use serde::{Deserialize, Deserializer, ser};
use serde_json::{Map, Value};

/// A present key, `null` included, is `Some`; serde's default gives `None` when it is absent.
pub(crate) fn present<'de, D, T>(d: D) -> Result<Option<Option<T>>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(d).map(Some)
}

/// A present non-nullable key must deserialize as `T` (refusing explicit `null`); serde's
/// default gives `None` when absent.
pub(crate) fn non_null<'de, D, T>(d: D) -> Result<Option<T>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(d).map(Some)
}

pub(crate) fn check_extra<E: ser::Error>(
    extra: &Map<String, Value>,
    forbidden: &[&str],
) -> Result<(), E> {
    for key in extra.keys() {
        if forbidden.contains(&key.as_str()) {
            return Err(E::custom(format!("extra must not contain key {key:?}")));
        }
    }
    Ok(())
}

/// Implements `serde::Serialize` for a contract wire struct with an `extra: Map<String, Value>`
/// field: refuses any known (or extra-forbidden) key in `extra`, omits `#[skip_if_none]` fields
/// when `None` (keeping `Some(None)` as `null`), and writes flattened `extra` entries directly
/// through `SerializeMap` without `#[serde(flatten)]` indirection.
macro_rules! impl_checked_wire {
    (
        $ty:ty {
            $( $(#[$attr:ident])? $field:ident ),* $(,)?
            $( ; forbid: [$($forbid:literal),* $(,)?] )?
        }
    ) => {
        impl serde::Serialize for $ty {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                use serde::ser::SerializeMap;
                crate::wire::check_extra(
                    &self.extra,
                    &[$(stringify!($field),)* $($($forbid,)*)?],
                )?;
                let mut map = serializer.serialize_map(None)?;
                $(
                    crate::wire::impl_checked_wire!(@entry map, self.$field, stringify!($field) $(, $attr)?);
                )*
                for (k, v) in &self.extra {
                    map.serialize_entry(k, v)?;
                }
                map.end()
            }
        }
    };
    (@entry $map:ident, $val:expr, $key:expr, skip_if_none) => {
        if $val.is_some() {
            $map.serialize_entry($key, &$val)?;
        }
    };
    (@entry $map:ident, $val:expr, $key:expr) => {
        $map.serialize_entry($key, &$val)?;
    };
}

pub(crate) use impl_checked_wire;
