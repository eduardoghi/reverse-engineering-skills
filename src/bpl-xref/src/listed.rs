//! Enums whose variants, names and list come from one table.

/// Declares an enum without data. `ALL` has every variant in order and
/// `as_str` gives the name written next to it, so a new variant cannot be left
/// out of what is built from the list, as a set of them.
macro_rules! listed {
    (
        $(#[$meta:meta])*
        $vis:vis enum $name:ident {
            $($(#[$doc:meta])* $variant:ident = $text:literal,)+
        }
    ) => {
        $(#[$meta])*
        $vis enum $name {
            $($(#[$doc])* $variant,)+
        }

        impl $name {
            $vis const ALL: [$name; [$($text),+].len()] = [$($name::$variant),+];

            $vis fn as_str(self) -> &'static str {
                match self {
                    $($name::$variant => $text,)+
                }
            }
        }
    };
}

pub(crate) use listed;
