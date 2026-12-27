use std::io;

pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug)]
pub enum Error {
    /// What is wrong with the installer. Its name goes in front when this is shown.
    Installer(String),
    /// Stdout can't be written.
    Output(io::Error),
}

pub fn fail<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::Installer(message.into()))
}
