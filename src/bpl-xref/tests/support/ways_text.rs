/// `text`, that `case` prints, without what its maps say of the rest of the
/// program, which the tests of the ways into a jump read.
pub fn without_ways(text: &str) -> String {
    text.split_inclusive('\n')
        .filter(|line| {
            !line.starts_with("    no other value comes by the paths of the flow of ")
                && !line.contains(" ended before the image was searched for other ways into ")
        })
        .collect()
}
