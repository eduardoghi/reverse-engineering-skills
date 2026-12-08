// Package fixturedep is a local module, so that the fixtures list a dependency without downloads.
package fixturedep

//go:noinline
func Value() int { return 7 }
