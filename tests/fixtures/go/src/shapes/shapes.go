// Package shapes gives the fixture methods with value and pointer receivers.
package shapes

type Shape interface {
	Area() int
}

type Rect struct {
	W, H int
}

func (r Rect) Area() int { return r.W * r.H }

type Square struct {
	Side int
}

func (s *Square) Area() int { return s.Side * s.Side }
