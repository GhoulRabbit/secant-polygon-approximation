"""Rational secant and clipping checks, followed by separate disk checks."""

from fractions import Fraction as F
from itertools import combinations
from math import atan, cos, pi, sin, tan


def add(u, v):
    return (u[0]+v[0], u[1]+v[1])


def scale(k, u):
    return (k*u[0], k*u[1])


def subtract(u, v):
    return add(u, scale(-1, v))


def cross(u, v):
    return u[0]*v[1]-u[1]*v[0]


def cmul(u, v):
    return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0])


def circle(z):
    return ((1-z*z)/(1+z*z), 2*z/(1+z*z))


def oval(normal):
    tangent = (-normal[1], normal[0])
    second = cmul(normal, normal)
    third = cmul(second, normal)
    support = 1+third[0]/20+second[1]/16
    derivative = -3*third[1]/20+second[0]/8
    radius = 1-2*third[0]/5-3*second[1]/16
    assert radius > 0
    return add(scale(support, normal), scale(derivative, tangent)), scale(radius, tangent)


def secant_checks():
    normals = [circle(F(k, 3)) for k in range(-12, 13)] + [(F(-1), F(0))]
    total = 0
    for h in (F(1, 7), F(1, 2), F(2), F(11, 3)):
        A, g = 1+h, 1+2*h
        for na, nb in combinations(normals, 2):
            if cross(na, nb) == 0:
                continue
            if cross(na, nb) < 0:
                na, nb = nb, na
            a, da = oval(na)
            b, db = oval(nb)
            x, y = subtract(scale(A, a), scale(h, b)), subtract(scale(A, b), scale(h, a))
            assert add(x, scale(h/g, subtract(y, x))) == a
            assert add(x, scale(A/g, subtract(y, x))) == b
            assert cross(x, y) == g*cross(a, b)
            xa, xb, ya, yb = scale(A, da), scale(-h, db), scale(-h, da), scale(A, db)
            assert cross(xa, xb) == cross(ya, yb) < 0
            assert cross(y, ya)-cross(x, xa) == -g*cross(a, da)
            assert cross(y, yb)-cross(x, xb) == g*cross(b, db)
            assert ya == scale(-h/A, xa) and yb == scale(-A/h, xb)
            total += 1
    return total


def edges(poly):
    return zip(poly, poly[1:]+poly[:1])


def area(poly):
    return sum(cross(a, b) for a, b in edges(poly))/2


def clip_left(poly, x, y):
    direction = subtract(y, x)
    clipped = []
    for a, b in edges(poly):
        sa = cross(direction, subtract(a, x))
        sb = cross(direction, subtract(b, x))
        if sa >= 0:
            clipped.append(a)
        if sa*sb < 0:
            clipped.append(add(a, scale(sa/(sa-sb), subtract(b, a))))
    return clipped


def affine(p, k):
    return (2*p[0]+k*p[1]+3, p[0]+(k+2)*p[1]-7)


def clip_checks():
    total = 0
    for n in range(3, 13):
        for k in (0, 1, 3):
            polygon = [affine(circle(F(i-n//2, 2)), k) for i in range(n-1)]
            polygon.append(affine((F(-1), F(0)), k))
            assert area(polygon) > 0
            for alpha, beta in ((F(1), F(1)), (F(2),F(3)), (F(4),F(1))):
                h, g = alpha/(2*beta), 1+alpha/beta
                target = []
                arcs = F(0)
                for i, (x,y) in enumerate(edges(polygon)):
                    side = subtract(y, x)
                    a, b = add(x, scale(h/g, side)), add(x, scale((1+h)/g, side))
                    outward = (side[1], -side[0])
                    middle = add(scale(F(1,2), add(a,b)), scale(F(1+i, 2**24), outward))
                    target.extend((a, middle, b))
                    arcs += (cross(a, middle)+cross(middle, b))/2
                for i in range(len(target)):
                    u, v, w = target[i-2], target[i-1], target[i]
                    assert cross(subtract(v,u), subtract(w,v)) > 0
                intersect = target
                for x,y in edges(polygon):
                    intersect = clip_left(intersect, x, y)
                common = area(intersect)
                geometric = alpha*(area(target)-common) + beta*(area(polygon)-common)
                assert geometric == beta*(g*arcs - area(target))
                total += 1
    return total


def disk_checks():
    formulas = fourier = 0
    for alpha,beta in ((1,1), (1,3), (3,1), (7,5)):
        g = 1+alpha/beta
        for n in range(3, 102):
            theta = pi/n
            u = atan(tan(theta)/g)
            r = (cos(theta)**2 + sin(theta)**2/g**2)**(-0.5)
            assert abs(r*cos(theta)-cos(u)) < 3e-15
            polygon = n*r*r*sin(2*theta)/2
            missing = n*(u-sin(2*u)/2)
            geometric = beta*(polygon-pi)+(alpha+beta)*missing
            assert abs(geometric-beta*(g*n*u-pi)) < 2e-13
            formulas += 1
            if n > 26:
                continue
            phi = 0.197
            for m in range(1, 3*n+1):
                endpoints = [(phi+2*pi*j/n-u, phi+2*pi*j/n+u) for j in range(n)]
                direct = (alpha+beta)*sum((sin(m*b)-sin(m*a))/m for a,b in endpoints)
                expected = 0 if m%n else 2*(alpha+beta)*n*cos(m*phi)*sin(m*u)/m
                assert abs(direct-expected) < 2e-12
                fourier += 1
    return formulas, fourier


if __name__ == "__main__":
    print(f"Exact secant, Jacobian, eigenvalue and action identities: {secant_checks()} weighted chords.")
    print(f"Exact independent convex clipping comparisons: {clip_checks()} weighted polygon pairs.")
    models, harmonics = disk_checks()
    print(f"Floating-point geometric checks: {models} optimal disk polygons and {harmonics} Fourier responses.")
