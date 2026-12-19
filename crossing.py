"""Equality with the reference ellipse along a symmetric stationary branch.

This is a numerical check of the displacement in Theorem 5.2. The computed
branch is not assumed to minimize. The expansion applies at every critical phase.
"""
from asymptotics import D, PI, ONE, Oval, stationary_area, sine_cosine


def atan_small(z):
    assert abs(z) < D('.2')
    term, total = z, z
    for i in range(1,70):
        term *= -z*z
        total += term/(2*i+1)
        if abs(term) < D('1e-55'):
            break
    return total


def compare(oval):
    length, first, second = oval.invariants()
    rho = length/(2*PI)
    a = rho**2 * first/length
    b = rho**4 * second/length
    assert a < 1 < b
    q0 = D(2)/3
    delta = (b-1)/(84*(1-a))
    print('harmonic',oval.m, 'predicted scaled shift = %.12f' % delta)
    residuals = []
    for n in [2*oval.m*j for j in (6,12,24,48)]:
        s,c = sine_cosine(PI/n)
        step = (2*PI/n)**2

        def gap(q):
            assert 0 < q < 1
            g = 1/q.sqrt()
            disk = n*g*atan_small(s/(g*c))-PI
            value, err, _ = stationary_area(oval,n,g)
            assert err < D('1e-41')
            return (rho**3 * disk - value)/(1-q)

        x,y = q0,q0+step*delta
        fx,fy = gap(x),gap(y)
        assert fx>0
        for _ in range(9):
            if abs(fy) < D('1e-35'):
                break
            z = y-fy*(y-x)/(fy-fx)
            x,fx,y,fy=y,fy,z,gap(z)
        assert y>q0 and abs(fy)<D('1e-35')
        if residuals:
            assert previous > y
        previous=y
        diff = (y-q0)/step-delta
        residuals.append(abs(diff))
        print('n=%4d  q=%.14f  scaled shift=%.12f  diff=%+.4e' %
              (n,y,(y-q0)/step,diff))
    assert residuals[-1] < residuals[0]/20
    assert residuals[-1] < delta/100


if __name__ == '__main__':
    compare(Oval(3,D('.035')))
    compare(Oval(4,D('.015')))
