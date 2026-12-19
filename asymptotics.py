"""High-precision independent check of the free polygon expansion on nonelliptic ovals.

The program solves the original two-crossing matching equations. It does not minimize
the relaxed local line objective used to derive the sixth coefficient.
"""

from bisect import bisect_left
from decimal import Decimal as D, getcontext
from math import cos, pi


getcontext().prec=56
PI=D("3.14159265358979323846264338327950288419716939937510582097494459")
ONE=D(1)
ZERO=D(0)


def sine_cosine(x):
    x=x%(2*PI)
    if x>PI:
        x-=2*PI
    if x<-PI:
        x+=2*PI
    x2=-x*x
    sin,ct=x,ONE
    s,c=sin,ct
    for i in range(1,70):
        sin*=x2/D((2*i)*(2*i+1))
        ct*=x2/D((2*i-1)*(2*i))
        s+=sin
        c+=ct
        if abs(sin)+abs(ct)<D("1e-58"):
            break
    return s,c


def plus(a,b): return (a[0]+b[0],a[1]+b[1])
def minus(a,b): return (a[0]-b[0],a[1]-b[1])
def times(k,a): return (k*a[0],k*a[1])
def wedge(a,b): return a[0]*b[1]-a[1]*b[0]
def basis(v,a,b): return (wedge(v,b)/wedge(a,b),wedge(a,v)/wedge(a,b))


def quadrature_nodes(n):
    result=[]
    for j in range(n):
        x=D(str(cos(pi*(j+.75)/(n+.5))))
        for _ in range(20):
            old,cur=ONE,x
            for k in range(2,n+1):
                old,cur=cur,((2*k-1)*x*cur-(k-1)*old)/k
            derivative=n*(x*cur-old)/(x*x-1)
            delta=cur/derivative
            x-=delta
            if abs(delta)<D("1e-51"):
                break
        result.append((x,2/((1-x*x)*derivative*derivative)))
    return result


class Oval:
    def __init__(self,m,e):
        self.m=m
        self.e=e
        self.amplitude=(1-m*m)*e
        self.area=PI*(1+self.amplitude*e/2)
        self.angle=PI/m
        sn,cs=sine_cosine(self.angle)
        self.axis=(cs,sn)

    def boundary(self,t):
        s,c=sine_cosine(t)
        sm,cm=sine_cosine(self.m*t)
        p=1+self.e*cm
        dp=-self.m*self.e*sm
        rad=1+self.amplitude*cm
        return (p*c-dp*s,p*s+dp*c),(-rad*s,rad*c)

    def primitive(self,t):
        sm,_=sine_cosine(self.m*t)
        s2,_=sine_cosine(2*self.m*t)
        return ((1+self.amplitude*self.e/2)*t+(self.amplitude+self.e)*sm/self.m+
                self.amplitude*self.e*s2/(4*self.m))/2

    def invariants(self):
        totals=[ZERO]*3
        m=self.m
        nodes=quadrature_nodes(18)
        for j in range(16):
            center=(D(j)+D(".5"))*self.angle/16
            half=self.angle/32
            for x,gw in nodes:
                sm,cm=sine_cosine(m*(center+half*x))
                r=1+self.amplitude*cm
                rp=-self.amplitude*m*sm
                rpp=-self.amplitude*m*m*cm
                cube=r**(ONE/3)
                density=cube*cube
                curvature=(1-rpp/(3*r)+4*rp*rp/(9*r*r))/cube**4
                mass=2*m*half*gw*density
                totals[0]+=mass
                totals[1]+=mass*curvature
                totals[2]+=mass*curvature**2
        return totals

    def initial(self,cells,g):
        # Approximate affine lengths only to start Newton's method.
        steps=1024
        stop=float(self.angle)
        cum=[0.]
        density=[(1+float(self.amplitude)*cos(self.m*stop*j/steps))**(2/3)
                 for j in range(steps+1)]
        for left,right in zip(density,density[1:]):
            cum.append(cum[-1]+.5*(left+right))
        def location(f):
            val=cum[-1]*float(f)/cells
            k=bisect_left(cum,val)
            return D(str((k-1+(val-cum[k-1])/(cum[k]-cum[k-1]))*stop/steps))
        return [[location(i+(1-1/g)/2),location(i+(1+1/g)/2)] for i in range(cells)]


def stationary_area(oval,n,g):
    cells=n//(2*oval.m)
    assert 2*oval.m*cells==n
    pars=oval.initial(cells,g)
    h=(g-1)/2
    A=1+h
    for iteration in range(20):
        data=[]
        for a,b in pars:
            p,dp=oval.boundary(a)
            q,dq=oval.boundary(b)
            x=minus(times(A,p),times(h,q))
            y=minus(times(A,q),times(h,p))
            data.append((x,y,times(A,dp),times(-h,dq),times(-h,dp),times(A,dq)))
        residuals=[abs(data[0][0][1]),abs(wedge(oval.axis,data[-1][1]))]
        for first,second in zip(data,data[1:]):
            residuals.extend(map(abs,minus(first[1],second[0])))
        residual=max(residuals)
        if residual<D("1e-41"):
            break
        # dx_i is constant+sensitivity*z. First vertex is constrained to its axis.
        const=(ZERO,-data[0][0][1])
        sens=(ONE,ZERO)
        changes=[]
        for i,(x,y,xa,xb,ya,yb) in enumerate(data):
            base=basis(const,xa,xb)
            coefficient=basis(sens,xa,xb)
            changes.append((base,coefficient))
            const=plus(times(base[0],ya),times(base[1],yb))
            sens=plus(times(coefficient[0],ya),times(coefficient[1],yb))
            if i+1<len(data):
                const=plus(const,minus(y,data[i+1][0]))
        z=-wedge(oval.axis,plus(data[-1][1],const))/wedge(oval.axis,sens)
        for ab,(base,coefficient) in zip(pars,changes):
            ab[0]+=base[0]+z*coefficient[0]
            ab[1]+=base[1]+z*coefficient[1]
    else:
        raise ValueError(("No convergence",n,str(residual)))
    angles=[v for pair in pars for v in pair]
    assert 0<angles[0] and angles[-1]<oval.angle and all(a<b for a,b in zip(angles,angles[1:]))
    arc=sum(oval.primitive(b)-oval.primitive(a) for a,b in pars)*2*oval.m
    action=g*arc-oval.area
    poly=sum(wedge(x,y)/2 for x,y,*_ in data)*2*oval.m
    chords=sum(wedge(oval.boundary(a)[0],oval.boundary(b)[0])/2 for a,b in pars)*2*oval.m
    by_areas=poly-oval.area+g*(arc-chords)
    assert abs(action-by_areas)<D("1e-46")
    return action,residual,iteration


def run(oval,g,mesh_sizes):
    length,mean_integral,square=oval.invariants()
    q=1/g**2
    c3=(1-q)/24
    c5=(1-q)*(2-3*q)/480
    c7=(1-q)*(17-60*q+45*q*q)/40320
    v2 = square * length**3/(2*PI)**4
    v1 = mean_integral * length/(2*PI)**2
    assert v2>1 and (1+v2-2*v1) <= 17*(v2-1)
    pred=c7*square-4*c5*c5/(3*c3)*(square-mean_integral**2/length)
    output=[]
    for n in mesh_sizes:
        h=length/n
        error,res,it=stationary_area(oval,n,g)
        observed=(error-c3*length*h*h-c5*mean_integral*h**4)/h**6
        output.append(dict(n=n,coefficient=float(observed),predicted=float(pred),
                           difference=float(observed-pred),closure_residual=float(res),newton_steps=it))
    errors=[abs(x["difference"]) for x in output]
    assert errors[-1]<errors[0]/14,output
    assert errors[-1]<float(abs(pred))*.018,output
    return output


if __name__=="__main__":
    result={}
    for label,g in (("equal",D(2)),("vanishing_fourth",(D(3)/2).sqrt()),("small_g",D("1.12")),("large_g",D(5))):
        for m,e in ((3,D(".035")),(4,D(".015"))):
            result[f"{label}_harmonic_{m}"]=run(Oval(m,e),g,[2*m*j for j in (4,8,16,32,64)])
    for lab, rows in result.items():
        print(lab, "expected %.10e" % rows[0]["predicted"])
        for z in rows:
            print("n=%4d  measured=%.10e  diff=%+.5e  closure=%.2e" %
                  (z["n"],z["coefficient"],z["difference"],z["closure_residual"]))
