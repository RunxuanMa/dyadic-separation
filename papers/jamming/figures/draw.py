"""Deterministic TikZ plates for both editions. Python 3.10+, standard library.

The two cell drawings and the filling diagrams use the quadratic-integer
coordinates of the independent checkers. The strip plate uses their face
constructors. Conversion and rounding are for the final printed paths only.
Use --check to compare with the versioned TikZ sources without writing them.
"""
from argparse import ArgumentParser
from itertools import combinations
from math import sqrt, exp, log
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "check"))
import extended as ext
from verify import Z, zero, H, r, gap, O

SQ2, SQ3 = sqrt(2), sqrt(3)
L = SQ2*(2+SQ3)
out = []
ap = out.append


def num(x):
    return '0' if abs(x) < .0000005 else f'{x:.6f}'.rstrip('0').rstrip('.')


def pt(x):
    return '(' + ','.join(map(num, x)) + ')'


def line(a, b, opts='ink,line width=.45pt'):
    ap(r'\draw['+opts+'] '+pt(a)+' -- '+pt(b)+';')


def box(a, b, opts):
    ap(r'\path['+opts+'] '+pt(a)+' rectangle '+pt(b)+';')


def path(xs, opts, closed=True):
    ap(r'\path['+opts+'] '+' -- '.join(map(pt, xs))+(' -- cycle;' if closed else ';'))


def disk(x, rad, opts='fill=ink'):
    ap(r'\path['+opts+'] '+pt(x)+' circle[radius='+num(rad)+'cm];')


def label(x, t, opts=''):
    ap(r'\node['+opts+'] at '+pt(x)+' {'+t+'};')


def duo(en, zh):
    return r'\figtext{'+en+'}{'+zh+'}'


def arrow(a, b, text, offset=(0,0)):
    line(a, b, '{Stealth[length=1.55mm]}-{Stealth[length=1.55mm]},ink,line width=.4pt')
    label(tuple((p+q)/2+t for p,q,t in zip(a,b,offset)), text, 'fill=white,inner sep=1.4pt')


def val(t):
    return (t.a + SQ3*t.b)/2


def cells():
    for m, x0, size in [(1,.12,6.83), (2,7.65,7.34)]:
        pts, contacts, clear, _, _ = ext.grid(m, [0]*m, 6)
        assert len(pts) == 23*m*m+4*m
        assert set(contacts) == ext.distances(pts)
        s = size/(m*L+1)
        y0 = (7.34-size)/2+.28
        def xy(x, y):
            return x0+(x+.5)*s, y0+(y+.5)*s

        def at(p):
            return xy(*[val(t)/SQ2 for t in clear(p)[:2]])

        def wheel(p):
            d = min((at(p)[0]-xy(L*(a+.5),0)[0])**2
                    +(at(p)[1]-xy(0,L*(b+.5))[1])**2
                    for a in range(m) for b in range(m))
            return d < 1.1*s*s

        box((x0,y0),(x0+size,y0+size),'draw=ink,line width=.68pt')
        if m == 2:
            rim = [(4*H+u,v) for u,v in ext.RIM]
            assert set(rim) <= pts and (4*H,zero) not in pts
            path(map(at, rim), 'fill=gold!14')
        for p in sorted(pts,key=ext.ordinal):
            style = ('fill=accent!14,draw=accent!76' if wheel(p)
                     else 'fill=ink!5,draw=slate!75')
            disk(at(p), .5*s, style+',line width=.35pt')
        for i in range(m+1):
            v = L*i
            for a,b in ((xy(0,v),xy(m*L,v)),(xy(v,0),xy(v,m*L))):
                line(a,b,'slate,dash pattern=on 2pt off 1.2pt,line width=.44pt')
        for a,b in sorted(contacts, key=lambda pq:tuple(map(ext.ordinal,pq))):
            t = 'accent' if wheel(a) or wheel(b) else 'ink'
            line(at(a), at(b), t+(',line width=.69pt' if m == 1 else ',line width=.43pt'))
        if m == 2:
            path(map(at, rim), 'draw=rust,line width=.87pt')
        for p in sorted(pts,key=ext.ordinal):
            t = 'accent' if wheel(p) else ('rust' if zero in clear(p) else 'ink')
            disk(at(p), .056 if m == 1 else .038, 'fill='+t)
        label((x0+size/2,-.02),
              f'$m={m}' + r',\quad n=' + str(len(pts)) + '$')


def strips():
    for start, width, w, l in [(.08,5.84,0,0),(6.93,8.02,2,1)]:
        U,V=2*H+2*w,2*H+2*l
        s = width/val(U)
        y0 = .44+(6.59-s*val(V))/2
        def at(z):
            return start + val(z[0])*s, y0 + val(z[1])*s
        def home(z):
            return all(not (-t).pos() for t in (z[0],z[1],U-z[0],V-z[1]))
        faces = []
        for i in (zero,U):
            for j in (zero,V):
                ext.chamber(lambda *x:faces.append((x,'ink!5')), (i,j), None)
        a = 1+r
        ext.append_grid(lambda *x:faces.append((x,'accent!13')),a,a,w+1,l+1)
        for u in (zero,U):
            ext.bridge(lambda *x:faces.append((x,'rust!17' if len(x)==4 else 'gold!17')),
                       zero,u,l,True)
        for v in (zero,V):
            ext.bridge(lambda *x:faces.append((x,'rust!17' if len(x)==4 else 'gold!17')),
                       zero,v,w)
        pset = set()
        ap(r'\begin{scope}')
        ap(r'\clip '+pt(at(O))+' rectangle '+pt(at((U,V)))+';')
        for face,c in faces:
            for i,p in enumerate(face):
                assert gap(p,face[i-1]) == Z(4)
                if home(p):
                    pset.add(p)
            path(map(at,face),'draw=ink,line width=.52pt,fill='+c)
        ap(r'\end{scope}')
        box(at(O),at((U,V)),'draw=slate,dash pattern=on 2pt off 1.5pt,line width=.44pt')
        for point in sorted(pset,key=ext.ordinal):
            disk(at(point),.043)
        x,y=at((a,a))
        X,Y=at((U-a,V-a))
        for b,c in [((x,y),(X,y)),((X,y),(X,Y))]:
            line(b,c,'accent,line width=1.23pt')
        label(((x+X)/2,y+.29),r'$\alpha_{ij}$','accent,fill=pale,inner sep=.45pt')
        label((X-.29,(y+Y)/2+.06),r'$\beta_{ij}$','accent,fill=pale,inner sep=.45pt')
        for z,delta,t in [((H,zero),(-.37,.32),r'$\xi_{ij}$'),
                          ((zero,H),(.36,-.31),r'$\eta_{ij}$')]:
            p = at(z)
            b = (p[0]+(.5*s if z[0]==zero else 0),p[1]+(.5*s if z[1]==zero else 0))
            line(p,b,'rust,line width=1.16pt')
            label((p[0]+delta[0],p[1]+delta[1]),t,'rust')
        label((start+width/2,0),r'$s_i='+str(w)+r',\qquad s_j='+str(l)+'$')


def checker():
    m=6
    step=.99
    for section,left in enumerate((.7,8.38)):
        def coord(i,j):
            return left+step*i,.52+step*j
        for i in range(m):
            for j in range(m):
                full = section==0 or (i+j)%2 or i*j*(m-1-i)*(m-1-j)==0
                box(coord(i,j),coord(i+1,j+1),
                    'draw=slate!42,line width=.32pt,fill='+('accent!7' if full else 'white'))
                c=coord(i+.5,j+.5)
                if full:
                    disk(c,.114,'fill=accent')
                else:
                    disk(c,.114,'draw=rust,line width=.85pt')
        for i in range(1,m):
            for j in range(1,m):
                disk(coord(i,j),.096,'fill=white,draw=rust,line width=.8pt')
        box(coord(0,0),coord(m,m),'draw=ink,line width=.72pt')
        f=(36,28)[section]
        label((left+m*step/2,0),f'$F={f}'+r',\quad M='+str(61-f)+'$')


def fillings():
    for cx, group in zip((2.38,7.49,12.60), ([], [0,4,8], list(range(0,12,2)))):
        def at(x):
            return cx+.977*val(x[0]),2.83+.977*val(x[1])
        path(map(at,ext.RIM),'fill=gold!6')
        added = [O]+[ext.TIPS[j] for j in group] if group else []
        for x in ext.RIM:
            disk(at(x),.977/2,'draw=slate!85,line width=.34pt,fill=ink!5')
        for x in added:
            disk(at(x),.977/2,'draw=accent,line width=.38pt,fill=accent!13')
        for p,q in combinations([*ext.RIM,*added],2):
            if gap(p,q) != Z(4):
                continue
            style = 'rust' if q in added and p in ext.RIM else (
                    'accent' if q in added else 'ink')
            line(at(p),at(q),style+',line width=.74pt')
        for x in ext.RIM:
            disk(at(x),.044)
        for x in added:
            disk(at(x),.061,'fill=accent')
        label((cx,.025),duo(f'{len(added)} added',f'填入 {len(added)} 点'))

def layers():
    m,k=7,8
    # The positive root of (1+k^2) delta^2 + 2m delta + m^2 - k^2.
    delta = (sqrt(m*m+(1+k*k)*(k*k-m*m))-m)/(1+k*k)
    h=(m+delta)/k
    assert 0 < delta < .5 and abs(h*h+delta*delta-1)<1e-12
    for zoom,(s,n,z) in enumerate(((.805,m,k),(2.23,2,2))):
        def at(i,j):
            return (.18 if not zoom else 8.3)+s*(i+delta*(j%2)+.5),s*(h*j+.5)+.12
        u,v=at(0,0)
        w=u+(n+delta)*s
        t=v+z*h*s
        if not zoom:
            box((u-.5*s,v-.5*s),(w+.5*s,t+.5*s),'draw=ink,line width=.65pt')
        else:
            line((u-.18,v),(w+.26,v),'slate,densely dotted')
            line((u-.18,v+h*s),(w+.26,v+h*s),'slate,densely dotted')
            line((u,v-.46),(u,t),'slate,densely dashed')
            line((u+delta*s,v-.46),(u+delta*s,v+h*s),'slate,densely dashed')
        for j in range(z+1):
            for i in range(n+1):
                c=at(i,j)
                if not zoom:
                    disk(c,.5*s,('fill=ink!5,draw=slate!65' if j%2==0
                                 else 'fill=accent!9,draw=accent!65')+',line width=.33pt')
        if not zoom:
            box((u,v),(w,t),'draw=slate,densely dashed,line width=.43pt')
        for j in range(z+1):
            for i in range(n+1):
                c=at(i,j)
                if i<n:
                    line(c,at(i+1,j),'ink,line width=.58pt')
                if j<z:
                    line(c,at(i,j+1),'accent,line width=.69pt')
        for j in range(z+1):
            for i in range(n+1):
                disk(at(i,j),.043 if not zoom else .085,'fill='+('accent' if j%2 else 'ink'))
        if zoom:
            arrow((u,v-.42),(u+delta*s,v-.42),r'$\delta$',(0,-.26))
            arrow((w+.19,v),(w+.19,v+h*s),r'$h$',(.22,0))
            label((u+delta*s/2-.20,v+h*s/2),r'$1$','accent,anchor=east')
            label((u+1.5*s,t+.26),r'$1$')
            label((u+.5*s,t+.26),r'$1$')
        else:
            label(((u+w)/2,-.24),r'$m=7,\qquad k=8$')


def spectrum():
    P = 3.141592653589793/(4*L*L)
    low,reg,hi,hexmax = P*19.5,P*23,P*30,3.141592653589793/(2*SQ3)
    f = [(0,1),(4,40),(5,93),(6,38),(7,2)]
    def evaluate(t):
        a = [exp(t*w)*b for w,b in f]
        x = sum(w*c for (w,b),c in zip(f,a))/sum(a)
        h = log(sum(a))-x*t
        return P*(39+3*x)/2,(log(2)+3*h)/(39+3*x)
    def left(x):
        return .13+6.72*(x-.52)/.42

    for t in (.55,.65,.75,.85,.90):
        line((left(t),.05),(left(t),4.32),'slate!24,line width=.35pt')
        label((left(t),-.18),'$%.2f$'%t,'font=\\scriptsize')
    line((left(.52),.05),(left(.94),.05),'ink,-Stealth')
    label((left(.94),-.21),r'$\phi$')
    bands = [
        (low,hexmax,3.74,'ink','Subsequences','点数子序列'),
        (low,hi,2.74,'accent','Every large population','全部大点数'),
        (reg,hi,1.74,'rust','Original array','原阵列'),
        (3.141592653589793/4,hexmax,.74,'slate','Staggered grid','交错网格')
    ]
    for l,u,y,c,en,zh in bands:
        label((left(.52),y+.29),duo(en,zh),'anchor=west,text='+c+',font=\\small')
        line((left(l),y),(left(u),y),c+',line width=1.7pt')
        for x in (l,u):
            disk((left(x),y),.07,'fill='+c)
    def right(x,y):
        return 8.29+6.04*(x-low)/(hi-low),.05+12.6*y
    for y in (.1,.2,.3):
        line(right(low,y),right(hi,y),'slate!27,line width=.38pt')
        label(right(low,y),'$%.1f$'%y,'font=\\scriptsize,anchor=east')
    for x in (.55,.65,.75,hi):
        a,b=right(x,0)
        line((a,b),(a,b-.07))
        label((a,b-.27),'$%.3f$'%x if x>.8 else '$%.2f$'%x,'font=\\scriptsize')
    line(right(low,0),right(hi+.028,0),'ink,-Stealth')
    line(right(low,0),right(low,.355),'ink,-Stealth')
    label(right(low+.012,.342),r'$s_{\rm arr}(\phi)$','anchor=west')
    label(right(hi+.030,-.016),r'$\phi$')
    xy=[right(*evaluate(i/32)) for i in range(-384,385)]
    xy=[right(low,log(2)/39)]+xy+[right(hi,4*log(2)/60)]
    path([right(low,0),*xy,right(hi,0)],'fill=accent!7,fill opacity=.6')
    path(xy,'draw=accent,line width=1.1pt,line join=round',False)
    for c in (xy[0],xy[-1]):
        disk(c,.058,'fill=accent')
    c=max(xy,key=lambda t:t[1])
    disk(c,.068,'fill=rust')
    label((c[0],c[1]+.3),r'$\log\mu$','rust')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    for name,draw in [('cell',cells), ('strips',strips), ('checker',checker),
                      ('fillings',fillings), ('layers',layers), ('spectrum',spectrum)]:
        out.clear()
        ap('% Generated by figures/draw.py. Lengths in cm.')
        ap(r'\begin{tikzpicture}[x=1cm,y=1cm,line cap=round,line join=round,'
           r'every node/.style={font=\small,text=ink,inner sep=.6pt}]')
        draw()
        ap(r'\end{tikzpicture}')
        content = '\n'.join(out)+'\n'
        target = HERE / (name+'.tex')
        if args.check:
            if target.read_text(encoding='utf-8') != content:
                raise SystemExit(f'Figure needs regeneration: {target.name}')
        else:
            target.write_text(content, encoding='utf-8',newline='\n')
        print(f"{target.name}: {len(out)} lines")


if __name__ == '__main__':
    main()
