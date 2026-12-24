"""Exact terminal reference data. Coordinate unit 1/6, squared length unit 1/36."""
A,B,C,D = (0,0),(6,0),(6,6),(0,6)
U,V,W,Z = (0,3),(3,0),(6,3),(3,6)
# A coordinate (a,b) denotes (a+b*sqrt(3))/6. Integers denote (a,0).
a=(12,-6)  # 2-sqrt(3)
r=(-6,6)   # 1-T7/2
s=(-18,12) # 1-T7
h=(6,-3)   # (2-sqrt(3))/2
k=(0,3)
cases = {
 2: ((72,0), [A,C]),
 3: ((288,-144), [A,(6,a),(a,6)]),
 4: ((36,0), [A,B,C,D]),
 5: ((18,0), [A,B,C,D,(3,3)]),
 6: ((13,0), [B,C,(2,0),(2,6),U,(4,3)]),
 7: ((1008,-576), [C,(0,r),(r,0),(6,s),(s,6),(s,s),A]),
 8: ((72,-36), [A,B,C,D,(3,h),(k,3),(3,k),(h,3)]),
 9: ((9,0), [A,B,C,D,U,V,W,Z,(3,3)])
}

def pair(x):
    return (x,0) if type(x) is int else x

def site(n):
    t2, config = cases[n]
    return t2, [tuple(map(pair,pt)) for pt in config]
