"""Price certificates for RunClocks and RowRelay. Requires C++17 and Python 3."""
from fractions import Fraction as Q
from pathlib import Path
import re
import subprocess
import tempfile


PRICES = """constexpr int M = 160, H = M/2, K = 33057, J = 13;
constexpr Int target = 17236400000;
constexpr Int P[M+1] = {
    0, 2690344, 10761378, 24213099, 43045510, 67258609, 96852398,
    131826875, 172182040, 217917895, 269034438, 325531670, 387409591, 454668200,
    538778368, 550267312, 561062957, 573245199, 586165759, 606036977, 635630766,
    670605243, 710960408, 756696263, 807812806, 864310038, 926187959, 993446568,
    1077556736, 1089045680, 1100534624, 1112023567, 1124944127, 1144815345, 1174409134,
    1209383611, 1249738776, 1295474631, 1346591174, 1403088406, 1464966327, 1532224936,
    1616335104, 1627824048, 1639312992, 1650801936, 1686660418, 1703438229, 1732556094,
    1786822446, 1841088797, 1857340773, 1885741285, 1943313433, 2003744695, 2071003304,
    2155113472, 2166602416, 2178091360, 2189580304, 2243846655, 2299792466, 2322910469,
    2377176821, 2379867165, 2396119141, 2439759598, 2494025949, 2542523063, 2609781672,
    2693891840, 2705380784, 2716869728, 2728358672, 2782625023, 3304187983, 3359930969,
    3416412274, 3473631896, 3531589836, 3590337306, 3649084777, 3651775121, 3700212282,
    3805846980, 3864930508, 4398049590, 4452315941, 4455006286, 4463077319, 4476529041,
    4495361452, 4519574551, 4549168339, 4599641531, 4644227182, 4689284639, 4725027919,
    4791228419, 4852717790, 4936827958, 4991094309, 5002583253, 5013378899, 5025561141,
    5038481701, 5058352919, 5087946707, 5138419899, 5183005550, 5232099979, 5263806287,
    5330006787, 5391496158, 5475606326, 5529872677, 5541361621, 5552850565, 5564339509,
    5577260069, 5616975802, 5626725075, 5677198267, 5721783918, 5770878347, 5802584655,
    5868785155, 5930274526, 6014384694, 6068651045, 6080139989, 6091628933, 6103117877,
    6138976360, 6155754170, 6184872036, 6239138387, 6293404739, 6309656715, 6341363023,
    6407563523, 6469052894, 6553163062, 6607429413, 6618918357, 6630407301, 6641896245,
    6697842056, 6752108408, 6775226411, 6829492762, 6832183107, 6848435083, 6892075539,
    6946341891, 7007831262, 7091941430, 7146207781, 7157696725, 7169185669, 7180674613
};
constexpr Int L[H+1] = {
    0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0,
    0, 838506827, 838506827, 838506827, 838506827, 1021436215, 1021436215,
    1021436215, 1021436215, 1021436215, 1021436215, 1329865861, 1329865861, 1329865861,
    1329865861, 1805705857, 1805705857, 1805705857, 1805705857, 1805705857, 1805705857,
    2329842087, 2329842087, 2329842087, 2329842087, 2329842087, 2632180715, 2663741525,
    2669064560, 2678850543, 2678850543, 2678850543, 2706652036, 2744913909, 2744913909,
    2744913909, 2744913909, 2819325387, 2819325387, 2819325387, 2819325387, 2819325387,
    2819325387, 2819325387, 2819325387, 2819325387
};
"""
M, K, UNIT, TARGET = 160, 33057, 10**10, 17236400000
P, L = ([int(n) for n in re.findall(r'\d+', block)]
        for block in re.findall(r'constexpr Int [PL]\[.\+1\] = \{([^}]+)\}', PRICES))


def ordinary():
    """Use the identical all-list DP and segment tests as in TableRecursion."""
    source = Path(__file__).with_name("clocks.cpp").read_text()
    start, finish = source.index("constexpr int M"), source.index("Int Lc(")
    source = source[:start] + PRICES + source[finish:]
    old = 'require(Wide(target)*target>Wide(3)*W(M)*W(M), "strict gap");'
    assert source.count(old) == 1
    new = (f'require(M=={M} && K=={K} && target=={TARGET} && '
           f'W(M)=={UNIT}, "run prices");')
    source = source.replace(old, new)
    with tempfile.TemporaryDirectory() as name:
        cpp = Path(name, "check.cpp")
        cpp.write_text(source)
        binary = Path(name, "check")
        subprocess.run(["g++", "-std=c++17", "-O2", str(cpp), "-o", str(binary)],
                       check=True)
        subprocess.run([str(binary)], check=True)


def packed(w, x):
    c, r = divmod(w, x)
    return c*x*x + r*r


def runs():
    """Round amplitudes up for energy and down for the price."""
    assert len(P) == M+1 and len(L) == M//2+1 and P[-1]+L[-1] == UNIT
    assert Q(K, M*M) < Q('1.29130')
    assert Q(K, M*M)*Q(1, 4) > Q('.210')
    assert Q(K, M*M)-1 > Q('.210')
    smallest = [10*UNIT]*2
    count = 0
    for i in range(4*M//5+1, M+1):
        for j in range(M//2+1, i+1):
            for x in range(M//2+1, i+1):
                a = min(packed(i, x), K)
                b = min(packed(j, x), K-a)
                c = K-a-b
                # The lower x bin includes the whole interval [0,1/2].
                step = 2*UNIT*(M-x)*(2*x-2-M)//(5*M*M)
                first = UNIT*a*(M-i)//(i*M*M) + UNIT*b*(M-j)//(j*M*M)
                base = P[i-1]+P[j-1]+2*(L[-1]-L[M-x+1])
                # If c=0, omitting the entire third price is safe.
                for k in range(j+1 if c else 1):
                    h = max(2, k)
                    q = max(step, first + UNIT*c*(M-h)//(h*M*M))
                    if q >= 2100000000:
                        continue
                    price = base+P[max(0, k-1)]
                    smallest[0] = min(smallest[0], price+2*q//5)
                    smallest[1] = min(smallest[1], price+4*q)
                    count += 1
    print("run boxes", count, "floored bounds", *smallest)
    for a, slope, delta in zip(smallest, (Q(2, 5), 4), (Q('.210'), Q('.064'))):
        assert a > TARGET+UNIT*slope*delta


def forces():
    max_e = Q("1.29600")
    assert 1 + Q(".210")/Q("1.29130") < Q("1.2")
    A = Q(".004857")
    assert (1-A)**2*3 < Q(TARGET, UNIT)**2
    for G, slope, d, W in ((Q(".51"), Q(2, 5), Q(".210"), 5),
                           (Q(1, 8), 4, Q(".064"), 128)):
        f = (1+d/max_e)*(1-max_e*G/6)-G*W*A/slope
        lower = f-(max_e+d)*Q(".0005")
        assert lower > Q("1.0008")
        assert 1+100*Q(".000001") == Q("1.0001")
        print("wall bound", G, "threshold", W, "lower count", lower)


if __name__ == "__main__":
    ordinary()
    runs()
    forces()
