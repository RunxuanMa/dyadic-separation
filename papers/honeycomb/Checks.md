# 有限检查与复现

以下程序对具体整数表、有限路径、实际接触例子或不等式的有理乘子做检查。连续极限、全局最优和接触力取样的证明在各篇正文，程序没有对 $J(n)$ 作数值估计。运行时不要使用 Python 的 `-O` 选项，检查依赖断言。

在 `papers/honeycomb` 中运行。除 `choice_dual.py` 外使用 Python 3.10 及以上的标准库，本次使用 Python 3.12.16。短检查可用

```sh
python3 -B same_side.py --slow
python3 -B same_side_sweep.py
python3 -B wall_shift.py
python3 -B double_turn.py
python3 -B moving_rank.py
python3 -B wall_intervals.py
python3 -B channel_square.py
```

## 同侧重接

[same_side.py](same_side.py) 独立从水平力时刻恢复全部轨道后逐项核对。第一批 24,000 张原网有 470,444 次重接，其中 402,204 次六臂齐全，226,656 次选择的 $B$ 份不构成末段。第二批把竖力份数上限提高到 44，有 27,098 次重接。两批合计 497,542 次。

```sh
python3 -B same_side.py --trials 24000 --seed 1901 --all-up-to 6 --nmax 12 --radius 6 --slow
python3 -B same_side.py --trials 3600 --seed 30041 --all-up-to 3 --nmax 44 --radius 9 --slow
```

[same_side_sweep.py](same_side_sweep.py) 在给定范围枚举原网。初始标签、时刻、允许加进的水平力均有限。对每张网遍历全部非空出口选择，若同时选择两轴就核对两种顺序。网的呈现约定见文件开头。

| 参数 | 原网数 | 选择和处理顺序合计 |
|---|---:|---:|
| 3 份，半径 1，额外水平力至多 1 | 113,280 | 1,029,120 |
| 4 份，半径 1，额外水平力 0 | 137,907 | 2,947,688 |
| 2 份，半径 2，额外水平力至多 1 | 1,435,552 | 4,998,656 |

```sh
python3 -B same_side_sweep.py --n 3
python3 -B same_side_sweep.py --n 4 --extra 0
python3 -B same_side_sweep.py --n 2 --radius 2 --first -2 --last 2 --extra 1
```

[wall_shift.py](wall_shift.py) 在半平面直接生成整数力，再换坐标读表。30,000 张网有 13,009 张含奇数排入口。核对 247,800 次旋转坐标中的上行移动、94,506 次水平移动。其中 80,818 次两轴同时动，已计入前述类别。

```sh
python3 -B wall_shift.py --seed 33311 --max-units 15 --width 18 --trials 30000 --all-up-to 5
```

## 几何例子和名次

[double_turn.py](double_turn.py) 检查 1,979 个有理旋转参数下的几何与平衡，另对三个参数各检查一个含 145,861 个顶点的固定外部区域，沿正力接触及方向约束推出内部所有一阶速度为零。无限网和任意有限区域的论证见 [DoubleTurn](DoubleTurn.md)。

```sh
python3 -B double_turn.py --radius 220 --through 2048
```

[moving_rank.py](moving_rank.py) 在 11,716,640 组路径中核对名次。17,918,470 对端点间距恰好符合全程速度上限，其中 16,421,942 对的名次区间不重叠。出现次数取决于枚举方式，不能用作概率。逐排枚举 1,492,992 组，8,957,952 个截口。额外 350,000 组有理数据核对导数、交叉点付款和逐排比较。

```sh
python3 -B moving_rank.py --walks 5 --count 4 --radius 3 --rows 0 --random 0
python3 -B moving_rank.py --walks 0 --rows 6 --random 350000 --seed 754441
```

[wall_intervals.py](wall_intervals.py) 的两个整数构造共 154 张实际平衡网，累计 18,979,114 个顶点。按格桶检查所有可能相距不超过一的点对，核对每个顶点的两个力分量，并检查 158,312 个由受力点确定的闭区间。另在两族例子所有折点比较式 (6) 的两边并核对式 (5) 取等。改变逐边荷载、加上横贯整墙的高压直排，沿两轴分别反射，另核对有体力时式 (6) 的 7,392 个截线和力矩原点组合。另对 108,000 条有理方向路径，从两端各核对一次局部代价。后者检验路径上的不等式，无需整张网可实现。

```sh
python3 -B wall_intervals.py --through 155 --trials 108000 --seed 71943
```

## 独立有限一阶检验

[choice_dual.py](choice_dual.py) 使用 NumPy 2.3.5、SciPy 1.17.0 和副分支的 [star_budget.py](../bulk-jumps/certificates/star_budget.py)、[outer_transfer.py](../bulk-jumps/certificates/outer_transfer.py)。可在仓库相应目录运行，或将这两个原文件所在目录放进 `PYTHONPATH`。不调用本目录的重接算法。先用线性规划寻找乘子，再用有理数检查全部符号与每一个坐标的等式。求解器未给出可核对乘子时程序中断，不将数值失败计为反例。各种子下生成的网络可以重复。同一组外臂上相同的目标向量只检查一次。

| 模式 | 核对的有理等式 | 其中六臂均有力 |
|---|---:|---:|
| direct | 42,239 | 26,123 |
| A-to-P | 6,161 | 3,707 |
| B-to-P | 10,483 | 5,152 |
| combined | 61,534 | 49,144 |
| choice | 49,564 | 34,944 |

前三组最初用分开的同逻辑程序运行，下列是合并后的等效命令。后两组使用本目录版本。前两种转到 $P$ 的模式检验单轴选份，combined 只取同时选中两个出口的情况，choice 在可选名次内考虑给定入口和处理顺序。

```sh
export OPENBLAS_NUM_THREADS=1
python3 -B choice_dual.py --mode direct --seed 8039 --trials 900 --radius 5
python3 -B choice_dual.py --mode A-to-P --seed 539 --trials 1200 --radius 5
python3 -B choice_dual.py --mode B-to-P --seed 23901 --trials 1600 --radius 5
python3 -B choice_dual.py --mode combined --seed 621 --trials 2400 --radius 5
python3 -B choice_dual.py --mode choice --seed 68345 --trials 1050 --radius 5
```

短检查可改为 `--trials 30 --radius 2`。这些是确定范围的程序测试。本文未对无限格的解析证明、孔尖极限的假设传递或原跳数问题作形式化证明。

## 三排模型

[channel_square.py](channel_square.py) 用半格坐标核对 230,496 个位置判定、40,376 个转点、536,256 次平块读数、8,661 次中线读数，以及 11,607 对近墙端口，其中 5,344 对读到同一平块。另有 77,003 条绕路的投影符号检查、1,976 组平行线的区分和 1,200 组有理数荷载恒等式。绕路使用任意赋值验算恒等式，不把这些赋值当作实际点集。上述计数都不验证全局最优性或连续极限。
