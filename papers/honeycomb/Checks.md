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
python3 -B channel_relay.py
python3 -B channel_return.py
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

## 内部闭合、换排和孔尖修改

[channel_relay.py](channel_relay.py) 使用 Python 标准库，固定种子 104729。执行结果如下。

* [ChannelClose](ChannelClose.md) 用两侧端排相隔 5 到 44 个半格步的所有合法近墙口对，共 7,330 对。首次能转向时有 3,420 对在墙上转向，3,910 对在离墙一个半格步的地方转向。另有 16,885 次严格未碰面的移动，核对中央取样格位 248,490 次，其中 98,956 次中线在两排之间。
* [ChannelRelay](ChannelRelay.md) 采用 [DropTransport](../bulk-jumps/proofs/DropTransport.md) 的有限格条件。两种奇偶各以 5 个位置、高度 0 到 2 的所有端排和另 180 份长度 14 的随机端排为输入。每份选一个满足逐格等号的延伸，复核全部用到的格步和等号。846 张网、7,470 列中有 623 列的正增量个数超过端排下降步个数。对每个时间后缀和每个取数分别测试可达前缀、终值加转出总和，共 697,815 次成对检验，204,020 次两部分同时为正。没有穷举每份输入的全部延伸。
* [ChannelBand](ChannelBand.md) 在 60 张格上验算 10,080 个斜步差和 60 次分部求和，另验算 58 个阶梯逼近。[ChannelTotal](ChannelTotal.md) 有 13,122 次端点反序后的高度差估计。
* [ChannelScale](ChannelScale.md) 按缩小的内接菱形测试台阶附近 597,868 个格步，含 624 个扣宽横步和 1,296 个横修正改变的斜步。后者中有 684 个由 $N$ 而非台阶跳差补偿。面积与常数的有理余量另行验算。测试在孔尖局部进行，不生成完整的最优点集。

以上数字对应不同项目，不能相加成独立样本数。强极限、带功的实际标记和得分误差由正文论证。

## 两种回落斜率和共同面积

[channel_return.py](channel_return.py) 对 [ChannelReturn](ChannelReturn.md) 检查 226,032 对不同中央位置的两种斜率组合，包括近处 13,668 对、严格阈值边界 3,060 对，另含 1,224 组同位反斜率。固定种子 8208，用有理数核对 7,436 条线的费用、1,500 次整组求和、2,520 种竖力分配和 $2/65$ 的换算。人工生成的横移跳差用来核对求和不等式，不预设路径或最优构型能够实现。
