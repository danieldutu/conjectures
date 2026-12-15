# A strict three-letter row bound of 1566 for the seven-cycle weighted walk

Unrefereed research note. This note proves a bound at word length exactly three. It does not prove the corresponding bound at every length, and it gives no improvement to the capacity bound of Lovász. Priority for the length-three maximum discussed below belongs to earlier published work, as credited in the text.

## Statement

Work on the cyclic group $\mathbb{Z}_7$. The cyclic distance $d(i,j)$ is the smaller of the clockwise and anticlockwise steps between $i$ and $j$, so $d$ takes the values $0,1,2,3$. A *code* is a nonempty set $F\subseteq\mathbb{Z}_7^n$ such that any two distinct words of $F$ are at cyclic distance at least two in at least one coordinate. Write $N=|F|$.

Fix integer weights by distance,

| Distance | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $b$ | 1000 | 802 | 357 | 0 |

Let $B$ be the single-coordinate matrix with entries $B_{ij}=b(d(i,j))$, let $W$ be the restriction of $B^{\otimes 3}$ to $F\times F$ when $n=3$, and write $\mathbf{1}$ for the all-ones vector on $F$. The quantity $(W^{16}\mathbf{1})_x$ is the sixteen-step weighted row score at the starting word $x$.

**Theorem.** For every nonempty code $F$ of length three and every $x\in F$,

$$(W^{16}\mathbf{1})_x<1566^{48}.$$

More precisely, the same proof gives $(W^{16}\mathbf{1})_x<1564^{48}$ when $N\le32$, and $(W^{16}\mathbf{1})_x<1551^{48}$ when $N\le28$. All inequalities are strict.

The exponent $48$ is $16\cdot3$. The theorem is length-three only. It does not establish a bound for arbitrary longer codes.

## The size bound $N\le33$ is imported

The proof uses $N\le33$ for every length-three code. This is the published maximum for the strong cube of the seven-cycle: Baumert et al. (1971) already established that the cube maximum is $33$, in [Theorem 4 and the concluding computation of their paper](https://www-math.mit.edu/~rstan/pubs/pubfiles/17.pdf). Their argument excludes a $34$-word code through two-dimensional packings of maximum size ten, a finite list of size profiles, and a completion search. We cite that result as prior work and do not reprove it here. The two-letter maximum $10$ used below for slice caps is part of the same imported input.

Nothing in this note improves the cube maximum, the two-letter maximum, or any capacity bound. In particular, a bound at one fixed length cannot bound the supremum over all lengths that defines the capacity. Lovász's upper bound $\Theta(C_7)\le7h\approx3.317667$ ([1979](https://doi.org/10.1109/TIT.1979.1055985)), with $h$ defined below, is unchanged by this result.

## Fourier normalization at length three

Let $c=\cos(\pi/7)$, $h=c/(1+c)$, $\theta=7h$, $\alpha=7h^2$, and $\beta=2c-1$. The [seven-cycle note](../../../seven/README.md) defines the single-coordinate Gram matrix

$$S_{ij}=\frac{c+\cos(2\pi(i-j)/7)}{1+c},$$

and records the entrywise comparison $1000S\le B\le1001S$. The script [cube.py](cube.py) rechecks the rational bracket for $c$ and the distance entries of this comparison; see the verification section below.

Write $G_{ij}=\cos(2\pi(i-j)/7)$. Then $S=hJ+G/(1+c)$, where $J$ is the all-ones matrix. The Fourier eigenvalues of $G$ are $7/2$ at frequencies $\pm1$ and $0$ at frequencies $0,\pm2,\pm3$, because $G$ is the real part of the rank-one character matrix of the seventh roots of unity. Hence $S$ has eigenvalue $\theta=7h$ at frequency $0$, eigenvalue $7/(2(1+c))$ at frequencies $\pm1$, and eigenvalue $0$ at frequencies $\pm2,\pm3$.

Let $K$ be the circulant matrix whose entry depends only on distance, with values $1$, $1/(2c)$, $0$, $0$ at distances $0,1,2,3$. Its eigenvalue at frequency $j$ is $1+\cos(2\pi j/7)/c$. At frequency $0$ this is $1/h$. At frequencies $\pm1$, using $\cos(2\pi/7)=2c^2-1$, it equals $(c+2c^2-1)/c=\beta/h$. At frequencies $\pm2$ it is $\gamma/h$, where $\gamma=(c+\cos(4\pi/7))/(1+c)>0$. At frequencies $\pm3$ it is $1+\cos(6\pi/7)/c=1-c/c=0$.

For a code $F$ of length three, $K^{\otimes3}[F,F]=I_N$: the diagonal entries are $1$, and two distinct codewords have some coordinate at distance at least two, where $K$ vanishes. Weight the characters of $\mathbb{Z}_7^3$ by $\sqrt{K^{\otimes3}_\xi}/7^{3/2}$ to form a matrix $U$ with $U^*U=I_N$. A direct eigenvalue comparison gives $S\preceq\alpha K$, with equality at frequency $0$. Therefore

$$H:=\frac{S^{\otimes3}[F,F]}{\alpha^3}=U^*DU,$$

where the multiplier $D_\xi$ is $1$ at the zero frequency, is $\rho^j$ at a frequency with $j$ nonzero entries all equal to $\pm1$, and is $0$ otherwise. Here

$$\rho=\frac{1}{2c\beta},$$

which is the ratio of the $S$ and $\alpha K$ eigenvalues at frequencies $\pm1$: the ratio is $[7/(2(1+c))]/(7h\beta)=1/(2c\beta)$ because $(1+c)h=c$.

Two kinds of zero multiplier must be distinguished. At a frequency containing an entry $\pm3$, the corresponding $K$ eigenvalue is $0$, so the whole row of $U$ is zero and assigning $D=0$ there is harmless. At a frequency with no $\pm3$ entry but at least one $\pm2$ entry, the row of $U$ is nonzero, the $S$ eigenvalue is $0$, and $D=0$ is a genuine multiplier that carries mass. At a frequency of weight $j$, meaning $j$ entries equal to $\pm1$ and the rest $0$, every entry of the column satisfies $|U_{\xi,x}|^2=\theta^{-3}\beta^j$, independently of $x$. Indeed the squared modulus is $K^{\otimes3}_\xi/7^3=\beta^jh^{-3}/7^3$.

Since $B\le1001S$ entrywise, tensoring and restricting to $F$ gives $W\le1001^3S^{\otimes3}[F,F]$, and hence for every $x\in F$,

$$(W^{16}\mathbf{1})_x\le(1001\alpha)^{48}(H^{16}\mathbf{1})_x.$$

It therefore suffices to bound $(H^{16}\mathbf{1})_x$ above by $(1566/\text{scale})^{48}$, where $\text{scale}=1001\alpha=7007h^2$ is bounded above by evaluating $h$ at the upper endpoint of the bracket for $c$. Proving the bound with this larger scale proves it with the true scale, because the target $(1566/\text{scale})^{48}$ only becomes smaller.

Let $\mu$ be the largest eigenvalue of $H$, with a unit nonnegative Perron vector $f$. Write $u=\mathbf{1}/\sqrt{N}$, $a=\langle u,f\rangle\ge0$, and $b=\sqrt{1-a^2}$, so $f=au+bw$ for a unit vector $w$ orthogonal to $u$ when $b>0$. Put $z=a^2N/\theta^3$, the squared modulus of the zero-frequency coefficient of $Uf$. Let $m_j$ be the squared mass of $Uf$ on weight-$j$ frequencies for $j=1,2,3$, and let $m_0$ be the squared mass on frequencies with $D=0$ and nonzero row. Then

$$z+m_1+m_2+m_3+m_0=1,\qquad \mu=z+\rho m_1+\rho^2m_2+\rho^3m_3. \tag{1}$$

From $H=vv^*+R$ with $v$ the zero-frequency vector and $R\preceq\rho(I-vv^*)$, the second eigenvalue of $H$ is at most $\rho$. Expanding $\mathbf{1}$ in an eigenbasis of $H$, the part orthogonal to $f$ contributes at most $\rho^{16}b\sqrt{N}$ to each entry of $H^{16}\mathbf{1}$. This $b$-linked remainder vanishes when $b=0$.

## Slice caps and bounds for $\mu$

Slice $F$ in one coordinate by symbol counts $s_0,\dots,s_6$. The union of two adjacent slices is a two-coordinate code, so of size at most $10$ by the imported two-letter maximum. The deficits $e_i=10-s_i-s_{i+1}$ are therefore nonnegative and sum to $70-2N$. Indeed $\sum_i e_i\omega^i=-(1+\omega^{-1})\sum_i s_i\omega^i$ by shifting the second sum. The triangle inequality on $\mathbb{Z}_7$ gives $|1+\omega^{-1}|=2c$ for $\omega=e^{2\pi i/7}$, and bounds each coordinate contribution to the weight-one mass of $Uu$. Summing over the three coordinates gives, for $t^2=\|P_1Uu\|^2$ with $P_1$ the projection onto the six weight-one frequencies,

$$t^2\le\frac{6\beta}{N\theta^3}\left(\frac{70-2N}{2c}\right)^2. \tag{2}$$

For $N\le31$ the proof uses only the trivial bound $t\le1$, valid because $U$ is an isometry and $\|Uu\|=1$; the right side of (2) can exceed $1$ for small $N$, but the norm bound does not. For $N=32$ and $N=33$, [cube.py](cube.py) verifies from (2) with endpoint arithmetic that $t<0.213724$ and $t<0.140308$ respectively. By the triangle inequality, $m_1\le(ta+b)^2$ in all cases.

Bounding $\rho^3$ by $\rho^2$ in (1) and using $m_2+m_3\le1-z-m_1$ gives $\mu\le\rho^2+(1-\rho^2)z+(\rho-\rho^2)m_1$. Keeping only the extreme multipliers gives $\mu\le z+\rho(1-z)$. In the cell verification below, $\rho$ is replaced by its upper endpoint $r$ where an increasing function of $\rho$ needs an upper bound, and $\rho-\rho^2$ is replaced by its value at the lower endpoint $r_0$ of the $\rho$ interval, because $\rho-\rho^2$ decreases for $\rho>1/2$. The scripts assert the side conditions used here: $r_0>1/2$, $r<1$, $\theta^3>36.5$, and $(1+2\beta_0)^3/T_1<1$, where subscripts $0$ and $1$ denote evaluation at the lower and upper endpoints of the bracket for $c$, and $T=\theta^3$.

## The shifted estimate

Fix the shift $d=11/50$ and suppose $\mu>d$. From $(H-dI)f=(\mu-d)f$, the coordinate at $x$ reads

$$(\mu-d)f_x=\sum_\xi(D_\xi-d)\overline{U_{\xi,x}}(Uf)_\xi.$$

The zero-frequency term is the positive real $(1-d)a\sqrt{N}/\theta^3$. Apply Cauchy-Schwarz to the remaining frequencies with weights $\sqrt{1-D_\xi}$, which are positive because every off-zero multiplier lies in $\{\rho,\rho^2,\rho^3,0\}$. The second factor is exactly $\sqrt{1-\mu}$: since $U$ is an isometry,

$$\sum_\xi(1-D_\xi)|(Uf)_\xi|^2=\|Uf\|^2-\mu=1-\mu,$$

the zero term vanishes, zero rows contribute nothing, and the mass $m_0$ enters with weight $1$, consistently with (1). The square of the first factor is

$$C_d:=\sum_{\xi\ne0}|U_{\xi,x}|^2\frac{(D_\xi-d)^2}{1-D_\xi},$$

which does not depend on $x$ because $|U_{\xi,x}|^2$ does not. At a zero-multiplier frequency the summand is $|U_{\xi,x}|^2d^2$, so retaining the zero-multiplier mass is essential. The column norm $\sum_\xi|U_{\xi,x}|^2=1$ determines that mass exactly:

$$W_0:=1-\theta^{-3}\sum_{j=0}^{3}\binom{3}{j}(2\beta)^j=1-\frac{(1+2\beta)^3}{T},$$

because there are $\binom{3}{j}2^j$ weight-$j$ frequencies, each with squared modulus $\beta^j/T$. Hence

$$C_d=d^2W_0+\sum_{j=1}^{3}\theta^{-3}\binom{3}{j}(2\beta)^j\frac{(\rho^j-d)^2}{1-\rho^j}.$$

Multiplying through by $\mu^{16}a\sqrt{N}/(\mu-d)$ in the eigenbasis expansion and adding the orthogonal remainder gives, for every $x\in F$,

$$(H^{16}\mathbf{1})_x\le\frac{\mu^{16}}{\mu-d}\Big[(1-d)z+a\sqrt{NC_d(1-\mu)}\Big]+\rho^{16}b\sqrt{N}. \tag{*}$$

When $a=0$ both main terms vanish and only the remainder survives; the cell bounds below remain valid upper bounds at that corner.

For $\mu$ between $0.85$ and $0.96$, both $\Psi(\mu)=\mu^{16}/(\mu-d)$ and $\Phi(\mu)=\Psi(\mu)\sqrt{1-\mu}$ are increasing. Indeed $\mu\Phi'(\mu)/\Phi(\mu)=15-d/(\mu-d)-\mu/(2(1-\mu))$, and this stays positive when the two subtracted terms are bounded at opposite endpoints of the interval, namely with $d$ replaced by $1/3$ and $\mu$ replaced by its upper bound. The ratio $\Psi$ is increasing by the same estimate without the last term. The script asserts this numerically in every cell.

## Endpoint arithmetic and the bracket for $c$

Let $c=\cos(\pi/7)$. It is the largest root of $f(t)=8t^3-4t^2-4t+1$, whose three roots are $\cos(\pi/7)$, $\cos(3\pi/7)$, and $\cos(5\pi/7)$. The script [cube.py](cube.py) certifies the narrow rational bracket

$$0.900968867<c<0.900968868$$

by exact evaluation: $f$ is negative at the left endpoint and positive at the right endpoint, $f'(t)=24t^2-8t-4$ is positive at the left endpoint, and $f''(t)=48t-8$ is positive there, so $f$ is strictly increasing on the bracket and has one root in it; the other two roots lie below $1/2$, so the bracketed root is $c$. This bracket recertifies the entrywise comparison $1000S\le B\le1001S$ at distances $0,1,2,3$. At distance one, $S_1(c)=2c-1$ is increasing in $c$. At distance two, $S_2(c)=(-2c^2+2c+1/2)/(1+c)$ is decreasing, because the numerator of its derivative is $-2c^2-4c+3/2$, which is negative throughout the bracket. At distance three both matrices vanish.

On the bracket, $\beta=2c-1$ and $T=\theta^3$ increase, while $\rho=1/(2c\beta)$ decreases because $2c\beta$ increases. The script bounds each factor of $C_d$ over the whole bracket in the safe direction: the zero-multiplier term uses the lower endpoint for $(1+2\beta)^3$ and the upper endpoint for $T$, giving an upper bound for $W_0$; each weight-$j$ term uses the upper endpoint for $(2\beta)^j$, the lower endpoint for $T$, the larger endpoint value of $(\rho^j-d)^2$, and the upper endpoint $r$ in $1/(1-\rho^j)$. Bounding over the full bracket box only enlarges the set of values, so the resulting rational number is a proved upper bound for the true $C_d$. No decimal bound for $\rho$ or $C_d$ is imported.

## Cell verification and transfer to smaller sizes

The script [check.py](check.py) partitions $b\in[0,1]$ into $2500$ closed cells. In cell $i$, it takes $b$ at its upper endpoint $(i+1)/2500$ and $a$ at its upper bound from the lower endpoint, $a\le\sqrt{1-(i/2500)^2}$, rounded outward by an integer square root at scale $10^{12}$. The pair of upper bounds need not be simultaneously attainable, but every expression used is nondecreasing in each argument separately, so the overestimate is safe. Cell bounds for $z$ and $\mu$ are the endpoint forms of the two inequalities from (1): with $Z=a_{\mathrm{upper}}^2N/T_0$ and $m_1\le(ta_{\mathrm{upper}}+b_{\mathrm{upper}})^2$,

$$\bar\mu=\min\big\{r+(1-r)Z,\;Z+r^2(1-Z)+(r_0-r_0^2)(ta_{\mathrm{upper}}+b_{\mathrm{upper}})^2\big\}.$$

If $\bar\mu<0.85$ the cell is skipped, because the crude bound below already applies. Otherwise the script asserts $\bar\mu<0.96$ and the monotonicity estimate of the previous section, then evaluates $(*)$ at $\bar\mu$ with $C_d$ replaced by its endpoint upper bound and every square root rounded outward. The maximum over the crude value and all evaluated cells, together with the maximizing cell index, is printed for each size.

The crude bound handles $\mu\le0.85$: since $H$ is positive semidefinite with operator norm $\mu$,

$$(H^{16}\mathbf{1})_x\le\|H^{16}\mathbf{1}\|\le\mu^{16}\sqrt{N}\le0.85^{16}\sqrt{N},$$

with $\sqrt{N}$ rounded outward. A cell whose true $\mu$ is below $0.85$ but whose upper bound $\bar\mu$ is not is covered by this initial value, which the maximum retains.

For $N=1$ the orthogonal remainder is empty. The script evaluates $N=28$ and $N=31$ with $t=1$, and $N=32$ and $N=33$ with the slice-cap values verified by [cube.py](cube.py). It asserts, in exact rational arithmetic, that the resulting maxima are below $(1551/\text{scale})^{48}$ at $N=28$, below $(1564/\text{scale})^{48}$ at $N=31$ and $N=32$, and below $(1566/\text{scale})^{48}$ at $N=33$.

It remains to transfer the $N=31$ evaluation to every $N\le31$, and the $N=28$ evaluation to every $N\le28$, both at $t=1$. Fix a cell and compare the ideal form of $(*)$, with exact square roots and exact $C_d$ replaced by its fixed endpoint upper bound, at size $N$ and at the top size $N_0\in\{28,31\}$. The quantity $Z(N)=a_{\mathrm{upper}}^2N/T_0$ increases linearly in $N$, and both bounds defining $\bar\mu(N)$ are affine and increasing in $Z$, so $\bar\mu(N)$ is nondecreasing in $N$. Whenever $\bar\mu(N)\ge0.85$, each term of the ideal bound is therefore nondecreasing in $N$: the product $\Psi(\bar\mu(N))(1-d)Z(N)$, the product $\Phi(\bar\mu(N))a_{\mathrm{upper}}\sqrt{NC_d}$ with $\Phi$ increasing by the asserted estimate at the top size, and the remainder $r^{16}\sqrt{N}b_{\mathrm{upper}}$. The script value dominates the ideal value pointwise because outward rounding only increases square roots. Hence an actual code of size $N\le N_0$ in this cell satisfies the bound proved at $N_0$: by the crude bound when $\mu\le0.85$, and by the chain of inequalities through the ideal bound at $N_0$ when $\mu\ge0.85$. This transfer argument, with $N_0=31$, gives the bound $1564$ for all $N\le32$; with $N_0=28$ it gives $1551$ for all $N\le28$; and $N=33$ is evaluated directly. Together with $N\le33$, this proves the theorem.

## Scope

This is a length-three row bound only, proved by the displayed Fourier argument together with the exact cell arithmetic in the accompanying scripts and the imported inputs listed above: the cube maximum $33$ and the two-letter maximum $10$ from Baumert et al. (1971), and standard facts about eigenvalues, tensor products, and the trigonometric bracket for $\cos(\pi/7)$, the last of which the scripts recheck rationally. Products of length-three codes inherit the same per-coordinate bound by tensor multiplication, and nonempty subsets inherit it by nonnegativity, but arbitrary codes at other lengths need not have any separated length-three structure. No improvement to Lovász's capacity bound, and no resolution of the all-lengths weighted walk conjecture in the [seven-cycle note](../../../seven/README.md), follows. Earlier sufficient conditions of this type, for codes with separated blocks, are in the [conditional-block note](../README.md). The result is unrefereed, and priority beyond the credited cube maximum is not claimed.

## Verification

The optional [packing replay](packing.py) independently enumerates the 26,496 reduced completion cases for the classical size bound. Run it with `python3 -B packing.py`.

The three arithmetic scripts use only the Python 3.9+ standard library, exact integer and rational arithmetic for every assertion, and relative paths only; they read no data files and make no network requests. Run them from this directory with assertions enabled:

```sh
python3 -B cube.py
python3 -B check.py
python3 -B independent.py
```

Do not run them with `-O`: each script exits with an error if assertions have been disabled, because the assertions are load-bearing. Running with `-B` also prevents bytecode files from being written.

[cube.py](cube.py) certifies the bracket for $c$ and its consequences: the interval for $\rho$ with $1/2<r_0$ and $r<1$, the lower bound $\theta^3>36.5$, the positivity side conditions for the zero-multiplier term, the entrywise comparisons $1000S\le B\le1001S$ at distances $0$ through $3$, the slice-cap values at $N=32$ and $N=33$ from equation (2), and the deficit sums $70-2N$ at the evaluated sizes. It does not reprove the cube maximum or the two-letter maximum; those are imported as credited above, and no script output should be read as a new proof of them.

[check.py](check.py) certifies the shifted cell bound. For each evaluated size it asserts $\bar\mu<0.96$ and the monotonicity estimate in every cell with $\bar\mu\ge0.85$, and it asserts the final strict rational comparisons against $(1551/\text{scale})^{48}$, $(1564/\text{scale})^{48}$, and $(1566/\text{scale})^{48}$ as described above. Decimal values printed by any script are display only and are never used in an assertion.

[Independent replay](independent.py) computes the shifted bounds again with exact fractions and reports the maximizing cells.

## References

- Baumert et al. (1971). [Paper establishing the strong-cube maximum $\alpha(C_7^3)=33$, Theorem 4 and concluding computation](https://www-math.mit.edu/~rstan/pubs/pubfiles/17.pdf).
- Lovász, L. (1979). [On the Shannon capacity of a graph](https://doi.org/10.1109/TIT.1979.1055985). *IEEE Transactions on Information Theory*.
- [Seven-cycle weighted walk note](../../../seven/README.md), for the definitions of $S$, $K$, $B$, and the all-lengths conjecture that this note does not resolve.
- [Conditional-block note](../README.md), for earlier sufficient conditions at general lengths under separated-block hypotheses.

## Research process and availability

Daniel Dutu ([ORCID 0009-0009-1348-3383](https://orcid.org/0009-0009-1348-3383)), independent researcher, Bucharest, Romania. Correspondence at danieldutu3.14@gmail.com.

Daniel Dutu selected the literature and questions, developed ideas and arguments, checked proofs and interpreted results. This research received no external funding.

Generative AI tools including GPT-6.3 Astra, Muse Ember, DeepSeek Flash and Gemini proposed arguments, drafted proofs and text, wrote verification programs, and assisted in running checks and reviewing results. These internal checks do not constitute external peer review or formal verification. The scripts and certificates accompany this draft.
