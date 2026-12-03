# Banach’s fixed-point theorem for uniform spaces

This repo formalizes a small generalization of Banach’s fixed-point theorem to uniform spaces that I arrived at while writing my bachelor’s thesis, back when my last name was still Pfeifer. The thesis was *Topologische Vektorräume und Distributionen* (*Topological Vector Spaces and Distributions*, 2014), supervised by Matthias Hieber. [TU Darmstadt Department of Mathematics, *Biannual Report 2013 and 2014*, §5.6, p. 163](https://www.mathematik.tu-darmstadt.de/media/mathematik/forschung/jahresberichte/jahresbericht1314.pdf#page=165)

## Prior work

Claude found that this statement was already known in this setting: Kok-Keong Tan, *Fixed Point Theorems for Nonexpansive Mappings*, Pacific Journal of Mathematics 41(3), 829–842 (1972), Theorem 2.3, with strictly contractive maps defined in Definition 1.3 ([PDF](https://msp.org/pjm/1972/41-3/pjm-v41-n3-p19-p.pdf)). I didn't know this at the time, and apparently neither did anyone I worked with. Nor did ChatGPT, which formalized this result.

In the source, the proof is omitted because it follows the classical argument. In my thesis I wrote it out to make sure it goes through. Now it is formalized.

## The idea

The proof is just the classical proof of Banach’s fixed-point theorem carried over to uniform spaces. The geometric estimate works one pseudometric at a time. In the uniform space itself, sequential completeness gives the orbit a limit, and the Hausdorff property turns agreement in every generating pseudometric into equality.

**German**

> Mit anderen Worten: Eine uniforme strikte Kontraktion kontrahiert so wie man es von (pseudo-)metrischen Räumen kennt, allerdings bezüglich jeder Pseudometrik.

**English**

> In other words, a uniform strict contraction contracts in the familiar sense from (pseudo)metric spaces, with respect to each pseudometric.

Take a family of pseudometrics that generates the uniformity. Each pseudometric $d$ gets its own contraction constant $L_d < 1$. The constants can approach $1$, and the family can be uncountable.

**German**

> Da $d$ beliebig war, ist $x_n$ bezüglich jeder Pseudometrik eine Cauchy-Folge. Somit ist $x_n$ eine Cauchy-Folge in $U$.

**English**

> Since $d$ was arbitrary, $(x_n)$ is a Cauchy sequence with respect to each pseudometric. Hence $(x_n)$ is a Cauchy sequence in $U$.

Start at any $x_0$ and set $x_{n+1}=f(x_n)$. For a fixed $d$, the successive distances shrink geometrically. Summing that bound makes the orbit Cauchy with respect to $d$. Since the pseudometrics generate the uniformity, the orbit is Cauchy in the uniform space, and sequential completeness gives a limit $x^*$.

**German**

> Da $d$ beliebig war und $U$ hausdorffsch ist, folgt $y=x^*$.

**English**

> Since $d$ was arbitrary and $U$ is Hausdorff, it follows that $y=x^*$.

If $y$ and $x^{\ast}$ are both fixed, then $d(y,x^{\ast})\leq L_d d(y,x^{\ast})$ for every generating pseudometric. All these distances are therefore zero. Hausdorffness is what lets us conclude that the two points coincide.

## The Lean proof

[Fixpoint.lean](Fixpoint.lean#L24) states the result as `Fixpoint.existsUnique_isFixedPt`. It expresses generation as an infimum of uniform structures and uses mathlib’s `LipschitzWith` for the bound in each pseudometric. The statement makes the choice of a starting point explicit with `Nonempty` and allows contraction constants equal to zero.

In the thesis I showed that the limit is fixed with an explicit $\varepsilon/2$ estimate. In Lean, the Lipschitz bounds give uniform continuity for the generated uniformity. Mathlib’s `isFixedPt_of_tendsto_iterate` then identifies the limit with its image, since the shifted orbit converges to the same point.

## Build

With Elan installed, run the following from the repository root.

```sh
lake exe cache get
lake build
```
