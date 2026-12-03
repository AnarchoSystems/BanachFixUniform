module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Banach's fixed-point theorem for uniform spaces

The ambient uniform structure is the infimum of the uniform structures induced by
a family of pseudometrics. The contraction constant can depend on the pseudometric.
-/

public section

open Filter Function
open scoped ENNReal NNReal Topology Uniformity

namespace Fixpoint

/-- A self-map that contracts in each generating pseudometric has a unique fixed point
on a nonempty, sequentially complete Hausdorff uniform space. Constants equal to zero
are allowed. -/
theorem existsUnique_isFixedPt
    {X ι : Type*} [u : UniformSpace X] [T2Space X] [Nonempty X]
    (d : ι → PseudoMetricSpace X)
    (hu : u = ⨅ i, (d i).toUniformSpace)
    (hcomplete : ∀ s : ℕ → X, CauchySeq s → ∃ x, Tendsto s atTop (𝓝 x))
    {f : X → X}
    (hcontract : ∀ i, ∃ K : ℝ≥0, K < 1 ∧ @LipschitzWith X X
      (d i).toPseudoEMetricSpace (d i).toPseudoEMetricSpace K f) :
    ∃! x, IsFixedPt f x := by
  have hcauchy (x : X) : CauchySeq (fun n ↦ f^[n] x) := by
    change Cauchy (uniformSpace := u) (map (fun n ↦ f^[n] x) atTop)
    rw [hu, cauchy_iInf_uniformSpace']
    intro i
    let _ := d i
    obtain ⟨K, hK, hf⟩ := hcontract i
    exact cauchySeq_of_edist_le_geometric K (edist x (f x))
      (ENNReal.coe_lt_one_iff.2 hK) (edist_ne_top _ _)
      (hf.edist_iterate_succ_le_geometric x)
  have hcontinuous : UniformContinuous f := by
    rw [hu, uniformContinuous_iInf_rng]
    intro i
    obtain ⟨K, hK, hf⟩ := hcontract i
    let _ := d i
    exact uniformContinuous_iInf_dom hf.uniformContinuous
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, hx⟩ := hcomplete _ (hcauchy x₀)
  have hfixed : IsFixedPt f x :=
    isFixedPt_of_tendsto_iterate hx hcontinuous.continuous.continuousAt
  refine ⟨x, hfixed, fun y hy ↦ eq_of_uniformity ?_⟩
  suffices pure (y, x) ≤ 𝓤 X from fun _ hV ↦ this hV
  rw [hu, iInf_uniformity, le_iInf_iff]
  intro i
  let _ := d i
  obtain ⟨K, hK, hf⟩ := hcontract i
  have hle : dist y x ≤ (K : ℝ) * dist y x := by
    simpa only [hy.eq, hfixed.eq] using hf.dist_le_mul y x
  have hzero : dist y x = 0 := by
    by_contra hne
    have hpos : 0 < dist y x := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
    exact (not_lt_of_ge hle) (by simpa using mul_lt_mul_of_pos_right hK' hpos)
  intro V hV
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.1 hV
  exact hsub (show dist y x < ε by simpa only [hzero] using hε)

end Fixpoint
