module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.height_norm_convergence_estimate
open NumberField Module TopologicalSpace bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness smooth_proper_scheme_over_field

private theorem weight_bound_le_product (hL : is_valuation_ring) {F : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : ι → ℕ+) (i : ι) : w.bound (M i) ≤ w.bound (∏ j, M j) := by
  have hB := (hL F).2.1 w
  rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i), (hB _ _).2.1]
  have h1 := (hB (M i) 1).1
  have h2 := (hB (∏ j ∈ Finset.univ.erase i, M j) 1).1
  nlinarith

theorem logarithmic_height_bound_height_norm_convergence_estimate (hL : is_valuation_ring) (hW : log_bounded_on_divisor_complement) {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k}
    {q s : ℕ} (𝒜 : V.extended_polynomial_valuation_conditions q s) (D : V.divisor_data) (l : V.real_valued_invariant) (f : Fin (q + 1) → V.K)
    (hl : D.bounded_log_height_condition_divisor_valuation_covering_data l) (hf : ∀ i, D.ratio_regular_on_affine (𝒜.U i) (f i)) (N : ℕ+) :
    ∃ N' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : theory_with_continuous_lub F) (i : Fin (q + 1)),
      P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.singular_locus → (∀ j, w.norm (P.branch_scalar (𝒜.t i j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.branch_scalar (f i)))| ≤ Real.log (w.bound N') := by
  classical
  choose M hM using fun i => hW k V D l (𝒜.U i) (f i) s (𝒜.t i) hl (hf i) (𝒜.variable_inclusion_map_substitution_polynomial_construction i) N
  refine ⟨∏ i, M i, fun F _ _ _ P w i hU hD hb => ?_⟩
  refine (hM i F P w hU hD hb).trans (Real.log_le_log ?_ (weight_bound_le_product hL w M i))
  exact lt_of_lt_of_le one_pos ((hL F).2.1 w (M i) 1).1

end bounded_height_framework.distance_completeness.height_norm_convergence_estimate
