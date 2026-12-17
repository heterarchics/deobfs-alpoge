module
public import Proofs.binomial_cone_transform
public import Proofs.level_set_submodule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.lp_embedding_properties

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem additive_zeta_cone_embedding (k k' : ℕ →₀ ℤ) : entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (k + k') = entropy_decomposition_determinant.module_map_teichmuller.integral_step_def k + entropy_decomposition_determinant.module_map_teichmuller.integral_step_def k' := by
  funext x
  unfold entropy_decomposition_determinant.module_map_teichmuller.integral_step_def
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ c₁ c₂ => by push_cast; ring)]
  rfl

theorem up_of_eq_C_mem_toLp (k : ℕ →₀ ℤ) : (X.sum_inr_zero_extension k).up = X.C.tag_of ((X.satisfies_C_condition k).mem.toLp (entropy_decomposition_determinant.module_map_teichmuller.integral_step_def k)) := rfl

theorem up_of_additive (k k' : ℕ →₀ ℤ) : (X.sum_inr_zero_extension (k + k')).up = (X.sum_inr_zero_extension k).up ⊞₂ (X.sum_inr_zero_extension k').up := by
  rw [up_of_eq_C_mem_toLp, up_of_eq_C_mem_toLp, up_of_eq_C_mem_toLp, ← X.C.lp_to_step_additive, ← MemLp.toLp_add]
  congr 1
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (additive_zeta_cone_embedding k k') x)

theorem up_of_zero : (X.sum_inr_zero_extension 0).up = 0 := by
  have h0 : entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (0 : ℕ →₀ ℤ) = 0 := by
    funext x
    unfold entropy_decomposition_determinant.module_map_teichmuller.integral_step_def
    exact Finsupp.sum_zero_index
  have hm : MemLp (0 : (ℕ → ℝ) → ℝ) 2 X.C.ν := h0 ▸ (X.satisfies_C_condition 0).mem
  rw [up_of_eq_C_mem_toLp, MemLp.toLp_congr _ hm (Filter.Eventually.of_forall fun x => congrFun h0 x), MemLp.toLp_zero,
    X.C.lp_to_step_zero]

theorem up_of_single (l n : ℕ) :
    (X.sum_inr_zero_extension (Finsupp.single l (n : ℤ))).up = (n : ℝ≥0) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) := by
  have h_linear_map_2 : entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (Finsupp.single l (n : ℤ)) =
      ((n : ℝ≥0) : ℝ) • entropy_decomposition_determinant.module_map_teichmuller.integral_step_def (Finsupp.single l 1) := by
    funext x
    unfold entropy_decomposition_determinant.module_map_teichmuller.integral_step_def
    simp [Finsupp.sum_single_index]
  rw [up_of_eq_C_mem_toLp, MemLp.toLp_congr _ ((X.satisfies_C_condition (Finsupp.single l 1)).mem.const_smul ((n : ℝ≥0) : ℝ))
    (Filter.Eventually.of_forall fun x => congrFun h_linear_map_2 x),
    MemLp.toLp_const_smul _ (X.satisfies_C_condition (Finsupp.single l 1)).mem, X.C.embedding_preserves_scalar_mult, ← up_of_eq_C_mem_toLp,
    show X.sum_inr_zero_extension (Finsupp.single l 1) = X.coordinate_cell l from rfl, X.coordinate_cell_up_is_zeta]

theorem up_of_nonneg {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.sum_inr_zero_extension k).up = span_of_finset_pairwise k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) := by
  have hL : ∀ L : List ℕ, (X.sum_inr_zero_extension (L.map fun l => Finsupp.single l (k l)).sum).up =
      (L.map fun l => ((k l).toNat : ℝ≥0) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m))).foldr (· ⊞₂ ·) 0 := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, List.foldr_nil]
      exact up_of_zero X
    | cons l L ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [up_of_additive, ih]
      congr 1
      have hs : Finsupp.single l (k l) = Finsupp.single l (((k l).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (hk l)]
      rw [hs, up_of_single]
  have hk' : k = (k.support.toList.map fun l => Finsupp.single l (k l)).sum := by
    rw [Finset.sum_map_toList]
    exact (Finsupp.sum_single k).symm
  unfold span_of_finset_pairwise
  conv_lhs => rw [hk']
  exact hL _

end spectral_character_approximation.cone_evaluation_bounds.lp_embedding_properties
