module
public import Proofs.binomial_cone_transform
public import Proofs.level_set_submodule
public import Proofs.finsupp_indicator_linear

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.cone_evaluation_bounds.norm_scaling_ramified_product

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem zero_satisfies_order_relation (N : filtration_pair Ω) : N.good_matrix_predicate 0 := (N.top_relation.step_partition_characterization 0).2 (by simp)

theorem norm_scaling_nonneg {N : filtration_pair Ω} {D : ℕ} {c : ℝ} {y : Ω.F} (h : N.bounded_lattice_approximation p D c y) (hc : 0 ≤ c) (a : ℝ≥0) :
    N.bounded_lattice_approximation p D (a * c) (a • y) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using filtration_pair.bounded_lattice_approximation.zero_base_norm_bound_properties (N := N) (p := p) (D := D) (zero_satisfies_order_relation N)
  · intro f hf hper b
    have h1 := h f hf hper (b / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have e : (b - (a : ℝ) * c / (p : ℝ) ^ D) / a = b / a - c / (p : ℝ) ^ D := by
      field_simp
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ha, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply ha, e]
    exact h1

theorem norm_scaling_family_nonneg {N : filtration_pair Ω} {ι : Type} {y : ℕ → ι → Ω.F} (h : eventually_bounded_family N p y) (a : ℝ≥0) :
    eventually_bounded_family N p fun D i => a • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨a * max c 0, hc.mono fun D hD i => norm_scaling_nonneg ((hD i).mono (le_max_left _ _)) (le_max_right _ _) a⟩

theorem ramified_product_expansion (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → finsupp_zmod_p_pow p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : Unit) => span_of_finset_pairwise Finset.univ fun i => a i • X.ζ (span_scaled_element (w i) (j i)) := by
  have hi : ∀ i, eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : Unit) => a i • X.ζ (span_scaled_element (w i) (j i)) := fun i =>
    norm_scaling_family_nonneg (finsupp_indicator_and_diagonal_map.zeta_multiplicativity X k (w i) (j i)) (a i)
  unfold span_of_finset_pairwise
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => exact eventually_bounded_family.zero_base_norm_bound_properties fun _ _ => zero_satisfies_order_relation _
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (hi i).box ih

end spectral_character_approximation.cone_evaluation_bounds.norm_scaling_ramified_product
