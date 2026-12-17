import Proofs.valuation_finset_chains

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

def is_logarithm_like {F : Type} [Field F] (g : F → ℝ) : Prop := ∀ a a', a ≠ 0 → a' ≠ 0 → g (a * a') = g a + g a'

namespace is_logarithm_like

variable {F : Type} [Field F] {g : F → ℝ} (h : is_logarithm_like g)
include h

theorem multiset_nil : g 1 = 0 := by simpa using h 1 1 one_ne_zero one_ne_zero

theorem one_inv_x {a : F} (ha : a ≠ 0) : g a⁻¹ = -g a := by
  have := h a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h.multiset_nil] at this
  linarith

theorem property_closed_under_division {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : g (a / a') = g a - g a' := by
  rw [div_eq_mul_inv, h _ _ ha (inv_ne_zero ha'), h.one_inv_x ha', sub_eq_add_neg]

theorem pow {a : F} (ha : a ≠ 0) (n : ℕ) : g (a ^ n) = n * g a := by
  induction n with
  | zero => simp [h.multiset_nil]
  | succ n ih => rw [pow_succ, h _ _ (pow_ne_zero n ha) ha, ih]; push_cast; ring

theorem map_pow_int {a : F} (ha : a ≠ 0) (n : ℤ) : g (a ^ n) = n * g a := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp [h.pow ha]
  · simp [h.one_inv_x (pow_ne_zero n ha), h.pow ha]

theorem finprod_2 {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j ∈ s, a j ≠ 0) : g (∏ j ∈ s, a j) = ∑ j ∈ s, g (a j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.multiset_nil]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, h _ _ (ha j (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]

end is_logarithm_like

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem compose_valuation_with_log (w : Valuation F ℝ≥0) : is_logarithm_like fun a => neg_log (w a) := fun a a' ha ha' => by
  simp only [map_mul]
  exact log_mul_nonneg ((map_ne_zero w).2 ha) ((map_ne_zero w).2 ha')

def lead (b : Valuation Ω ℝ≥0) (x : valuation_subring_data_reduced_basis_valuation Ω F) (a : F) : ℝ := neg_log (b (x.val (a / x.frame_K_of_other_place ^ x.to_fin_conversion a)))

theorem lead_at_zero_exponent (b : Valuation Ω ℝ≥0) {x : valuation_subring_data_reduced_basis_valuation Ω F} {a : F} (h : x.to_fin_conversion a = 0) :
    lead b x a = neg_log (b (x.val a)) := by simp [lead, h]

variable [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem normalized_element_properties (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation Ω F) {a : F} (ha : a ≠ 0) :
    a / x.frame_K_of_other_place ^ x.to_fin_conversion a ≠ 0 ∧ x.to_fin_conversion (a / x.frame_K_of_other_place ^ x.to_fin_conversion a) = 0 ∧ x.val (a / x.frame_K_of_other_place ^ x.to_fin_conversion a) ≠ 0 := by
  have hp := x.valuation_uniformizer_is_nonzero hC.h_val_surjective
  have h1 : a / x.frame_K_of_other_place ^ x.to_fin_conversion a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hp)
  have h2 : x.to_fin_conversion (a / x.frame_K_of_other_place ^ x.to_fin_conversion a) = 0 := by
    rw [x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ha (zpow_ne_zero _ hp), x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hp, x.valuation_uniformizer_val hC.h_val_surjective]
    ring
  exact ⟨h1, h2, (x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h1 (Or.inr h2.ge)).2 h2⟩

theorem lead_is_additive_valuation (hC : conjecture_bundle_reduced_basis_valuation) (b : Valuation Ω ℝ≥0) (x : valuation_subring_data_reduced_basis_valuation Ω F) : is_logarithm_like (lead b x) := fun a a' ha ha' => by
  obtain ⟨-, h2, h3⟩ := normalized_element_properties hC x ha
  obtain ⟨-, h2', h_g3_fixed⟩ := normalized_element_properties hC x ha'
  have hp := x.valuation_uniformizer_is_nonzero hC.h_val_surjective
  unfold lead
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x a a' ha ha', zpow_add₀ hp, mul_div_mul_comm,
    x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr h2.ge) (Or.inr h2'.ge), map_mul]
  exact log_mul_nonneg ((map_ne_zero b).2 h3) ((map_ne_zero b).2 h_g3_fixed)

end bounded_height_framework.scheme_height_bounds.Inter
