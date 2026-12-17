import Proofs.bounded_submodule_norm
import Proofs.height_divisor_axioms

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace valuation_subring_conjecture

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem valuation_zero_at_zero_valuation_residue_field_approximation (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) : P.val (0 : F) = 0 := by
  simpa using P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (0 : Ω)

theorem valuation_subring_membership_valuation_subring_construction_3 (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) {a : F}
    (ha : a ≠ 0) (h : ¬P.upper_tail_sup 0 a⁻¹) : P.upper_tail_sup 0 a ∧ b (P.val a) ≤ 1 := by
  have hi : a⁻¹ ≠ 0 := inv_ne_zero ha
  rw [P.iff_le_valuation hi, P.valuation_inv_negates hL.valuation_log_index_multiplicative_height_valuation_decompositio ha] at h
  have h1 : P.upper_tail_sup 1 a := (P.iff_le_valuation ha).2 (by omega)
  have frame_derivative_formula : P.val a = 0 :=
    P.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (c := 0) (by simpa using h1)
  exact ⟨P.val_mono_valuation_algebraic_properties_3 (by norm_num) h1, by simp [frame_derivative_formula]⟩

def ring (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation Ω F) (b : Valuation Ω ℝ≥0) : ValuationSubring F where
  carrier := {a | P.upper_tail_sup 0 a ∧ b (P.val a) ≤ 1}
  zero_mem' := ⟨P.zero_base_valuation_arithmetic_laurent_series 0, by simp [valuation_zero_at_zero_valuation_residue_field_approximation hL P]⟩
  one_mem' := by
    refine ⟨by simpa using P.zero_algebraMap hL.trivial_on_base (1 : Ω), ?_⟩
    have := P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (1 : Ω)
    rw [map_one] at this
    simp [this]
  add_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨hL.multiplicative_to_additive_valuation Ω F P 0 a c ha hc, ?_⟩
    rw [P.val_add_height_bound_valuation_framework hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx ha hc]
    exact (b.map_add _ _).trans (max_le ha' hc')
  mul_mem' := by
    rintro a c ⟨ha, ha'⟩ ⟨hc, hc'⟩
    refine ⟨by simpa using P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio ha hc, ?_⟩
    rw [P.valuation_val_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx ha hc, map_mul]
    exact mul_le_one' ha' hc'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨P.val_neg_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio ha, ?_⟩
    have frame_derivative_formula : P.val (-a) = -P.val a := by
      apply P.val_one_eq hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx
      have h := P.val_neg_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio (P.val_residue_exists hL.val_residue_approx ha)
      convert h using 1
      rw [map_neg]; ring
    rw [frame_derivative_formula, Valuation.map_neg]
    exact ha'
  mem_or_inv_mem' := by
    intro a
    by_cases h0 : a = 0
    · left
      subst h0
      exact ⟨P.zero_base_valuation_arithmetic_laurent_series 0, by simp [valuation_zero_at_zero_valuation_residue_field_approximation hL P]⟩
    by_cases h1 : P.upper_tail_sup 0 a⁻¹
    · by_cases h2 : P.upper_tail_sup 0 a
      · have frame_derivative_formula : P.val a * P.val a⁻¹ = 1 := by
          rw [← P.valuation_val_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx h2 h1, mul_inv_cancel₀ h0]
          simpa using P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx (1 : Ω)
        have hb : b (P.val a) * b (P.val a⁻¹) = 1 := by rw [← map_mul, frame_derivative_formula, map_one]
        rcases le_total (b (P.val a)) 1 with h | h
        · exact Or.inl ⟨h2, h⟩
        · refine Or.inr ⟨h1, ?_⟩
          calc b (P.val a⁻¹) = 1 * b (P.val a⁻¹) := (one_mul _).symm
            _ ≤ b (P.val a) * b (P.val a⁻¹) := mul_le_mul_of_nonneg_right h zero_le
            _ = 1 := hb
      · right
        refine valuation_subring_membership_valuation_subring_construction_3 hL P b (inv_ne_zero h0) ?_
        rwa [inv_inv]
    · exact Or.inl (valuation_subring_membership_valuation_subring_construction_3 hL P b h0 h1)

end valuation_subring_conjecture

theorem valuation_subring_conjecture : conjecture_2_proposition := by
  unfold conjecture_2_proposition valuation_subring_existence_valuation_module_main_theorems universal_field_extension_lift universal_quantifier_wrapper_scheme_height_bounds
  intro hB L Ω K _ _ _ _ _ t x ht hx F _ _ _ _ _ P b
  obtain ⟨hL, -⟩ := hB
  let A := valuation_subring_conjecture.ring hL P b.1
  let f := algebraMap F K
  obtain ⟨V, hV⟩ := (LocalSubring.map f A.toLocalSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := hV
  have is_unit_preserved_under_ring_map : ∀ a ∈ A, f a ∈ V := fun a ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)
  refine ⟨V, ?_, ?_⟩
  · intro c hc
    have hermitian_matrix_eq : algebraMap Ω F c ∈ A := by
      refine ⟨P.zero_algebraMap hL.trivial_on_base c, ?_⟩
      rw [P.val_algebraMap_eq_id hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation hL.trivial_on_base hL.val_residue_approx]
      exact hc
    rw [IsScalarTower.algebraMap_apply Ω F K]
    exact is_unit_preserved_under_ring_map _ hermitian_matrix_eq
  · intro a
    constructor
    · intro ha
      by_contra hna
      change a ∉ A at hna
      have a0 : a ≠ 0 := fun h => hna (h ▸ A.zero_mem)
      have hi : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left hna
      let y : (LocalSubring.map f A.toLocalSubring).toSubring :=
        ⟨f a⁻¹, Subring.mem_map.2 ⟨_, hi, rfl⟩⟩
      have bilinear_form_add_left_pointwise_product_bilinear_shift : f a ≠ 0 := (map_ne_zero f).2 a0
      have hu : IsUnit (Subring.inclusion hle y) := by
        refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
        change f a⁻¹ * f a = 1
        rw [map_inv₀, inv_mul_cancel₀ bilinear_form_add_left_pointwise_product_bilinear_shift]
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit y hu)
      obtain ⟨c, hc, h_aeval_eq_submodule⟩ := Subring.mem_map.1 w.2
      have h1 : f (a⁻¹ * c) = f 1 := by
        rw [map_mul, h_aeval_eq_submodule, map_one]
        exact congrArg Subtype.val hw
      have h2 : a⁻¹ * c = 1 := f.injective h1
      have h3 : c = a := by
        rw [← mul_right_inj' (inv_ne_zero a0), h2, inv_mul_cancel₀ a0]
      exact hna (h3 ▸ hc)
    · intro ha
      exact is_unit_preserved_under_ring_map a ha

end bounded_height_framework.scheme_height_bounds.integral_element_structure
