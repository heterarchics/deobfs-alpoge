import Proofs.bounded_submodule_norm
import Proofs.height_divisor_axioms

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace polynomial_evaluation_valuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (hC : conjecture_bundle_reduced_basis_valuation)

def def_evaluation_map_on_polynomials (E : divisor_data Ω F) (Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) : bounded_element_submodule Ω E →ₗ[Ω] Z → Ω where
  toFun a P := P.1.val ((a : F) * P.1.frame_K_of_other_place ^ E P.1)
  map_add' a b := funext fun P => by
    simp only [Submodule.coe_add, add_mul, Pi.add_apply]
    exact P.1.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (valuation_divisibility_coeff hC a.2 P.1)
      (valuation_divisibility_coeff hC b.2 P.1)
  map_smul' c a := funext fun P => by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [P.1.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (P.1.zero_algebraMap hC.trivial_on_base c)
      (valuation_divisibility_coeff hC a.2 P.1), P.1.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx]
    simp

include hC in
theorem valuation_of_scaled_monomial (P : valuation_subring_data_reduced_basis_valuation Ω F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    P.to_fin_conversion (a * P.frame_K_of_other_place ^ n) = P.to_fin_conversion a + n := by
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F P a _ ha (zpow_ne_zero n (P.valuation_uniformizer_is_nonzero hC.h_val_surjective)),
    P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio (P.valuation_uniformizer_is_nonzero hC.h_val_surjective), P.valuation_uniformizer_val hC.h_val_surjective, mul_one]

include hC in
theorem valuation_shift_equiv (P : valuation_subring_data_reduced_basis_valuation Ω F) (a : F) (n : ℤ) :
    P.upper_tail_sup 1 (a * P.frame_K_of_other_place ^ n) ↔ P.upper_tail_sup (-(n - 1)) a := by
  by_cases ha : a = 0
  · simp [ha, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  have h0 : a * P.frame_K_of_other_place ^ n ≠ 0 :=
    mul_ne_zero ha (zpow_ne_zero n (P.valuation_uniformizer_is_nonzero hC.h_val_surjective))
  rw [P.iff_le_valuation h0, P.iff_le_valuation ha, valuation_of_scaled_monomial hC P ha]
  omega

omit [alg_closed_char_zero_with_transcendental_ext Ω F] in
theorem sum_single_eq_indicator (Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (Q : valuation_subring_data_reduced_basis_valuation Ω F) :
    (∑ P ∈ Z, Finsupp.single P 1 : divisor_data Ω F) Q = if Q ∈ Z then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end polynomial_evaluation_valuation

theorem polynomial_evaluation_valuation : base_implies_conjecture_4 := by
  intro hB Ω F _ _ _ _ E Z
  have hC := hB.1
  have := hC.h_finite_dim_7 Ω F E
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := LinearMap.exists_extend (polynomial_evaluation_valuation.def_evaluation_map_on_polynomials hC E Z)
  have complex_sign_to_zmod2 : ∀ a ∈ bounded_element_submodule Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.frame_K_of_other_place ^ E P) :=
    fun a ha P => by
    have := congrArg (fun g => g ⟨a, ha⟩ P) homogeneous_form_eval_diophantine_approximation_main_2
    simpa [polynomial_evaluation_valuation.def_evaluation_map_on_polynomials] using this
  set D : divisor_data Ω F := ∑ P ∈ Z, Finsupp.single P 1 with hD
  have total_coeff_degree : (E - D).degree_2 = E.degree_2 - Z.card := by rw [divisor_data.degree_sub, hD, degree_sum_singles]
  have existence_of_differentiable_determinant_function : bounded_element_submodule Ω E ⊓ LinearMap.ker ev = bounded_element_submodule Ω (E - D) := by
    ext a
    constructor
    · rintro ⟨h_root_set, hk⟩
      have hk : ev a = 0 := hk
      have h_root_set : a ∈ bounded_element_submodule Ω E := h_root_set
      rw [hC.valuation_ring_membership Ω F] at h_root_set ⊢
      intro Q
      rw [Finsupp.sub_apply, hD, polynomial_evaluation_valuation.sum_single_eq_indicator]
      by_cases hQ : Q ∈ Z
      · rw [if_pos hQ, ← polynomial_evaluation_valuation.valuation_shift_equiv hC]
        have h0 : Q.val (a * Q.frame_K_of_other_place ^ E Q) = 0 := by
          have := congrFun hk ⟨Q, hQ⟩
          rwa [complex_sign_to_zmod2 a ((hC.valuation_ring_membership Ω F E a).mpr h_root_set)] at this
        have := Q.val_residue_exists hC.val_residue_approx (valuation_divisibility_coeff hC ((hC.valuation_ring_membership Ω F E a).mpr h_root_set) Q)
        rwa [h0, map_zero, sub_zero] at this
      · rw [if_neg hQ, sub_zero]
        exact h_root_set Q
    · intro ha
      have h_root_set : a ∈ bounded_element_submodule Ω E := by
        rw [hC.valuation_ring_membership Ω F] at ha ⊢
        intro Q
        refine Q.val_mono_valuation_algebraic_properties_3 ?_ (ha Q)
        rw [Finsupp.sub_apply, hD, polynomial_evaluation_valuation.sum_single_eq_indicator]
        split_ifs <;> omega
      refine ⟨h_root_set, ?_⟩
      show ev a = 0
      funext P
      rw [complex_sign_to_zmod2 a h_root_set P, Pi.zero_apply]
      apply P.1.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
      rw [map_zero, sub_zero, polynomial_evaluation_valuation.valuation_shift_equiv hC]
      have := (hC.valuation_ring_membership Ω F _ a).mp ha P.1
      rwa [Finsupp.sub_apply, hD, polynomial_evaluation_valuation.sum_single_eq_indicator, if_pos P.2] at this
  refine ⟨ev, complex_sign_to_zmod2, existence_of_differentiable_determinant_function, fun h => ?_, total_coeff_degree⟩
  have := hC.h_finite_dim_7 Ω F (E - D)
  have hE := hC.finrank_degree Ω F E (by omega)
  have h_k_exists := hC.finrank_degree Ω F (E - D) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (bounded_element_submodule Ω E))
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank Ω (LinearMap.ker (ev.domRestrict (bounded_element_submodule Ω E))) =
      Module.finrank Ω (bounded_element_submodule Ω (E - D)) := by
    rw [← Submodule.finrank_map_subtype_eq, ← existence_of_differentiable_determinant_function, ← Submodule.map_comap_subtype]
    rfl
  rw [hk] at hrn
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

end bounded_height_framework.scheme_height_bounds.integral_element_structure
