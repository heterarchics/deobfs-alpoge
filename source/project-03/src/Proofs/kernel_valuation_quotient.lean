module
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_quotient_subtraction_char_p_frobenius_coefficients (P : place_type_measure_minkowski_constructions k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuation_log_val (f / g) = P.valuation_log_val f - P.valuation_log_val g := by
  have hinv := P.valuation_pow_additive_valuation_derivation_degree g (-1)
  rw [zpow_neg_one] at hinv
  rw [div_eq_mul_inv, P.valuation_mul_brunn_minkowski_lattice hf (inv_ne_zero hg)]
  linarith

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem mul_left_preserves_finrank {s : F} (hs : s ≠ 0) (V : Submodule k F) :
    Module.finrank k (V.map (LinearMap.mulLeft k s)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) V).finrank_eq.symm

private theorem valuation_zero_submodule {A B : derivation_structure_standard_etale_charts k F} {f : F} (hAB : A ≤ B + monomial_weight k f)
    (hB : bounded_dimension B = 0) : bounded_dimension A = 0 := by
  have hle : bounded_dimension A ≤ bounded_dimension (B + monomial_weight k f) := Submodule.finrank_mono (valuation_set_monotone_valuation_derivation_degree hAB)
  rw [v_bound_add_principal_invariant (valuation_of_element_in_module f)] at hle
  omega

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem kernel_map_inf_eq_kernel_map_mul {D D' : derivation_structure_standard_etale_charts k F} {s s' : F} (hs : s ∈ bounded_element_submodule D')
    (hs' : s' ∈ bounded_element_submodule D') (hs0 : s ≠ 0) (h_derivation_3 : s' ≠ 0)
    (h_generic : ∀ P : place_type_measure_minkowski_constructions k F, P.valuation_log_val s = -D' P ∨ P.valuation_log_val s' = -D' P) :
    (bounded_element_submodule D).map (LinearMap.mulLeft k s) ⊓ (bounded_element_submodule D).map (LinearMap.mulLeft k s') =
      (bounded_element_submodule (D - D')).map (LinearMap.mulLeft k (s * s')) := by
  apply le_antisymm
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [LinearMap.mulLeft_apply] at hab ⊢
    refine ⟨a / s', ?_, by simp only [LinearMap.mulLeft_apply]; field_simp⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have corollary_Q : b ≠ 0 := by
      rintro rfl
      simp [hs0, ha0] at hab
    have hba : a / s' = b / s := by
      rw [div_eq_div_iff h_derivation_3 hs0]
      linear_combination -hab
    show a / s' ∈ bounded_element_submodule (D - D')
    rw [mem_bounded_iff_valuation_lower_bound (div_ne_zero ha0 h_derivation_3)]
    intro P
    rcases h_generic P with h | h
    · rw [hba, valuation_quotient_subtraction_char_p_frobenius_coefficients P corollary_Q hs0, h, Finsupp.sub_apply]
      have := (mem_bounded_iff_valuation_lower_bound corollary_Q).1 hb P
      linarith
    · rw [valuation_quotient_subtraction_char_p_frobenius_coefficients P ha0 h_derivation_3, h, Finsupp.sub_apply]
      have := (mem_bounded_iff_valuation_lower_bound ha0).1 ha P
      linarith
  · rintro x ⟨c, hc, rfl⟩
    have hD : D' + (D - D') = D := add_sub_cancel D' D
    refine ⟨⟨s' * c, hD ▸ valuation_set_mul_closed_valuation_derivation_degree hs' hc, ?_⟩, ⟨s * c, hD ▸ valuation_set_mul_closed_valuation_derivation_degree hs hc, ?_⟩⟩ <;>
      simp only [LinearMap.mulLeft_apply] <;> ring

theorem kernel_add_eq_sup_kernel_map {W D D' : derivation_structure_standard_etale_charts k F} (hW : v_degree_decomposition_property W) {s s' : F} (hs : s ∈ bounded_element_submodule D') (hs' : s' ∈ bounded_element_submodule D')
    (hs0 : s ≠ 0) (h_derivation_3 : s' ≠ 0) (h_generic : ∀ P : place_type_measure_minkowski_constructions k F, P.valuation_log_val s = -D' P ∨ P.valuation_log_val s' = -D' P)
    (h_homogeneous_in_set : bounded_dimension (W - D + D') = 0) :
    bounded_element_submodule (D + D') = (bounded_element_submodule D).map (LinearMap.mulLeft k s) ⊔ (bounded_element_submodule D).map (LinearMap.mulLeft k s') := by
  have hE : 0 ≤ monomial_weight k s + D' := (mem_divisor_module_iff hs0).1 hs
  have h_intro_35 : bounded_dimension (W - D) = 0 := valuation_zero_submodule (f := s) (B := W - D + D') (by
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_homogeneous_in_set
  have bounded_dim_zero : bounded_dimension (W - (D + D')) = 0 := valuation_zero_submodule (f := s * s) (B := W - D + D') (by
    rw [p_adic_val_times_p_pow_m hs0 hs0]
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) h_homogeneous_in_set
  have r1 := hW (D + D')
  have r2 := hW D
  have real_inequality_convexity := hW (D - D')
  rw [show W - (D - D') = W - D + D' by abel, h_homogeneous_in_set] at real_inequality_convexity
  rw [bounded_dim_zero] at r1
  rw [h_intro_35] at r2
  rw [map_add] at r1
  rw [map_sub] at real_inequality_convexity
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq ((bounded_element_submodule D).map (LinearMap.mulLeft k s))
    ((bounded_element_submodule D).map (LinearMap.mulLeft k s'))
  rw [kernel_map_inf_eq_kernel_map_mul hs hs' hs0 h_derivation_3 h_generic, mul_left_preserves_finrank (mul_ne_zero hs0 h_derivation_3),
    mul_left_preserves_finrank hs0, mul_left_preserves_finrank h_derivation_3] at hinf
  have hle : (bounded_element_submodule D).map (LinearMap.mulLeft k s) ⊔ (bounded_element_submodule D).map (LinearMap.mulLeft k s') ≤
      bounded_element_submodule (D + D') := by
    refine sup_le (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
      (Submodule.map_le_iff_le_comap.2 fun a ha => ?_) <;>
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, add_comm]
      exact valuation_set_mul_closed_valuation_derivation_degree (by assumption) ha
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change _ = bounded_dimension (D + D')
  change _ + bounded_dimension (D - D') = bounded_dimension D + bounded_dimension D at hinf
  omega
end char_p_frobenius_coefficients
