module
public import Proofs.transcendental_coeff_vanishing

@[expose] public section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace char_p_frobenius_coefficients

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

private theorem local_coefficient_at_zero_vanishes {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) :
    neg_det_val k x P 0 = 0 :=
  vanishing_char_p_frobenius_coefficients hx P (by simp)

private theorem local_coefficient_vanishes_below_bound {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) {D : divisibility_by_linear_factor k F}
    {α : place_type_measure_minkowski_constructions k F → F} (hα : α ∈ bounded_functional_submodule D) {P : place_type_measure_minkowski_constructions k F} (hP : D P ≤ finsupp_valuation k x P) :
    neg_det_val k x P (α P) = 0 := by
  refine vanishing_char_p_frobenius_coefficients hx P ?_
  rw [map_mul]
  rcases eq_or_ne (dual_derivation k P.u x) 0 with hd | hd
  · simp [hd]
  have add_order_eq_n : valuation_via_derivation k x P = P.analytic_order (dual_derivation k P.u x) := rfl
  rw [eq_char_p_frobenius_coefficients hx P, add_order_eq_n] at hP
  calc P.1 (α P) * P.1 (dual_derivation k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.analytic_order (dual_derivation k P.u x)) := by
        rw [← P.v_as_polynomial_in_V hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem local_coefficient_support_finite {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) {α : place_type_measure_minkowski_constructions k F → F}
    (hα : α ∈ valuation_module k F) : (Function.support fun P => neg_det_val k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - finsupp_valuation k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (local_coefficient_vanishes_below_bound hx hD (by omega))

private def valuation_sum_lt_one_complex {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) : (valuation_module k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, additive_char_p_frobenius_coefficients_3 hx]
    exact finsum_add_distrib (local_coefficient_support_finite hx α.2) (local_coefficient_support_finite hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, smul_linear_char_p_frobenius_coefficients hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem exists_linear_map_with_valuation_property {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x) :
    ∃ ω : (place_type_measure_minkowski_constructions k F → F) →ₗ[k] k, differential_form_structure ω (finsupp_valuation k x) ∧
      ∀ α ∈ valuation_module k F, ω α = ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (valuation_module k F).restrictScalars k) (valuation_sum_lt_one_complex hx)
  have e' : ∀ α ∈ valuation_module k F, ω α = ∑ᶠ P : place_type_measure_minkowski_constructions k F, neg_det_val k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (constant_function_bounded f)).trans (sum_partitions_witt_coeff_vanish hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : dual_derivation k P.u x ≠ 0 := (tangent_vector_iff_differential_nonzero (underlying_element_is_tangent_vector P)).1 hx
    have add_order_eq_n : valuation_via_derivation k x P = P.analytic_order (dual_derivation k P.u x) := rfl
    rw [eq_char_p_frobenius_coefficients hx P, add_order_eq_n] at hP
    have hα : Pi.single P (P.u⁻¹ * (dual_derivation k P.u x)⁻¹) ∈ bounded_functional_submodule D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.valuation_uniformizer_properties.1, Q.v_as_polynomial_in_V hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : neg_det_val k x P (P.u⁻¹ * (dual_derivation k P.u x)⁻¹) = 1 := by
      have hu : neg_det_val k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using power_of_u (k := k) P (-1)
      simp only [neg_det_val, zpow_neg_one, differential_at_tangent_vector_of_unit (underlying_element_is_tangent_vector P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, local_coefficient_at_zero_vanishes hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      local_coefficient_vanishes_below_bound hx hα (Finsupp.le_def.1 hle P)

end char_p_frobenius_coefficients
