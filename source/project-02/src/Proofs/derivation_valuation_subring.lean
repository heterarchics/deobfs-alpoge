import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace valuation_subring_closure

variable {Λ L M : Type} [CommRing Λ] [Field L] [Algebra Λ L] [AddCommGroup M] [Module L M]
  [Module Λ M] [IsScalarTower Λ L M]

theorem aeval_fin_bot_in_adjoin (O : ValuationSubring L) (hO : ∀ c : Λ, algebraMap Λ L c ∈ O) {z : L}
    (hz : z ∈ O) (P : Λ[X]) : aeval z P ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hO a) (pow_mem hz n)

theorem sqrt_mem_valuation_subring (O : ValuationSubring L) {Y : L} (h : Y ^ 2 ∈ O) : Y ∈ O := by
  rcases O.mem_or_inv_mem Y with hY | hY
  · exact hY
  · rcases eq_or_ne Y 0 with rfl | h0
    · exact O.zero_mem
    · have e : Y = Y ^ 2 * Y⁻¹ := by field_simp
      rw [e]; exact mul_mem h hY

omit [IsScalarTower Λ L M] in
theorem index_type_constructor (D : Derivation Λ L M) (G : Λ[X]) (R : Λ) (x y c : L) (hy : y ≠ 0)
    (hG : y ^ 2 = aeval x G) (hR : kernel_vanishing_condition R G) : ∃ A B : Λ[X],
    (algebraMap Λ L R * c / y) • D x =
      (c * aeval x A * y) • D x + (2 * c * aeval x B) • D y := by
  have r_nonneg : C R ∈ Ideal.span {G, derivative G} := hR
  obtain ⟨A, B, hAB⟩ := Ideal.mem_span_pair.1 r_nonneg
  refine ⟨A, B, ?_⟩
  have hR' : algebraMap Λ L R = aeval x A * y ^ 2 + aeval x B * aeval x (derivative G) := by
    have e := congrArg (aeval x) hAB
    simp only [map_add, map_mul, aeval_C] at e
    rw [← e, hG]
  have hD : aeval x (derivative G) • D x = (2 * y) • D y := by
    rw [← D.map_aeval, ← hG, D.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, smul_smul]
    norm_num
  rw [hR']
  calc ((aeval x A * y ^ 2 + aeval x B * aeval x (derivative G)) * c / y) • D x
      = (c * aeval x A * y) • D x + (c * aeval x B / y) • (aeval x (derivative G) • D x) := by
        rw [smul_smul, ← add_smul]; congr 1; field_simp
    _ = _ := by
        rw [hD, smul_smul, show c * aeval x B / y * (2 * y) = 2 * c * aeval x B by field_simp]

end valuation_subring_closure

theorem valuation_subring_closure : derivation_integral_point_decomposition := by
  intro Λ L M _ _ _ _ _ _ _ D O g G p R x y hO find_spec_prop hpdeg h_smul_collinear h_poly_identity hy h_y_property_3
  have h2 : (2 : L) ∈ O := by simp
  have hxc : x ∈ Subfield.closure {x, y} := Subfield.subset_closure (by simp)
  have hyc : y ∈ Subfield.closure {x, y} := Subfield.subset_closure (by simp)
  by_cases hx : x ∈ O
  · obtain ⟨A, B, h⟩ :=
      bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives.valuation_subring_closure.index_type_constructor D G R x y (aeval x p) hy h_y_property_3 h_smul_collinear
    have h_key_input : y ∈ O := bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives.valuation_subring_closure.sqrt_mem_valuation_subring O
      (h_y_property_3 ▸ bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives.valuation_subring_closure.aeval_fin_bot_in_adjoin O hO hx G)
    have hm := fun P => bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives.valuation_subring_closure.aeval_fin_bot_in_adjoin O hO hx P
    exact ⟨_, mul_mem (mul_mem (hm p) (hm A)) h_key_input, _, mul_mem (mul_mem h2 (hm p)) (hm B),
      x, hx, y, h_key_input, hxc, hyc, h⟩
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have morphism_evaluation_at_points : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    let _ := invertibleOfNonzero hx0
    have gb_result := eval₂_reflect_mul_pow (algebraMap Λ L) x (2 * (g + 1) + 2) G find_spec_prop
    have poly_range_in_domain := eval₂_reflect_mul_pow (algebraMap Λ L) x g p (by omega)
    rw [invOf_eq_inv, ← aeval_def, ← aeval_def] at gb_result poly_range_in_domain
    have log_height_nonneg_4 : y * x⁻¹ ^ (g + 2) ≠ 0 := mul_ne_zero hy (pow_ne_zero _ (inv_ne_zero hx0))
    have aeval_y_g_zero : (y * x⁻¹ ^ (g + 2)) ^ 2 = aeval x⁻¹ (reflect (2 * (g + 1) + 2) G) := by
      rw [mul_pow, h_y_property_3, ← gb_result, ← pow_mul, inv_pow, show (g + 2) * 2 = 2 * (g + 1) + 2 by ring]
      exact mul_inv_cancel_right₀ (pow_ne_zero _ hx0) _
    obtain ⟨A, B, h⟩ := bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives.valuation_subring_closure.index_type_constructor D
      (reflect (2 * (g + 1) + 2) G) R x⁻¹ (y * x⁻¹ ^ (g + 2)) (-aeval x⁻¹ (reflect g p))
      log_height_nonneg_4 aeval_y_g_zero h_poly_identity
    have hm := fun P => bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives.valuation_subring_closure.aeval_fin_bot_in_adjoin O hO morphism_evaluation_at_points P
    have h_coeff_in_o : y * x⁻¹ ^ (g + 2) ∈ O :=
      bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives.valuation_subring_closure.sqrt_mem_valuation_subring O (aeval_y_g_zero ▸ hm _)
    have hq := hm (reflect g p)
    refine ⟨_, mul_mem (mul_mem (neg_mem hq) (hm A)) h_coeff_in_o, _,
      mul_mem (mul_mem h2 (neg_mem hq)) (hm B), x⁻¹, morphism_evaluation_at_points, _, h_coeff_in_o, inv_mem hxc,
      mul_mem hyc (pow_mem (inv_mem hxc) _), ?_⟩
    rw [← h, D.leibniz_inv, smul_smul, ← poly_range_in_domain]
    congr 1
    simp only [inv_pow]
    field_simp
    ring

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
