import Proofs.coefficient_uniqueness
import Proofs.resultant_power_identity
import Proofs.ring_element_decomposition

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

private theorem monic_scalar_multiple_unique {c c' : ℂ} {P Q : ℂ[X]} (hc : c ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : C c * P = C c' * Q) : P = Q := by
  obtain rfl : c = c' := by simpa [hP.leadingCoeff, hQ.leadingCoeff] using congrArg leadingCoeff h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem main_result_conclusion_a : conclusion_a_genus_discriminant_chain := by
  intro cl product_gaussian_measure fl dl lt ld g k d hk hd
  obtain ⟨c, hc, hL⟩ := ld k (2 * g) hk
  refine ⟨c, hc, fun R _ C φ f hC hφ hf h_max_ideal_prop hfm => ?_⟩
  obtain ⟨χ, hχ, hq, hχ'⟩ := lt g k R C φ hC hk hφ h_max_ideal_prop
  obtain ⟨e, he⟩ := coefficient_uniqueness h_max_ideal_prop hfm
  obtain ⟨G, hG⟩ := resultant_power_identity hk (fun a : Fin k => config_element_in_ring C (2 * g + a)) hq
  refine ⟨e, G /ₘ χ ^ (k + 2), fun ρ φ' f' h₁ h₂ => ?_⟩
  have hV := ((cl g R C hC).2.2.2.2 ℂ ρ).1
  have hA := product_gaussian_measure.1 g _ hV
  have hφ' : leading_term_at_k k φ'.1 := h₁ ▸ h_max_ideal_prop.map ρ
  have hf' : leading_term_at_k (k + 1) f'.1 := h₂ ▸ hfm.map ρ
  let h : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), config_element_in_ring _ _⟩
  obtain ⟨⟨b, hb⟩, ⟨c₀, hc₀, -⟩, -⟩ := fl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨⟨D, ⟨h_sum_le_height, hD⟩, -⟩, h_intro_var_5, gram_det_result, -⟩ := dl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨M, hM⟩ := hb.equiv_between_generators h
  obtain ⟨total_coeff_degree, c₁, -, det_bound_divisibility⟩ := hχ' ρ φ' b M h₁ hb fun a => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, aeval_coe_eq] using congrArg Subtype.val (hM a)
  obtain ⟨c₂, -, hb'⟩ := gram_det_result D b hD hb
  obtain ⟨E, he_exists, hE, h_k_exists⟩ := hL _ g φ' f' h hA hφ' hf' fun a => f_k_weierstrass cl hV (Nat.le_add_right _ _)
  have term_fmemnl := eventually_fiber_cardinality_eq_k fl hA hk hφ' hf'
  have h_derivation_degree := (hχ.map ρ).pow 2
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h_one_le_pow_5 : E = χ.map ρ ^ 2 * D := monic_scalar_multiple_unique (c' := c₁ ^ 2 * c₂) hc' he_exists (h_derivation_degree.mul h_sum_le_height) <|
    polynomial_equality_from_eventually_agreeing <| term_fmemnl.mono fun T hT => by
      rw [eval_mul, eval_C, ← h_k_exists T hT, h_intro_var_5 b h M T hM, det_bound_divisibility, hb' T hT]
      simp only [eval_mul, eval_C, eval_pow]
      ring
  have h_norm_bound_6 : D.natDegree = d := by
    rw [h_one_le_pow_5, h_derivation_degree.natDegree_mul h_sum_le_height, (hχ.map ρ).natDegree_pow, total_coeff_degree] at hE
    omega
  have h_cast_nonneg_2 : G.map ρ = χ.map ρ ^ (k + 2) * (Polynomial.C (c : ℂ) * D) := polynomial_equality_from_eventually_agreeing <| by
    filter_upwards [term_fmemnl, (E.finite_setOfPred_isRoot he_exists.ne_zero).compl_mem_cofinite] with T hT hT'
    rw [hG ρ _ φ' h h₁ (fun _ => rfl) T hT (by rw [h_k_exists T hT]; exact mul_ne_zero hc' hT'), h_k_exists T hT, h_one_le_pow_5]
    simp only [eval_mul, eval_C, eval_pow]
    ring
  obtain rfl := he ρ _ φ' f' c₀ h₁ h₂ hc₀
  refine ⟨(ρ ∘ e, fun i => D.coeff i), ⟨hφ', hf', hc₀, ?_⟩, rfl, ?_⟩
  · rwa [coeff_vec_left_inverse h_sum_le_height h_norm_bound_6]
  · rw [coeff_vec_left_inverse h_sum_le_height h_norm_bound_6, map_divByMonic _ (hχ.pow _), h_cast_nonneg_2, Polynomial.map_pow,
      mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _)]

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
