import Proofs.bounded_integral_coefficients
import Proofs.jacobian_norm_bounds
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace derivation_frame_existence
open analytic_homogeneous_polynomial_framework

theorem valuation_substitution_chain_implies_height_bound : subst_operational_identities → valuation_theoretic_facts → scaling_to_integral_coefficients → valuation_substitution_properties → complex_substitution_norm_bounds → hermite_reduction_conditions → filtered_submodule_main_theorem → computable_integer_coefficient_bound_exists_computable_height_bounds_4 := by
  intro pointwise_subset_of_family_eq interleave_sequences_arithmetical_definability tm fin_function_fin_equiv_combinatorics nonarchimedean_valuation_sum_bound decode_index ms n d hd
  obtain ⟨c, hc⟩ := ms n d 1 hd
  obtain ⟨c₂, h₂⟩ := tm n d 1 (by omega)
  obtain ⟨c₃, h₃⟩ := nonarchimedean_valuation_sum_bound n d
  obtain ⟨c₄, h₄⟩ := decode_index n
  refine ⟨c₃ * (c₂ * (c + 1) ^ c₂) * ((⌈c₄⌉₊ + 1) * d * (c₂ * (c + 1) ^ c₂)) ^ d, c * c₂ + (1 + c * c₂) * d, fun F D hF norm_quotient_bound hD => ?_⟩
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, e6_weight_finset, -⟩ := pointwise_subset_of_family_eq n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 norm_quotient_bound) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    sum_is_type_fn hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have height_bound_implications : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs norm_quotient_bound
  have p1 := one_le_pow₀ (n := c) height_bound_implications
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have H1 : 1 ≤ (c + 1) * |(D : ℝ)| ^ c := one_le_mul_of_one_le_of_one_le (by linarith) p1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, index_three, mu_prime_at_base, hE, t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := h₂ ℚ _ _ (finrank_self ℚ).le H1 (main_theorem_chain_2_main_implication_chains g.val d hQ) (hypotheses_implication_chain g (sum_is_type_fn hD (Int.cast_ne_zero.2 norm_quotient_bound).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, fun ι => ((hg α).2 ι).trans (by linarith)⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 index_three.ne') • g, rfl⟩
  rw [← main_theorem_chain_3_main_implication_chains _ _ d hQ, ← hγ] at t1 t2 bound_on_bind_one_pow_height_bound_parameters
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using interleave_sequences_arithmetical_definability.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) norm_quotient_bound) (by omega)
  have term_inv (O : ValuationSubring ℚ) := (fin_function_fin_equiv_combinatorics n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (fin_function_fin_equiv_combinatorics n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (fin_function_fin_equiv_combinatorics n d ℚ O _ (main_theorem_chain_2_main_implication_chains γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := matrix_of_D_r_w t0 fun i j => ⟨(io _).1 fun O => (term_inv O i j).1, (io _).1 fun O => (term_inv O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) field_extension_valuation_closure
  obtain ⟨u, hu⟩ := existence_of_t_and_pi c₄ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have shifted_cl_index : (1 : ℝ) ≤ (⌈c₄⌉₊ + 1 : ℕ) := Nat.one_le_cast.2 (Nat.le_add_left 1 _)
  have k := (h₃ _ _ ((main_theorem_chain_2_main_implication_chains γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 mu_prime_at_base).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (bound_on_bind_one_pow_height_bound_parameters _).1
    (one_le_mul_of_one_le_of_one_le shifted_cl_index T1) (fun i j => (hu i j).trans (mul_le_mul_of_nonneg_right ((Nat.le_ceil c₄).trans (Nat.cast_le.2 (Nat.le_succ _))) (abs_nonneg _))) α
  rw [← ((pointwise_subset_of_family_eq n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((pointwise_subset_of_family_eq n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  have := k.trans (le_of_le_default (h_witness_38 := ⌈c₄⌉₊ + 1) (abs_nonneg _) (by positivity) hE (by rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast]))
  exact_mod_cast this
end derivation_frame_existence
