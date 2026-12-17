import Proofs.height_divisor_axioms
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem adjoin_root_element_decomposition {Ω K F : Type} [Field Ω] [Field K] [Field F] [Algebra Ω F] [Algebra F K] {l : List F}
    (h : list_not_in_image Ω l) (m : ℕ) : ∃ z : List F, list_not_in_image Ω z ∧ list_norm_sum K z = (m : ℚ) • list_norm_sum K l ∧ z.length = m * l.length := by
  induction m with
  | zero => exact ⟨[], by simp [list_not_in_image], by simp [valuation_list_nil_zero], by simp⟩
  | succ m ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    refine ⟨z ++ l, fun u hu => (List.mem_append.mp hu).elim (h1 u) (h u), ?_, by rw [List.length_append, h3]; ring⟩
    rw [valuation_list_append, h2]; push_cast; module

theorem linear_map_monomial_bound {K σ : Type} [Field K] [Fintype σ] (f : lattice_integral_closure K →ₗ[ℚ] ℝ) (M : σ → lattice_integral_closure K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ α : σ →₀ ℕ, |f (mono M α)| ≤ c * (∑ i, α i : ℕ) := by
  refine ⟨∑ i, |f (M i)|, by positivity, fun α => ?_⟩
  rw [mono, map_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, Rat.smul_def, abs_mul, mul_comm, Rat.cast_natCast, Nat.abs_cast]
  gcongr
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem three_hypotheses_imply_opaque_result : three_hypotheses_dual_height_result := by
  intro ⟨hC, hA⟩ h_intro_79 gaussian_summability_bound h_inj_result h_extra_58 h_intro_var_18 hTop h_intro_40 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc hσ X
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, convolution_shift_identity_witt_vector_measure, hH, -, hd⟩ := h_inj_result L Ω K t x ht hx B hB W σ o G e M hc o M hc X
  obtain ⟨S₀, hW⟩ := h_extra_58 Ω F σ _ fun i => ⟨(hH i).2.1, (hd i).1⟩
  have n0 := (hW hσ.some).1
  obtain ⟨l₀, R, h_radius_2, nR, norm_at_infty⟩ := gaussian_summability_bound L Ω K t x ht hx F y hy S₀ n0
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ hW
  obtain ⟨D, hD⟩ : ∃ D, D = norm_of_finset K S₀ - list_norm_sum K l₀ := ⟨_, rfl⟩
  obtain ⟨c, c0, hc'⟩ := linear_map_monomial_bound (B D) fun i => M i + X
  have d1 := finrank_ge_one hC hx hy
  refine ⟨2 * genus_2 Ω F + |B (ef K t) D| + (2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length)),
    fun m I hI h1 h2 => ?_⟩
  obtain ⟨z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure⟩ := adjoin_root_element_decomposition (K := K) convolution_shift_identity_witt_vector_measure m
  have denominator_bound_bound_expression_positivity : ∀ α : I, mono M α + ((m : ℚ) • X + D) = mono (fun i => M i + X) α + D := fun α => by
    rw [mono_shift, (hI α α.2).1, add_assoc]
  have scaled_product_param : (m : ℚ) • X + D + list_norm_sum K (l₀ ++ z) = norm_of_finset K S₀ + (m : ℚ) • (X + list_norm_sum K l) := by
    rw [valuation_list_append, total_scale, hD]; module
  obtain ⟨ν, U, ceiling_quotient_formula, -, unit_shift_lemma⟩ := h_intro_40 L Ω K t x ht hx B hB F y hy _ I _ _
    (h_intro_var_18 L Ω K t x ht hx F W σ o G e M hc m I).1 (l₀ ++ z) ((m : ℚ) • X + D) _ trivial
    (fun u hu => (List.mem_append.mp hu).elim (h_radius_2 u) (derivation_pair_in_closure u)) (fun α => by
      rw [denominator_bound_bound_expression_positivity]
      refine ⟨(norm_decomposition.mono (fun i => ((integral_closure_is_integral_element (hH i).2.1).sub_2 (integral_of_list l)).congr fun V hV => ?_) _).add
        (hD ▸ (integral_closure_is_integral_element n0).sub_2 (integral_of_list l₀)), ?_⟩
      · rw [valuation_sub_div, (hH i).2.2 V hV, ← valuation_sub_div]; congr 1; abel
      · have a1 := h1 α α.2
        have a2 := neg_abs_le (B (ef K t) D)
        have a3 : 0 ≤ 2 * c + |B D D| + 2 * (|C₁| + l₀.length + l.length) := by positivity
        have a_le_t_minus_invR_times_J_with_Q : (0 : ℝ) ≤ genus_2 Ω F := by positivity
        rw [scaled_finrank_bilinear_form, map_add]
        nlinarith) (by rw [scaled_product_param]; exact hT m I hI)
  have full_sum_bounds_and_degree_inequality : (1 : ℝ) ≤ I.card := by
    rcases I.eq_empty_or_nonempty with rfl | h
    · simp at h2
    · exact_mod_cast h.card_pos
  have pair_four_eq_neg_2 : ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) - (2 * c * m + |B D D|) * I.card ≤
      ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) := by
    have : (2 * c * m + |B D D|) * I.card = ∑ _α : I, (2 * c * m + |B D D|) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
    rw [this, ← Finset.sum_coe_sort I, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    have a1 := (abs_le.mp (hc' α)).1
    rw [(hI α α.2).1] at a1
    rw [denominator_bound_bound_expression_positivity]
    generalize mono (fun i => M i + X) α = N at a1 ⊢
    simp only [map_add, LinearMap.add_apply, hB.symm N D]
    linarith [neg_abs_le (B D D)]
  obtain ⟨φ, h0, hφ⟩ := h_intro_79 L Ω K t x ht hx _ _ ν U ceiling_quotient_formula (by
    refine lt_of_lt_of_le ?_ unit_shift_lemma
    simp only [scaled_finrank_bilinear_form]
    rw [← Finset.sum_div, ← Finset.mul_sum, List.length_append, power_p_minus_one_in_closure]
    push_cast
    generalize ∑ α : I, B (mono M α + ((m : ℚ) • X + D)) (mono M α + ((m : ℚ) • X + D)) = Q at pair_four_eq_neg_2 ⊢
    have m0 : (0 : ℝ) ≤ m := by positivity
    have a0 : 0 ≤ (2 * genus_2 Ω F + |B (ef K t) D|) * (m + 1) * I.card := by positivity
    have a1 : 0 ≤ (2 * c + |B D D| * m) * I.card := by positivity
    have a2 : 2 * (|C₁| + l₀.length + l.length) * (m + 1) * I.card < Q := by linarith
    have a3 : C₁ * (m + 1) * I.card ≤ |C₁| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    have a_le_t_minus_invR_times_J_with_Q : ((l₀.length : ℝ) + l.length) * (m + 1) * 1 ≤ (l₀.length + l.length) * (m + 1) * I.card := by gcongr
    have ackermann_bound_by_A : 0 ≤ Q := le_trans (by positivity) a2.le
    have iterate_ack_four_le_ack_six : (0 : ℝ) ≤ l₀.length * m + l.length := by positivity
    nlinarith [mul_le_mul_of_nonneg_right d1 ackermann_bound_by_A])
  obtain ⟨r, hr, poly_f⟩ := id nR
  refine ⟨algebraMap F K r • map (algebraMap F K) φ, smul_ne_zero (by simpa using poly_f)
    (fun h => h0 (map_injective _ (algebraMap F K).injective (by rw [h, map_zero]))), fun V hV => ?_⟩
  refine submodule_smul_mem_iff _ ?_ (hφ V hV).2
  rw [S_bound_add_le_shift, hD, valuation_sub_div, norm_at_infty V hV, S_bound_add_le_shift, div_mul_cancel_left₀ (divisor_valuation_ne_zero _ V), mul_left_comm]
  exact mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (valuation_of_element_le_integral_closure nR V hr) zero_le)

end bounded_height_framework.scheme_height_bounds.integral_element_structure
