import Proofs.good_triples_height
import Proofs.lie_algebra_approximation
import Proofs.transcendence_bound_assembly
import Proofs.tower_height_bounds
import Proofs.norm_comparison_galois_invariance

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bound_and_fiber_analysis
open Matrix matrix_quadratic_form_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation NumberField
variable {g M : ℕ}
def rho_commutes_with_smul (g b : ℕ) : ℕ := (1 + 2 * (b + 4 ^ g * b)) * b + 2 * (1 + 2 * (b + b) + (1 + 2 * b) + b * (2 + (1 + 2 * (b + 4 ^ g * b)) * b))
def fast_growing_extends_ackermann (r : ℕ) (𝒯 : Finset (Finset (separating_model_data g M))) (C : ℕ) : Prop := ∀ T ∈ extended_siegel_domain g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X →
  ‖theta_series_lie_algebra.co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, theta_series_lie_algebra.co M T (none, c)‖ → (∀ o, ‖theta_series_lie_algebra.co M T‖ ≤ X * ‖fun c => theta_series_lie_algebra.co M T (o, c)‖) →
    ∀ i j, |(at_5 T i j).im| ≤ C * Real.log X
def imaginary_part_exponential_bound (r : ℕ) (𝒯 : Finset (Finset (separating_model_data g M))) (C : ℕ) : Prop := ∀ T ∈ extended_siegel_domain g r,
  ∀ (P : coefficient_sum_type g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖theta_series_lie_algebra.co M T c'‖ ≤ Real.exp β * ‖theta_series_lie_algebra.co M T c‖) → ∀ i j, |(at_5 T i j).im| ≤ C * β
def height_axioms_and_bounds (g r M e : ℕ) : Prop := ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, family_of_points M T k y →
  ∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ e
end theta_series_lie_algebra.height_bound_and_fiber_analysis

namespace theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
variable {g r M : ℕ} {c₀ : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (X : growth_data_sorting_network_permutation_bounds)
include X
theorem imaginary_part_log_bound_main {C₁ δ C₂ K₁ K₂ K₃ : ℝ} (hδ : 0 < δ) (hd : ∀ τ : triplet_structure g, hermite_reduction_conditions c₀ τ → (∃ i, δ ≤ ‖rational_theta_series M τ i‖) ∧
    (∀ i, ‖rational_theta_series M τ i‖ ≤ C₁) ∧ ∀ T ∈ 𝒯, ‖∏ i ∈ T, rational_theta_series M τ i‖ ≤ C₁ * Real.exp (-(δ * ∑ i, (τ i i).im))) (hC₂ : 0 < C₂)
    (hl : ∀ τ : triplet_structure g, hermite_reduction_conditions c₀ τ → ∀ y, Real.exp (-(C₂ * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖box_sum_over_finite_set M τ y‖ ∧ ‖box_sum_over_finite_set M τ y‖ ≤ C₂)
    (e₁ : K₁ = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ) (e₂ : K₂ = 1 + 2 * |Real.log C₂ - Real.log δ|)
    (e₃ : K₃ = 1 + 2 * |Real.log C₁ - Real.log 1|) : ∀ T ∈ extended_siegel_domain g r, hermite_reduction_conditions c₀ (delta_i T) → ∀ Y, 2 ≤ Y → lie_submodule_congruence_data 𝒯 Y (co M T) →
      ∀ i j, |(at_5 T i j).im| ≤ (K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁))) * Real.log Y := by
  intro T hT hr Y hY ⟨⟨U, hU, matrix_right_inverse⟩, matrix_left_inverse⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have log_height_nonneg_2 : 0 ≤ Y := by linarith
  have hL := log_lower_bound_theta_series_quadratic_forms hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (co_none_eq hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have shift_two : ‖co M T‖ ≤ Y * C₁ := (matrix_left_inverse none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [co_none_eq hT.1]; exact d2 c) log_height_nonneg_2)
  simp only [co_none_eq hT.1] at matrix_right_inverse
  have t1 : sum_of_diagonal_imaginary_parts (delta_i T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact implicit_function_weighted_bound (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (matrix_right_inverse.trans (mul_le_mul_of_nonneg_left (d3 U hU) log_height_nonneg_2)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have two_pow_le_ack_three : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have pow_four_le_two_pow : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(weighted_matrix_sum (at_5 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (weighted_matrix_sum (at_5 T) o).im)) * ‖box_sum_over_finite_set M (delta_i T) (abs_ev T *ᵥ monomial_to_poly o)‖ :=
      norm_equality_via_permutation (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, coefficient_formula_theta_series_quadratic_forms hT, norm_mul, norm_exp_lam_k, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, choice_q_H_pi_bound⟩ := hl _ hr (abs_ev T *ᵥ monomial_to_poly o)
    generalize (weighted_matrix_sum (at_5 T) o).im = w at hb ⊢
    have u1 := implicit_function_weighted_bound (t := Real.pi * w) hδ hC₂ hY (n1.trans ((matrix_left_inverse o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right choice_q_H_pi_bound (Real.exp_pos _).le) log_height_nonneg_2)))
    have double_submodule_via_product := implicit_function_weighted_bound (t := -(Real.pi * w) + -(C₂ * (1 + sum_of_diagonal_imaginary_parts (delta_i T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans shift_two)))
    rw [← e₂] at u1
    rw [← e₃] at double_submodule_via_product
    have triple_product_of_t_minus_one_is_zero : C₂ * (1 + sum_of_diagonal_imaginary_parts (delta_i T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  intro i j
  rcases prime_divisibility_matrix ((X.ad_J_is_idempotent_cubed g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (digit_weighted_with_piecewise_gamma i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (digit_weighted_with_piecewise_gamma i))
    have a3 := abs_le.1 (hI (digit_weighted_with_piecewise_gamma j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem imaginary_part_bound_from_cover {b : ℕ} (G : good_triples_height.good_triples_structure g M b) : height_bound_and_fiber_analysis.fast_growing_extends_ackermann r (all_valid_partitions_finset g M) (height_bound_and_fiber_analysis.rho_commutes_with_smul g b) := by
  have bound_iterated : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by norm_num) G.pure.1.1.tower_one_lower_bound)
  have p_adic_prime_nonzero := Real.log_nonneg bound_iterated
  have l1 := Real.log_le_self (zero_le_one.trans bound_iterated)
  have hG := G.good
  intro T hT U hU Y hY matrix_right_inverse matrix_left_inverse i j
  obtain ⟨γ, h, m1, double_poly_map, -⟩ := (X.ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 _ hG.red.2 T hT
  obtain ⟨-, γ₀, b', c', -, e⟩ := (X.double_poly_map g r).2.2.1 γ h
  have := X.imaginary_part_log_bound_main (by positivity) G.pure.1.1.decay (by positivity) G.low rfl rfl rfl _ m1 double_poly_map Y hY
    (X.co_map_galois_invariance hG h hT ⟨⟨U, hU, matrix_right_inverse⟩, matrix_left_inverse⟩) i j
  rw [(X.transformed_coordinate_relations h e hT).2.2, Matrix.add_apply, add_im, real_cast_bound_at_level, Matrix.map_apply, ofReal_im, add_zero] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg (by linarith)))
  rw [Real.log_pow, one_div, Real.log_inv, Real.log_one, sub_zero, div_inv_eq_mul, mul_neg, sub_neg_eq_add, sub_neg_eq_add,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg p_adic_prime_nonzero, height_bound_and_fiber_analysis.rho_commutes_with_smul]
  push_cast
  gcongr
end theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds

namespace theta_series_lie_algebra.height_bound_and_fiber_analysis
open Filter Topology Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation NumberField matrix_quadratic_form_bounds.number_theoretic_transfer.I
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym restrict_upper extend_action transcendence_flatness_framework bezout_coprime_data)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting integer_matrix_properties)
open matrix_quadratic_form_bounds.number_theoretic_transfer (covering_set_property shift_le_out bounded_rational_point matrix_to_complex rename_polynomial_with_factor int_to_complex_polynomial size_bound_class)
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (sym_is_symm_inv)
variable {g r M m n : ℕ}
theorem imaginary_part_bound_from_cover {𝒯 : Finset (Finset (separating_model_data g M))} {k : ℕ} (H : fast_growing_extends_ackermann r 𝒯 k) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : imaginary_part_exponential_bound r 𝒯 (k * 4 ^ g) := by
  intro T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => theta_series_lie_algebra.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]

theorem posdef_from_imaginary_part_bound (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (bound_iterated : germ_valuation_axioms) {𝒯 : Finset (Finset (separating_model_data g M))} {C : ℕ} (H : imaginary_part_exponential_bound r 𝒯 C) (hT : ∀ U, U ∈ 𝒯 ↔ covering_set_property U) :
    ∀ (I : extended_configuration_data g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ extended_siegel_domain g r, Is I (8 * (r * C) + 1) X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → theta_series_lie_algebra.co M T c₀ ≠ 0 → F.proportional_entries_from (theta_series_lie_algebra.co M) c₀ T = s ∘ cond j I.u' I.u →
      (2 * (r * C) * (Fintype.card (coefficient_sum_type g r M) + 1) + 1 : ℕ) * β ≤ t' →
      ((at_5 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  intro I X t s β t' j c₀ T h hI hz hβ hs h0 e ht
  obtain ⟨U, μ, ⟨⟨U₀, u1, double_submodule_via_product⟩, triple_product_of_t_minus_one_is_zero⟩, hμ, u4, h_snd_bound⟩ := degree_threshold_bound hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have witt_trunc_lift := ((ad_J_is_idempotent_cubed g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 (delta_i T) h.2 (abs_ev T) _ witt_trunc_lift
  generalize scaled_y0 _ _ _ = T' at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
  have n : ∀ c, ‖theta_series_lie_algebra.co M T' c‖ = ‖theta_series_lie_algebra.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.proportional_entries_from, mul_div_cancel₀ _ h0,
      (((bound_iterated g r).1 T h).2.2.2 M c).1, (((bound_iterated g r).1 T' a1).2.2.2 M c).1, a2, a3, a_le_t_minus_invR_times_J_with_Q, add_mulVec, dotProduct_add,
      add_div, torus_fourier_theta_series.exp_addition_formula, ← mul_assoc, norm_mul, torus_fourier_theta_series.norm_exp_lam_k, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (fin_enum_to_poly_ring c.1 j : ℂ)) ⬝ᵥ (fun j => (fin_enum_to_poly_ring c.1 j : ℂ)) = (((fin_enum_to_poly_ring c.1 ⬝ᵥ fin_enum_to_poly_ring c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (coefficient_sum_type g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (coefficient_sum_type g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := to_nat_primrec (witt_trunc_lift.map im) (t := μ / Real.pi + t') (a_le_t_minus_invR_times_J_with_Q ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, double_submodule_via_product⟩ triple_product_of_t_minus_one_is_zero
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_snd_bound c' h']) (by
      have q_bracket_bound : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have pm_identity := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q pm_identity
      push_cast at ht pm_identity
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem bounded_imaginary_part_propagation (galois_division_valuation : complex_conjugation_axioms) {q : ℕ} (hq : Fintype.card (fin_g_coproduct g) = q) : ∀ (T : triplet_structure (g + r)) (c P : ℝ), bounded_element_condition c T → 1 ≤ P → shift_le_out P (cast_to_complex (delta_i T)) →
    (∀ i j, |(at_5 T i j).im| ≤ P) → shift_le_out ((q ^ 3 + q ^ 2 + q + 4 : ℕ) * P) (to_onnf_abbrev T) := by
  intro T c P h poly_q h1 h2
  have v : shift_le_out 1 (abs_ev T) := h.2.2.1
  have w := mul_closed_in h1 v
  have x : shift_le_out (1 + Fintype.card (fin_g_coproduct g) * (P * 1)) (I • real_cast_bound_at_level (abs_ev T) - real_cast_bound_at_level (cast_to_complex (delta_i T) * abs_ev T)) := fun i j =>
    (norm_sub_le _ _).trans (add_le_add (by simpa [real_cast_bound_at_level] using v i j) ((norm_real _).trans_le (w i j)))
  have x' := mul_closed_in (A := _ᵀ) (fun i j => x j i) (tower_bound_base_case_at_one ℂ)
  have y := mul_closed_in (mul_closed_in (A := _ᵀ) (fun i j => w j i) (tower_bound_base_case_at_one ℝ)) v
  have y' := mul_closed_in (mul_closed_in (A := _ᵀ) (fun i j => v j i) (tower_bound_base_case_at_one ℝ)) w
  rw [hq] at x x' y y'
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have := mul_le_mul_of_nonneg_left poly_q q0
  have := mul_nonneg (pow_nonneg q0 2) (zero_le_one.trans poly_q)
  have := mul_nonneg (pow_nonneg q0 3) (zero_le_one.trans poly_q)
  have o : ∀ (c : ℂ) (a b : Fin r), ‖c‖ = 1 → ‖(c • (1 : neighborhood_structure r ℂ)) a b‖ ≤ 1 := fun c a b h => by
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [h]
  rw [(galois_division_valuation g r T h.1).2.2.1]
  intro i j
  rw [submodule_of_sub, fromBlocks_2, reindex_apply, submatrix_apply]
  generalize (g_inverse_lipschitz g r).symm i = a, (g_inverse_lipschitz g r).symm j = b
  push_cast
  obtain a | a | a := a <;> obtain b | b | b := b
  exacts [((norm_real _).trans_le (h1 a b)).trans (by linarith), norm_zero.trans_le (by linarith),
    (x a b).trans (by linarith), ((norm_neg _).trans_le (x' a b)).trans (by linarith),
    (o _ a b (by simp)).trans (by linarith), ((norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le
      (mul_le_mul (show ‖(2 * I : ℂ)‖ ≤ 2 by simp) ((norm_le_abs_re_add_abs_im _).trans (add_le_add (h.2.2.2 a b) (h2 a b)))
        (norm_nonneg _) zero_le_two)) ((norm_mul _ _).trans_le (mul_le_mul (show ‖(2 : ℂ)⁻¹‖ ≤ 2⁻¹ by simp)
      ((norm_real _).trans_le ((norm_sub_le _ _).trans (add_le_add (y a b) (y' a b)))) (norm_nonneg _)
        (by norm_num))))).trans (by linarith), norm_zero.trans_le (by linarith), norm_zero.trans_le (by linarith),
    (o _ a b (by simp)).trans (by linarith)]

theorem main_diophantine_approximation_result_height_bound_and_fiber_analysis (choice_q_H_pi_bound : symplectic_action_axiom) (analytic_zeta_polynomial_dependence_result : gaussian_sum_period_domain.form_preservation_diophantine) (f2 : bilinear_form_shift_operator.zmod_two) (c1 : bilinear_form_shift_operator.zero_sum_existence) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms)
    (card_bound_2 : pair_product_compatibility_axioms) (bound_iterated : germ_valuation_axioms) {c 𝒯} (h_mu_property : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {c1_upper_bound main_rank_bound K e q : ℕ}
    (H1 : ∀ (τ : triplet_structure g) k η, hermite_reduction_conditions c τ → gaussian_sum_period_domain.monotone_predicate_le M k τ → gaussian_sum_period_domain.bounded_growth_embeddings M k τ η →
      ∀ i j, |cast_to_complex τ i j| ≤ c1_upper_bound * ((Module.finrank ℚ k + 1) * η + 1)) (H2 : imaginary_part_exponential_bound r 𝒯 main_rank_bound)
    (tensor_extension_with_matrix_compatibility : ∀ (T : triplet_structure (g + r)) (c P : ℝ), bounded_element_condition c T → 1 ≤ P → shift_le_out P (cast_to_complex (delta_i T)) → (∀ i j, |(at_5 T i j).im| ≤ P) → shift_le_out (K * P) (to_onnf_abbrev T))
    (hermite_polynomial_family : height_axioms_and_bounds (g + g) (r + r) M e) (hq : Fintype.card (coefficient_sum_type (g + g) (r + r) M × coefficient_sum_type (g + g) (r + r) M) = q) :
    ∀ (I : extended_configuration_data g r M m) c₀ T T' (s : Fin m → ℂ) (k : vector_field_and_frame_conditions) [FiniteDimensional ℚ k] (D : ℂ) (η P : ℝ),
      shift_le_x I c₀ T T' s → D ≠ 0 → 1 ≤ η → (∀ i, s i ∈ k ∧ D * s i ∈ k ∧ IsIntegral ℤ (D * s i) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (D * s i)‖ ≤ Real.exp η) →
      (K * (c1_upper_bound + main_rank_bound + 1) + (2 * q + 2) : ℕ) * ((Module.finrank ℚ k + 1) * η + 1) ≤ P →
      (∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ (combine_integrals T T')) N ∧ (N : ℝ) ≤ P ^ e) ∧
        ∀ j, ∃ α : multiplicative_submultiplicative (g + r), fixes_low_vectors α ∧ shift_le_out P (to_onnf_abbrev (multiplicative_action_instance α.1 (cond j T' T))) := by
  obtain ⟨π₁, π₂, hπ, -⟩ := (bound_iterated g r).2 g r M
  intro I c₀ T T' s k _ D η P h zero_pos_def hη hs hP
  have : NumberField k := ⟨⟩
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have matrix_map_subtype : ∀ j c, theta_series_lie_algebra.co M (cond j T' T) c = theta_series_lie_algebra.co M (cond j T' T) (none, c₀) / D * (D * s (cond j I.u' I.u c)) :=
    fun j c => by
      rw [← show _ = s (cond j I.u' I.u c) from congrFun (cond_preserves_structure h j).2.2 c, F.proportional_entries_from, ← mul_assoc,
        div_mul_cancel₀ _ zero_pos_def, mul_div_cancel₀ _ (cond_preserves_structure h j).2.1]
  have n0 := fun j => div_ne_zero (cond_preserves_structure h j).2.1 zero_pos_def
  have A_succ2_E1 := mul_le_mul_of_nonneg_left hη d0.le
  obtain ⟨E, hE⟩ : ∃ E, (Module.finrank ℚ k + 1) * η + 1 = E := ⟨_, rfl⟩
  have mu_prime_at_base : 1 ≤ E := by linarith
  rw [hE] at hP
  push_cast at hP
  refine ⟨?_, fun j => ?_⟩
  · let a : coefficient_sum_type (g + g) (r + r) M → k := fun c =>
      ⟨D * s (I.u (π₁ c)) * (D * s (I.u' (π₂ c))), mul_mem (hs _).2.1 (hs _).2.1⟩
    have ha : ∀ c, IsIntegral ℤ (a c) ∧ ∀ φ : k →+* ℂ, ‖φ (a c)‖ ≤ Real.exp (η + η) := fun c =>
      ⟨(isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom Subtype.val_injective).1
        ((hs _).2.2.1.mul (hs _).2.2.1), fun φ => by
        obtain ⟨σ, e⟩ := bilinear_form_shift_operator.field_automorphism_extension_bilinear_form_shift_operator c1 k φ.toRatAlgHom
        rw [← show σ (_ * _) = φ (a c) from e (a c), map_mul, norm_mul, Real.exp_add]
        exact mul_le_mul ((hs _).2.2.2 σ) ((hs _).2.2.2 σ) (norm_nonneg _) (Real.exp_nonneg _)⟩
    obtain ⟨N, n1, shift_two⟩ := hermite_polynomial_family (combine_integrals T T') k (fun i => a i.1 / a i.2) ⟨((card_bound_2 g r g r).1 _ _).1.2 ⟨h.1, h.2.1⟩,
      h.2.2.2.2.1 ▸ (hs _).1, fun i => by
        have : ∀ c, theta_series_lie_algebra.co M (combine_integrals T T') c = _ * _ * (a c : ℂ) := fun c => (hπ T h.1 T' h.2.1 c).trans
          ((congrArg₂ _ (matrix_map_subtype false _) (matrix_map_subtype true _)).trans (mul_mul_mul_comm _ _ _ _))
        rw [scaling_factor_existence, this, this, mul_div_mul_left _ _ (mul_ne_zero (n0 false) (n0 true))]
        rfl⟩
    have t0 : 0 ≤ ht fun i : _ × _ => a i.1 / a i.2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) d0.le
    have t1 : (ht fun i : _ × _ => a i.1 / a i.2) ≤ q * (η + η) := (div_le_iff₀ d0).2 ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => (Height.logHeight₁_div_eq_logHeight _ _).trans_le (dependent_on_Z (by linarith)
        (Fin.forall_fin_two.2 ⟨ha _, ha _⟩))).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, hq]; ring))
    refine ⟨N, n1, shift_two.trans (pow_le_pow_left₀ (by positivity) ?_ e)⟩
    have := mul_le_mul_of_nonneg_left (show η ≤ E by linarith) q.cast_nonneg
    have : 0 ≤ K * (c1_upper_bound + main_rank_bound + 1) * E := by positivity
    linarith
  · obtain ⟨t1, t2, -⟩ := cond_preserves_structure h j
    replace matrix_map_subtype := matrix_map_subtype j
    replace n0 := n0 j
    generalize cond j T' T = T₀, cond j I.u' I.u = u at t1 t2 matrix_map_subtype n0
    have nu : ∀ c, rational_theta_series M (delta_i T₀) c = _ := fun c => (((bound_iterated g r).1 T₀ t1).2.2.2 M (none, c)).2.symm.trans (matrix_map_subtype _)
    obtain ⟨α, a1, a2⟩ := (ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c h_mu_property.red.2 T₀ t1
    obtain ⟨-, -, ⟨γ, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := action_preserves_structure choice_q_H_pi_bound double_poly_map ad_J_is_idempotent_cubed a1 t1
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := (analytic_zeta_polynomial_dependence_result g γ (delta_i T₀)).2 M c 𝒯 k h_mu_property.base h_mu_property.compatible_structure_canonical_family.1 ⟨t1.2, ‹_›, 
      (h.2.2.2.2.1 ▸ (hs I.ζ).1 : height_bounds_and_theta_series_approximation.epsilon_M M ∈ k), fun c c' => by
      rw [growth_factor_growth_sequence_moments, nu, nu, mul_div_mul_left _ _ n0]
      exact div_mem (hs _).2.1 (hs _).2.1⟩
    have bound_iterated := H1 _ k η (a3 ▸ a2.2.1) i_two_ge_one (inv_gamma_mul_eq_one η ⟨by linarith, _, inv_ne_zero n0, fun c => by
      rw [nu, inv_mul_cancel_left₀ n0]; exact (hs _).2⟩)
    have k_leq_R_bound := H2 T₀ t1 (theta_series_lie_algebra.co M T₀ · ≠ 0) E mu_prime_at_base ((b.off _ t1).1.imp fun U h =>
      ⟨h.1, Finset.prod_ne_zero_iff.1 h.2⟩) (b.off _ t1).2 fun c hc c' => by
        rw [matrix_map_subtype c, matrix_map_subtype c', norm_mul, norm_mul _ (D * _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left (((hs _).2.2.2 (RingEquiv.refl ℂ)).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (f2 k _ η (hs _).2.1 (right_ne_zero_of_mul (matrix_map_subtype c ▸ hc)) (by linarith)
            (hs _).2.2.1 (hs _).2.2.2) (Real.exp_nonneg _)))) (norm_nonneg _)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
    rw [hE, ← a3] at bound_iterated
    have : 0 ≤ c1_upper_bound * E := by positivity
    have : 0 ≤ main_rank_bound * E := by positivity
    have : 0 ≤ q * E := by positivity
    exact ⟨α, a1, fun x y => (tensor_extension_with_matrix_compatibility _ c ((c1_upper_bound + main_rank_bound + 1) * E) a2 (by linarith) (fun i j => (bound_iterated i j).trans (by linarith))
      (fun i j => a_le_t_minus_invR_times_J_with_Q i j ▸ (k_leq_R_bound i j).trans (by linarith)) x y).trans (by linarith)⟩

theorem finite_monoid_quotient_existence (G : ℕ) : ∃ (R : Type) (_ : Monoid R) (_ : Fintype R) (f : multiplicative_submultiplicative G →* R),
    Fintype.card R = (32 ^ (G + G)) ^ (G + G) ∧ ∀ γ, f γ = 1 → approx_mod_integer 32 γ.1 1 :=
  ⟨_, _, inferInstance, (torus_fourier_theta_series.t_pow_r_eq 32).toMonoidHom.comp (symplecticGroup (Fin G) ℤ).subtype,
    (Fintype.card_congr Matrix.of.symm).trans (by simp), fun _ h => torus_fourier_theta_series.zmod_matrix_equiv_iff.2 (h.trans (map_one _).symm)⟩

theorem main_conclusion_under_all_hypotheses (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (h_main_implication : good_uniformization_hypotheses.strip_domain_existence) (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (ci : good_uniformization_hypotheses.analytic_inverse_function_theorem_symmetric_matrix_foundation_3) (c2 : good_uniformization_hypotheses.connected_component_subgroup) (p1 : linear_recurrence_and_polynomial_bounds.poly_q)
    (block_embed : linear_recurrence_and_polynomial_bounds.algebra_extension_step) (h3 : linear_recurrence_and_polynomial_bounds.ideal_generation_bounds) (re : number_theoretic_transfer.norm_torsion_bound) (lt_def_2 : number_theoretic_transfer.transcendence_basis_auxiliary_polynomial) (op : number_theoretic_transfer.embedding_continuity) (analytic_zeta_polynomial_dependence_result : gaussian_sum_period_domain.form_preservation_diophantine) (integer_null_vector_existence_result : approximation_growth_bounds.coefficient_bound_approximation_growth_bounds)
    (f2 : bilinear_form_shift_operator.zmod_two) (c1 : bilinear_form_shift_operator.zero_sum_existence) (X₀ : B.growth_data_sorting_network_permutation_bounds) (card_bound_2 : pair_product_compatibility_axioms) {R₁ : ℕ} (G : good_triples_height.good_triples_structure g M (approximation_growth_bounds.E 95 M))
    (hT : ∀ U, U ∈ all_valid_partitions_finset g M ↔ covering_set_property U) (finite_ideal_generator_completeness_group_representation_bounds : good_triples_height.finite_ideal_generator_completeness_good_triples_height) (lv : good_triples_height.OpSubgroupStructure 6 g M) (amf_construction : good_triples_height.size_bound_condition_good_triples_height g r M R₁)
    (lc : height_axioms_and_bounds (g + g) (r + r) M (approximation_growth_bounds.E 41 R₁)) : algebraic_closure_interpolation_property g r M (approximation_growth_bounds.E 42 R₁) := fun m n R₀ hR hb hm₀ hn₀ => by
  classical
  obtain ⟨choice_q_H_pi_bound, double_poly_map, ad_J_is_idempotent_cubed, bound_iterated⟩ : symplectic_action_axiom ∧ symplectic_embedding_axioms ∧ orbit_decomposition_axioms ∧ germ_valuation_axioms := ⟨X₀.choice_q_H_pi_bound, X₀.double_poly_map, X₀.ad_J_is_idempotent_cubed, X₀.bound_iterated⟩
  have h_mu_property := G.good
  have b := X₀.graded_alg_hom_iterated g r M _ _ h_mu_property
  have r1 : R₁ ≤ R₀ := (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _).trans hb
  have hg₀ : g ≤ R₀ := (Nat.le_add_right g r).trans (amf_construction.2.trans r1)
  have hr₀ : r ≤ R₀ := (Nat.le_add_left r g).trans (amf_construction.2.trans r1)
  have h_continuous_bound : M ≤ R₀ := (approximation_growth_bounds.E_geq_R_monotone_lower_bound _ _).trans (amf_construction.1.trans r1)
  have integer_matrix_one : approximation_growth_bounds.E 95 M ≤ R₀ := amf_construction.1.trans r1
  have total_scale : approximation_growth_bounds.E 4 (approximation_growth_bounds.E 95 M) ≤ R₀ := ((approximation_growth_bounds.E_monotone 4 amf_construction.1).trans (approximation_growth_bounds.E_mono_left (by norm_num) _)).trans hb
  have power_p_minus_one_in_closure : approximation_growth_bounds.E 41 R₁ ≤ R₀ := (approximation_growth_bounds.E_mono_left (by norm_num) _).trans hb
  have four_vector_interleave : approximation_growth_bounds.E 9 R₁ ≤ R₀ := (approximation_growth_bounds.E_mono_left (by norm_num) _).trans hb
  have convexity_bound := good_triples_height.R.card_triple_param_bounded_by_E hR hg₀ hr₀ h_continuous_bound
  have value_preservation := good_triples_height.R.card_fintype_bounded_by_E hR hg₀
  have h_value_pres := (good_triples_height.R.card_triple_param_bounded_by_E (hR.E 1) (good_triples_height.R.sum_k_n_le_F_R hR hg₀ hg₀) (good_triples_height.R.sum_k_n_le_F_R hR hr₀ hr₀) (approximation_growth_bounds.le_R_implies_le_E 1 h_continuous_bound)).trans_eq (approximation_growth_bounds.E_add_cancel 1 1 R₀)
  have ad_cubic_quadratic_identity := imaginary_part_bound_from_cover (X₀.imaginary_part_bound_from_cover (r := r) G) h_mu_property.base.card
  have lo := posdef_from_imaginary_part_bound (m := m) ad_J_is_idempotent_cubed bound_iterated ad_cubic_quadratic_identity hT
  obtain ⟨main_rank_bound, iterated_power_tower_bounded_height_finiteness⟩ := both (m := m) b hT
  have ar := main_diophantine_approximation_result_height_bound_and_fiber_analysis (m := m) choice_q_H_pi_bound analytic_zeta_polynomial_dependence_result f2 c1 double_poly_map ad_J_is_idempotent_cubed card_bound_2 bound_iterated h_mu_property b (integer_null_vector_existence_result g M _ G.pure.1.1) ad_cubic_quadratic_identity (bounded_imaginary_part_propagation X₀.galois_division_valuation rfl) lc (Fintype.card_prod _ _)
  choose 𝓔 mu_prime_at_base E2 using finite_ideal_generator_completeness_group_representation_bounds g M lv r R₁ amf_construction
  have A_succ2_E1 := fun c₀ T h h' f hf => (mu_prime_at_base c₀ f hf).2 T h h'
  replace mu_prime_at_base := fun c₀ f hf => (mu_prime_at_base c₀ f hf).1
  have iota_pow_eight : rho_commutes_with_smul g (approximation_growth_bounds.E 95 M) * 4 ^ g ≤ approximation_growth_bounds.E 1 R₀ := approximation_growth_bounds.approximate_function (k := 0) hR (by
    unfold rho_commutes_with_smul
    generalize approximation_growth_bounds.E 95 M = y at integer_matrix_one
    repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow) | (apply approximation_growth_bounds.Le.self_2; decide))
  generalize rho_commutes_with_smul g (approximation_growth_bounds.E 95 M) * 4 ^ g = y₁, approximation_growth_bounds.E 4 (approximation_growth_bounds.E 95 M) = y₂, approximation_growth_bounds.E 41 R₁ = e, approximation_growth_bounds.E 9 R₁ = y₄,
    Fintype.card (coefficient_sum_type g r M) = y₅, Fintype.card (fin_g_coproduct g) = y₆, Fintype.card (coefficient_sum_type (g + g) (r + r) M) = y₇ at lo ar mu_prime_at_base total_scale power_p_minus_one_in_closure four_vector_interleave convexity_bound value_preservation h_value_pres iota_pow_eight
  obtain ⟨C, hC⟩ : ∃ C, C = 8 * (r * y₁) + 1 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * (r * y₁) * (y₅ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨ring_hom_commutes, valuation_bound_4⟩ : ∃ ring_hom_commutes, ring_hom_commutes = (y₆ ^ 3 + y₆ ^ 2 + y₆ + 4) * (y₂ + y₁ + 1) + (2 * (y₇ * y₇) + 2) := ⟨_, rfl⟩
  rw [← hC, ← hC'] at lo
  rw [← valuation_bound_4] at ar
  have C0 : 0 < C := hC ▸ Nat.succ_pos _
  obtain ⟨e', coroot_commutes_with_other_e, he⟩ := number_theoretic_transfer.R.exponent_bound_existence_gauss_sum_identities m 0 ring_hom_commutes
  rw [Nat.ceil_natCast] at coroot_commutes_with_other_e
  obtain ⟨nat_matrix_to_real, b₁, R⟩ := re m R₀ hR hm₀
  obtain ⟨c, b₂, Eq⟩ := lt_def_2 n m R₀ hR hn₀ hm₀
  obtain ⟨k, e₁, hk⟩ : ∃ k, k = y₄ + 8 * M ^ 2 + 1 ∧ ∀ Y ≥ k, integer_matrix_properties (MvPolynomial.X (none : Option (coefficient_sum_type g r M)) ^ (8 * M ^ 2) - 1) Y
      (2 ^ Y) ∧ ∀ c₀, ∀ f ∈ 𝓔 c₀, integer_matrix_properties f Y (2 ^ Y) := ⟨_, rfl, fun Y hY => ⟨approximation_growth_bounds.binomial_coefficient_bound_approximation_growth_bounds _ (by omega), fun c₀ f hf =>
        approximation_growth_bounds.mv_poly_height_bound_mono (mu_prime_at_base c₀ f hf) (by omega)⟩⟩
  obtain ⟨R', _, _, f, nat_matrix_to_real_fwd, hf⟩ := finite_monoid_quotient_existence (exists_renaming_subgroup g r)
  obtain ⟨ν, hν⟩ : ∃ ν, ν = n + 2 + (c + 1) + (m + Fintype.card R') + (k + 1) * nat_matrix_to_real +
    (C' * 2 + 1) + e' * e + e' := ⟨_, rfl⟩
  refine ⟨C, ν, approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hR (by rw [hC]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow) | (apply approximation_growth_bounds.Le.self_2; decide))),
    approximation_growth_bounds.up (approximation_growth_bounds.approximate_function (k := 2) hR (by rw [hν, nat_matrix_to_real_fwd, e₁, hC', coroot_commutes_with_other_e, valuation_bound_4, exists_renaming_subgroup]; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.up (by with_reducible assumption) (by norm_num)) | exact approximation_growth_bounds.Le.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (by with_reducible assumption)) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow) | (apply approximation_growth_bounds.Le.self_2; decide))),
    fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D approx_of_leq_R one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  clear integer_matrix_one total_scale power_p_minus_one_in_closure four_vector_interleave convexity_bound value_preservation h_value_pres iota_pow_eight hC hC' valuation_bound_4 coroot_commutes_with_other_e e₁ nat_matrix_to_real_fwd b₁ b₂ mu_prime_at_base ad_cubic_quadratic_identity r1 hg₀ hr₀ h_continuous_bound hb hm₀ hn₀
  have c0_prime_bound := D.two
  have monomial_to_poly : ∀ {a}, a ≤ ν → X ^ a ≤ X ^ ν := Nat.pow_le_pow_right (by omega)
  have a1 := xi_i_in_T_span D.mod
  have h_loc_nested := approx_of_leq_R.2.2.2.2.1
  obtain ⟨one_le_y_x, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self c0_prime_bound).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : coefficient_sum_type g r M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (c0_prime_bound.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds) _ (rank_preserved_under_injective_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le c0_prime_bound fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      norm_le_total_norm D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have witt_index_inr_inr_inr_inl : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) c0_prime_bound
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; omega
  have h_mono_bound_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((integer_matrix_properties.X 0).mul pm_identity).mono (witt_index_inr_inr_inr_inl.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  obtain ⟨A, fiber_norm_scaling⟩ := Z_satisfies_relation D J
  obtain ⟨𝒮, Γ, ρ, s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset⟩ := lift_concat choice_q_H_pi_bound delta_eq_difference group_action_cocycle h_main_implication c0 ci c2 double_poly_map ad_J_is_idempotent_cubed card_bound_2 bound_iterated b hf ev_negation_identity four_arg_typed_product (ext_galois_basis block_embed op D.mod
    (fun φ i => field_extension_rational_function_closure φ i _ (by simp [linear_recurrence_and_polynomial_bounds.val_map_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (K := 8 * M ^ 2)
    (by have := h_mu_property.compatible_structure_canonical_family.1; positivity) (sub_eq_zero.1 (by
      simpa using R I.u _ one_le_y_x (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h_mu_property.compatible_structure_canonical_family.1.ne'
        simp only [map_sub, map_pow, MvPolynomial.rename_X, map_one, MvPolynomial.aeval_X, Option.elim, h_loc_nested,
          height_bounds_and_theta_series_approximation.epsilon_M, compatible_complex_real_algebra_structure.exp_power_rule, sub_eq_zero]
        convert torus_fourier_theta_series.exp_int_one 1 using 2
        push_cast
        field_simp)))) (fun p hp h => by
      obtain ⟨n1, shift_two, -⟩ := fiber_norm_scaling p hp.2 h
      choose U u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun j => E2 (none, c₀) (p.2 ∘ cond j I.u' I.u) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 _ f hf) (by
          rw [MvPolynomial.aeval_rename, ← A_succ2_E1 _ _ (cond_preserves_structure approx_of_leq_R j).1 (cond_preserves_structure approx_of_leq_R j).2.1 f hf, (cond_preserves_structure approx_of_leq_R j).2.2, ← h_loc_nested]
          exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [linear_recurrence_and_polynomial_bounds.val_phi_aeval φ a1, ← funext h2, linear_recurrence_and_polynomial_bounds.val_phi_zero, MvPolynomial.aeval_rename] at this
        rw [← this, ← h_loc_nested, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (MvPolynomial.aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) (by
          obtain ⟨U, μ, ⟨⟨U₀, v1, v2⟩, v3⟩, -, bound_g_by_beta_J, -⟩ := degree_threshold_bound n1 C0 shift_two (norm_nonneg p.2) (fun i =>
            (norm_le_pi_norm _ i).trans (by linarith [Real.add_one_le_exp ‖p.2‖])) j
          exact ⟨⟨U₀, (hT _).2 v1, Finset.prod_ne_zero_iff.2 fun c hc => (bound_g_by_beta_J _ (v2 c hc)).1⟩,
            fun o => (v3 o).imp fun c hc => (bound_g_by_beta_J _ hc).1⟩)
      exact ⟨U false, U true, u1 _, u1 _, double_submodule_via_product _, double_submodule_via_product _, hp.1.trans h_loc_nested, fun c =>
        ⟨(congrFun (triple_product_of_t_minus_one_is_zero false) c).symm, (congrFun (triple_product_of_t_minus_one_is_zero true) c).symm⟩⟩)
    ⟨rfl, ev, rfl, fun i => (D.mod.eval_linear_map_equals_eval i).symm⟩ (fun h => q_bracket_bound (by
      rw [(mul_eq_zero.1 (D.mod.indep _ (h_mono_bound_4 Z ((monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)) ((eval_mul_X0_identity _ J).symm.trans
        h))).resolve_left (MvPolynomial.X_ne_zero 0)]
      exact dvd_zero _)) approx_of_leq_R
  clear R one_le_y_x y2 A_succ2_E1 E2 hk Eq field_extension_rational_function_closure
  replace fiber_norm_scaling := fun p hp => fiber_norm_scaling _ (iterated_ack_right_bound p hp).1.2 (s1.mem p hp).1
  have complex_analytic_bound : ∀ j (v : upper_triangle_function (exists_renaming_subgroup g r)), cond j (coordinate_growth_bound true v) (coordinate_growth_bound false v) = coordinate_growth_bound j v := fun j v => j.rec rfl rfl
  have transition_matrix_e7_padic_matrix_and_dense_action := fun p hp j => complex_analytic_bound j _ ▸ cond_preserves_structure (iterated_ack_right_bound p hp).2.2 j
  have span_of_pair : (2 : ℝ) ≤ X := Nat.ofNat_le_cast.2 c0_prime_bound
  have one : ∀ {R : ℝ}, 1 ≤ R → 1 ≤ 2 * X * R := fun h => one_le_mul_of_one_le_of_one_le (by linarith) h
  refine ⟨J, 𝒮, Γ, ρ, ⟨q_bracket_bound, ⟨size p1 (rank_preserved_under_injective_rename (h_mono_bound_4 _ le_rfl) _) (le_trans ?_ (monomial_to_poly (a := n + 2 + (c + 1)) (by omega))),
    s1, s2, fun p hp => ⟨(iterated_ack_right_bound p hp).2.1 ▸ ((card_bound_2 g r g r).1 _ _).1.2 ⟨(transition_matrix_e7_padic_matrix_and_dense_action p hp _).1, (transition_matrix_e7_padic_matrix_and_dense_action p hp _).1⟩, (iterated_ack_right_bound p hp).2.1⟩,
    fun γ => ⟨(existence_bound_nat_param γ).1, (existence_bound_nat_param γ).2.1, fun j => ((b.mem _).1 ((existence_bound_nat_param γ).2.2 j).1).1⟩, fun w => (cancellation_mod_three w).imp fun F h =>
      ⟨h.1.trans (Nat.cast_le.2 ((Nat.mul_le_mul_left _ (Nat.lt_pow_self c0_prime_bound).le).trans
        ((pow_add _ _ _).ge.trans (monomial_to_poly (by omega))))), h.2⟩, fun p hp R hR hw j => lo I X t _ _ _ j _ _ (transition_matrix_e7_padic_matrix_and_dense_action p hp j).1
      (fiber_norm_scaling p hp).1 (fiber_norm_scaling p hp).2.1 (one hR) ((fiber_norm_scaling p hp).2.2 R hR hw).1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.2 ?_,
    ⟨main_rank_bound * (2 * X + X * A), fun p hp R hR hw hh j i i' => (iterated_power_tower_bounded_height_finiteness I C X t _ _ _ j _ _ (transition_matrix_e7_padic_matrix_and_dense_action p hp j).1 (fiber_norm_scaling p hp).1 C0
      (fiber_norm_scaling p hp).2.1 (one hR) ((fiber_norm_scaling p hp).2.2 R hR hw).1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.1 (transition_matrix_e7_padic_matrix_and_dense_action p hp j).2.2
      (((fiber_norm_scaling p hp).2.2 R hR hw).2 hh) i i').trans_eq (by ring)⟩, fun W hW p hp h => ?_⟩,
    fun j γ => (existence_bound_nat_param γ).2.2 j, fun p hp => ⟨(iterated_ack_right_bound p hp).2.2, (iterated_ack_right_bound p hp).1.2⟩, pointwise_has_witness⟩, e6_weight_finset⟩
  · rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self c0_prime_bound).le
  · rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR)
    exact_mod_cast (Nat.mul_le_mul_right X (Nat.lt_pow_self c0_prime_bound).le).trans ((pow_succ _ _).ge.trans
      (monomial_to_poly (a := C' * 2 + 1) (by omega)))
  · obtain ⟨⟨-, φ, e1, e2⟩, g_inverse_lipschitz, eventually_property_c_at_top⟩ := iterated_ack_right_bound p hp
    obtain ⟨k, d, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := is_rat_theta_exponential_symmetry_3 p1 h3 D.mod φ hW (e1 ▸ h)
    have symplectic_block_embed := (pow_one X).ge.trans (monomial_to_poly (by omega))
    have ax_schining_main : (1 : ℝ) ≤ (X ^ ν : ℕ) + W := le_add_of_le_of_nonneg (Nat.one_le_cast.2 (by omega)) hW
    obtain ⟨⟨N', r1, r2⟩, minimum_exponential_sum_implies_zero_derivative⟩ := ar I c₀ _ _ _ k d _ _ eventually_property_c_at_top unit_shift_lemma (le_add_of_le_of_nonneg (by linarith) (by positivity))
      (fun i => (e2 i : p.2.2 i = _).symm ▸ pair_four_eq_neg_2 i) (he X _ _ W c0_prime_bound symplectic_block_embed hW matrix_left_inverse).2
    simp only [complex_analytic_bound] at minimum_exponential_sum_implies_zero_derivative
    refine ⟨⟨N', g_inverse_lipschitz ▸ r1, r2.trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ ax_schining_main (by omega)))⟩, fun j =>
      (minimum_exponential_sum_implies_zero_derivative j).imp fun α h => ⟨h.1, fun x y => (h.2 x y).trans ((pow_le_pow_right₀ ax_schining_main (by omega)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩⟩

end theta_series_lie_algebra.height_bound_and_fiber_analysis
