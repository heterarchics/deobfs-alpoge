import Proofs.height_growth_bounds
import Proofs.lattice_height_reduction

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open MvPolynomial NumberField Module Height bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices.height_and_growth_bounds bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open diophantine_approximation_height_bounds (ht is_scalar_tower_map)
open Fintype (card)

private theorem exponential_bound_inequality_height_bound_conjectures_and_lattice_reduction {c Z : ℕ} (g : ℕ) (hc : c ≤ Z) (morphism_evaluation_at_points : 4 ≤ Z) :
    2 * c * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) ≤ 2 ^ Z ^ (2 * g + 5) := by
  have h₁ : Z ≤ Z ^ (2 * (g + 1) + 2) := Nat.le_self_pow (by omega) Z
  rw [show Z ^ (2 * g + 5) = Z ^ (2 * (g + 1) + 2) * Z from pow_succ Z _]
  generalize Z ^ (2 * (g + 1) + 2) = A at h₁
  have h₂ : 1 ≤ 2 ^ A := Nat.one_le_two_pow
  calc 2 * c * (1 + 2 ^ A) ≤ 2 * 2 ^ Z * (2 * 2 ^ A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hc.trans Nat.lt_two_pow_self.le)) (by omega)
    _ = 2 ^ (Z + A + 2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by omega) (Nat.mul_le_mul_left A morphism_evaluation_at_points))

theorem opaque_implication_chain_3 : implication_to_frame_existence := by
  intro lift_scale_factor intro_hypothesis_2 h_intro_19 h_extra_param_2 h_w_exists_3 h_defect_term_2 join_meet_defect h_root_intro h_sigma_bound_2 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx
  beta_reduce
  have hE : 2 ^ (((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)) ^ (2 * g + 5) ≤
      is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) := h_root_intro g
  have hga : g ≤ 2 ^ (20000 * (g + 1) ^ 4 + 1) := by
    have : g + 1 ≤ (g + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨h_intro_36, iterate_height_growth_2⟩ := tower_iterate_bound_height_and_growth_bounds intro_hypothesis_2 _ g hga
  have hcs : card σ + card ν ≤ g := Fintype.card_sum.ge.trans hcard
  have hg0 : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le)
  have reduce_polynomial_identity_to_S : matrix_reduction_relation (2 ^ (20000 * (g + 1) ^ 4 + 1)) _ (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] :=
    ⟨(intro_hypothesis_2 _).1, fun _ => le_rfl⟩
  have det_ratio_eq := fun β => h_extra_param_2 _ _ _ reduce_polynomial_identity_to_S _ F (σ ⊕ ν) x _
    ((h_w_exists_3 _ _ _ reduce_polynomial_identity_to_S (2 ^ 2 ^ g) σ ν F ρ x v (hcard.trans hg0) hρ hx).2.2 β)
  have h_rho_prime_fun := fun ρ' x' v' h_one_le_rho => h_sigma_bound_2 (2 ^ (20000 * (g + 1) ^ 4 + 1)) F σ (card ν + 1) (g + 1) (g + 1) (2 ^ g)
    (20000 * (g + 1) ^ 4) (48 * (g + 1)) (2 * 2 ^ 2 ^ g) ρ' x' v' (Nat.succ_pos _) (Nat.succ_pos _) (by omega) h_one_le_rho
    (polynomial_exponential_growth_bound_height_and_growth_bounds g) (cubic_quartic_polynomial_bound g) le_rfl
  have h_eval_factorization : (g + 1) ^ 5 ≤ is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) := (Nat.le_mul_of_pos_left _ (by positivity)).trans (n_le_opaque_fn _ _)
  clear reduce_polynomial_identity_to_S h_sigma_bound_2 h_root_intro
  generalize ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g) = Z at hE h_intro_36 iterate_height_growth_2 h_rho_prime_fun
  generalize (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9] (2 ^ 2 ^ g)) = C
    at h_intro_36 det_ratio_eq
  generalize is_scalar_tower_map 3 (10 ^ 15 * (g + 1) ^ 5) = E at hE h_eval_factorization ⊢
  have h_pow_le_e : 2 ^ Z ≤ E := (Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by omega) Z)).trans hE
  by_cases h0 : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := h0
    exact .inl (bounded_algebraic_dependence_degree_monotone (one_if_vanishing (t := x ∘ .inl) (s := s) hs) (Nat.one_le_two_pow.trans h_pow_le_e))
  push Not at h0
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have sum : ∀ {ι : Type} [Fintype ι] (y : ι → F), ∑ l, logHeight₁ (y l) = finrank ℚ F * ∑ l, ht (y l) := fun y => by
    simp only [ht, ← Finset.sum_div, mul_div_cancel₀ _ d0.ne']
  have h_alg_indep_apply : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun _ _ => div_nonneg (zero_le_logHeight₁ _) d0.le
  obtain ⟨h_eta_ne_one, geometric_bound_sequence, -⟩ := (lift_scale_factor F).2 E
  have ev_join_defect := ((lift_scale_factor F).2 Z).2.2 E (Nat.lt_two_pow_self.le.trans h_pow_le_e)
  rw [geometric_bound_sequence, sum]
  refine or_iff_not_imp_right.2 fun cubic_diophantine_bound_for_helper_fn => ?_
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨a, b, ha, hb, hlt⟩ := cubic_diophantine_bound_for_helper_fn
  obtain ⟨ρ', x', v', f, h_one_le_rho, h_eventually_all, h_log_height_nonneg, hxl, hH, hf⟩ := join_meet_defect F (2 ^ 2 ^ g) σ ν ρ x v (by positivity) hρ hx h0
  rw [sum, sum, mul_right_inj' d0.ne'] at hH
  obtain ⟨S, o, o', h₁, h₂, h₃⟩ := h_defect_term_2 F σ (σ ⊕ ν) (σ ⊕ Fin (card ν + 1)) x v x' v' f a b hf ha hb
  refine hxl ▸ bounded_algebraic_dependence_degree_monotone (h_rho_prime_fun ρ' x' v' h_one_le_rho h_log_height_nonneg h_eventually_all ?_ ⟨S, o, o', h₁, le_trans ?_ h₂, h₃⟩) h_pow_le_e
  · rw [hH]
    refine le_of_not_gt fun small => hlt.not_ge ((h_intro_19 F (σ → σ ⊕ ν) σ _ _ a b).trans ?_)
    have hB : card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
      rw [Fintype.card_fun, Fintype.card_sum]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have implies_sieve_eventually : ((2 * (card (σ → σ ⊕ ν) * C) * (1 + 2 ^ Z ^ (2 * (g + 1) + 2)) : ℕ) : ℝ) ≤ E :=
      Nat.cast_le.2 ((exponential_bound_inequality_height_bound_conjectures_and_lattice_reduction g ((Nat.mul_le_mul_right C hB).trans h_intro_36) iterate_height_growth_2).trans hE)
    generalize 2 ^ Z ^ (2 * (g + 1) + 2) = B at small implies_sieve_eventually
    push_cast at implies_sieve_eventually
    have one : 1 + ∑ l, ht (x l) ≤ 2 * (1 + B) * height_bound_threshold E F := by
      linarith [mul_le_mul_of_nonneg_left (add_le_add h_eta_ne_one ev_join_defect) (B.cast_nonneg (α := ℝ))]
    rw [sum]
    refine le_add_of_nonneg_of_le (mul_nonneg (one_div_nonneg.2 (add_nonneg g.cast_nonneg zero_le_one))
      (mul_nonneg d0.le h_alg_indep_apply)) (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun β _ =>
      (det_ratio_eq β).trans (mul_le_mul_of_nonneg_left one C.cast_nonneg)).trans ?_) d0.le)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right implies_sieve_eventually (zero_le_one.trans h_eta_ne_one)]
  · have sq : (card σ : ℝ) ^ 2 ≤ E := by
      exact_mod_cast ((Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by norm_num))).trans h_eval_factorization
    have := mul_le_mul_of_nonneg_left (sq.trans (le_mul_of_one_le_right E.cast_nonneg h_eta_ne_one)) d0.le
    rw [hH, mul_sub, mul_div_cancel₀ _ d0.ne', div_eq_mul_one_div]
    push_cast
    linarith

end bounded_height_framework_2.additive_point_functor
