import Proofs.valuation_submodule_constructions
import Proofs.transcendence_density_bounds

set_option autoImplicit false
namespace transcendence_main_conjectures.module_membership_psi.C
open transcendence_main_conjectures.C derivation_approximation_framework

theorem unique_derivation_extension_module_membership_psi_bounds (atom_2 : transcendence_main_conjectures.C.graded_algebra_growth_property) (existence_filtered_submodule_chain : transcendence_main_conjectures.C.frequently_rank_product_bound) (one : transcendence_main_conjectures.C.inductive_linear_witness_bound_valuation_submodule_constructions) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : transcendence_main_conjectures.C.inductive_bound_propagation_valuation_submodule_constructions := by
  rintro n b deg_lex_monomial_order index_three ih k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval _ μ l' monotone_in_g_independence_valuation property_transfer_to_module rfl mu_is_nonzero pull_preserves_finite_type lw'
  classical
  obtain ⟨l, lw, least⟩ : ∃ l, Lw D μ l ∧ ∀ m, Lw D μ m → l ≤ m := ⟨_, Nat.find_spec (⟨l', lw'⟩ : ∃ l, Lw D μ l), fun m => Nat.find_min' _⟩
  obtain ⟨β, s0, s1⟩ : ∃ β : ℕ → ℕ, β 0 = 1 ∧ ∀ d, β (d + 1) = b d := ⟨fun d => d.casesOn 1 b, rfl, fun _ => rfl⟩
  have monomial_X_mul_ball_containment : Monotone β := monotone_nat_of_le_succ fun d => by
    cases d with
    | zero => rw [s0, s1]; exact index_three
    | succ d => rw [s1, s1]; exact deg_lex_monomial_order d.le_succ
  have h_beta_3 : ∀ d, 0 < β d := fun d => (s0.ge.trans (monomial_X_mul_ball_containment d.zero_le) : 1 ≤ β d)
  rw [show ∏ d ∈ Finset.range (Fintype.card σ), b d = ∏ d ∈ Finset.range (Fintype.card σ + 1), β d by simp only [Finset.prod_range_succ', s0, s1, mul_one]]
  refine ⟨l, (le_or_gt l (2 * (32 * (Fintype.card σ + 3) ^ 3 * β (Fintype.card σ)))).elim (pointwise_bound_implies_product_bound h_beta_3) fun sigma_tendsto_at_top => ?_, lw⟩
  obtain ⟨quadratic_form_expr, tb, ceil_ratio_k⟩ := span_set fg teichmuller_rep_eval.tb (property_transfer_to_module trivial)
  obtain ⟨E, lift_to_zmod_p_pow, -⟩ := (lifted_char_poly_eval k (RatFunc K) quadratic_form_expr (Option σ) _ tb).1
  obtain ⟨v1, J, eisenstein_lambert_series, g1, lo⟩ := atom_2 k K (RatFunc K) σ z D RatFunc.X E teichmuller_rep_eval RatFunc.adjoin_X lift_to_zmod_p_pow μ l pull_preserves_finite_type lw
  have power_2 : ∀ c j, digit_decomposition_quadratic_forms D μ (RatFunc.X : RatFunc K) c ^ (j + 1) ≤ digit_decomposition_quadratic_forms D μ RatFunc.X ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j h => rw [pow_succ, add_one_mul (j + 1)]; exact (mul_le_mul' h le_rfl).trans (v1 _ _).2
  have h_intro_45 : ∀ d, (0 : ℝ) < (4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) := fun d => Nat.cast_pos.2 (by have := h_beta_3 d; positivity)
  refine fiber_card h_beta_3 eisenstein_lambert_series lo (existence_filtered_submodule_chain k (RatFunc K) quadratic_form_expr ceil_ratio_k (Fintype.card σ + 1) (tb.cardinalMk_eq_trdeg.symm.trans (by simp)) (digit_decomposition_quadratic_forms D μ RatFunc.X (2 * l * J))
    (fun d => ((4 * (32 * (Fintype.card σ + 3) ^ 3 * β d) * J : ℕ) : ℝ)⁻¹) (v1 _ 0).1 (fun e => ?_) g1 (fun d => inv_pos.2 (h_intro_45 d))
    (fun d d' q => inv_anti₀ (h_intro_45 d) (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (monomial_X_mul_ball_containment q)))))) fun F d j N monomial_basis_function tr lt ring_int_embedding bounded_function_finset => ?_)
  · have := lo 1 one_pos
    rw [pow_one, e, finrank_bot, mul_zero, one_mul] at this
    exact (mul_pos lw.1 (pow_pos eisenstein_lambert_series _)).not_ge this
  rw [inv_mul_le_iff₀' (h_intro_45 d), ← Nat.cast_mul, Nat.cast_le]
  rcases N.eq_zero_or_pos with rfl | valuation_bound_submodule
  · exact Nat.zero_le _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ring_int_embedding.ne'
  obtain ⟨ι, choice_I2_lower_bound, choice_alpha_exponential_bound, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3, a_le_t_minus_invR_times_J_with_Q⟩, ackermann_bound_by_A⟩ := bounded_function_finset
  obtain ⟨m, le, q⟩ := one k K (RatFunc K) σ z D RatFunc.X E teichmuller_rep_eval RatFunc.adjoin_X lift_to_zmod_p_pow μ l F monotone_in_g_independence_valuation (property_transfer_to_module trivial) mu_is_nonzero pull_preserves_finite_type lw d (β d) ((j + 1) * (2 * l * J) / N + 1) ((j + 1) * (2 * l * J)) N monomial_basis_function tr
    (Nat.le_of_lt_succ lt) (h_beta_3 d) (by rintro d' rfl; rw [s1]; exact ih d' (Nat.lt_of_succ_lt_succ lt)) (mul_pos ring_int_embedding (mul_pos (mul_pos two_pos lw.1) eisenstein_lambert_series))
    ((Nat.lt_mul_div_succ _ valuation_bound_submodule).le.trans_eq (mul_comm _ _)) ⟨ι, choice_I2_lower_bound, choice_alpha_exponential_bound, t, D', τ, ω, γ, a1, a2, s, ⟨r, u, c, a3.trans (power_2 _ j), a_le_t_minus_invR_times_J_with_Q⟩, ackermann_bound_by_A⟩
  exact ratio_def ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (monomial_X_mul_ball_containment (Nat.le_of_lt_succ lt)))).trans_lt sigma_tendsto_at_top) ((least m q).trans le)

end transcendence_main_conjectures.module_membership_psi.C
