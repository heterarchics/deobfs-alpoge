module
public import Proofs.height_evaluation
public import Proofs.galois_field_decomposition
public import Proofs.monotone_exchange_estimate
public import Proofs.galois_decomposition_bounds
public import Proofs.tiling_cardinality_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.galois_twist_monotonicity
open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monotone_in_hi {g : Parameters} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi : ℝ} (h : is_trivial_section (g := g) a x y τ lo hi) (hβ : 0 < g.β) (hη : 0 < g.η)
    (hhi : hi ≤ lo) (hi' : ℝ) : is_trivial_section (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  refine ⟨A, B, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := h5 i
  refine ⟨e1, e2, g_inverse_lipschitz, fun kernel_nonzero => ?_⟩
  obtain ⟨l1, choice_q_H_pi_bound⟩ := eventually_property_c_at_top kernel_nonzero
  have hlt : exponential_weight_main_existence_theorem g i < exponential_weight_main_existence_theorem g (i + 1) := by
    unfold exponential_weight_main_existence_theorem
    have hi : (i : ℝ) * g.η < ((i + 1 : ℕ) : ℝ) * g.η := by push_cast; nlinarith
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hi) hβ
  exact absurd (choice_q_H_pi_bound.trans (hhi.trans l1)) (not_le.mpr hlt)

theorem succ_eq_inr {κ : Type} {Ps : Finset (transcendental_witness L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) :
    extended_index_from_prime (n := n) p (j + 1) α = Sum.inr (p, α, ⟨j % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp [extended_index_from_prime]

theorem eval_index_alpha_injective {κ : Type} {Ps : Finset (transcendental_witness L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : extended_index_from_prime (n := n) p j α = extended_index_from_prime p j' α') :
    j = j' ∧ α = α' := by
  unfold extended_index_from_prime at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, reduceCtorEq] at h
  all_goals first
    | exact ⟨by omega, h⟩
    | (obtain ⟨hα, hm⟩ := h
       rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
       exact ⟨by omega, hα⟩)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.galois_twist_monotonicity

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_existence_bound_main_existence_theorem (hH : uniform_nonempty_property L) : ∃ threshold_nat : ℕ, 10 ≤ threshold_nat ∧ ∀ c₂ : ℕ, threshold_nat ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
      σ ≠ 1 →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, letI := U.lv.h_lv_instance; ∀ p (hp : p ∈ Ps),
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field)
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (weighted_morphism_construction w p (fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) ≤
        (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field)
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (weighted_morphism_construction w p (fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * exponential_weight_main_existence_theorem g (iA α) / (prime_ideal_degree p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨h_submodule_fst_comap, -, h_equiv_2⟩ := teichmuller_downward hH
  refine ⟨max 10 h_submodule_fst_comap, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have bound_le_c2 : h_submodule_fst_comap ≤ c₂ := (le_max_right _ _).trans hc₂
  have h_ten_le_c2 : 10 ≤ c₂ := (le_max_left _ _).trans hc₂
  obtain ⟨c₁, h₁⟩ := main_existence_for_large_c (L := L) c₂ cF
  obtain ⟨c₃, h₃⟩ := monotonicity_in_index_main_existence_theorem (L := L) c₂ cF
  obtain ⟨c₄, h₄⟩ := existence_of_threshold_constant_for_transition_bound (L := L) c₂ cF
  obtain ⟨h_witness_32, h₅⟩ := card_bound_by_t_pow_four (L := L) c₂ cF h_ten_le_c2
  obtain ⟨c₆, h₆⟩ := instance_construction_for_bound (L := L) c₂ cF h_ten_le_c2
  refine ⟨max (max c₁ c₃) (max c₄ (max h_witness_32 c₆)), ?_⟩
  intro c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s hyp hσ U
  letI := U.lv.h_lv_instance
  intro p hp
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc₄ : c₄ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_model_bounded : h_witness_32 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have c6_ne_zero : c₆ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hcard := h₅ c h_model_bounded w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp U
  have h_red := h₆ c c6_ne_zero w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp U
  have h_open_cover := U.bounded_family_cond p hp
  have upper_tail_sup_2 : (100 : ℝ) ≤ sc.T := (U.ctx p hp).h_lower_bound_17
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have h_t_pow_le_beta : sc.T ^ 39 ≤ g.β := by
    have h3 := (U.ctx p hp).jacobian_u_bound_exp.1.2.2.2.1
    rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
    exact (pow_le_pow_right₀ analytic_approx_3 (by omega)).trans h3
  have prime_factor_result : 0 < g.β := lt_of_lt_of_le (by positivity) h_t_pow_le_beta
  have h_eta_pos : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr h_t_pos_2) (U.ctx p hp).eta
  let restrict_first_coords : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α => (s α p).toNNReal
  let F : (κ → extended_index_type_main_existence_theorem κ Ps sc.n) → ℝ := fun pos =>
    (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) (eval_composed_map w p U.lv.doubly_stoch_matrix_field pos st)
  let score_function : κ → ℝ := fun α => 16 * Real.log (g.β * sc.T ^ 61) * (5 * exponential_weight_main_existence_theorem g (iA α) / (prime_ideal_degree p : ℝ)) +
    g.β * (sc.T ^ 50)⁻¹
  have reduce_polynomial_identity_to_S : ∀ j < sc.n, ∀ (α₀ : κ) (pos : κ → extended_index_type_main_existence_theorem κ Ps sc.n), Function.Injective pos →
      pos α₀ = extended_index_from_prime restrict_first_coords j α₀ → extended_index_from_prime restrict_first_coords (j + 1) α₀ ∉ Set.range pos →
      F pos ≤ F (Function.update pos α₀ (extended_index_from_prime restrict_first_coords (j + 1) α₀)) + score_function α₀ := by
    intro j hj α₀ pos hinj hpos hy
    have h_fourth_chosen : 4 ≤ prime_ideal_degree p := by
      have pow_k_eq_16 := (hyp.prime_count_in_range p hp).2.2.2 α₀
      have he : 1 ≤ Real.exp (((commuting_subalgebra_def α₀ : ℝ) - iA α₀) * g.η) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles α₀).1)) h_eta_pos.le)
      have h4 : (4 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by simp only [prime_ideal_degree]; linarith
      exact_mod_cast h4
    have h_shift_result_2 := (h₄ c hc₄ w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp U p hp hσ α₀).1 j hj
    have h_lam_nonneg : 0 ≤ 5 * exponential_weight_main_existence_theorem g (iA α₀) / (prime_ideal_degree p : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg prime_factor_result.le (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    obtain ⟨hi, h_upper_bound_13, hhi⟩ : ∃ hi : ℝ, is_trivial_section (g := increase_K_by_log_T g sc.T) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S)
        (extended_index_from_prime restrict_first_coords j α₀) (extended_index_from_prime restrict_first_coords (j + 1) α₀) σ g.β hi ∧ hi ≤ 5 * exponential_weight_main_existence_theorem g (iA α₀) / (prime_ideal_degree p : ℝ) := by
      rcases Nat.eq_zero_or_pos (shifted_index_lower_bound g (iA α₀) (prime_ideal_degree p)) with h0 | h0
      · refine ⟨0, galois_twist_monotonicity.monotone_in_hi h_shift_result_2 prime_factor_result h_eta_pos ?_ 0, h_lam_nonneg⟩
        rw [h0]
        simp [exponential_weight_main_existence_theorem]
      · exact ⟨_, h_shift_result_2, (scaling_bound g (iA α₀) (prime_ideal_degree p) h_fourth_chosen).2 h0⟩
    have h_domain : (U.ctx p hp).good_norm_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime restrict_first_coords (j + 1) α₀)) := by
      rw [galois_twist_monotonicity.succ_eq_inr]
      exact h₁ c hc₁ w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp U p hp α₀ _
    have hsucc : (extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime restrict_first_coords (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime restrict_first_coords j α₀) := by
      exact_mod_cast h₃ c hc₃ w sc g σ κ iA commuting_subalgebra_def S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have nonvanishing_log_representation := (h_open_cover.2 (extended_index_from_prime restrict_first_coords j α₀)).2.2
    have hxy : extended_index_from_prime restrict_first_coords j α₀ ≠ extended_index_from_prime restrict_first_coords (j + 1) α₀ := fun h =>
      absurd (galois_twist_monotonicity.eval_index_alpha_injective (n := sc.n) restrict_first_coords (by omega) (by omega) h).1 (by omega)
    have hst : ∀ α, (st α : ℝ) ≤ (increase_K_by_log_T g sc.T).β * sc.T := fun α => by
      simp only [st, Real.coe_toNNReal']
      exact max_le (hyp.weights α p).2 (mul_nonneg prime_factor_result.le h_t_pos_2.le)
    have hd := h_equiv_2 c₂ bound_le_c2 cF hcF w U.sc₂ (increase_K_by_log_T g sc.T) sc.T σ p κ (U.ctx p hp) (extended_index_type_main_existence_theorem κ Ps sc.n)
      (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S) (U.sc₂.T ^ 5)⁻¹ U.lv.Λ le_rfl h_open_cover
      hcard U.lv.doubly_stoch_matrix_field (proper_analytic_action_data.prod_fst_x (E := fun o γ => U.lv.doubly_stoch_matrix_field γ o) (E' := fun o α => V α o) U.lv.proper_action_data_2) h_red
      (extended_index_from_prime restrict_first_coords j α₀) (extended_index_from_prime restrict_first_coords (j + 1) α₀) g.β hi (5 * exponential_weight_main_existence_theorem g (iA α₀) / (prime_ideal_degree p : ℝ)) hxy hσ h_t_pow_le_beta
      h_upper_bound_13 le_rfl hhi h_lam_nonneg h_domain hsucc nonvanishing_log_representation pos hinj α₀ hpos hy st hst
    have hz : sc.T ^ (-50 : ℤ) = (sc.T ^ 50)⁻¹ := by rw [zpow_neg]; norm_cast
    have theta_matrix_eq : (increase_K_by_log_T g sc.T).β = g.β := rfl
    rw [theta_matrix_eq, hz] at hd
    simp only [F, score_function]
    linarith
  let f_index : ℕ → Finset κ → κ → extended_index_type_main_existence_theorem κ Ps sc.n := fun j M α =>
    if α ∈ M then extended_index_from_prime restrict_first_coords (j + 1) α else extended_index_from_prime restrict_first_coords j α
  have h_injective_family : ∀ j M, j < sc.n → Function.Injective (f_index j M) := by
    intro j M hj α α' h
    simp only [f_index] at h
    split_ifs at h <;> exact (galois_twist_monotonicity.eval_index_alpha_injective (n := sc.n) restrict_first_coords (by omega) (by omega) h).2
  have h_snd_eq_zero : ∀ j < sc.n, ∀ M : Finset κ, F (f_index j ∅) ≤ F (f_index j M) + ∑ α ∈ M, score_function α := by
    intro j hj M
    refine Finset.induction_on M (by simp) ?_
    intro a M ha ih
    have h_update_col : Function.update (f_index j M) a (extended_index_from_prime restrict_first_coords (j + 1) a) = f_index j (insert a M) := by
      funext α
      by_cases h : α = a
      · subst h
        simp [f_index]
      · simp [f_index, Function.update_of_ne h, Finset.mem_insert, h]
    have hpa : f_index j M a = extended_index_from_prime restrict_first_coords j a := by simp [f_index, ha]
    have hy : extended_index_from_prime restrict_first_coords (j + 1) a ∉ Set.range (f_index j M) := by
      rintro ⟨α, hα⟩
      simp only [f_index] at hα
      split_ifs at hα with h_dvd_2
      · obtain ⟨-, rfl⟩ := galois_twist_monotonicity.eval_index_alpha_injective (n := sc.n) restrict_first_coords (by omega) (by omega) hα
        exact ha h_dvd_2
      · exact absurd (galois_twist_monotonicity.eval_index_alpha_injective (n := sc.n) restrict_first_coords (by omega) (by omega) hα).1 (by omega)
    have h1 := reduce_polynomial_identity_to_S j hj a (f_index j M) (h_injective_family j M hj) hpa hy
    rw [h_update_col] at h1
    rw [Finset.sum_insert ha]
    linarith
  have h_cost_lower_bound : ∀ j ≤ sc.n, F (f_index 0 ∅) ≤ F (f_index j ∅) + (j : ℝ) * ∑ α, score_function α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h_snd_eq_zero j (by omega) Finset.univ
      have h3 : f_index j Finset.univ = f_index (j + 1) ∅ := by
        funext α
        simp [f_index]
      rw [h3] at h2
      have h4 : ((j + 1 : ℕ) : ℝ) * ∑ α, score_function α = (j : ℝ) * ∑ α, score_function α + ∑ α, score_function α := by
        push_cast
        ring
      rw [h4]
      linarith
  have hfin := h_cost_lower_bound sc.n le_rfl
  have h0 : f_index 0 ∅ = fun α => extended_index_from_prime restrict_first_coords 0 α := by
    funext α
    simp [f_index]
  have hn : f_index sc.n ∅ = fun α => extended_index_from_prime restrict_first_coords sc.n α := by
    funext α
    simp [f_index]
  rw [h0, hn] at hfin
  rw [← Finset.mul_sum]
  exact hfin

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
