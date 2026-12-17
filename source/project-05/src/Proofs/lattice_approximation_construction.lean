import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : product_finite_type → ZMod Q} {a : W.M.F} {y : modular_function_space W j}

private theorem ratio_bound_from_quintic (left_kernel_of_one_minus_eps : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ h_log_height_nonneg_2, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem inverse_power_inequality_lattice_approximation_construction (left_kernel_of_one_minus_eps : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem exists_independent_mod_p_map {Δ : Type} {Z : product_finite_type → Δ} (hX : uniform_random_variable X) (hi : Indep X Z) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ left_kernel_of_one_minus_eps)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, h_eisenstein_data, hpr⟩ := modular_update_probability.exists_map_embedding (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, h_eisenstein_data, le_trans (le_of_eq (sieve_projection_bounds.prob_congr_modular_update_probability_2 fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [int_to_zmod_reduction, zmod_to_int_lift]
  · push_cast
    exact ratio_bound_from_quintic (by linarith) hpn

private theorem approximation_with_group_action {Γ : Type} {T : product_finite_type → Γ} {S : Γ → ℤ} (hX : uniform_random_variable X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (of_target : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, good_shift_structure X id J T S g ∧ ∃ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => submodule_transfer_map p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have h_norm_le_t := hT.symm
  obtain ⟨g, h_g_le_x, h_cutoff_estimate⟩ := exists_group_element_adding_function (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX h_norm_le_t
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, h_disjoint_surj_2, h_independent_mod_p, indep_mod_p_map⟩ := exists_independent_mod_p_map hX h_norm_le_t (by linarith) hm hQ
  have h_pow_ineq : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have h_indep_reindexed : Indep (loc_rename g E₀) T := h_cutoff_estimate ▸ h_independent_mod_p.loc_rename g
  obtain ⟨h_approx_condition, neg_shift_indep⟩ := sieve_projection_bounds.neg_shift_preserves_independence (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (h_disjoint_surj_2.loc_rename g) h_indep_reindexed
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨h_cutoff_estimate, ?_⟩, _, h_approx_condition, neg_shift_indep, of_target _ h_approx_condition ?_, ?_⟩
  · rw [sieve_projection_bounds.prob_empty fun ω h => h (congrFun h_g_le_x ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω :=
      modular_update_probability.loc_pair_fst_snd h_disjoint_surj_2.1 (hX.1.pair_is_dependent fun ω ω' h => by simp [int_to_zmod_reduction, zmod_to_int_lift, h]) fun u v => u ≠ v
    have indicator_weighted_sum_circuit_complexity_encoding := measure_invariant_under_reindexing g hloc
    have wrap := small_v_discrepancy_bound (V := fun ω => S (T ω)) hX
      (sieve_projection_bounds.indep_trans_right h_norm_le_t fun ω ω' h => by simp only [h]) hS
    refine (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 (indicator_weighted_sum_circuit_complexity_encoding.trans_le indep_mod_p_map)
      (wrap.trans (ratio_bound_from_quintic (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps)
    simp only [not_not, loc_rename, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun h_g_le_x ω
    simp only [int_to_zmod_reduction, zmod_to_int_lift] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := of_target E₀ h_disjoint_surj_2 (indep_mod_p_map.trans h_pow_ineq)
    have h_main_bound_2 : (fun ω => submodule_transfer_map p j ((fun ω => loc_rename g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = loc_rename g (submodule_transfer_map p j ∘ E₀) := funext fun ω => by
      simp only [cast_zmod_eq_cast_hom hjn, map_sub, map_intCast, sub_add_cancel, loc_rename, Function.comp_apply]
    rw [h_main_bound_2, ← hy g _ (h_disjoint_surj_2.comp (lift_map_is_injective hjn)), _root_.dist_smul]
    exact h₀

private theorem local_to_global_transfer_renaming_approximation_bounds (ρ : ℝ≥0) (hX : uniform_random_variable X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (of_target : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    approx_condition_B X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := approximation_with_group_action hX hT (fun ω => (hS ω).1) hjn left_kernel_of_one_minus_eps hm hQ hy of_target
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => submodule_transfer_map p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = submodule_transfer_map p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [smul_comm_group_nnreal W g ρ a, ultrametric_quotient_smul_dist]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem fiberwise_scaled_approximation (ρ : ℝ≥0) (hX : uniform_random_variable X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (of_target : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : modular_function_space W j} {b : ℝ} (hq : pairwise_approximate_independence b y q) :
    existence_bounded_near_invariant_shifted X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, h_eisenstein_data, h₁, h₂⟩ := approximation_with_group_action hX hT hS hjn left_kernel_of_one_minus_eps hm hQ hy of_target
  refine ⟨g, hg, ?_⟩
  have hind : Indep (submodule_transfer_map p j ∘ E) (int_to_zmod_reduction (p ^ j) (S ∘ T)) :=
    sieve_projection_bounds.indep_trans_left (sieve_projection_bounds.indep_trans_right h_eisenstein_data fun ω ω' h => by simp [int_to_zmod_reduction, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (sieve_projection_bounds.indep_pair_join_finite (hE.comp (lift_map_is_injective hjn)) hB hind)
  rw [smul_comm_group_nnreal W g ρ a, ← smul_sup_x, ← smul_sup_x, ultrametric_quotient_smul_dist]
  gcongr
  set B := int_to_zmod_reduction (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (submodule_transfer_map p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (submodule_transfer_map p j ∘ E) ω + B ω) ⊞₂ q B) (y (submodule_transfer_map p j ∘ E) ⊞₂ q B) +
        dist (y (submodule_transfer_map p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((boxop_contractive_left _ _ _).trans h₂) hle)
          ((boxop_contractive_left _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem low_weight_vanishing (h_indep_transform_2 : indep_loc_exists_transform) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J)
    (hX : uniform_random_variable X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (of_target : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : modular_function_space W j} {c : ℝ} (hr : Eqv r) (h_linear_comb_def : Le r fun E => l • kernel_quotient_path_construction W E)
    (hc : pairwise_approximate_independence c r fun E => ρ • y E) : ge_pow_two X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE h_eval_ne_prob
  obtain ⟨E₁, h_approx_condition, -, h_indep_mod_p⟩ := exists_independent_mod_p_map hX h_eval_ne_prob.symm (by linarith) hm hQ
  obtain ⟨h, submodule_inclusion, hind⟩ := h_indep_transform_2 (T := X) (Z := E) (E := E₁) h_eval_ne_prob.symm h_approx_condition.1
  set E₀ := loc_rename h E₁ with eq_def_2
  have h_disjoint_surj_2 : uniform_random_variable E₀ := h_approx_condition.loc_rename h
  have indep_mod_p_map : probability_x (fun ω => E₀ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω :=
      modular_update_probability.loc_pair_fst_snd h_approx_condition.1 (hX.1.pair_is_dependent fun ω ω' h => by simp [int_to_zmod_reduction, zmod_to_int_lift, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((measure_invariant_under_reindexing h hloc).trans_le h_indep_mod_p)
    refine sieve_projection_bounds.prob_congr_modular_update_probability_2 fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun submodule_inclusion ω
    simp only [eq_def_2, loc_rename, Function.comp_apply, int_to_zmod_reduction, zmod_to_int_lift, hx]
  have h_pow_ineq : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := submodule_transfer_map p j ∘ E₀
  have hD : uniform_random_variable D := h_disjoint_surj_2.comp (lift_map_is_injective hjn)
  have h_eisenstein_data : Indep E (shifted_pair E₀ X) := hind.symm
  have poly_sum_expr := sieve_projection_bounds.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE h_eisenstein_data
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have h_pow := sieve_projection_bounds.shift (f := D) hE h_eisenstein_data fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair E D) :=
    sieve_projection_bounds.indep_pair_join_finite hE hD (sieve_projection_bounds.indep_trans_right h_eisenstein_data fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have nonvanishing_log_representation : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨h_p_divides, -, hJt⟩ := hN.entropy_entropy_decomposition_determinant
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := h_p_divides.trans hJt
  have third_component_5 : entropy_rate_condition (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have h_log_height_bound_11 : probability_x (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω := by
      intro ω kernel_nonzero heq
      refine kernel_nonzero ?_
      simp only [D, Function.comp_apply, heq, int_to_zmod_reduction, zmod_to_int_lift, cast_zmod_eq_cast_hom hjn, map_intCast, id]
      push_cast
      rfl
    refine (sieve_projection_bounds.prob_mono_modular_update_probability pt).trans (indep_mod_p_map.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := third_component_5.dist_bound_exact hr h_linear_comb_def poly_sum_expr.1 h_pow.1 h_log_height_bound_11
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.mutual_info_fano_bound_fintype
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [ultrametric_quotient_smul_dist]
    exact mul_le_mul_of_nonneg_left (of_target E₀ h_disjoint_surj_2 (indep_mod_p_map.trans h_pow_ineq)) ρ.2
  have h_entropy_bound_4 := hc E D h_lift_preserves_pair
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((boxop_contractive_right _ _ _).trans ha)
          ((boxop_contractive_left _ _ _).trans (hF.trans hl))) h_entropy_bound_4)
          ((boxop_contractive_right _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem main_theorem_lattice_approximation_construction_3 (h_indep_transform_2 : indep_loc_exists_transform) : equivalence_class_approximation_package := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn h_intertwining_2 hy pm_intertwining_2 of_target
  have left_kernel_of_one_minus_eps : 16 ≤ J := by obtain ⟨-, h4, left_kernel_of_one_minus_eps⟩ := hN.entropy_entropy_decomposition_determinant; nlinarith
  have hX : uniform_random_variable X := h_intertwining_2.pair_AD_satisfies
  obtain ⟨-, hQ, -⟩ := h_intertwining_2.size
  exact ⟨local_to_global_transfer_renaming_approximation_bounds ρ hX hjn left_kernel_of_one_minus_eps pm_intertwining_2 hQ hy of_target, fun r c hr h_linear_comb_def hc => low_weight_vanishing h_indep_transform_2 hN hX hjn left_kernel_of_one_minus_eps pm_intertwining_2 hQ of_target hr h_linear_comb_def hc,
    fun q b hq => fiberwise_scaled_approximation ρ hX hjn left_kernel_of_one_minus_eps pm_intertwining_2 hQ hy of_target hq⟩

end bounded_height_framework.E.lattice_approximation_construction
