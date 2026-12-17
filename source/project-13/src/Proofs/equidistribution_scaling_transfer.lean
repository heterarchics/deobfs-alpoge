import Proofs.lattice_approximation_ladder
import Proofs.lift_measure_construction
import Proofs.convolution_shift_compat
import Proofs.zmod_gauss_sum_reduction

section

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

private theorem existence_of_good_scalar {Γ : Type} {T : product_finite_type → Γ} {S : Γ → ℤ} (hX : uniform_random_variable X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (of_target : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, good_shift_structure X id J T S g ∧ ∃ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => subgroup_map p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have h_norm_le_t := hT.symm
  obtain ⟨g, h_g_le_x, h_cutoff_estimate⟩ := exists_group_element_adding_function (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX h_norm_le_t
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, h_disjoint_surj_2, h_independent_mod_p, indep_mod_p_map⟩ := exists_independent_mod_p_map hX h_norm_le_t (by linarith) hm hQ
  have h_pow_ineq_2 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have h_indep_reindexed : Indep (loc_rename g E₀) T := h_cutoff_estimate ▸ h_independent_mod_p.loc_rename g
  obtain ⟨h_approx_condition, neg_shift_indep⟩ := sieve_projection_bounds.neg_shift_preserves_independence (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n)))
      (h_disjoint_surj_2.loc_rename g) h_indep_reindexed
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
  · have h₀ := of_target E₀ h_disjoint_surj_2 (indep_mod_p_map.trans h_pow_ineq_2)
    have h_main_bound_2 : (fun ω => subgroup_map p j ((fun ω => loc_rename g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = loc_rename g (subgroup_map p j ∘ E₀) := funext fun ω => by
      simp only [cast_zmod_eq_cast_hom hjn, map_sub, map_intCast, sub_add_cancel, loc_rename, Function.comp_apply]
    rw [h_main_bound_2, ← hy g _ (h_disjoint_surj_2.comp (lift_map_is_injective hjn)), _root_.dist_smul]
    exact h₀

private theorem approximation_bound_with_renamings (ρ : ℝ≥0) (hX : uniform_random_variable X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (of_target : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    approx_condition_B X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := existence_of_good_scalar hX hT (fun ω => (hS ω).1) hjn left_kernel_of_one_minus_eps hm hQ hy of_target
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => subgroup_map p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = subgroup_map p j ∘ E :=
      funext fun ω => by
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
    approximation_existence_lattice_approximation_construction X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, h_eisenstein_data, h₁, h₂⟩ := existence_of_good_scalar hX hT hS hjn left_kernel_of_one_minus_eps hm hQ hy of_target
  refine ⟨g, hg, ?_⟩
  have hind : Indep (subgroup_map p j ∘ E) (int_to_zmod_reduction (p ^ j) (S ∘ T)) :=
    sieve_projection_bounds.indep_trans_left (sieve_projection_bounds.indep_trans_right h_eisenstein_data fun ω ω' h => by simp [int_to_zmod_reduction, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (sieve_projection_bounds.indep_pair_join_finite (hE.comp (lift_map_is_injective hjn)) hB hind)
  rw [smul_comm_group_nnreal W g ρ a, ← smul_sup_2, ← smul_sup_2, ultrametric_quotient_smul_dist]
  gcongr
  set B := int_to_zmod_reduction (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (subgroup_map p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (subgroup_map p j ∘ E) ω + B ω) ⊞₂ q B) (y (subgroup_map p j ∘ E) ⊞₂ q B) +
        dist (y (subgroup_map p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((boxop_contractive_left _ _ _).trans h₂) hle)
          ((boxop_contractive_left _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem low_weight_vanishing (h_indep_transform_2 : indep_local_factorization) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ}
    (hN : parameter_constraints_structure_lattice_approximation_construction p n l θ R t J)
    (hX : uniform_random_variable X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (of_target : ∀ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E → probability_x (fun ω => E ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : modular_function_space W j} {c : ℝ} (hr : Eqv r) (h_linear_comb_def : Le r fun E => l • kernel_quotient_path_construction W E)
    (hc : pairwise_approximate_independence c r fun E => ρ • y E) : ge_pow_two X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE h_eval_ne_prob
  obtain ⟨E₁, h_approx_condition, -, h_indep_mod_p⟩ := exists_independent_mod_p_map hX h_eval_ne_prob.symm (by linarith) hm hQ
  obtain ⟨h, submodule_inclusion, hind⟩ := h_indep_transform_2 (T := X) (Z := E) (E := E₁) h_eval_ne_prob.symm h_approx_condition.1
  set E₀ := loc_rename h E₁ with eq_def_x
  have h_disjoint_surj_2 : uniform_random_variable E₀ := h_approx_condition.loc_rename h
  have indep_mod_p_map : probability_x (fun ω => E₀ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X) ω :=
      modular_update_probability.loc_pair_fst_snd h_approx_condition.1 (hX.1.pair_is_dependent fun ω ω' h => by simp [int_to_zmod_reduction, zmod_to_int_lift, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((measure_invariant_under_reindexing h hloc).trans_le h_indep_mod_p)
    refine sieve_projection_bounds.prob_congr_modular_update_probability_2 fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun submodule_inclusion ω
    simp only [eq_def_x, loc_rename, Function.comp_apply, int_to_zmod_reduction, zmod_to_int_lift, hx]
  have h_pow_ineq_2 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := subgroup_map p j ∘ E₀
  have hD : uniform_random_variable D := h_disjoint_surj_2.comp (lift_map_is_injective hjn)
  have h_eisenstein_data : Indep E (shifted_pair E₀ X) := hind.symm
  have poly_sum_expr := sieve_projection_bounds.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE h_eisenstein_data
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have h_pow := sieve_projection_bounds.shift (f := D) hE h_eisenstein_data fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [D, h.1]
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
  have third_component : entropy_rate_condition (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have h_log_height_bound_5 : probability_x (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤
      2 * J⁻¹ ^ 3 := by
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
  have hF := third_component.dist_bound_exact hr h_linear_comb_def poly_sum_expr.1 h_pow.1 h_log_height_bound_5
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.entropy_bound_expression
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [ultrametric_quotient_smul_dist]
    exact mul_le_mul_of_nonneg_left (of_target E₀ h_disjoint_surj_2 (indep_mod_p_map.trans h_pow_ineq_2)) ρ.2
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
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
              (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((boxop_contractive_right _ _ _).trans ha)
          ((boxop_contractive_left _ _ _).trans (hF.trans hl))) h_entropy_bound_4)
          ((boxop_contractive_right _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem main_theorem_7 (h_indep_transform_2 : indep_local_factorization) : scaling_transfer_triple := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn h_intertwining_2 hy pm_intertwining of_target
  have left_kernel_of_one_minus_eps : 16 ≤ J := by obtain ⟨-, h4, left_kernel_of_one_minus_eps⟩ := hN.entropy_entropy_decomposition_determinant; nlinarith
  have hX : uniform_random_variable X := h_intertwining_2.bool_generator
  obtain ⟨-, hQ, -⟩ := h_intertwining_2.size
  exact ⟨approximation_bound_with_renamings ρ hX hjn left_kernel_of_one_minus_eps pm_intertwining hQ hy of_target, fun r c hr h_linear_comb_def hc =>
      low_weight_vanishing h_indep_transform_2 hN hX hjn left_kernel_of_one_minus_eps pm_intertwining hQ of_target hr h_linear_comb_def hc,
    fun q b hq => fiberwise_scaled_approximation ρ hX hjn left_kernel_of_one_minus_eps pm_intertwining hQ hy of_target hq⟩

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

namespace interpolation_construction_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η : ℝ}
  {l : ℝ≥0} {n : ℕ}

theorem index_split_def (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) (i : Fin n) :
    eqv_and_measurable_structure (fun A : product_finite_type → ZMod (p ^ n) => epsilon_bound_lo η l • (L.G (n - i)).up n A) ∧
      Le (fun A : product_finite_type → ZMod (p ^ n) => epsilon_bound_lo η l • (L.G (n - i)).up n A) fun A =>
          epsilon_bound_lo η l • kernel_quotient_path_construction W A := by
  obtain ⟨Z_equiv, -, le, -⟩ := good_function_structure_probabilistic_independence_bounds.G_up_n_properties h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, Z_equiv.eqv g E hE], fun E hE => (Z_equiv.top_and_satisfy E hE).smul _⟩,
      le.smul _⟩

theorem equivariance_of_construction_interpolation_construction_bounds (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) : Eqv (g_interpolation_def L n) :=
  fun g E hE => by
  rw [g_interpolation_def, g_interpolation_def, smul_finsum_x]
  exact finsum_congr_probabilistic_independence_bounds fun i _ => (index_split_def h L i).1.eqv g _
      (((indep_pi_family_iff (E := fun i ω => E ω i)).1 hE).1 i)

theorem construction_le_bound (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) : Le (g_interpolation_def L n) fun E =>
    epsilon_bound_lo η l • kernel_quotient_path_construction W E :=
    fun E E' hE => by
  have fiber_sum_over_index : uniform_random_variable fun ω (i : Fin n) => (E ω i, E' ω i) :=
    independent_family_measure.measurable_comp_equiv hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨bool_generator, ind⟩ := (indep_pi_family_iff (E := fun i ω => (E ω i, E' ω i))).1 fiber_sum_over_index
  have one := fun i => indep_pair_iff_probabilistic_independence_bounds_2.1 (bool_generator i)
  have indicator_weighted_sum_circuit_complexity_encoding := fun i => sieve_projection_bounds.shift (one i).1 (one i).2.2
      (sieve_projection_bounds.measurable_self (fun ω => E' ω i))
  beta_reduce
  rw [conditional_expectation_factorization (W := W) (e := fun i ω => E' ω i) (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : product_finite_type → Fin n → ZMod (p ^ n),
      (∀ i, uniform_random_variable (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      measurable_wrt (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      g_interpolation_def L n A ⊞₂ epsilon_bound_lo η l • box_finset_sum Finset.univ (fun i => kernel_quotient_path_construction W fun ω => E' ω i) =
        box_finset_sum Finset.univ fun i : Fin n =>
            epsilon_bound_lo η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ epsilon_bound_lo η l • kernel_quotient_path_construction W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (index_split_def h L i).1.eqv.flat_implies (hA i).1
    have hV := fun i => satisfies_probabilistic_independence_bounds_2 (W := W) (one i).2.1.1
    refine bilinear_distributivity_over_sum ind (fun i => ⟨(index_split_def h L i).1.top_and_satisfy _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨loc_implies_of_map (one i).2.1.1, (hV i).mono (sieve_projection_bounds.relation_right_projection _ _)⟩) (fun i => ?_) _
    exact (norm_and_null_independent_shift (hA i).2.1 ((index_split_def h L i).1.top_and_satisfy _ (hA i).1) (hx i) (hV i)).2
        (loc_implies_of_map (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(indicator_weighted_sum_circuit_complexity_encoding i).1, (indicator_weighted_sum_circuit_complexity_encoding i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, sieve_projection_bounds.relation_left_projection _ _⟩]
  exact finsum_congr_probabilistic_independence_bounds fun i _ => equiv_independent_smoothing_identity (index_split_def h L i).1.eqv (index_split_def h L i).2 (one i).1
      (one i).2.2 id

end interpolation_construction_bounds

theorem box_covering_initial_lattice_approximation_construction_2 : interpolation_construction_bounds := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : measurable_wrt (fun ω (i : Fin n) => ch.X i ω) (coordinate_projection_probabilistic_independence_bounds I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact equiv_independent_smoothing_identity (interpolation_construction_bounds.equivariance_of_construction_interpolation_construction_bounds h L) (interpolation_construction_bounds.construction_le_bound h L) hE
      (hind.mono (sieve_projection_bounds.measurable_self E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem trivial_lattice_approximation_construction : fold_decomposition := by
  intro p _ _ W _ σ Γ _ _ Z x s i morphism_evaluation_at_points hx hi
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_convex_set_containing_family morphism_evaluation_at_points hx
  rw [← finset_barycenter_insert cone_indep_bounds (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

theorem linear_combination_additivity_lattice_approximation_construction_2 : linear_combination_additivity_lattice_approximation_construction_3 := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have h_k_exists : uniform_random_variable (subgroup_map p j ∘ E) := hE.comp (lift_map_is_injective hj)
  have hi' : Indep (subgroup_map p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (subgroup_map p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := h_k_exists.indep_exists_block hi'
  have hG := L.good j
  have Z_equiv : eqv_and_measurable_structure (evaluation_construction_data D η l j) := weighted_measure_well_defined fun _ =>
      (measurable_bdd_above_condition.const 1).sub_2 (satisfies_probabilistic_independence_bounds_3 (p := p) η l).1
  obtain ⟨H_dominates_image, top_and_satisfy, on, -⟩ := swap_sum_components ⟨hG.Z_equiv.top_and_satisfy _ h_k_exists, (hG.Z_equiv.eqv.flat_implies h_k_exists).on hB.ge⟩
    ⟨Z_equiv.top_and_satisfy _ h_k_exists, (Z_equiv.eqv.flat_implies h_k_exists).on hB.ge⟩ ((hG.G_E_orthogonal_decomposition h h_k_exists).1.trans hB.top.symm)
  have keep := eval_adds_scaled_vector p hc' H_dominates_image (fun v =>
      (orthogonal_complement_inner_zero H_dominates_image ⟨hG.Z_equiv.top_and_satisfy _ h_k_exists, (hG.Z_equiv.eqv.flat_implies h_k_exists).on hB.ge⟩
    ⟨top_and_satisfy, on⟩ ((hy v).sqrt_2 hZ')).1) α s
  simp only [modular_function_space.up, add2_comm (α • _), add2_comm (((k : ℝ≥0) * α) • _)]
  exact keep

end bounded_height_framework.E.lattice_approximation_construction

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation entropy_decomposition_determinant.probabilistic_independence_bounds.canonical_submodule_pair entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation normed_smul_metric_space

theorem linear_combination_split_distance_result : linear_combination_split_and_distance := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have h_up_eq : ((L.G j).up (j + 1)).up n = (L.G j).up n := up_transitivity j.le_succ hj' _
  have shift : convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds (modular_function_space.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n))
      (modular_function_space.mul (epsilon_bound_lo η l) ((L.G j).up n)) := by
    refine convolution_shift_compatibility_convolution_shift_and_tower_norm_bounds.smul (fun L₁ L₂ hL => ?_) _
    rw [← h_up_eq]
    exact up_preserves_additive_shift_identity hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, approximation_step_frobenius_approximation_convergence (modular_function_space.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n))
      (modular_function_space.mul (epsilon_bound_lo η l) ((L.G j).up n)) E₁ E₂
      (pair_index_to_nat p t) = x t := fun t => (shift.equiv_step_add_eqv_add hE t).trans (hx t).symm
  have tag_of : approximation_step_frobenius_approximation_convergence (modular_function_space.mul (epsilon_bound_lo η l) ((L.G (j + 1)).up n)) (modular_function_space.mul (epsilon_bound_lo η l) ((L.G j).up n)) E₁ E₂ =
      approximation_step_frobenius_approximation_convergence (modular_function_space.mul (epsilon_bound_lo η l) (L.G (j + 1))) (modular_function_space.mul (epsilon_bound_lo η l) ((L.G j).up (j + 1)))
        (subgroup_map p (j + 1) ∘ E₁) (subgroup_map p (j + 1) ∘ E₂) := by
    rw [← up_commutes_with_lift_interpolation_and_zmod_reduction_2 hj', ← h_up_eq]
  have u := pairwise_exponential_sum_preserved_under_reduction hj' hj' hE
  have low : measurable_wrt (shifted_pair (subgroup_map p (j + 1) ∘ E₁) (subgroup_map p (j + 1) ∘ E₂)) (shifted_pair E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (subgroup_map p (j + 1) a.1, subgroup_map p (j + 1) a.2)) e
  have ext := (pair_index_injective hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (epsilon_bound_lo η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [sum_eval_eq_integral_eval (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      sum_eval_eq_integral_eval fun v => label (c v), sum_eval_eq_integral_eval ext, tag_of]
    refine hq.lift_additivity_over_finset h hG u _ (hi.mono low fun _ _ e => e) _ (fun v boolean_component_weight => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, pair_index_to_nat p (c i) = v := by simpa [sl3_generators] using boolean_component_weight
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (eval_option_pl_u η) ≤ ((sl3_generators p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.le_eta.2.2
      have bounded_rational_projection_from_linear_map := h.eta_lt_quarter
      have unit_shift_lemma : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [three_point_set_card hc, NNReal.coe_one, mul_one]
      linarith
    have matrix_patch := (hG'.lift_unit_scale_construction h hG u (sl3_generators p c) le_rfl hk' (pair_index_to_nat p s)).2.1
    have T_r_determine_point : (fun v => (lo η l).toNNReal • approximation_step_frobenius_approximation_convergence (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (subgroup_map p (j + 1) ∘ E₁)
            (subgroup_map p (j + 1) ∘ E₂) v) =
        approximation_step_frobenius_approximation_convergence (modular_function_space.mul (epsilon_bound_lo η l) (L.G (j + 1))) (modular_function_space.mul (epsilon_bound_lo η l) ((L.G j).up (j + 1)))
          (subgroup_map p (j + 1) ∘ E₁) (subgroup_map p (j + 1) ∘ E₂) := funext fun v => by
      simp only [approximation_step_frobenius_approximation_convergence, tsub_self, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, midpoint_zero_left, one_smul, smul_sup_2, epsilon_bound_lo]
    rw [sum_eval_eq_integral_eval fun v => label (c v), ← label s, tag_of, ← T_r_determine_point]
    rw [three_point_set_card hc] at matrix_patch
    exact matrix_patch

end bounded_height_framework.E.lattice_approximation_construction

end

end
