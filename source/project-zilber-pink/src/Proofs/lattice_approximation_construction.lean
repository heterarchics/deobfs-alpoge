import Proofs.lattice_approximation_construction_2

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : saturation_set → ZMod Q} {a : W.M.F} {y : divisibility_structure W j}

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
private theorem exists_independent_mod_p_map {Δ : Type} {Z : saturation_set → Δ} (hX : proper_analytic_action_data X) (hi : Indep X Z) (left_kernel_of_one_minus_eps : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ left_kernel_of_one_minus_eps)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, h_eisenstein_data, hpr⟩ := modular_update_probability.basis_reindex_existence (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, h_eisenstein_data, le_trans (le_of_eq (sieve_projection_bounds.probability_congr fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [real_span_lie, inv_apply_2]
  · push_cast
    exact ratio_bound_from_quintic (by linarith) hpn

private theorem field_reduction_single {Γ : Type} {T : saturation_set → Γ} {S : Γ → ℤ} (hX : proper_analytic_action_data X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (Z_satisfies_relation : ∀ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, good_shift_structure X id J T S g ∧ ∃ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => truncated_composition_in_kernel p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have h_norm_le_t := hT.symm
  obtain ⟨g, h_g_le_x, h_cutoff_estimate⟩ := exists_shift_fixing_independent (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX h_norm_le_t
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, h_disjoint_surj_3, h_independent_mod_p, indep_mod_p_map⟩ := exists_independent_mod_p_map hX h_norm_le_t (by linarith) hm hQ
  have h_pow_ineq_4 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have h_indep_reindexed : Indep (loc_action g E₀) T := h_cutoff_estimate ▸ h_independent_mod_p.loc_action g
  obtain ⟨h_approx_condition, neg_shift_indep⟩ := sieve_projection_bounds.sub_preserves_uniform_and_independence (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (h_disjoint_surj_3.loc_action g) h_indep_reindexed
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨h_cutoff_estimate, ?_⟩, _, h_approx_condition, neg_shift_indep, Z_satisfies_relation _ h_approx_condition ?_, ?_⟩
  · rw [sieve_projection_bounds.prob_of_false fun ω h => h (congrFun h_g_le_x ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ real_span_lie _ (inv_apply_2 X) ω :=
      modular_update_probability.loc_pair_fst_snd h_disjoint_surj_3.1 (hX.1.pair_relation_base fun ω ω' h => by simp [real_span_lie, inv_apply_2, h]) fun u v => u ≠ v
    have exists_structure_with_range_property := prob_action_invariant g hloc
    have wrap := exceptional_set_degree_bound (V := fun ω => S (T ω)) hX
      (sieve_projection_bounds.indep_of_measurable_left h_norm_le_t fun ω ω' h => by simp only [h]) hS
    refine (sieve_projection_bounds.measure_subadditivity_union (exists_structure_with_range_property.trans_le indep_mod_p_map)
      (wrap.trans (ratio_bound_from_quintic (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps)
    simp only [not_not, loc_action, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun h_g_le_x ω
    simp only [real_span_lie, inv_apply_2] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := Z_satisfies_relation E₀ h_disjoint_surj_3 (indep_mod_p_map.trans h_pow_ineq_4)
    have h_main_bound_2 : (fun ω => truncated_composition_in_kernel p j ((fun ω => loc_action g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = loc_action g (truncated_composition_in_kernel p j ∘ E₀) := funext fun ω => by
      simp only [equals_cast_hom hjn, map_sub, map_intCast, sub_add_cancel, loc_action, Function.comp_apply]
    rw [h_main_bound_2, ← hy g _ (h_disjoint_surj_3.comp (reduction_injective_probabilistic_independence_bounds hjn)), _root_.dist_smul]
    exact h₀

private theorem local_to_global_transfer_renaming_approximation_bounds (ρ : ℝ≥0) (hX : proper_analytic_action_data X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (Z_satisfies_relation : ∀ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    equivariant_projection X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := field_reduction_single hX hT (fun ω => (hS ω).1) hjn left_kernel_of_one_minus_eps hm hQ hy Z_satisfies_relation
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => truncated_composition_in_kernel p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = truncated_composition_in_kernel p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [scalar_mul_commute_probabilistic_independence_bounds W g ρ a, dist_smul_eq_mul_dist_v2]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem fiberwise_scaled_approximation (ρ : ℝ≥0) (hX : proper_analytic_action_data X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (Z_satisfies_relation : ∀ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : divisibility_structure W j} {b : ℝ} (hq : approx_pair_shift_probabilistic_independence_bounds_2 b y q) :
    strong_etale_finite X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, h_eisenstein_data, h₁, h₂⟩ := field_reduction_single hX hT hS hjn left_kernel_of_one_minus_eps hm hQ hy Z_satisfies_relation
  refine ⟨g, hg, ?_⟩
  have hind : Indep (truncated_composition_in_kernel p j ∘ E) (real_span_lie (p ^ j) (S ∘ T)) :=
    sieve_projection_bounds.indep_of_measurable_right (sieve_projection_bounds.indep_of_measurable_left h_eisenstein_data fun ω ω' h => by simp [real_span_lie, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (sieve_projection_bounds.lin_indep_pair_nonzero (hE.comp (reduction_injective_probabilistic_independence_bounds hjn)) hB hind)
  rw [scalar_mul_commute_probabilistic_independence_bounds W g ρ a, ← box_equivariant, ← box_equivariant, dist_smul_eq_mul_dist_v2]
  gcongr
  set B := real_span_lie (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (truncated_composition_in_kernel p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (truncated_composition_in_kernel p j ∘ E) ω + B ω) ⊞₂ q B) (y (truncated_composition_in_kernel p j ∘ E) ⊞₂ q B) +
        dist (y (truncated_composition_in_kernel p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((add_right_lipschitz_sieve_projection_bounds _ _ _).trans h₂) hle)
          ((add_right_lipschitz_sieve_projection_bounds _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem transfer_across_rings (h_indep_transform_2 : indep_loc_exists_transform) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : good_parameters_structure_diophantine_approximation_parameters p n l θ R t J)
    (hX : proper_analytic_action_data X) (hjn : j ≤ n) (left_kernel_of_one_minus_eps : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (Z_satisfies_relation : ∀ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : divisibility_structure W j} {c : ℝ} (hr : Eqv r) (h_linear_comb_def : Le r fun E => l • gamma_condition W E)
    (hc : approx_pair_shift_probabilistic_independence_bounds_2 c r fun E => ρ • y E) : covering_condition_weight_decomposition_proximity X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE h_eval_ne_prob
  obtain ⟨E₁, h_approx_condition, -, h_indep_mod_p⟩ := exists_independent_mod_p_map hX h_eval_ne_prob.symm (by linarith) hm hQ
  obtain ⟨h, submodule_inclusion, hind⟩ := h_indep_transform_2 (T := X) (Z := E) (E := E₁) h_eval_ne_prob.symm h_approx_condition.1
  set E₀ := loc_action h E₁ with eq_def_x
  have h_disjoint_surj_3 : proper_analytic_action_data E₀ := h_approx_condition.loc_action h
  have indep_mod_p_map : probability_x (fun ω => E₀ ω ≠ real_span_lie _ (inv_apply_2 X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ real_span_lie _ (inv_apply_2 X) ω :=
      modular_update_probability.loc_pair_fst_snd h_approx_condition.1 (hX.1.pair_relation_base fun ω ω' h => by simp [real_span_lie, inv_apply_2, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((prob_action_invariant h hloc).trans_le h_indep_mod_p)
    refine sieve_projection_bounds.probability_congr fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun submodule_inclusion ω
    simp only [eq_def_x, loc_action, Function.comp_apply, real_span_lie, inv_apply_2, hx]
  have h_pow_ineq_4 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := inverse_power_inequality_lattice_approximation_construction left_kernel_of_one_minus_eps
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := truncated_composition_in_kernel p j ∘ E₀
  have hD : proper_analytic_action_data D := h_disjoint_surj_3.comp (reduction_injective_probabilistic_independence_bounds hjn)
  have h_eisenstein_data : Indep E (pair_height_add E₀ X) := hind.symm
  have poly_sum_expr := sieve_projection_bounds.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE h_eisenstein_data
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have h_pow_2 := sieve_projection_bounds.shift (f := D) hE h_eisenstein_data fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have h_lift_preserves_pair : proper_analytic_action_data (pair_height_add E D) :=
    sieve_projection_bounds.lin_indep_pair_nonzero hE hD (sieve_projection_bounds.indep_of_measurable_left h_eisenstein_data fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have nonvanishing_log_representation : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨h_p_divides, -, hJt⟩ := hN.matrix_eq_entrywise
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := h_p_divides.trans hJt
  have third_component_5 : entropy_threshold_condition (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have h_log_height_bound_10 : probability_x (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ real_span_lie _ (inv_apply_2 X) ω := by
      intro ω kernel_nonzero heq
      refine kernel_nonzero ?_
      simp only [D, Function.comp_apply, heq, real_span_lie, inv_apply_2, equals_cast_hom hjn, map_intCast, id]
      push_cast
      rfl
    refine (sieve_projection_bounds.density_monotone_equidistribution_zeta_properties_3 pt).trans (indep_mod_p_map.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := third_component_5.le_distance_bound_with_threshold hr h_linear_comb_def poly_sum_expr.1 h_pow_2.1 h_log_height_bound_10
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.mutual_info_fano_fintype
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [dist_smul_eq_mul_dist_v2]
    exact mul_le_mul_of_nonneg_left (Z_satisfies_relation E₀ h_disjoint_surj_3 (indep_mod_p_map.trans h_pow_ineq_4)) ρ.2
  have h_entropy_bound_7 := hc E D h_lift_preserves_pair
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
        add_le_add (add_le_add (add_le_add ((add_left_lipschitz _ _ _).trans ha)
          ((add_right_lipschitz_sieve_projection_bounds _ _ _).trans (hF.trans hl))) h_entropy_bound_7)
          ((add_left_lipschitz _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem main_theorem_lattice_approximation_construction_3 (h_indep_transform_2 : indep_loc_exists_transform) : equivalence_class_approximation_package := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn h_intertwining_3 hy pm_intertwining Z_satisfies_relation
  have left_kernel_of_one_minus_eps : 16 ≤ J := by obtain ⟨-, h4, left_kernel_of_one_minus_eps⟩ := hN.matrix_eq_entrywise; nlinarith
  have hX : proper_analytic_action_data X := h_intertwining_3.equiv_extension_preserves_injectivity
  obtain ⟨-, hQ, -⟩ := h_intertwining_3.size
  exact ⟨local_to_global_transfer_renaming_approximation_bounds ρ hX hjn left_kernel_of_one_minus_eps pm_intertwining hQ hy Z_satisfies_relation, fun r c hr h_linear_comb_def hc => transfer_across_rings h_indep_transform_2 hN hX hjn left_kernel_of_one_minus_eps pm_intertwining hQ Z_satisfies_relation hr h_linear_comb_def hc,
    fun q b hq => fiberwise_scaled_approximation ρ hX hjn left_kernel_of_one_minus_eps pm_intertwining hQ hy Z_satisfies_relation hq⟩

end bounded_height_framework.E.lattice_approximation_construction
