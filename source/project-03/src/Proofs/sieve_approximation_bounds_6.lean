module

public import Proofs.probabilistic_independence_bounds_7
import Proofs.interval_endpoint_defs
import Proofs.orthogonal_pair_projection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

theorem prob_union_bound_modular_update_probability_2 {A B B' : product_finite_type → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : probability_x A ≤ probability_x B + probability_x B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem action_inv_cancel {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_rename g⁻¹ (loc_rename g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem combined_seq_pair_property {m : ℕ} [NeZero m] {E₁ E₂ : product_finite_type → ZMod m} (h : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂)) (c : ℤ) : uniform_random_variable (span_scaled_element E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  exact (Indep.eval_succ_poly h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem group_action_property_transfer {s : Sc} {m : ℕ} [NeZero m] {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} {g : equiv_relabeling_as_monodromy_matrix} (h : zmod_equidistribution_main s E (loc_rename g V))
    (hV : Loc V) : zmod_equidistribution_main s (loc_rename g⁻¹ E) V := by
  simpa only [action_inv_cancel] using h.loc_rename (hV.loc_rename g) g⁻¹

theorem approximate_decomposition {s : Sc} (left_kernel_of_one_minus_eps : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : product_finite_type → ZMod m} {X Y : product_finite_type → ℤ} {g : equiv_relabeling_as_monodromy_matrix} {v : ℤ}
    (hE : uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂)) (h : probability_x (fun ω => E₁ ω ≠ int_to_zmod_reduction _ X ω ∨ E₂ ω ≠ int_to_zmod_reduction _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : probability_x (fun ω => loc_rename g (computable_pair_computable_function_closure_5_2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    zmod_equidistribution_main s (span_scaled_element E₁ E₂ v) (loc_rename g X) ∧ zmod_equidistribution_main s E₂ (loc_rename g Y) := by
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ j_squared_eq_neg_one.ne', one_mul]
  have key : ∀ B : product_finite_type → Prop, (∀ ω, E₁ ω = int_to_zmod_reduction m X ω → E₂ ω = int_to_zmod_reduction m Y ω → loc_rename g X ω = X ω + v * Y ω →
      loc_rename g Y ω = Y ω → ¬ B ω) → probability_x B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (prob_union_bound_modular_update_probability_2 fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra kernel_nonzero
    simp only [not_or, not_not, Prod.ext_iff] at kernel_nonzero
    exact hB ω kernel_nonzero.1.1 kernel_nonzero.1.2 kernel_nonzero.2.1 kernel_nonzero.2.2 hω
  refine ⟨⟨combined_seq_pair_property hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [span_scaled_element, int_to_zmod_reduction, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [int_to_zmod_reduction, h₂, h₄, not_not]

theorem inverse_power_nonneg {C₀ : ℕ} {J ε : ℝ} {Q : divisibility_constraints_full C₀ J → Prop} (h : almost_every_def ε Q) (hn : 0 < prime_count_in_interval C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem norm_subadditive_sieve_projection_bounds {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  simpa only [infop_zero_right, norm_from_origin] using shift_isometry x y 0 0

theorem norm_lipschitz_sieve_approximation_bounds_2_2 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : |norm_from_origin x - norm_from_origin y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_self_eq_abs {L : Type*} [valued_complete_lattice L] (hm : top_val L = 1) (y : step_function_structure_entropy_decomposition_determinant L) : dist y.shift_by_neg_mean y = |y.step_mean| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), step_function_structure_entropy_decomposition_determinant.dist_sq_projection_decomposition hm, step_function_structure_entropy_decomposition_determinant.projection_idempotent_orthogonal_pair_lattice_steps hm, step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps hm]
  simp

structure parameter_conditions (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  h_eta_bound_5 : η / 2 ≤ eval_option_pl_u η
  le_eta : eval_option_pl_u η ≤ η
  exp_bound_from_log_inequality : Real.exp (eval_option_pl_u η) ≤ 1 + η
  lower_endpoint_bound : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : hi_embedding η l - lo η l ≤ (1 + η) * lo η l * eval_option_pl_u η

theorem shift_join {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : parameter_conditions η l := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := sieve_parameter_conditions.le_eta (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ eval_option_pl_u η := by linarith
  have hhi : hi_embedding η l = lo η l * Real.exp (eval_option_pl_u η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [eval_option_pl_u, Real.exp_log (by positivity), hi_embedding, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have exp_nilpotent_intertiner : Real.exp (eval_option_pl_u η) - 1 ≤ Real.exp (eval_option_pl_u η) * eval_option_pl_u η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-eval_option_pl_u η)) (Real.exp_pos (eval_option_pl_u η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc hi_embedding η l - lo η l = lo η l * (Real.exp (eval_option_pl_u η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * eval_option_pl_u η) := by
        gcongr
        · linarith
        · exact exp_nilpotent_intertiner.trans (by gcongr)
    _ = _ := by ring

theorem eventually_lambda_bound : ∀ᶠ s : Sc in good_filter, parameter_conditions s.inv_sq s.lam := by
  filter_upwards [eventually_c_le_t 3, eventually_c_le_lam 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine shift_join (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem sqrt_bounds_eventually : ∀ᶠ s : Sc in good_filter, s.t⁻¹ / 2 ≤ √(eval_option_pl_u s.inv_sq) ∧ √(eval_option_pl_u s.inv_sq) ≤ s.t⁻¹ := by
  filter_upwards [eventually_lambda_bound, eventually_c_le_t 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.inv_sq = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.le_eta⟩⟩
  have := h.h_eta_bound_5
  rw [e] at this ⊢
  nlinarith

theorem scaled_lo_bounded_by_lam : ∀ᶠ s : Sc in good_filter, 0 ≤ (1 + 3 / √s.t) * lo s.inv_sq s.lam * eval_option_pl_u s.inv_sq ∧
    (1 + 3 / √s.t) * lo s.inv_sq s.lam * eval_option_pl_u s.inv_sq ≤ s.lam := by
  filter_upwards [eventually_lambda_bound, eventually_c_le_t 1, eventually_c_le_lam 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.inv_sq s.lam := by linarith [h.lower_endpoint_bound]
  have h₄ : 0 ≤ eval_option_pl_u s.inv_sq := by linarith [h.h_eta_bound_5, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.inv_sq s.lam * eval_option_pl_u s.inv_sq ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.le_eta, h.small]
    _ = s.lam := by ring

section galois_module_structure_galois_lattice_decomposition
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {lam η α : ℝ} (T : bounded_computable_fn W n lam η)

theorem T_at_one_equals_G (j : ℕ) : T.galois_module_structure_galois_lattice_decomposition j 1 = T.G (j + 1) := by
  funext E
  simp [bounded_computable_fn.galois_module_structure_galois_lattice_decomposition, metric_convex_combination]

theorem T_satisfies (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : eqv_and_measurable_structure (T.galois_module_structure_galois_lattice_decomposition j α) := T.lift_interpolation_properties j hj α hα
theorem T_le_W (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.galois_module_structure_galois_lattice_decomposition j α) (kernel_quotient_path_construction W) := T.tower_eval_le_scaled j hj α hα

theorem T_E_norm_bound (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ eval_option_pl_u η) {E} (hE : uniform_random_variable E) :
    norm_from_origin (T.galois_module_structure_galois_lattice_decomposition j α E) ≤ √(n * eval_option_pl_u η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.convex_comb_T_G_bounds j hj α hα E hE).2.1.trans (by gcongr))

theorem G_j_E_norm_bound (hj : j ≤ n) (hw : 0 ≤ eval_option_pl_u η) {E} (hE : uniform_random_variable E) : norm_from_origin (T.G j E) ≤ √(n * eval_option_pl_u η) :=
  Real.le_sqrt_of_sq_le ((T.norm_moment_bound j hj E hE).1.trans_le (by gcongr))

theorem dist_T_G_equals_one_minus_alpha (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : uniform_random_variable E) :
    dist (T.galois_module_structure_galois_lattice_decomposition j α E) (T.G (j + 1) E) = (1 - α) * √(eval_option_pl_u η) := by
  have h := congrArg (√·) (T.convex_comb_T_G_bounds j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [bounded_computable_fn.galois_module_structure_galois_lattice_decomposition, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end galois_module_structure_galois_lattice_decomposition

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
