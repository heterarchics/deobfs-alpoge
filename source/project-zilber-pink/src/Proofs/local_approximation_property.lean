module
public import Proofs.equidistribution_box_approximation
import Proofs.renaming_group_projection
import Proofs.lift_approximation
import Proofs.outer_measure_properties
import Proofs.submodule_lattice_preserve
import Proofs.step_function_lattice_metric
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_lift
public import Proofs.eigenvalue_sieve_lift
public import Proofs.probabilistic_independence_map

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation (A : matroid_structure_entropy_decomposition_determinant_3) (n C₀ : ℕ) (s : Sc) := ∀ p : product_dimension_structure C₀ s.J, dense_embedding_data (p := p.1) (A.res p.1) n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)
def _root_.bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules {s : Sc} (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : product_dimension_structure C₀ s.J, (saturation_set → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : saturation_set → ℤ) : Prop :=
  weight_exception_sum_bound ς fun p => ∀ E, zmod_equidistribution_main s E V → dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {analytic_continuation_data : alg_closure_zmod_p_probabilistic_independence_bounds p} {lam η : ℝ} (S : dense_embedding_data analytic_continuation_data n lam η)
end Inc
namespace reduction_compatibility_descent_data_morphisms_pole_submodules
variable {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : product_dimension_structure C₀ s.J, (saturation_set → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : saturation_set → ℤ}
theorem _root_.bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules.mono (h : bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V) {h_scaled e' : ℝ} (h_mono_3 : ς ≤ h_scaled) (he : e ≤ e') : bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 h_scaled e' y x V :=
  weight_exception_sum_bound.mono h h_mono_3 fun _ H E hE => (H E hE).trans he
theorem _root_.bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules.g (h : bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e (g • y) x (loc_action g V) := weight_exception_sum_bound.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : saturation_set → Γ), loc_action g⁻¹ (loc_action g Z) = Z ∧ loc_action g (loc_action g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.loc_action (hV.loc_action g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, dense_embedding_data.group_smul_x, projection_commutes_with_smul_probabilistic_independence_bounds_3, _root_.dist_smul]
  exact H _ hat
end reduction_compatibility_descent_data_morphisms_pole_submodules
private theorem _root_.bounded_height_framework.schanuel_constants_2.log_card_zmod_bound_probabilistic_independence_bounds_5 (n C₀ : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ p : product_dimension_structure C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_log_J_le_scale,
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq (n * (C₀ + 1)) 1 (bounded_height_framework.schanuel_constants_2.n_times_C0_plus_one_le_threshold_T n C₀) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s h_log_norm_eq_2 hl ⟨ht, _, left_kernel_of_one_minus_eps⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity))
    _ = n * (C₀ + 1) * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans left_kernel_of_one_minus_eps
set_option linter.unusedVariables false in
theorem _root_.bounded_height_framework.schanuel_constants_2.perturbation_of_relation (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] (h_shift_bound_3 : 4 * c + 5 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : saturation_set → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (gamma_condition (𝒮 p).W)) → parameter_size_constraints_complexity_degree_bounds s n C₀ V' →
    probability_x (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V → bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς (e + s.sc_inv_lam_pow_c c) y x V' := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_entropy_bound (c + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.log_card_zmod_bound_probabilistic_independence_bounds_5 n C₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 4 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 4 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s mutual_info_fano_fintype card left_kernel_of_one_minus_eps hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx nilpotent_vector_in_span submodule_setup h
  clear h_shift_bound_3
  refine weight_exception_sum_bound.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, equiv_extension_preserves_injectivity, Z_satisfies_relation⟩ := nilpotent_vector_in_span.2 p
  have ring_int_embedding : 0 ≤ s.J⁻¹ := by positivity
  have commutator_prop_imp : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : zmod_equidistribution_main s E₀ V := by
    refine ⟨equiv_extension_preserves_injectivity, (sieve_projection_bounds.measure_subadditivity_union Z_satisfies_relation submodule_setup fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, real_span_lie, real_span_lie, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 4)]
  have reduced_matrix_construction : probability_x (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (sieve_projection_bounds.measure_subadditivity_union Z_satisfies_relation hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 4), mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 3),
        pow_nonneg ring_int_embedding 3]
  have unit_factor_two : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ ring_int_embedding commutator_prop_imp 3).trans (by norm_num)
  have le : approx_pair_shift_probabilistic_independence_bounds_2 0 (x p) fun E => (1 : ℝ≥0) • gamma_condition (𝒮 p).W E := by simpa only [one_smul] using iff_not_succ.1 (hx p).2
  have move := equidistribution_distance_bound_probabilistic_independence_bounds (hx p).1 le equiv_extension_preserves_injectivity hE.1 reduced_matrix_construction unit_factor_two
  have score_function := (mutual_info_fano_fintype _ _ (pow_nonneg ring_int_embedding 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [dense_embedding_data.embedding_is_isometry]
  refine move.trans (le_trans ?_ score_function)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.rational_approximation_step_probabilistic_independence_bounds_5 (c : ℕ)
    (h_shift_bound_3 : 4 * c + 5 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : saturation_set → ℤ),
    (∀ p E, proper_analytic_action_data E → subgaussian_moment_bound (x p E) ∧ p_adic_norm_formula (x p E) ≤ 1 ∧ (x p E).step_mean = 0) → parameter_size_constraints_complexity_degree_bounds s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 1) B ∧ bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς (e + s.sc_inv_lam_pow_c c) y' x V := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_dist_bound (c + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_lift_to_zmod,
    bounded_height_framework.schanuel_constants_2.eventually_positive h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t 100 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s clip hat hn ht ⟨_, drop_prefix_x, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx nilpotent_vector_in_span h_mono_3 he hy h
  clear h_shift_bound_3
  set a := (bounded_height_framework.schanuel_constants_2.trace_norm_weight s).toNNReal
  have ha : (a : ℝ) = (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by
    have : 10 ≤ √(bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) by linarith)]
  have Z_satisfies_relation : ∀ p E, proper_analytic_action_data E → dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (x p E)) ≤ e →
      dist (A.field_map p.1 (y.is_rat_trunc a)).is_rat_of ((𝒮 p).core_morphism_map (x p E)) ≤ e + s.sc_inv_lam_pow_c (c + 1) ∧
        |(y.is_rat_trunc a).step_mean| ≤ e + s.sc_inv_lam_pow_c (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (drop_prefix_x.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (A.field_map p.1 y) ((𝒮 p).core_morphism_map (x p E))
    rw [← dense_embedding_data.embedding_is_isometry, dense_embedding_data.commutes_with_probabilistic_independence_bounds, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← matroid_structure_entropy_decomposition_determinant_3.proj_dilation] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := proj_dist_le_dist (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.field_map p.1 (y.is_rat_trunc a))
      (((𝒮 p).preserves_and_probabilistic_independence_bounds _).1.trans mean)
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_3] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := weight_exception_sum_bound.dense_nonempty h h_mono_3 hn
  obtain ⟨E, hE⟩ := hat nilpotent_vector_in_span p
  have mean := (Z_satisfies_relation p E hE.1 (hp E hE)).2
  have unit_factor_two : s.sc_inv_lam_pow_c (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c, pow_zero] at small
    rw [Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c] at this
    rw [Sc.sc_inv_lam_pow_c]
    linarith
  refine ⟨_, (hy.is_rat_trunc hA a).mono (by linarith) le_rfl, weight_exception_sum_bound.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.lift_proj_commutes]
  exact (Z_satisfies_relation p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.bounded_height_framework.schanuel_constants_2.existence_of_good_approximant_probabilistic_independence_bounds (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_shift_bound_3 : 30 * c + 49 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) {Γ : Type} (Z : saturation_set → Γ) (v : A.M.F)
    (R B : ℝ) (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (preserves_truncation Z v) ≤ s.sc_inv_lam_pow_c c ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p =>
      dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation Z (algebraic_dependence_scaling_algebraic_dependence_bounds p))) ≤ dist (A.field_map p.1 v) ((𝒮 p).core_morphism_map (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c) := by
  obtain ⟨C', normalized_approx, hC'⟩ := bounded_height_framework.schanuel_constants_2.exists_rat_approximation_lift_construction_approximation_2 hA h₀ (c + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 3 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B algebraic_dependence_scaling_algebraic_dependence_bounds one_point_weighted_sum_probabilistic_independence_bounds boolean_component_weight hR hB
  clear h_shift_bound_3 normalized_approx
  rw [pow_zero, mul_one, add_zero] at small
  have h_intro_56 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds v h_intro_56).and
    (eventually_all.2 fun p => Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds (algebraic_dependence_scaling_algebraic_dependence_bounds p) h_intro_56)).exists
  have := Lift.lift_finite_index_set Z I
  obtain ⟨w, hw, Z_satisfies_relation, mean_bound⟩ := mean (Lift.renaming_subgroup_2 Z I) v R B boolean_component_weight (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add Z_satisfies_relation hI).trans (by linarith)),
    mean_bound.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.projection_is_nonexpansive_lift_construction_approximation_2 (Lift.renaming_subgroup_2 Z I) (A.field_map p.1 v) ((𝒮 p).core_morphism_map (algebraic_dependence_scaling_algebraic_dependence_bounds p))
  have h₃ := hIP p
  rw [← dense_embedding_data.embedding_is_isometry, dense_embedding_data.commutes_with_group_projection] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.bounded_height_framework.schanuel_constants_2.distance_bound_for_approximants_probabilistic_independence_bounds (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_shift_bound_3 : 30 * c + 79 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (v : A.M.F) (R B : ℝ) (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p =>
      p_adic_norm_formula (proj_onto_set (algebraic_dependence_scaling_algebraic_dependence_bounds p)) ≤ dist (A.field_map p.1 v) ((𝒮 p).core_morphism_map (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c := by
  obtain ⟨C', normalized_approx, hC'⟩ := bounded_height_framework.schanuel_constants_2.existence_of_good_approximant_probabilistic_independence_bounds (n := n) hA h₀ (c + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  filter_upwards [hC',
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B algebraic_dependence_scaling_algebraic_dependence_bounds boolean_component_weight hR hB
  clear h_shift_bound_3 normalized_approx
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, Z_satisfies_relation, mean_bound⟩ := proj 𝒮 (fun _ => ()) v R B algebraic_dependence_scaling_algebraic_dependence_bounds ⟨∅, fun _ _ _ => rfl⟩ boolean_component_weight
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [barycenter_constant_eq_projection, (zero_iff_projection_zero v).1 (zero_norm_implies_special_property boolean_component_weight.mean)] at Z_satisfies_relation
  refine mean_bound.mono (anti c.le_succ) fun p h => ?_
  rw [barycenter_constant_eq_projection] at h
  have := dist_triangle_left ((𝒮 p).core_morphism_map (proj_onto_set (algebraic_dependence_scaling_algebraic_dependence_bounds p))) 0 (A.field_map p.1 w)
  rw [← p_adic_norm_formula, ← p_adic_norm_formula, ((𝒮 p).preserves_and_probabilistic_independence_bounds _).2, (map_preserves_lattice_configuration_box_element_3 p.1 w).2, p_adic_norm_formula.eq_1 w] at this
  linarith
theorem _root_.bounded_height_framework.schanuel_constants_2.box_approximation_existence_probabilistic_independence_bounds_5 (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_shift_bound_3 : 36 * c + 183 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (cross_block_apply : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, stabilizer_of_coloring (pair_height_add B.X B.Y) (cross_block_apply p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (preserves_truncation B.X w) ≤ s.sc_inv_lam_pow_c c ∧
      p_adic_norm_formula w ≤ 3 * p_adic_norm_formula z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p =>
        let e := 3 * dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) + 20
        let u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B (cross_block_apply p)
        dist (B.g 6 • A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation B.Box_g6_eval u)) ≤ e ∧ p_adic_norm_formula (proj_onto_set u) ≤ e ∧ p_adic_norm_formula (proj_onto_set (preserves_truncation B.Box_g6_eval u)) ≤ e) := by
  obtain ⟨C₁, normalized_approx, pre⟩ := bounded_height_framework.schanuel_constants_2.lift_main_approximation_lift_construction_approximation_2_2 hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, h_m, proj⟩ := bounded_height_framework.schanuel_constants_2.existence_of_good_approximant_probabilistic_independence_bounds (n := n) hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    bounded_height_framework.schanuel_constants_2.distance_bound_for_approximants_probabilistic_independence_bounds (n := n) hA h₀ (c + 3) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_primes_geq_seven h₀,
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 3 m (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 5 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.g_and_w_positive_antitone]
    with s pre proj distance_bound_for_approximants_probabilistic_independence_bounds valuation_bound_abs_norm_power hl drop_prefix_x ht hm left_kernel_of_one_minus_eps small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D cross_block_apply hq hq' matrix_eq_entrywise hz hR hD fix
  clear h_shift_bound_3 normalized_approx h_m
  have h1 : 1 ≤ s.lam := by linarith
  have nat_poly_bound_growth_bound_predicates : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have sc_inv_lam_pow_le_one : s.sc_inv_lam_pow_c (c + 3) ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le (c + 3))
  have h_inv_lam_pow_ineq : 5 * s.sc_inv_lam_pow_c (c + 3) ≤ s.sc_inv_lam_pow_c c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨nat_poly_bound_growth_bound_predicates (by omega), nat_poly_bound_growth_bound_predicates (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), nat_poly_bound_growth_bound_predicates (show c + 1 ≤ c + 2 by omega), nat_poly_bound_growth_bound_predicates (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left drop_prefix_x (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.H_of_I_equals_log_q_plus_log_q_prime B hq hq'] at matrix_eq_entrywise ⊢
  obtain ⟨v, h_pre_condition, pre_image_bound, h_pre_image⟩ := pre (fun i => B.g (degree_triple i) • z) R D B.I (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (nat_poly_bound_growth_bound_predicates (by omega))) hD matrix_eq_entrywise (bounded_height_framework.schanuel_constants_2.epsilon_bound_le_two_lam (by linarith))
  obtain ⟨u, h_projection_bound, projection_bound, proj_result⟩ := proj 𝒮 (coordinate_projection_probabilistic_independence_bounds B.I) v _ _ (fun p => one_point_weighted_sum_probabilistic_independence_bounds p.1 (fun i => (degree_triple i : ℤ))
    (fun i => B.g (degree_triple i) • cross_block_apply p) 6 ⊞₂ epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • indexed_module_construction (𝒮 p).W B.I) (indep_finset_family _).1 h_pre_condition (by linarith)
    (by linarith)
  have h_loc_reindexed : Loc B.Box_g6_eval := Loc.loc_action ⟨_, depends_on_singleton_modular_update_probability_3 q B.box_dim⟩ _
  obtain ⟨w, term_cakrhr, h_box_bound, h_fourth_component_12⟩ := proj 𝒮 B.Box_g6_eval u _ _ (fun p => box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B (cross_block_apply p)) h_loc_reindexed h_projection_bound
    (by linarith) (by linarith)
  have h_frobenius_2 := distance_bound_for_approximants_probabilistic_independence_bounds 𝒮 u _ _ (fun p => box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B (cross_block_apply p)) h_projection_bound (by linarith) (by linarith)
  have frobenius_composition_result := distance_bound_for_approximants_probabilistic_independence_bounds 𝒮 w _ _ (fun p => preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam) B (cross_block_apply p))) term_cakrhr (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (term_cakrhr.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((h_pre_image.tower_le_prod proj_result).tower_le_prod h_fourth_component_12).tower_le_prod h_frobenius_2).tower_le_prod frobenius_composition_result).mono (by linarith) ?_⟩
  ·
    have cc := (fixed_set_of_cocycle_nonempty_closed (X := A.M.F) B.Box_g6_eval).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed B.Box_g6_eval).2
    rw [← _root_.dist_smul (B.g 6), barycenter_equivariance_probabilistic_independence_bounds_3, smul_inv_smul]
    exact ((katet_metric_space.proj_minimizes_distance_convex_geometry_busemann cc w (katet_metric_space.proj_mem cc u)).trans h_box_bound).trans (by linarith [pos (c + 3)])
  · have combined_gauge_map : ∀ (g : equiv_relabeling_as_monodromy_matrix) (y : A.M.F), p_adic_norm_formula (g • y) = p_adic_norm_formula y := fun g y => by
      rw [p_adic_norm_formula, p_adic_norm_formula, ← _root_.dist_smul g y, smul_zero_eq_zero_indexed_family_kernel_3]
    have h₁ := Lift.entropy_inequality_via_independence B.Box_g6_eval u
    have h₂ := Lift.entropy_inequality_via_independence (coordinate_projection_probabilistic_independence_bounds B.I) v
    simp only [combined_gauge_map, Fin.sum_univ_three] at pre_image_bound ⊢
    unfold p_adic_norm_formula at h₁ h₂ pre_image_bound ⊢
    linarith [dist_triangle w (preserves_truncation B.Box_g6_eval u) 0, dist_triangle u (preserves_truncation (coordinate_projection_probabilistic_independence_bounds B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).core_morphism_map (B.g (degree_triple i) • cross_block_apply p)
    rw [← Lift.lift_decomposition_lift_construction_approximation_2 B hq hq' (valuation_bound_abs_norm_power p) _ (fix p), dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul, dense_embedding_data.finset_construction,
      dense_embedding_data.map_commutes_with_construction_probabilistic_independence_bounds _ (coefficients_injective_mod_p (valuation_bound_abs_norm_power p))] at h₂
    have scaled_ker_projection : ∀ g : equiv_relabeling_as_monodromy_matrix, dist (A.field_map p.1 (g • z)) ((𝒮 p).core_morphism_map (g • cross_block_apply p)) = dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) :=
      fun g => by rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, dense_embedding_data.group_smul_x, _root_.dist_smul]
    simp only [scaled_ker_projection, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_3, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
