module
public import Proofs.box_approximation_existence
import Proofs.fixed_point_projection
import Proofs.approximation_lift_bound
import Proofs.outer_measure_properties
import Proofs.lattice_valuation_preservation
import Proofs.modular_lattice_step_metric
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_lift
public import Proofs.eigenvalue_sieve_lift
public import Proofs.probabilistic_independence_bounds_7

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework_2.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure (A : adelic_structure) (n C₀ : ℕ) (s : Sc) := ∀ p : divisibility_constraints_full C₀ s.J, dense_embedding_data (p := p.1) (A.res p.1) n s.lam (bounded_height_framework_2.schanuel_constants_2.inv_sq s)
def _root_.bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules {s : Sc} (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : product_finite_type → ℤ) : Prop :=
  almost_every_def ς fun p => ∀ E, zmod_equidistribution_main s E V → dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p} {lam η : ℝ} (S : dense_embedding_data witness_structure_algebraic_independence_closure n lam η)
end Inc
namespace reduction_compatibility_descent_data_morphisms_pole_submodules
variable {s : Sc} {𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : product_finite_type → ℤ}
theorem _root_.bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules.mono (h : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V) {h_scaled e' : ℝ} (h_mono_3 : ς ≤ h_scaled) (he : e ≤ e') : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 h_scaled e' y x V :=
  almost_every_def.mono h h_mono_3 fun _ H E hE => (H E hE).trans he
theorem _root_.bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules.g (h : bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e (g • y) x (loc_rename g V) := almost_every_def.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : product_finite_type → Γ), loc_rename g⁻¹ (loc_rename g Z) = Z ∧ loc_rename g (loc_rename g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.loc_rename (hV.loc_rename g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, dense_embedding_data.map_preserves_group_action, projection_commutes_with_smul_probabilistic_independence_bounds_2, _root_.dist_smul]
  exact H _ hat
end reduction_compatibility_descent_data_morphisms_pole_submodules
private theorem _root_.bounded_height_framework_2.schanuel_constants_2.log_cardinality_eventually_bounded (n C₀ : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ p : divisibility_constraints_full C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_log_J_le_scale,
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t (n * (C₀ + 1)) 1 (bounded_height_framework_2.schanuel_constants_2.n_times_C0_plus_one_le_threshold_T n C₀) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num))] with s h_log_norm_eq_2 hl ⟨ht, _, left_kernel_of_one_minus_eps⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity))
    _ = n * (C₀ + 1) * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans left_kernel_of_one_minus_eps
set_option linter.unusedVariables false in
theorem _root_.bounded_height_framework_2.schanuel_constants_2.shifted_solution_transfer (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : product_finite_type → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (algebraic_zeros_property (𝒮 p).W)) → parameter_size_constraints_complexity_degree_bounds s n C₀ V' →
    probability_x (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V → bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς (e + s.sc_inv_lam_pow_c c) y x V' := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_entropy_bound (c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.log_cardinality_eventually_bounded n C₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 4 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 4 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone]
    with s entropy_bound_expression card left_kernel_of_one_minus_eps hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx implies_sieve_eventually submodule_setup h
  clear h_shift_bound
  refine almost_every_def.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, bool_generator, of_target⟩ := implies_sieve_eventually.2 p
  have ring_int_embedding : 0 ≤ s.J⁻¹ := by positivity
  have commutator_prop_imp : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : zmod_equidistribution_main s E₀ V := by
    refine ⟨bool_generator, (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 of_target submodule_setup fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, real_span_lie, real_span_lie, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 4)]
  have reduced_matrix_construction : probability_x (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 of_target hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 4), mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 3),
        pow_nonneg ring_int_embedding 3]
  have pair_of_fin2 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ ring_int_embedding commutator_prop_imp 3).trans (by norm_num)
  have le : pairwise_approximate_independence 0 (x p) fun E => (1 : ℝ≥0) • algebraic_zeros_property (𝒮 p).W E := by simpa only [one_smul] using top_le_preimage_iff_mem.1 (hx p).2
  have move := equicontinuous_dist_bound (hx p).1 le bool_generator hE.1 reduced_matrix_construction pair_of_fin2
  have threshold_power := (entropy_bound_expression _ _ (pow_nonneg ring_int_embedding 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [dense_embedding_data.map_preserves_distance_core_morphism_isometry_2]
  refine move.trans (le_trans ?_ threshold_power)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework_2.schanuel_constants_2.rational_point_approximation_refinement (c : ℕ)
    (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : product_finite_type → ℤ),
    (∀ p E, proper_analytic_action_data E → moment_bound_double_factorial (x p E) ∧ hermitian_norm (x p E) ≤ 1 ∧ (x p E).step_mean = 0) → parameter_size_constraints_complexity_degree_bounds s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 1) B ∧ bounded_height_framework_2.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 ς (e + s.sc_inv_lam_pow_c c) y' x V := by
  filter_upwards [bounded_height_framework_2.schanuel_constants_2.eventually_dist_bound (c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_lift_to_zmod,
    bounded_height_framework_2.schanuel_constants_2.eventually_positive h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 100 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 0 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone]
    with s clip hat hn ht ⟨_, drop_prefix_x, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx implies_sieve_eventually h_mono_3 he hy h
  clear h_shift_bound
  set a := (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s).toNNReal
  have ha : (a : ℝ) = (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by
    have : 10 ≤ √(bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) by linarith)]
  have of_target : ∀ p E, proper_analytic_action_data E → dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (x p E)) ≤ e →
      dist (A.fiber_map_x p.1 (y.is_unit_dilation a)).shift_by_neg_mean ((𝒮 p).map_2 (x p E)) ≤ e + s.sc_inv_lam_pow_c (c + 1) ∧
        |(y.is_unit_dilation a).step_mean| ≤ e + s.sc_inv_lam_pow_c (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (drop_prefix_x.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (x p E))
    rw [← dense_embedding_data.map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_preserves_dilation, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← adelic_structure.proj_dilation] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := proj_distance_le_distance (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.fiber_map_x p.1 (y.is_unit_dilation a))
      (((𝒮 p).map_preserves_invariants _).1.trans mean)
    rw [adelic_structure.map_preserves_lattice_configuration_box_element_3] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := almost_every_def.almost_every_nonempty h h_mono_3 hn
  obtain ⟨E, hE⟩ := hat implies_sieve_eventually p
  have mean := (of_target p E hE.1 (hp E hE)).2
  have pair_of_fin2 : s.sc_inv_lam_pow_c (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c, pow_zero] at small
    rw [Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c] at this
    rw [Sc.sc_inv_lam_pow_c]
    linarith
  refine ⟨_, (hy.is_unit_dilation hA a).mono (by linarith) le_rfl, almost_every_def.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.commutes_with_map_lift_construction_approximation_2]
  exact (of_target p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.bounded_height_framework_2.schanuel_constants_2.existence_approximate_solution (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 30 * c + 49 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) {Γ : Type} (Z : product_finite_type → Γ) (v : A.M.F)
    (R B : ℝ) (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (proj_onto_config_range Z v) ≤ s.sc_inv_lam_pow_c c ∧ almost_every_def (s.sc_inv_lam_pow_c c) fun p =>
      dist (A.fiber_map_x p.1 w) ((𝒮 p).map_2 (proj_onto_config_range Z (algebraic_dependence_scaling_algebraic_dependence_bounds p))) ≤ dist (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c) := by
  obtain ⟨C', normalized_approx, hC'⟩ := bounded_height_framework_2.schanuel_constants_2.exists_rat_approximation_lift_construction_approximation_2 hA h₀ (c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 3 0 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B algebraic_dependence_scaling_algebraic_dependence_bounds morphism_evaluation_at_points ratio_le_sum_cross hR hB
  clear h_shift_bound normalized_approx
  rw [pow_zero, mul_one, add_zero] at small
  have h_intro_68 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.proj_fixed_points_approximation morphism_evaluation_at_points v h_intro_68).and
    (eventually_all.2 fun p => Lift.proj_fixed_points_approximation morphism_evaluation_at_points (algebraic_dependence_scaling_algebraic_dependence_bounds p) h_intro_68)).exists
  have := Lift.renaming_subgroup_finite Z I
  obtain ⟨w, hw, of_target, mean_bound⟩ := mean (Lift.renaming_subgroup_2 Z I) v R B ratio_le_sum_cross (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add of_target hI).trans (by linarith)),
    mean_bound.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.proj_fixed_points_lipschitz (Lift.renaming_subgroup_2 Z I) (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (algebraic_dependence_scaling_algebraic_dependence_bounds p))
  have h₃ := hIP p
  rw [← dense_embedding_data.map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_commutes_with_invariant_projection] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.bounded_height_framework_2.schanuel_constants_2.frobenius_composition (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 30 * c + 79 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) (v : A.M.F) (R B : ℝ) (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → almost_every_def (s.sc_inv_lam_pow_c c) fun p =>
      hermitian_norm (proj_onto_special_set (algebraic_dependence_scaling_algebraic_dependence_bounds p)) ≤ dist (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c := by
  obtain ⟨C', normalized_approx, hC'⟩ := bounded_height_framework_2.schanuel_constants_2.existence_approximate_solution (n := n) hA h₀ (c + 1) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  filter_upwards [hC',
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 2 0 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B algebraic_dependence_scaling_algebraic_dependence_bounds ratio_le_sum_cross hR hB
  clear h_shift_bound normalized_approx
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, of_target, mean_bound⟩ := proj 𝒮 (fun _ => ()) v R B algebraic_dependence_scaling_algebraic_dependence_bounds ⟨∅, fun _ _ _ => rfl⟩ ratio_le_sum_cross
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [barycenter_of_constant_weight, (zero_canonical_projection_iff v).1 (mean_zero_implies ratio_le_sum_cross.mean)] at of_target
  refine mean_bound.mono (anti c.le_succ) fun p h => ?_
  rw [barycenter_of_constant_weight] at h
  have := dist_triangle_left ((𝒮 p).map_2 (proj_onto_special_set (algebraic_dependence_scaling_algebraic_dependence_bounds p))) 0 (A.fiber_map_x p.1 w)
  rw [← hermitian_norm, ← hermitian_norm, ((𝒮 p).map_preserves_invariants _).2, (map_preserves_lattice_configuration_box_element_3 p.1 w).2, hermitian_norm.eq_1 w] at this
  linarith
theorem _root_.bounded_height_framework_2.schanuel_constants_2.box_approximation_with_height_control (c : ℕ)
    [bounded_height_framework_2.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 36 * c + 183 ≤ bounded_height_framework_2.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in bounded_height_framework_2.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework_2.schanuel_constants_2.smooth_nonvanishing_theta_structure A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (entropy_binary_bound : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B.X B.Y) (entropy_binary_bound p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (proj_onto_config_range B.X w) ≤ s.sc_inv_lam_pow_c c ∧
      hermitian_norm w ≤ 3 * hermitian_norm z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ almost_every_def (s.sc_inv_lam_pow_c c) fun p =>
        let e := 3 * dist (A.fiber_map_x p.1 z) ((𝒮 p).map_2 (entropy_binary_bound p)) + 20
        let u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B (entropy_binary_bound p)
        dist (B.g 6 • A.fiber_map_x p.1 w) ((𝒮 p).map_2 (proj_onto_config_range B.Box_g6_eval u)) ≤ e ∧ hermitian_norm (proj_onto_special_set u) ≤ e ∧ hermitian_norm (proj_onto_special_set (proj_onto_config_range B.Box_g6_eval u)) ≤ e) := by
  obtain ⟨C₁, normalized_approx, pre⟩ := bounded_height_framework_2.schanuel_constants_2.approximation_existence_with_distance_control hA h₀ (c + 3) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  obtain ⟨C₂, h_m, proj⟩ := bounded_height_framework_2.schanuel_constants_2.existence_approximate_solution (n := n) hA h₀ (c + 3) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    bounded_height_framework_2.schanuel_constants_2.frobenius_composition (n := n) hA h₀ (c + 3) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_large_prime h₀,
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_lam 18 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.lam_dominates_poly_in_t 1 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_t 1 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.J_dominates_poly_in_lam 3 m (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework_2.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega)),
    bounded_height_framework_2.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.c_lam_pow_b_w_succ_le_w 5 0 c (bounded_height_framework_2.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework_2.schanuel_constants_2.seqs_positive_antitone]
    with s pre proj frobenius_composition computable_height_growth_bound_under_hypotheses hl drop_prefix_x ht hm left_kernel_of_one_minus_eps small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D entropy_binary_bound hq hq' zero_adjoined_range hz hR hD fix
  clear h_shift_bound normalized_approx h_m
  have h1 : 1 ≤ s.lam := by linarith
  have power_sum_product_bound : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have sc_inv_lam_pow_le_one : s.sc_inv_lam_pow_c (c + 3) ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le (c + 3))
  have h_inv_lam_pow_ineq : 5 * s.sc_inv_lam_pow_c (c + 3) ≤ s.sc_inv_lam_pow_c c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨power_sum_product_bound (by omega), power_sum_product_bound (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (bounded_height_framework_2.schanuel_constants_2.tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), power_sum_product_bound (show c + 1 ≤ c + 2 by omega), power_sum_product_bound (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left drop_prefix_x (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.lift_log_sum B hq hq'] at zero_adjoined_range ⊢
  obtain ⟨v, h_pre_condition, pre_image_bound, h_pre_image⟩ := pre (fun i => B.g (degree_triple i) • z) R D B.I (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (power_sum_product_bound (by omega))) hD zero_adjoined_range (bounded_height_framework_2.schanuel_constants_2.sc_bound_by_lambda (by linarith))
  obtain ⟨u, h_projection_bound, projection_bound, proj_result⟩ := proj 𝒮 (prime_homogeneity_conjecture B.I) v _ _ (fun p => morphism_evaluation_at_points p.1 (fun i => (degree_triple i : ℤ))
    (fun i => B.g (degree_triple i) • entropy_binary_bound p) 6 ⊞₂ epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam • indexed_module_construction (𝒮 p).W B.I) (image_preserves_automorphic_data _).1 h_pre_condition (by linarith)
    (by linarith)
  have h_loc_reindexed : Loc B.Box_g6_eval := Loc.loc_rename ⟨_, depends_on_singleton_modular_update_probability_2 q B.box_dim⟩ _
  obtain ⟨w, term_lhozir, h_box_bound, h_fourth_component_12⟩ := proj 𝒮 B.Box_g6_eval u _ _ (fun p => box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B (entropy_binary_bound p)) h_loc_reindexed h_projection_bound
    (by linarith) (by linarith)
  have h_frobenius_4 := frobenius_composition 𝒮 u _ _ (fun p => box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B (entropy_binary_bound p)) h_projection_bound (by linarith) (by linarith)
  have frobenius_composition_result := frobenius_composition 𝒮 w _ _ (fun p => proj_onto_config_range B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds (bounded_height_framework_2.schanuel_constants_2.inv_sq s) s.lam) B (entropy_binary_bound p))) term_lhozir (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (term_lhozir.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((h_pre_image.holds_for_and proj_result).holds_for_and h_fourth_component_12).holds_for_and h_frobenius_4).holds_for_and frobenius_composition_result).mono (by linarith) ?_⟩
  ·
    have cc := (config_range_nonempty_closed (X := A.M.F) B.Box_g6_eval).1.cone_is_star_convex (config_range_nonempty_closed B.Box_g6_eval).2
    rw [← _root_.dist_smul (B.g 6), barycenter_equivariance_probabilistic_independence_bounds_2, smul_inv_smul]
    exact ((katet_metric_space.proj_le_any_point_in_set cc w (katet_metric_space.proj_mem cc u)).trans h_box_bound).trans (by linarith [pos (c + 3)])
  · have det_nonzero_adjoin : ∀ (g : equiv_relabeling_as_monodromy_matrix) (y : A.M.F), hermitian_norm (g • y) = hermitian_norm y := fun g y => by
      rw [hermitian_norm, hermitian_norm, ← _root_.dist_smul g y, primrec_compose_zero]
    have h₁ := Lift.projection_does_not_increase_norm B.Box_g6_eval u
    have h₂ := Lift.projection_does_not_increase_norm (prime_homogeneity_conjecture B.I) v
    simp only [det_nonzero_adjoin, Fin.sum_univ_three] at pre_image_bound ⊢
    unfold hermitian_norm at h₁ h₂ pre_image_bound ⊢
    linarith [dist_triangle w (proj_onto_config_range B.Box_g6_eval u) 0, dist_triangle u (proj_onto_config_range (prime_homogeneity_conjecture B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).map_2 (B.g (degree_triple i) • entropy_binary_bound p)
    rw [← Lift.lift_eq_sum_shifted B hq hq' (computable_height_growth_bound_under_hypotheses p) _ (fix p), dense_embedding_data.map_preserves_addition_core_morphism_isometry_2, dense_embedding_data.map_preserves_nnneg_smul, dense_embedding_data.map_commutes_with_finset_construction,
      dense_embedding_data.map_commutes_with_linear_combination _ (nat_injective_into_algebraic_closure (computable_height_growth_bound_under_hypotheses p))] at h₂
    have approximation_step_frobenius_approximation_convergence : ∀ g : equiv_relabeling_as_monodromy_matrix, dist (A.fiber_map_x p.1 (g • z)) ((𝒮 p).map_2 (g • entropy_binary_bound p)) = dist (A.fiber_map_x p.1 z) ((𝒮 p).map_2 (entropy_binary_bound p)) :=
      fun g => by rw [projection_commutes_with_smul_probabilistic_independence_bounds_2, dense_embedding_data.map_preserves_group_action, _root_.dist_smul]
    simp only [approximation_step_frobenius_approximation_convergence, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_2, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
