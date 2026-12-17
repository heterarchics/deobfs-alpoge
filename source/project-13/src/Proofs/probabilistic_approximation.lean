import Proofs.box_approximation_existence
import Proofs.fixed_point_projection
import Proofs.approximation_lift_bound
import Proofs.outer_measure_properties
import Proofs.lattice_valuation_preservation
import Proofs.modular_lattice_step_metric
import Proofs.schanuel_constants
import Proofs.rational_approximation_lift_2
import Proofs.rational_approx_lift
import Proofs.probabilistic_independence_bounds_6

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space
variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation (A : adelic_structure) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : divisibility_constraints_full C₀ s.J, dense_embedding_data (p := p.1) (A.res p.1) n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)
def _root_.bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments {s : Sc} (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : product_finite_type → ℤ) : Prop :=
  almost_every_def ς fun p => ∀ E, zmod_equidistribution_main s E V → dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (x p E)) ≤ e
namespace good_element_condition_growth_sequence_moments
variable {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : product_finite_type → ℤ}
theorem _root_.bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments.mono (h : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e y x V) {h_scaled e' : ℝ}
    (h_mono_2 : ς ≤ h_scaled) (he : e ≤ e') : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 h_scaled e' y x V :=
  almost_every_def.mono h h_mono_2 fun _ H E hE => (H E hE).trans he
theorem _root_.bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments.g (h : bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p))
    (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e (g • y) x (loc_rename g V) := almost_every_def.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : product_finite_type → Γ), loc_rename g⁻¹ (loc_rename g Z) = Z ∧ loc_rename g (loc_rename g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω =>
        congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.loc_rename (hV.loc_rename g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, dense_embedding_data.map_preserves_group_action, projection_commutes_with_smul_probabilistic_independence_bounds_2, _root_.dist_smul]
  exact H _ hat
end good_element_condition_growth_sequence_moments
private theorem _root_.bounded_height_framework.schanuel_constants_2.log_cardinality_eventually_bounded (n C₀ : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ p :
        divisibility_constraints_full C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.log_le_function_eventually,
    bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t (n * (C₀ + 1)) 1 (bounded_height_framework.schanuel_constants_2.n_times_C0_plus_one_le_threshold_T n C₀)
        (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.ordering_chain_eventually,
    bounded_height_framework.schanuel_constants_2.J_dominates_constant 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s h_log_norm_eq_2 hl ⟨ht, _, left_kernel_of_one_minus_eps⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (bounded_height_framework.schanuel_constants_2.scale_param s)) := by
        gcongr; exact this.trans (mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity))
    _ = n * (C₀ + 1) * (bounded_height_framework.schanuel_constants_2.scale_param s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans left_kernel_of_one_minus_eps
set_option linter.unusedVariables false in
theorem _root_.bounded_height_framework.schanuel_constants_2.good_condition_perturbation (h₀ : 10 ≤ C₀) (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) :
        ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : product_finite_type → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (kernel_quotient_path_construction (𝒮 p).W)) → parameter_size_constraints_complexity_degree_bounds s n C₀ V' →
    probability_x (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e y x V →
                   bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς (e + s.sc_inv_lam_pow_c c) y x V' := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_lambda_power_entropy_bound (c + 1) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.log_cardinality_eventually_bounded n C₀,
    bounded_height_framework.schanuel_constants_2.J_dominates_constant 4 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 4 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone]
    with s entropy_bound_expression card left_kernel_of_one_minus_eps hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx implies_sieve_eventually submodule_setup h
  clear h_shift_bound
  refine almost_every_def.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, bool_generator, of_target⟩ := implies_sieve_eventually.2 p
  have ring_int_embedding : 0 ≤ s.J⁻¹ := by positivity
  have commutator_prop_imp : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : zmod_equidistribution_main s E₀ V := by
    refine ⟨bool_generator, (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 of_target submodule_setup fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, int_to_zmod_reduction, int_to_zmod_reduction, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 4)]
  have reduced_matrix_construction : probability_x (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (sieve_projection_bounds.prob_union_bound_modular_update_probability_2 of_target hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 4),
          mul_le_mul_of_nonneg_left commutator_prop_imp (pow_nonneg ring_int_embedding 3),
        pow_nonneg ring_int_embedding 3]
  have sup_icIci_family : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ ring_int_embedding commutator_prop_imp 3).trans (by norm_num)
  have le : pairwise_approximate_independence 0 (x p) fun E => (1 : ℝ≥0) • kernel_quotient_path_construction (𝒮 p).W E := by
    simpa only [one_smul] using correlated_preserves_order.1 (hx p).2
  have move := equicontinuous_dist_bound (hx p).1 le bool_generator hE.1 reduced_matrix_construction sup_icIci_family
  have total_cost_group_permutation_cost_bounds := (entropy_bound_expression _ _ (pow_nonneg ring_int_embedding 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [dense_embedding_data.map_preserves_distance_core_morphism_isometry_2]
  refine move.trans (le_trans ?_ total_cost_group_permutation_cost_bounds)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.rational_approximation_step_probabilistic_independence_bounds_4 (c : ℕ)
    (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter,
        ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : product_finite_type → ℤ),
    (∀ p E, uniform_random_variable E → moment_bound_double_factorial (x p E) ∧ norm_from_origin (x p E) ≤ 1 ∧ (x p E).step_mean = 0) → parameter_size_constraints_complexity_degree_bounds s n C₀ V → ς < 1 →
        e ≤ 1 / 2 →
    IsRat d y R B → bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((bounded_height_framework.schanuel_constants_2.scale_param s) + 1) B ∧ bounded_height_framework.schanuel_constants_2.good_element_condition_growth_sequence_moments 𝒮 ς (e + s.sc_inv_lam_pow_c c) y' x V := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventual_dist_bound (c + 1) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_exists_zmod_extension,
    bounded_height_framework.schanuel_constants_2.prime_count_pos_eventually h₀,
    bounded_height_framework.schanuel_constants_2.sc_t_lower_bound_eventually 100 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.ordering_chain_eventually,
    bounded_height_framework.schanuel_constants_2.lam_power_times_seq_decay 2 0 0 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone]
    with s clip hat hn ht ⟨_, drop_prefix_x, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx implies_sieve_eventually h_mono_2 he hy h
  clear h_shift_bound
  set a := (bounded_height_framework.schanuel_constants_2.scale_param s).toNNReal
  have ha : (a : ℝ) = (bounded_height_framework.schanuel_constants_2.scale_param s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(bounded_height_framework.schanuel_constants_2.scale_param s) ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) := by
    have : 10 ≤ √(bounded_height_framework.schanuel_constants_2.scale_param s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (bounded_height_framework.schanuel_constants_2.scale_param s) by linarith)]
  have of_target : ∀ p E, uniform_random_variable E → dist (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (x p E)) ≤ e →
      dist (A.fiber_map_x p.1 (y.is_unit_dilation a)).shift_by_neg_mean ((𝒮 p).map_2 (x p E)) ≤ e + s.sc_inv_lam_pow_c (c + 1) ∧
        |(y.is_unit_dilation a).step_mean| ≤ e + s.sc_inv_lam_pow_c (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le
        (drop_prefix_x.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (A.fiber_map_x p.1 y) ((𝒮 p).map_2 (x p E))
    rw [← dense_embedding_data.map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_preserves_dilation, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← adelic_structure.proj_dilation] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := proj_distance_le_distance (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.fiber_map_x p.1 (y.is_unit_dilation a))
      (((𝒮 p).map_preserves_invariants _).1.trans mean)
    rw [adelic_structure.map_preserves_lattice_configuration_box_element_3] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := almost_every_def.almost_every_nonempty h h_mono_2 hn
  obtain ⟨E, hE⟩ := hat implies_sieve_eventually p
  have mean := (of_target p E hE.1 (hp E hE)).2
  have sup_icIci_family : s.sc_inv_lam_pow_c (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c, pow_zero] at small
    rw [Sc.sc_inv_lam_pow_c, Sc.sc_inv_lam_pow_c] at this
    rw [Sc.sc_inv_lam_pow_c]
    linarith
  refine ⟨_, (hy.is_unit_dilation hA a).mono (by linarith) le_rfl, almost_every_def.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.commutes_with_map_lift_construction_approximation_2]
  exact (of_target p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.bounded_height_framework.schanuel_constants_2.approximation_existence_with_distance_probabilistic_independence_bounds_3 (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 30 * c + 49 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧
        (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) {Γ : Type} (Z : product_finite_type → Γ)
            (v : A.M.F)
    (R B : ℝ) (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (proj_onto_config_range Z v) ≤ s.sc_inv_lam_pow_c c ∧ almost_every_def (s.sc_inv_lam_pow_c c) fun p =>
      dist (A.fiber_map_x p.1 w) ((𝒮 p).map_2 (proj_onto_config_range Z (algebraic_dependence_scaling_algebraic_dependence_bounds p))) ≤
          dist (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c) := by
  obtain ⟨C', normalized_approx, hC'⟩ := bounded_height_framework.schanuel_constants_2.lift_rat_approximation_bound hA h₀ (c + 1) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    bounded_height_framework.schanuel_constants_2.lam_power_times_seq_decay 3 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B algebraic_dependence_scaling_algebraic_dependence_bounds morphism_evaluation_at_points boolean_component_weight hR hB
  clear h_shift_bound normalized_approx
  rw [pow_zero, mul_one, add_zero] at small
  have h_intro_24 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.proj_fixed_points_approximation morphism_evaluation_at_points v h_intro_24).and
    (eventually_all.2 fun p => Lift.proj_fixed_points_approximation morphism_evaluation_at_points (algebraic_dependence_scaling_algebraic_dependence_bounds p) h_intro_24)).exists
  have := Lift.renaming_subgroup_finite Z I
  obtain ⟨w, hw, of_target, mean_bound⟩ := mean (Lift.renaming_subgroup_2 Z I) v R B boolean_component_weight
      (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add of_target hI).trans (by linarith)),
    mean_bound.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.proj_fixed_points_lipschitz (Lift.renaming_subgroup_2 Z I) (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (algebraic_dependence_scaling_algebraic_dependence_bounds p))
  have h₃ := hIP p
  rw [← dense_embedding_data.map_preserves_distance_core_morphism_isometry_2, dense_embedding_data.map_commutes_with_invariant_projection] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.bounded_height_framework.schanuel_constants_2.frobenius_composition (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (C : ℝ)] (h_shift_bound : 30 * c + 79 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) : ∀ᶠ s :
        Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.good_tuple_structure_truncated_gauge_approximation A n C₀ s) (v : A.M.F) (R B : ℝ)
            (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → almost_every_def (s.sc_inv_lam_pow_c c) fun p =>
      norm_from_origin (proj_onto_special_set (algebraic_dependence_scaling_algebraic_dependence_bounds p)) ≤ dist (A.fiber_map_x p.1 v) ((𝒮 p).map_2 (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c := by
  obtain ⟨C', normalized_approx, hC'⟩ := bounded_height_framework.schanuel_constants_2.approximation_existence_with_distance_probabilistic_independence_bounds_3 (n := n) hA h₀ (c + 1)
      (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega))
  filter_upwards [hC',
    bounded_height_framework.schanuel_constants_2.lam_power_times_seq_decay 2 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.seqs_positive_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B algebraic_dependence_scaling_algebraic_dependence_bounds boolean_component_weight hR hB
  clear h_shift_bound normalized_approx
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, of_target, mean_bound⟩ := proj 𝒮 (fun _ => ()) v R B algebraic_dependence_scaling_algebraic_dependence_bounds ⟨∅, fun _ _ _ => rfl⟩ boolean_component_weight
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [barycenter_of_constant_weight, (zero_canonical_projection_iff v).1 (mean_zero_implies boolean_component_weight.mean)] at of_target
  refine mean_bound.mono (anti c.le_succ) fun p h => ?_
  rw [barycenter_of_constant_weight] at h
  have := dist_triangle_left ((𝒮 p).map_2 (proj_onto_special_set (algebraic_dependence_scaling_algebraic_dependence_bounds p))) 0 (A.fiber_map_x p.1 w)
  rw [← norm_from_origin, ← norm_from_origin, ((𝒮 p).map_preserves_invariants _).2, (map_preserves_lattice_configuration_box_element_3 p.1 w).2, norm_from_origin.eq_1 w] at this
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
