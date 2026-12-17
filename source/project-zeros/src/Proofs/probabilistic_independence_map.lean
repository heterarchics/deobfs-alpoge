module

public import Proofs.equidistribution_box_approximation
import Proofs.renaming_group_projection
import Proofs.lift_approximation
import Proofs.outer_measure_properties
import Proofs.submodule_lattice_preserve
import Proofs.step_function_lattice_metric

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

abbrev approximation_data_field_sieve_construction (A : matroid_structure_entropy_decomposition_determinant_3) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : divisibility_constraints_full C₀ s.J, dense_embedding_data (p := p.1) (A.res p.1) n s.lam s.sc_v_eq_inv_log_j_sq
def sc_approximation_monotonicity {s : Sc} (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : product_finite_type → ℤ) : Prop :=
  weight_exception_sum_bound ς fun p => ∀ E, zmod_equidistribution_main s E V → dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {weight_bracket_coefficients : alg_closure_zmod_p_probabilistic_independence_bounds p} {lam η : ℝ} (S : dense_embedding_data weight_bracket_coefficients n lam η)
theorem dense_embedding_data.embedding_is_isometry (x y : S.W.M.F) : dist (S.core_morphism_map x) (S.core_morphism_map y) = dist x y :=
  (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation S.φ S.is_pow_of_succ).dist_eq x y
theorem dense_embedding_data.additive_probabilistic_independence_bounds (x y : S.W.M.F) : S.core_morphism_map (x ⊞₂ y) = S.core_morphism_map x ⊞₂ S.core_morphism_map y :=
  finite_strict_complete_distance.map_preserves_addition_matroid_filtration_valuation _ _ x y
theorem dense_embedding_data.nnonneg_smul (c : ℝ≥0) (x : S.W.M.F) : S.core_morphism_map (c • x) = c • S.core_morphism_map x :=
  finite_strict_complete_distance.map_preserves_smul _ _ c x
theorem dense_embedding_data.group_smul_x (g : equiv_relabeling_as_monodromy_matrix) (x : S.W.M.F) : S.core_morphism_map (g • x) = g • S.core_morphism_map x :=
  S.map_preserves_group_smul g x
theorem dense_embedding_data.commutes_with_probabilistic_independence_bounds (a : ℝ≥0) (x : S.W.M.F) : S.core_morphism_map (x.is_rat_trunc a) = (S.core_morphism_map x).is_rat_trunc a :=
  finite_strict_complete_distance.isometry_commutes_with _ _ a x
theorem dense_embedding_data.preserves_and_probabilistic_independence_bounds (x : S.W.M.F) : (S.core_morphism_map x).step_mean = x.step_mean ∧ norm_from_origin (S.core_morphism_map x) = norm_from_origin x :=
  ⟨finite_strict_complete_distance.preserves_valuation _ _ x, isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ x⟩
theorem dense_embedding_data.zero_probabilistic_independence_bounds : S.core_morphism_map 0 = 0 :=
  finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation _ _
theorem dense_embedding_data.localized_construction {Γ : Type} {Z : product_finite_type → Γ} (h : Loc Z) : S.core_morphism_map (kernel_quotient_path_construction S.W Z) = kernel_quotient_path_construction weight_bracket_coefficients Z :=
  S.cone_maps_eq _ (kernel_quotient_valid h)
theorem dense_embedding_data.finset_construction (I : Finset pair_index_type_entropy_decomposition_determinant) : S.core_morphism_map (indexed_module_construction S.W I) = indexed_module_construction weight_bracket_coefficients I :=
  S.cone_maps_eq _ (top_level_finset_satisfies_property I)
theorem dense_embedding_data.commutes_with_group_projection (Γ : Subgroup equiv_relabeling_as_monodromy_matrix) [Finite Γ] (x : S.W.M.F) :
    S.core_morphism_map (katet_metric_space.proj {y | ∀ g ∈ Γ, g • y = y} x) =
      katet_metric_space.proj {y | ∀ g ∈ Γ, g • y = y} (S.core_morphism_map x) := by
  have := Fintype.ofFinite Γ
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g : Γ => isometry_smul _ (g : equiv_relabeling_as_monodromy_matrix)⟩
  have : IsIsometricSMul Γ weight_bracket_coefficients.M.F := ⟨fun g : Γ => isometry_smul _ (g : equiv_relabeling_as_monodromy_matrix)⟩
  have e : ∀ (X : Type) [MulAction equiv_relabeling_as_monodromy_matrix X],
      {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    fun _ _ => Set.ext fun y => ⟨fun h g => h g.1 g.2, fun h g hg => h ⟨g, hg⟩⟩
  have h1 : ∑ _g ∈ (Finset.univ : Finset Γ), (1 / Fintype.card Γ : ℝ) = 1 := by simp
  rw [e, e, ← katet_metric_space.uniform_barycenter_is_fixed_point_projection x, ← katet_metric_space.uniform_barycenter_is_fixed_point_projection (S.core_morphism_map x)]
  refine (katet_metric_space.barycenter_isometry_commutes _ _ _ (fun _ _ => by positivity) h1
    (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation S.φ S.is_pow_of_succ)).trans ?_
  congr 1
  funext g
  exact S.map_preserves_group_smul (g : equiv_relabeling_as_monodromy_matrix) x
theorem dense_embedding_data.map_commutes_with_additive_combinatorics_sieve_5 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.core_morphism_map (one_point_weighted_sum_probabilistic_independence_bounds p c z s) = one_point_weighted_sum_probabilistic_independence_bounds p c (fun v => S.core_morphism_map (z v)) s :=
  (sum_commutes_with_module_hom p hc S.φ S.is_pow_of_succ z s).symm
end Inc

namespace sc_approximation_monotonicity
variable {s : Sc} {𝒮 : approximation_data_field_sieve_construction A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : divisibility_constraints_full C₀ s.J, (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : product_finite_type → ℤ}
theorem mono (h : sc_approximation_monotonicity 𝒮 ς e y x V) {h_scaled e' : ℝ} (h_mono_5 : ς ≤ h_scaled) (he : e ≤ e') :
    sc_approximation_monotonicity 𝒮 h_scaled e' y x V :=
  weight_exception_sum_bound.mono h h_mono_5 fun _ hp E hE => (hp E hE).trans he
theorem g (h : sc_approximation_monotonicity 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : equiv_relabeling_as_monodromy_matrix) :
    sc_approximation_monotonicity 𝒮 ς e (g • y) x (loc_action g V) :=
  weight_exception_sum_bound.mono h le_rfl fun p hp E hE => by
    have hat : zmod_equidistribution_main s (loc_action g⁻¹ E) V := by simpa only [weighted_triple_approximation.action_inverse_cancel_weighted_triple_approximation] using hE.loc_action (hV.loc_action g) g⁻¹
    rw [← weighted_triple_approximation.stabilizer_double_action_identity g E, ← hx p g _ hat.1, dense_embedding_data.group_smul_x, projection_commutes_with_smul_probabilistic_independence_bounds_3, _root_.dist_smul]
    exact hp _ hat
end sc_approximation_monotonicity
private theorem log_card_zmod_bound_probabilistic_independence_bounds_5 (n C₀ : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ p : divisibility_constraints_full C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [t_eventually_ge_const 1, lam_dominates_const_times_t_pow (n * (C₀ + 1)) 1, J_dominates_const_times_lam_pow 1 1, J_eventually_ge_const 1] with s ht hl left_kernel_of_one_minus_eps hJ1 p
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have lp : Real.log (p.1 : ℕ) ≤ Real.log 2 + C₀ * s.t := by
    rw [Sc.t, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
set_option linter.unusedVariables false in
theorem perturbation_of_relation (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (ς e : ℝ)
    (y : A.M.F) x (V V' : product_finite_type → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (kernel_quotient_path_construction (𝒮 p).W)) → parameter_size_constraints_complexity_degree_bounds s n C₀ V' →
    probability_x (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → sc_approximation_monotonicity 𝒮 ς e y x V →
    sc_approximation_monotonicity 𝒮 ς (e + s.sc_inv_lam_pow_c c) y x V' := by
  filter_upwards [J_eventually_ge_const 4, lam_eventually_ge_const 4, entropy_bound_eventually_probabilistic_independence_bounds_3 (c + 1), log_card_zmod_bound_probabilistic_independence_bounds_5 n C₀, eventually_positive_antitone_sequences_probabilistic_independence_bounds] with
    s left_kernel_of_one_minus_eps hl entropy_growth_bound card ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hV' submodule_setup h
  refine weight_exception_sum_bound.mono h le_rfl fun p hp E hE => ?_
  obtain ⟨E₁, u₁, h₁⟩ := hV'.2 p
  have i : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  have k : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg i0 4]
  have hat : zmod_equidistribution_main s E₁ V :=
    ⟨u₁, (sieve_projection_bounds.measure_subadditivity_union h₁ submodule_setup fun ω a b => by simp_all [slice_by_fixed_q]).trans (by linarith)⟩
  have F : weighted_triple_approximation.entropy_threshold_condition (ZMod ((p.1 : ℕ) ^ n)) (2 * s.J⁻¹ ^ 4) (s.sc_inv_lam_pow_c c) :=
    ⟨by nlinarith [pow_le_pow_left₀ i0 i 4], (mul_le_mul_of_nonneg_right
      (hl.trans (le_self_pow₀ (by linarith) (by omega))) (Real.sqrt_nonneg _)).trans
      ((entropy_growth_bound _ _ (by positivity) (by rw [pow_succ]; nlinarith [pow_nonneg i0 3]) (card p)).trans
        (anti (by omega)))⟩
  have := F.le_distance_bound_with_threshold (ϱ := 1) (hx p).1 (by simpa only [one_smul] using (hx p).2) u₁ hE.1
    (weighted_triple_approximation.two_approximations_agree_mostly ⟨u₁, h₁.trans (by linarith [pow_nonneg i0 5])⟩ hE)
  rw [NNReal.coe_one, one_mul] at this
  linarith [dist_triangle (A.field_map p.1 y) ((𝒮 p).core_morphism_map (x p E₁)) ((𝒮 p).core_morphism_map (x p E)),
    dense_embedding_data.embedding_is_isometry (𝒮 p) (x p E₁) (x p E), hp E₁ hat]
variable (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem rational_approximation_step_probabilistic_independence_bounds_5 (c : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x
    (V : product_finite_type → ℤ), (∀ p E, uniform_random_variable E → subgaussian_moment_bound (x p E) ∧ norm_from_origin (x p E) ≤ 1 ∧ (x p E).step_mean = 0) →
    parameter_size_constraints_complexity_degree_bounds s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → sc_approximation_monotonicity 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ sc_approximation_monotonicity 𝒮 ς (e + s.sc_inv_lam_pow_c c) y' x V := by
  filter_upwards [u_eventually_positive_approximate_embedding_pairing, t_eventually_ge_const 100, lam_eventually_ge_const 2, eventually_trunc_dist_bound (c + 1), parameter_size_constraints_complexity_degree_bounds.hat, eventually_positive_height_bound h₀,
    eventually_positive_antitone_sequences_probabilistic_independence_bounds] with
    s ⟨_, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ lam_ge_hundred linear_le_tower clip approximation_implies_eventually_probabilistic_independence_bounds prime_count_in_interval ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hV h_mono_5 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have t1 : s.sc_inv_lam_pow_c (c + 1) ≤ 1 / 2 := (anti (by omega : 1 ≤ c + 1)).trans
    (by rw [Sc.sc_inv_lam_pow_c, pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have h_construction_2 : 10 ≤ √s.t := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
  have step : ∀ p E, zmod_equidistribution_main s E V → dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (x p E)) ≤ e →
      dist (A.field_map p.1 (y.is_rat_trunc a).is_rat_of) ((𝒮 p).core_morphism_map (x p E)) ≤ e + s.sc_inv_lam_pow_c (c + 1) ∧
        |(y.is_rat_trunc a).step_mean| ≤ e + s.sc_inv_lam_pow_c (c + 1) := by
    intro p E hE hd
    obtain ⟨sg, n1, m0⟩ := hx p E hE.1
    have k := proj_dist_le_dist (show top_val ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
      ((A.field_map p.1 y).is_rat_trunc a) ((((𝒮 p).preserves_and_probabilistic_independence_bounds _).1).trans m0)
    have q := clip (x p E) a sg
      (by rw [ha, pow_succ]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ s.lam) (n := c)])
      (by rw [ha]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ s.t), norm_nonneg_normed_cone_structure_3 (x p E)])
    rw [← dense_embedding_data.embedding_is_isometry (𝒮 p), dense_embedding_data.commutes_with_probabilistic_independence_bounds, dist_comm] at q
    have l := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (A.field_map p.1 y) ((𝒮 p).core_morphism_map (x p E))
    rw [Lift.lift_proj_commutes, matroid_structure_entropy_decomposition_determinant_3.proj_dilation, ← (restriction_preserves_invariants p.1 (y.is_rat_trunc a)).1, matroid_structure_entropy_decomposition_determinant_3.proj_dilation]
    simp only [NNReal.coe_one, one_mul] at l
    constructor <;> linarith [k.1, k.2,
      dist_triangle ((A.field_map p.1 y).is_rat_trunc a) (((𝒮 p).core_morphism_map (x p E)).is_rat_trunc a) ((𝒮 p).core_morphism_map (x p E))]
  obtain ⟨p, hp⟩ := weight_exception_sum_bound.dense_nonempty h h_mono_5 prime_count_in_interval
  obtain ⟨E, hE⟩ := approximation_implies_eventually_probabilistic_independence_bounds hV p
  have := (step p E hE (hp E hE)).2
  exact ⟨_, (hy.is_rat_trunc hA a).mono (by rw [ha]; linarith) le_rfl, weight_exception_sum_bound.mono h le_rfl fun p hp E hE =>
    (step p E hE (hp E hE)).1.trans (by linarith [anti (by omega : c ≤ c + 1)])⟩
theorem existence_of_good_approximant_probabilistic_independence_bounds (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) {Γ : Type} (Z : product_finite_type → Γ)
    (v : A.M.F) (R B : ℝ) (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c →
    B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (preserves_truncation Z v) ≤ s.sc_inv_lam_pow_c c ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p =>
      dist (A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation Z (algebraic_dependence_scaling_algebraic_dependence_bounds p))) ≤
        dist (A.field_map p.1 v) ((𝒮 p).core_morphism_map (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c := by
  obtain ⟨C', hC'⟩ := Lift.rational_approximation_existence_lift_construction_approximation_2 hA h₀ (c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', lam_eventually_ge_const 1, decay_inequality_probabilistic_independence_bounds_3 3 0 c, eventually_positive_antitone_sequences_probabilistic_independence_bounds] with
    s mean hl bound_on_bind_one_pow_lie_lattice_entry_bounds ⟨_, _, pos, anti⟩ 𝒮 Γ Z v R B algebraic_dependence_scaling_algebraic_dependence_bounds one_point_weighted_sum_probabilistic_independence_bounds boolean_component_weight hR hB
  have := divisibility_constraints_full.pair_finite_instance C₀ s.J
  obtain ⟨I, hI, hIp⟩ := ((Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds v (pos (c + 2))).and
    (Filter.eventually_all.2 fun p => Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds (algebraic_dependence_scaling_algebraic_dependence_bounds p) (pos (c + 2)))).exists
  have := Lift.lift_finite_index_set Z I
  obtain ⟨w, hw, d₁, density_zero_filter⟩ :=
    mean (Lift.renaming_subgroup_2 Z I) v R B boolean_component_weight (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [pow_zero, mul_one, add_zero] at bound_on_bind_one_pow_lie_lattice_entry_bounds
  have := anti (by omega : c + 1 ≤ c + 2)
  refine ⟨w, hw, by linarith [dist_triangle w (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) v) (preserves_truncation Z v)],
    density_zero_filter.mono (by linarith [pos (c + 1)]) fun p hp => ?_⟩
  have := hIp p
  rw [← dense_embedding_data.embedding_is_isometry (𝒮 p), dense_embedding_data.commutes_with_group_projection] at this
  linarith [Lift.projection_is_nonexpansive_lift_construction_approximation_2 (Lift.renaming_subgroup_2 Z I) (A.field_map p.1 v) ((𝒮 p).core_morphism_map (algebraic_dependence_scaling_algebraic_dependence_bounds p)),
    dist_triangle4 (A.field_map p.1 w)
    (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (A.field_map p.1 v)) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) ((𝒮 p).core_morphism_map (algebraic_dependence_scaling_algebraic_dependence_bounds p)))
    ((𝒮 p).core_morphism_map (preserves_truncation Z (algebraic_dependence_scaling_algebraic_dependence_bounds p)))]
theorem bridge_backward_map (c : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) (v : A.M.F) (R B : ℝ)
    (algebraic_dependence_scaling_algebraic_dependence_bounds : ∀ p, (𝒮 p).W.M.F), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p =>
      norm_from_origin (proj_onto_set (algebraic_dependence_scaling_algebraic_dependence_bounds p)) ≤ dist (A.field_map p.1 v) ((𝒮 p).core_morphism_map (algebraic_dependence_scaling_algebraic_dependence_bounds p)) + s.sc_inv_lam_pow_c c := by
  obtain ⟨C', hC'⟩ := existence_of_good_approximant_probabilistic_independence_bounds hA h₀ (c + 1)
  filter_upwards [hC', lam_eventually_ge_const 1, decay_inequality_probabilistic_independence_bounds_3 2 0 c, eventually_positive_antitone_sequences_probabilistic_independence_bounds] with
    s op hl t2 ⟨_, _, pos, _⟩ 𝒮 v R B algebraic_dependence_scaling_algebraic_dependence_bounds boolean_component_weight hR hB
  simp only [pow_zero, mul_one, add_zero] at t2
  obtain ⟨w, -, d₁, density_zero_filter⟩ := op 𝒮 (fun _ => ()) v R B algebraic_dependence_scaling_algebraic_dependence_bounds ⟨∅, fun _ _ _ => rfl⟩ boolean_component_weight
    (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [barycenter_constant_eq_projection] at d₁ density_zero_filter
  rw [(zero_iff_projection_zero v).1 (zero_norm_implies_special_property boolean_component_weight.mean)] at d₁
  refine density_zero_filter.mono (by linarith [pos (c + 1)]) fun p hp => ?_
  have h1 := dist_triangle ((𝒮 p).core_morphism_map (proj_onto_set (algebraic_dependence_scaling_algebraic_dependence_bounds p))) (A.field_map p.1 w) 0
  have h2 := (restriction_preserves_invariants p.1 w).2
  rw [← ((𝒮 p).preserves_and_probabilistic_independence_bounds _).2]
  unfold norm_from_origin at h2 ⊢
  rw [dist_comm] at hp
  linarith
theorem box_approximation_existence_probabilistic_independence_bounds_5 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (𝒮 : approximation_data_field_sieve_construction A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R D : ℝ) (cross_block_apply : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, stabilizer_of_coloring (shifted_pair B.X B.Y) (cross_block_apply p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧
      dist w (preserves_truncation B.X w) ≤ s.sc_inv_lam_pow_c c ∧
      norm_from_origin w ≤ 3 * norm_from_origin z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ weight_exception_sum_bound (s.sc_inv_lam_pow_c c) fun p =>
        let e := 3 * dist (A.field_map p.1 z) ((𝒮 p).core_morphism_map (cross_block_apply p)) + 20
        let u := box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B (cross_block_apply p)
        dist (B.g 6 • A.field_map p.1 w) ((𝒮 p).core_morphism_map (preserves_truncation B.Box_g6_eval u)) ≤ e ∧ norm_from_origin (proj_onto_set u) ≤ e ∧
          norm_from_origin (proj_onto_set (preserves_truncation B.Box_g6_eval u)) ≤ e := by
  obtain ⟨C₁, base_case_implies_step⟩ := Lift.lift_main_approximation_lift_construction_approximation_2_2 hA h₀ (c + 4)
  obtain ⟨C₂, proj⟩ := existence_of_good_approximant_probabilistic_independence_bounds hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + 1, ?_⟩
  filter_upwards [base_case_implies_step, proj, bridge_backward_map hA h₀ (c + 4), weighted_triple_approximation.prime_lower_bound_eventually h₀, u_eventually_positive_approximate_embedding_pairing, lam_eventually_ge_const 23,
    J_dominates_const_times_lam_pow 1 (C₁ + C₂), J_eventually_ge_const 3, decay_inequality_probabilistic_independence_bounds_3 18 0 c, eventually_positive_antitone_sequences_probabilistic_independence_bounds] with
    s base_case_implies_step proj co prime ⟨height_of_pair_u_one, main_result_with_hypotheses_padic_matrix_lie_algebra, _⟩ hl h_in_restrict_support modular_estimates h_complexity_bound_11
    ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D cross_block_apply hq hq' hH hz hR hD hfix
  simp only [pow_zero, mul_one, one_mul, add_zero] at h_complexity_bound_11 h_in_restrict_support
  have h1 : (1 : ℝ) ≤ s.lam := by linarith
  have power_2 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ h1 h
  have := anti (by omega : c + 1 ≤ c + 4)
  have t1 : s.sc_inv_lam_pow_c (c + 4) ≤ 1 := by simpa [Sc.sc_inv_lam_pow_c] using anti (Nat.zero_le (c + 4))
  have := pos (c + 4)
  have p2 := pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) C₂
  have lambda_at_least_100 : 3 * R + 2 * s.lam * s.t ^ 2 + 18 ≤ s.lam ^ (c + 4) := by
    rw [pow_succ s.lam (c + 3)]
    have := one_le_pow₀ (n := c + 3) h1
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s.lam ^ (c + 3))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) main_result_with_hypotheses_padic_matrix_lie_algebra 2)
      (by linarith : 0 ≤ s.lam)
    nlinarith [power_2 (by omega : c ≤ c + 3), power_2 (by omega : 3 ≤ c + 3)]
  have q_bracket_bound := power_2 (by omega : C₁ ≤ C₁ + C₂)
  have pm_identity := power_2 (by omega : C₂ ≤ C₁ + C₂)
  have q_expansion_image_ball : 3 * D + s.lam ^ C₁ + s.lam ^ C₂ + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by nlinarith
  obtain ⟨w₀, r₀, n₀, m₀⟩ := base_case_implies_step (fun v => B.g (degree_triple v) • z) R D B.I (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam)
    (fun v => hz.g hA _)
    (hR.trans (power_2 (by omega))) hD (by rwa [Lift.H_of_I_equals_log_q_plus_log_q_prime B hq hq']) (Lift.epsilon_bound_le_two_lam (by linarith))
  obtain ⟨w₂, r₂, d₂, m₂⟩ := proj 𝒮 (coordinate_projection_probabilistic_independence_bounds B.I) w₀ _ _ (fun p => one_point_weighted_sum_probabilistic_independence_bounds (p.1 : ℕ) (fun v => (degree_triple v : ℤ))
    (fun v => B.g (degree_triple v) • cross_block_apply p) 6 ⊞₂ epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam • indexed_module_construction (𝒮 p).W B.I) (indep_finset_family B.I).1 r₀
    (by linarith) (by linarith)
  obtain ⟨w, r, d, m₃⟩ := proj 𝒮 B.X ((B.g 6)⁻¹ • w₂) _ _
    (fun p => (B.g 6)⁻¹ • box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B (cross_block_apply p))
    ⟨_, depends_on_singleton_modular_update_probability_3 _ _⟩ (r₂.g hA _) (by linarith) (by linarith)
  have m₄ := co 𝒮 w₂ _ _ (fun p => box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B (cross_block_apply p)) r₂ (by linarith) (by linarith)
  have h_closure_3 := co 𝒮 (B.g 6 • w) _ _ (fun p => preserves_truncation B.Box_g6_eval (box_theta_transform (epsilon_bound_probabilistic_independence_bounds s.sc_v_eq_inv_log_j_sq s.lam) B (cross_block_apply p))) (r.g hA _)
    (by linarith) (by linarith)
  have term_neg_x : ∀ (g : equiv_relabeling_as_monodromy_matrix) (u : A.M.F), norm_from_origin (g • u) = norm_from_origin u := fun g u => by
    rw [norm_from_origin, norm_from_origin, ← _root_.dist_smul g u 0, smul_zero_eq_zero_indexed_family_kernel_3]
  have ev_negation_identity : 3 * s.lam ^ (C₁ + C₂) ≤ s.lam ^ (C₁ + C₂ + 1) := by rw [pow_succ]; nlinarith
  refine ⟨w, r.mono (by nlinarith [pow_le_pow_left₀ (by norm_num) height_of_pair_u_one 2]) (by linarith), ?_, ?_, ?_⟩
  · exact (katet_metric_space.proj_minimizes_distance_convex_geometry_busemann ((fixed_set_of_cocycle_nonempty_closed B.X).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed B.X).2) w
      (weighted_triple_approximation.holds_for_shifted B.X ((B.g 6)⁻¹ • w₂))).trans (d.trans (by linarith))
  · have := Lift.entropy_inequality_via_independence (coordinate_projection_probabilistic_independence_bounds B.I) w₀
    have := Lift.entropy_inequality_via_independence B.X ((B.g 6)⁻¹ • w₂)
    simp only [Fin.sum_univ_three, term_neg_x, Lift.H_of_I_equals_log_q_plus_log_q_prime B hq hq'] at n₀ this
    unfold norm_from_origin at *
    linarith [dist_triangle w (preserves_truncation B.X ((B.g 6)⁻¹ • w₂)) 0, dist_triangle w₂ (preserves_truncation (coordinate_projection_probabilistic_independence_bounds B.I) w₀) 0]
  · refine ((((m₀.and_complexity m₂).and_complexity m₃).and_complexity m₄).and_complexity h_closure_3).mono (by linarith)
      fun p ⟨⟨⟨⟨h₀', h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ?_
    rw [← Lift.lift_decomposition_lift_construction_approximation_2 B hq hq' (prime p) _ (hfix p), dense_embedding_data.additive_probabilistic_independence_bounds, dense_embedding_data.nnonneg_smul,
      dense_embedding_data.map_commutes_with_additive_combinatorics_sieve_5 _ (coefficients_injective_mod_p (prime p)), dense_embedding_data.finset_construction] at h₂
    have := h₀' fun v => (𝒮 p).core_morphism_map (B.g (degree_triple v) • cross_block_apply p)
    simp only [projection_commutes_with_smul_probabilistic_independence_bounds_3, dense_embedding_data.group_smul_x, _root_.dist_smul, Fin.sum_univ_three] at this h₂ h₃ h₅
    rw [← _root_.dist_smul (B.g 6) (A.field_map p.1 w), ← dense_embedding_data.group_smul_x, barycenter_equivariance_probabilistic_independence_bounds_3, smul_inv_smul] at h₃
    dsimp only [Box.Box_g6_eval] at h₅ ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds
