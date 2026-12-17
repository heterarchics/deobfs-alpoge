import Proofs.congruence_lifting_result
import Proofs.growth_bound_predicates_2
import Proofs.bounded_complexity_conjecture
import Proofs.diophantine_reduction_assembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix Filter Topology W.weighted_homogeneous_constructions smoothness_elimination_density.A
open MvPolynomial (eval X aeval)
open matrix_quadratic_form_bounds (triplet_structure matrix_over symm_implies extract_row_from_torus conjugate_tau helper_lemma rational_theta_series valid_params_probabilistic_independence_bounds separating_model_data)
open W (over_morphism_component_properties symplectic_structure irreducibility_and_nonzero Int derivation_as_end theta_functoriality)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open smoothness_elimination_density (scaled_y0 saturation_set)
open smoothness_elimination_density.K (local_chart_structure_nonvanishing_interpolation)
open H (weight_positive_phragmen_lindelof_decay)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation gamma_in_level3_implies_L_property)
theorem complex_property_derivation (mul_e2_eq_self : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.divisibility_base_property) (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (lw : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_minimal_divisor_alt) (fl : matrix_quadratic_form_bounds.analytic_zariski_dense_extension) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (commutator_x : smoothness_elimination_density.m_def_5) (mu : conjecture_8_statement) (relation_B_unique : group_action_compatibility_property) (ball_norm_equivalence : polynomial_eval_growth_bound_matrix_determinant_diophantine_approximation) (fg : descent_approximation_framework.commuting_set_cardinality_bound)
    (inverse_determinant_scalar : linear_independence_bound_exponent_48) (bp : conjecture_exponent_40_approximation) (pr : compact_escape_bound) : diophantine_approximation_property_main_reduction_assembly_3 := fun g => by
  obtain ⟨M₀, m0, lv⟩ := lw g
  obtain ⟨M₁, m1, mu⟩ := mu g
  obtain ⟨M₂, double_poly_map, ball_norm_equivalence⟩ := ball_norm_equivalence g
  refine ⟨M₀ * M₁ * M₂, by positivity, fun M M0 dvd_map D r τ B q p b 𝒥 Γ Y d index_three p0 s h coefficient_true_branch graded_alg_hom_iterated L sp => ?_⟩
  have n0 : 0 < 3 * d := mul_pos three_pos sp.1
  have d0 := dvd_of_mul_right_dvd dvd_map
  replace ball_norm_equivalence := ball_norm_equivalence M M0 (dvd_of_mul_left_dvd dvd_map) D r τ B q
  obtain ⟨h_homogeneous_6, L₀⟩ := lv M M0 (dvd_of_mul_right_dvd d0)
  obtain ⟨𝒯, L'⟩ := lv _ (mul_pos M0 n0) ((dvd_of_mul_right_dvd d0).mul_right _)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bound_iterated⟩ := id L₀
  obtain ⟨-, -, _, _, _, -, -, -, -, -, k_leq_R_bound⟩ := id L'
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, c⟩ := smoothness_elimination_density.K.ex commutator_x hβ
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := existence_of_compatible_subgroup relation_B_unique s h (N := 3 * (2 * (M * (3 * d)) ^ 2)) (by positivity)
  have L₂ := intersection_subgroup_product_bound L L₁
  have mv : ∀ γ ∈ Γ ⊓ Γ₁, projector_pair_structure D p b τ 𝒥 (M * (3 * d)) γ := fun γ a => (u γ a.2).elim fun δ e => psi_equality_under_galois h coefficient_true_branch L' n0 graded_alg_hom_iterated (L.1 a.1)
    (((matrix_quadratic_form_bounds.index_type_option_holds g _ 𝒯 L').1 δ).1 ((mu _ (mul_pos M0 n0) ((dvd_of_mul_left_dvd d0).mul_right _)).2 δ fun i j =>
      (Int.natCast_dvd_natCast.2 (Dvd.intro_left 3 rfl)).trans (e.1 i j)))
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro _ rfl)).trans (e.1 i j)) fun y m => e.2 y m.1
  have sz := fun x y => etale_orthogonality h coefficient_true_branch L' n0 graded_alg_hom_iterated (x := x) (y := y) L.1 (mul_comm d 3).dvd sp
  have card_le_two_pow_T := fun k f (a : D.symplectic_change_of_basis 3 (p * k) f) => (ball_norm_equivalence p b 𝒥 s h coefficient_true_branch).2 _ 1 k f ⟨le_rfl, by simp⟩ (equivariant_function_characterization_filtered_ring_approximation.2 a)
  have vec_concat := fun y => vec_concat h coefficient_true_branch (y := y)
  have fn := fun k f γ y (v : projector_pair_structure D p b τ 𝒥 (M * (3 * d)) γ) => v.of_Over_pair h coefficient_true_branch (k := k) (f := f) (y := y) L.1
  have element_p_is_regular : ∀ T ∈ 𝒯, ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖rational_theta_series (M * (3 * d)) (τ y)‖ ^ 4 ^ g ≤
      ‖eval (rational_theta_series (M * (3 * d)) (τ y)) (∏ i ∈ T, X i)‖ → ∃ y' ∈ K, ∃ γ ∈ Γ ⊓ Γ₁, y = multiplicative_action_instance γ y' := fun T t ε e0 => by
    obtain ⟨K₀, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := matrix_quadratic_form_bounds.opaque_proposition_trivial_proof g _ 𝒯 L' ε e0
    obtain ⟨ρ, pair_four_eq_neg_2⟩ := matrix_left_inverse.exists_bound_of_continuousOn (f := nonunit_iff_valuation_lt_one M) (((((continuousOn_pi.2 fun i => (bound_iterated.jet_implies i).continuousOn :
      ContinuousOn (rational_theta_series M) (symm_implies g)).norm.pow 2).pow 2).mul (continuous_id.matrix_map Complex.continuous_im).matrix_det.continuousOn).mono matrix_right_inverse)
    refine (compact_covering_existence h coefficient_true_branch bp pr s c p0 L₂ card_le_two_pow_T ρ).imp fun K => And.imp_right (And.imp_right fun a y m l => a y m ?_)
    obtain ⟨δ, -, σ, o, e⟩ := unit_shift_lemma T t _ (linear_poly_eval h m) (by simpa only [map_prod, MvPolynomial.eval_X, matrix_quadratic_form_bounds.Z_F_family] using l)
    rw [e, norm_power_invariance L₀ δ (matrix_right_inverse o)]
    exact (le_abs_self _).trans (pair_four_eq_neg_2 σ o)
  have hz : ∀ i, D.smooth_decay_condition fun y => rational_theta_series (M * (3 * d)) (τ y) i := fun i => composition_preserves_property_main_reduction_assembly h coefficient_true_branch (u := (rational_theta_series _ · i)) (k_leq_R_bound.jet_implies i)
  have nz : ∀ y ∈ D.X, rational_theta_series (M * (3 * d)) (τ y) ≠ 0 := fun y m => (matrix_quadratic_form_bounds.index_type_option_holds g _ 𝒯 L').2.2.2.1 _ (linear_poly_eval h m)
  have evaluated_family_in_kernel : ∀ y ∈ D.X, ∃ T ∈ 𝒯, eval (rational_theta_series (M * (3 * d)) (τ y)) (∏ i ∈ T, X i) ≠ 0 := fun y m => by
    simpa only [map_prod, MvPolynomial.eval_X] using k_leq_R_bound.Z_F_family _ (linear_poly_eval h m)
  have hh : ∀ T ∈ 𝒯, (∏ i ∈ T, X i : MvPolynomial _ ℂ).IsHomogeneous (4 ^ g) := fun T t => by
    simpa [k_leq_R_bound.card T t] using MvPolynomial.IsHomogeneous.prod T X (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i
  have im := fun y m => (matrix_quadratic_form_bounds.non_splitting_chain_holds g _ 𝒯 L' _ _ _ _ _ (by rintro _ ⟨v, a, rfl⟩; exact linear_poly_eval h (c.mem _ a).1)
    (image_property h c (fun i j => composition_preserves_property_main_reduction_assembly h coefficient_true_branch (u := (· i j)) (by unfold matrix_quadratic_form_bounds.differentiable_on_matrix_subset; simp only [of_apply]; fun_prop)) (y := y) m)).2
  have property_embedding_monotone_in_R : ∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous (2 * b * j) → poly_degree_bound_structure D (Γ ⊓ Γ₁) 1 (p * j) fun y =>
      𝒥 y ^ j * eval (rational_theta_series (M * (3 * d)) (τ y)) P := fun j P a => equivariant_function_characterization_filtered_ring_approximation.2 ⟨(ball_norm_equivalence _ _ _ s h (scaling_property_j coefficient_true_branch j)).1 _ n0 P (mul_assoc 2 b j ▸ a),
    fun γ o y m => by
      obtain ⟨t, -, t1, t2⟩ := mv γ o y m
      beta_reduce
      rw [t1, algebraic_dependence_evaluation.homogeneous_eval_scalar_mul a, pow_mul, pow_mul _ p, ← mul_assoc, ← mul_pow, t2, mul_pow, mul_assoc]⟩
  have it : ∀ k f, poly_degree_bound_structure D Γ 1 (p * k) f → Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) fun y => rational_theta_series (M * (3 * d)) (τ y) :=
    fun k f a => lagrange_interp_poly (up n0) vec_concat (by
      simp only [scale_invariance_main_reduction_assembly]
      exact (fg D _ _ p _ (trace_sequence D τ M b 𝒥) s L₂ p0 (fun i => by
        simpa only [mul_one, pow_one, map_pow, MvPolynomial.eval_X, scale_invariance_main_reduction_assembly, trace_sequence] using property_embedding_monotone_in_R 1 (X (up n0 i) ^ (2 * b * 1))
          (MvPolynomial.isHomogeneous_X_pow _ _)) card_le_two_pow_T).2 Γ Y k f L a)
  have ir := descent_approximation_framework.filtered_ring_approximation.divisor_x_is_variable le_H_plus_one_times_pi D
  obtain ⟨Δ, hd⟩ := determinant_existence inverse_determinant_scalar s ir L₂ (mul_pos two_pos index_three) p0 hz (nz _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V) vec_concat property_embedding_monotone_in_R
  intro z
  have combined_gauge_map : ∀ {σ : Type} [Fintype σ] (w : σ → ℕ) (u : vec_2 D.n ℝ → σ → ℂ) (ι : _ → σ), (∀ y, u y ∘ ι = z y) → (∀ o, D.smooth_decay_condition (u · o)) →
      IsDomain (PerfectoidData D.X w u) ∧ ContinuousOn u D.X ∧ ∀ y ∈ D.X, matrix_inverse_data D.X u ι y fun v => scaled_y0 D β (cd y + v) := fun w u ι e a =>
    ⟨weighted_eval_range_is_domain (fun _ _ P P' _ _ o => ir _ _ (smoothness_elimination_density.K.mvPoly_eval_analytic (RingHom.id ℂ) a P) (smoothness_elimination_density.K.mvPoly_eval_analytic (RingHom.id ℂ) a P') fun y m =>
      (map_mul (eval (u y)) P P').symm.trans (o y m)) ⟨_, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V⟩, continuousOn_pi.2 fun o => c.matrix_content (a o), fun y m =>
      have o : cd y + 0 ∈ saturation_set D β := by simpa using (c.inv y m).1
      ⟨by simpa using (c.inv y m).2, ((continuous_const_add _).continuousAt.eventually_mem (c.op.mem_nhds o)).mono fun v q => (c.mem _ q).1,
        fun i => AnalyticAt.comp (f := (cd y + ·)) (c.analytic (a i) _ o) (analyticAt_const.add analyticAt_id), by
          simp only [e]; exact im y m⟩⟩
  refine ⟨fun y m => ?_, fun k f a => ⟨it k f a, ?_⟩⟩
  · obtain ⟨T, t, h0⟩ := evaluated_family_in_kernel y m
    obtain ⟨_, wronskian_growth_bound, ch⟩ := combined_gauge_map 1 z id (fun _ => rfl) hz
    have smul_zero_is_zero : e7_structure D.X 1 z id (4 ^ g) (∏ i ∈ T, X i) := fun ε e0 => (element_p_is_regular T t ε e0).imp fun K k => ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m l
      let ⟨σ, _, eta2_over_eta3_cubed, _⟩ := mv γ g1 y' (k.1 o)
      ⟨y', o, σ, g2 ▸ eta2_over_eta3_cubed.trans (composition_with_inclusion (w := 1) (u := z) (ι := id) (fun _ => rfl) σ y').symm⟩⟩
    rw [← algebraic_dependence_evaluation.variety_as_common_zeros]
    refine local_analytic_parametrization_near_nonzero wronskian_growth_bound nz (hh T t) smul_zero_is_zero (local_data_update (ι := id) (fun _ => rfl) wronskian_growth_bound nz (hh T t) smul_zero_is_zero fl (by positivity) hd (fun T _ => smoothness_elimination_density.A.gen T)
      fun y m => ⟨_, ch y m⟩) m h0 (ch y m) fun x o e => ?_
    obtain ⟨γ, g1, rfl, g2⟩ := sz x y o m e
    have eta2_over_eta3_cubed := fun y => matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset (y := y) (gamma_in_level3_implies_L_property (L.1 g1))
    refine ⟨fun v => cd (multiplicative_action_instance γ v) - cd (multiplicative_action_instance γ x), tendsto_sub_nhds_zero_iff.2 (c.cc.comp
      (continuous_const.matrix_mulVec continuous_id).continuousOn eta2_over_eta3_cubed x o), fun v a => ?_⟩
    rw [add_sub_cancel, (c.inv _ (eta2_over_eta3_cubed v a)).2]
    exact (g2 v a).imp fun _ b => ⟨b.1, b.2.1⟩
  obtain ⟨T, t, h0⟩ := evaluated_family_in_kernel _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V
  obtain ⟨u, e1, e2⟩ : ∃ u : vec_2 D.n ℝ → Option _ → ℂ, (fun y => f y / 𝒥 y ^ k) = (u · none) ∧ z = (u · ∘ some) :=
    ⟨fun y o => o.elim (f y / 𝒥 y ^ k) (z y), rfl, rfl⟩
  have g_inverse_lipschitz := fun y => (congrFun e2 y).symm
  obtain ⟨_, wronskian_growth_bound, ch⟩ := combined_gauge_map (option_degree_weight (2 * b * k)) u some g_inverse_lipschitz fun o => o.rec (e1 ▸ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.division_preserves_membership (equivariant_function_characterization_filtered_ring_approximation.1 a).1.1 coefficient_true_branch.jet_implies.1 vec_concat k) fun i =>
    (funext fun y => congrFun (g_inverse_lipschitz y) i : (u · (some i)) = _) ▸ hz i
  have pi := composition_with_inclusion (w := option_degree_weight (2 * b * k)) (u := u) (ι := some) fun _ => rfl
  have mu : ∀ γ ∈ Γ, projector_pair_structure D p b τ 𝒥 (M * (3 * d)) γ → ∀ y ∈ D.X, ∃ σ, u (multiplicative_action_instance γ y) = analytic_path_structure (option_degree_weight (2 * b * k)) u (σ, y) := fun γ o v y m =>
    (fn k f γ y v o a m).imp fun σ e => funext fun i => i.rec ((congrFun e1 _).symm.trans (e.2.2.trans (congrArg _ (congrFun e1 y))))
      (congrFun ((g_inverse_lipschitz _).trans (e.2.1.trans ((pi σ y).trans (congrArg _ (g_inverse_lipschitz y))).symm)))
  have all : ∀ T, W.weighted_homogeneous_constructions.compatible_subring_structure T → (∀ i, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition D.X (option_degree_weight (2 * b * k)) u (X (some i)) ∈ T) → ∀ x, x ∈ T := fun T t o => smoothness_elimination_density.A.gen T fun i =>
    i.rec (special_set_implies_condition (a := 1) (k := 2 * b * k) (fun i => MvPolynomial.isWeightedHomogeneous_X ℂ _ (some i))
      ((one_mul (2 * b * k)).symm ▸ MvPolynomial.isWeightedHomogeneous_X ℂ _ none) (by
        have : Int D.X Set.univ _ _ z := it k f a
        rw [e1, e2] at this
        simp only [MvPolynomial.eval_X]
        exact this) t o) o
  have nu : ∀ y ∈ D.X, u y ∘ some ≠ 0 := fun y m => (g_inverse_lipschitz y).trans_ne (nz y m)
  have proper_subgroup_existence := local_data_update (w := option_degree_weight (2 * b * k)) (ι := some) (fun _ => rfl) wronskian_growth_bound nu (hh T t) (fun ε e0 => (element_p_is_regular T t ε e0).imp fun K k =>
    ⟨k.1, k.2.1, fun y m l =>
      let ⟨y', o, γ, g1, g2⟩ := k.2.2 y m (by rwa [g_inverse_lipschitz] at l)
      ⟨y', o, g2 ▸ mu γ g1.1 (mv γ g1) y' (k.1 o)⟩⟩) fl (by positivity) (e2.subst (motive := fun z => filtered_ring_structure_witt_verschiebung_filtration D.X 1 z (derivation_as_end D) Δ) hd) all
      fun y m => ⟨_, ch y m⟩
  simp only [congrFun e1, ← g_inverse_lipschitz]
  refine coeff_is_integral all matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V (by rwa [g_inverse_lipschitz]) ?_
  rintro _ ⟨y, m, s, rfl⟩ x' o v e
  obtain ⟨y', m', s', rfl⟩ := proper_subgroup_existence x' o (e ▸ v)
  replace e := (pi s' y').symm.trans (e.trans (pi s y))
  have s0 : s ≠ 0 := fun o => v ((congrArg (eval · _) (pi s y)).trans (by
    rw [algebraic_dependence_evaluation.homogeneous_eval_scalar_mul (hh T t), o, zero_pow (by positivity), zero_mul]))
  have s1 : s' ≠ 0 := left_ne_zero_of_smul (e.trans_ne (smul_ne_zero s0 (nu y m)))
  obtain ⟨γ, g1, rfl, g2⟩ := sz y y' m m' ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, show z y' = _ • z y by
    rw [← g_inverse_lipschitz, ← g_inverse_lipschitz, mul_smul, ← e, inv_smul_smul₀ s1]⟩
  obtain ⟨σ, eta2_over_eta3_cubed⟩ := mu γ g1 g2 y m
  rw [eta2_over_eta3_cubed, pi, smul_smul] at e
  funext o
  rw [eta2_over_eta3_cubed, analytic_path_structure, ← mul_assoc, ← mul_pow, smul_left_injective ℂ (nu y m) e]
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
