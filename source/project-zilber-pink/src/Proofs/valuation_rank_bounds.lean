import Proofs.lifting_approximation_conditions

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.E.pair_correlation_complexity
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)

private theorem valuation_lift_bound {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.field_data t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → witt_vector_over_Zp S.p) (T : Finset ι)
    (homogeneous_component_preserved_under_move : ∀ d (c : ℝ), c ≤ ∑ β ∈ gen_set_at_j dep T, (S.P.A + S.P.Δ - 3 - unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.indicator_vec d β) →
      (S.m.a.G.sub_2 {d}).sub_map_by_endomorphism (predicate_from_base_condition S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : graded_ideal_witt_constructions.spanning_communicator_condition dep}
    (ha : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p (graded_ideal_witt_constructions.coefficients_small_mod_p T) a ≤
      θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) {J : S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (left_kernel_of_one_minus_eps : J ∈ graded_ideal_witt_constructions.span_power S.p (peirce_condition S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.indicator_vec + β.1.2)) :
    (S.div_nat_map t).sub_map_by_endomorphism (graded_ideal_witt_constructions.val (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((gen_set_at_j dep T).card * S.P.A - θ)) := by
  rw [Sub.sub_map_by_endomorphism_mul, Sub.sub_map_by_endomorphism_mul]
  refine (Sub.monotone_in_sub_submodule_rank_support _ ((Sub.monotone_in_sub_submodule_rank_support J (S.valuation_rho_bound a t)).trans (S.valuation_bound_shifted_set left_kernel_of_one_minus_eps _))).trans ?_
  refine S.m.a.G.seminorm_sub_le_add ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine homogeneous_component_preserved_under_move _ _ ?_
  have reindex_valuation : ∀ β ∈ gen_set_at_j dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.height_data_distance (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.indicator_vec + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (valuation_counting_bounds.prime_positive S) _)).2 (by exact_mod_cast hw β)
    linarith [valuation_counting_bounds.weight_add_decomposition S d w β, (valuation_counting_bounds.weight_two_sided_bound_valuation_counting_bounds_3 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum reindex_valuation)
  rw [← hs, valuation_counting_bounds.weighted_sum_expansion_valuation_counting_bounds] at ha
  simp only [← valuation_counting_bounds.evaluation_of_truncated_monomial, valuation_counting_bounds.sum_indicator_mul_eq_finset_sum] at ha
  have card : ((gen_set_at_j dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.delta_at_least_eight]) (by linarith [S.delta_at_least_eight])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem linear_map_image_bound {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.field_data t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → witt_vector_over_Zp S.p} {e : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (positive_valuation_set S.p) dep}
    (T : Finset ι) (θ : ℝ) (pred_trace : valuation_approximation_property_algebraic_number_theory_minkowski S.indicator_vec S.m.a.T S.h.ϱ e x)
    (homogeneous_component_preserved_under_move : ∀ d (c : ℝ), c ≤ ∑ β ∈ gen_set_at_j dep T, (S.P.A + S.P.Δ - 3 - unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.indicator_vec d β) →
      (S.m.a.G.sub_2 {d}).sub_map_by_endomorphism (predicate_from_base_condition S.m.a.T x) ≤ S.m.lift (Y c)) :
    (graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_3 S.p dep (peirce_condition S.p) (graded_ideal_witt_constructions.coefficients_small_mod_p T)
        (θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).map (LinearMap.mulLeft (peirce_condition S.p) e) ≤
      valuation_counting_bounds.exists_subalgebra_with_measure_equality S t (S.m.lift (S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (valuation_counting_bounds.restrict_support_le_submodule_valuation_counting_bounds_3 fun a ha => ?_)
  obtain ⟨J, left_kernel_of_one_minus_eps, err⟩ := pred_trace
  have main := (valuation_lift_bound S h x T homogeneous_component_preserved_under_move ha left_kernel_of_one_minus_eps).trans (valuation_counting_bounds.lift_monotone_join _)
  have small := (valuation_counting_bounds.bound_N_times_T_inv err ((S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P))
  rw [← Sub.sub_map_by_endomorphism_mul] at small
  have total := (Sub.sub_map_by_endomorphism_add_le _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem rank_bound_by_lift {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.field_data t C₀) {y : ι → witt_vector_over_Zp S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : lift_data_structure S y T Y) (θ : ℝ) :
    S.minimal_sub_object t (graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (positive_valuation_set S.p) S.P.N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (positive_valuation_set S.p) y (graded_ideal_witt_constructions.coefficients_small_mod_p T)
        (θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ))) ≤
      S.sub_with_lift t (S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) := by
  obtain ⟨x, e, lifting_bound, tr, mv⟩ := hY.move
  rw [← lifting_bound.2 _ S.N_leq_p]
  refine smul_submodule_le_iff_unitary_approximation_setup_3.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.height_bound_via_equivariant_map h φ le_sup_right (linear_map_image_bound S h T θ tr mv hφ)

private theorem monotone_in_theta {y : ι → witt_vector_over_Zp S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : lift_data_structure S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (positive_valuation_set S.p) S.P.N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (positive_valuation_set S.p) y (graded_ideal_witt_constructions.coefficients_small_mod_p T) θ) ≤
      graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (positive_valuation_set S.p) S.P.N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (positive_valuation_set S.p) y (graded_ideal_witt_constructions.coefficients_small_mod_p T) θ') := by
  obtain ⟨x, e, lifting_bound, -⟩ := hY.move
  rw [← lifting_bound.2 _ S.N_leq_p, ← lifting_bound.2 _ S.N_leq_p]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrank_formula (y : ι → witt_vector_over_Zp S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (peirce_condition S.p) (graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (positive_valuation_set S.p) S.P.N
        (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (positive_valuation_set S.p) y (graded_ideal_witt_constructions.coefficients_small_mod_p T) θ)) : ℝ) =
      valuation_counting_bounds.finsupp_of_tuple S (fun β => Z_F_family (gen_set_at_j dep T) β) θ := by
  rw [graded_ideal_witt_constructions.finrank_eq_counting_upper_bound, valuation_counting_bounds.finsupp_of_tuple]
  simp only [valuation_counting_bounds.evaluation_of_truncated_monomial]
  exact congrArg (fun s : Set (graded_ideal_witt_constructions.spanning_communicator_condition dep) => (s.ncard : ℝ))
    (Set.ext fun a => (valuation_counting_bounds.x_in_eigenspace S _ θ a).symm)

private theorem rank_difference_bound_algebraic_number_theory_minkowski {y : ι → witt_vector_over_Zp S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : lift_data_structure S y T Y)
    (θ : ℝ) : theta_log_map (S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) ≤
      (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (structure_morphism (fun β => Z_F_family (gen_set_at_j dep T) β)
        (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact valuation_counting_bounds.measure_difference_upper_bound_valuation_counting_bounds_3 S.X S.P (by linarith [S.delta_at_least_eight]) _ _ θ

theorem main_result_49 : main_theorem_hypotheses_algebraic_number_theory_minkowski_3 := by
  intro h_intro_var_5 h_count count_common_support_bool ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := valuation_counting_bounds.weighted_count_nonneg hT
  have wide : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 1 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ with h_theta_4
  set Z := S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P with one_point_weighted_sum_probabilistic_independence_bounds
  set b := fun c : ℝ => graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (positive_valuation_set S.p) S.P.N
    (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (positive_valuation_set S.p) y (graded_ideal_witt_constructions.coefficients_small_mod_p T) c) with hb
  have below : S.minimal_sub_object t (b θ') ≤ S.sub_with_lift t Z := rank_bound_by_lift S h hY θ
  have volume_mono : S.minimal_sub_object t (b θ') ≤ S.minimal_sub_object t (b θ) :=
    valuation_counting_bounds.valuation_submodule_monotone_valuation_counting_bounds S t (monotone_in_theta S hY (show θ' ≤ θ by linarith))
  have three_way_shifted_sum := valued_lattice.edist_triangle_inequality (S.sub_with_lift t Z) (S.minimal_sub_object t (b θ')) (S.minimal_sub_object t (b θ))
  rw [valued_lattice.dist_comm_modular_lattice_metric_3 _ (S.minimal_sub_object t (b θ')), valued_lattice.dist_of_le below, valued_lattice.dist_of_le volume_mono] at three_way_shifted_sum
  simp only [val_unfold, valuation_counting_bounds.valuation_submodule_finrank_multiplicative, hb, finrank_formula] at three_way_shifted_sum
  have len := (abs_le.1 (h_intro_var_5 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.leq_M))).2
  have extended_ideal_generator := rank_difference_bound_algebraic_number_theory_minkowski S hY θ
  have flat := (abs_le.1 (valuation_counting_bounds.gaussian_integral_approx S (fun β => Z_F_family (gen_set_at_j dep T) β)
    (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ))).2
  have cut := (valuation_counting_bounds.counting_monotone_in_c_and_N S _ (c := θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_count dep S _ θ' hτ)
  have low := valuation_counting_bounds.counting_upper_with_scaling h hτ θ'
  have high := count_common_support_bool dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : total_bound (count_in_set dep) C₀ * S.P.ε * S.X.p_adic_prime_nonzero S.P = sum_of_bounds (count_in_set dep) C₀ * S.P.ε * S.X.p_adic_prime_nonzero S.P +
      20 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.ε * S.X.p_adic_prime_nonzero S.P + scaled_exp_8b_alt (count_in_set dep) * S.P.ε * S.X.p_adic_prime_nonzero S.P +
      bound_with_abs_C0 (count_in_set dep) C₀ * S.P.ε * S.X.p_adic_prime_nonzero S.P + 2 * (2 * |C₀| * S.P.ε * S.X.p_adic_prime_nonzero S.P) := by
    simp only [total_bound, bounded_height_framework.E.pair_correlation_complexity.count_in_set]; ring
  show _ ≤ total_bound (count_in_set dep) C₀ * S.P.ε * S.X.p_adic_prime_nonzero S.P
  rw [split]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski
