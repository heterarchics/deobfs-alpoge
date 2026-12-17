import Proofs.lifting_approximation_conditions

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.E.pair_correlation_complexity
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : full_setup_structure dep)

private theorem valuation_lift_bound {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.span_relation_weighted_sum_generators t C₀)
    {Y : ℝ → S.Ω.Sub Unit} (x : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → witt_vector_over_Zp S.p) (T : Finset ι)
    (homogeneous_component_preserved_under_move : ∀ d (c : ℝ), c ≤ ∑ β ∈ gen_set_at_j dep T, (S.P.A + S.P.Δ - 3 - unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.generator_difference d β) →
      (S.m.a.G.sub_2 {d}).map_algEndo (option_elim_selector S.m.a.T x) ≤ S.m.lift (Y c))
    {θ : ℝ} {a : graded_ideal_witt_constructions.grid_index_type dep}
    (ha : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions S.p (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) a ≤
      θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) {J : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (left_kernel_of_one_minus_eps : J ∈ graded_ideal_witt_constructions.meet_step_sub S.p (alg_closure_zmod_p_unitary_approximation_setup S.p) (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T
      fun w => ∀ β, w β ≤ 2 * S.p ^ (S.generator_difference + β.1.2)) :
    (S.stab_sup_pi t).map_algEndo (graded_ideal_witt_constructions.val (dep := graded_ideal_witt_constructions.shifted_j dep) S.m.a.T x * J *
        S.h.ϱ (MvPolynomial.monomial a 1)) ≤ S.m.lift (Y ((gen_set_at_j dep T).card * S.P.A - θ)) := by
  rw [Sub.map_algEndo_mul, Sub.map_algEndo_mul]
  refine (Sub.sub_map_le_of_le _ ((Sub.sub_map_le_of_le J (S.valuation_bound_by_translated_set a t)).trans (S.valuation_bound_from_relation_frobenius_weighted_sandwich left_kernel_of_one_minus_eps _))).trans ?_
  refine S.m.a.G.sub_map_sub_le ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine homogeneous_component_preserved_under_move _ _ ?_
  have compose_phi_with_projection : ∀ β ∈ gen_set_at_j dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.height_data_distance (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.generator_difference + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (valuation_counting_bounds.prime_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [valuation_counting_bounds.weight_add_decompose S d w β, (valuation_counting_bounds.weight_two_sided_bound_valuation_counting_bounds_2 h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum compose_phi_with_projection)
  rw [← hs, valuation_counting_bounds.weight_decompose_as_singleton_sum] at ha
  simp only [← valuation_counting_bounds.truncation_coefficient_identity, valuation_counting_bounds.sum_indicator_weight_eq_finset_sum] at ha
  have card : ((gen_set_at_j dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.delta_at_least_eight]) (by linarith [S.delta_at_least_eight])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private theorem linear_map_image_bound {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.span_relation_weighted_sum_generators t C₀)
    {Y : ℝ → S.Ω.Sub Unit} {x : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → witt_vector_over_Zp S.p} {e : graded_ideal_witt_constructions.computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) dep}
    (T : Finset ι) (θ : ℝ) (pred_trace : valuation_approximation_property_algebraic_number_theory_minkowski S.generator_difference S.m.a.T S.h.ϱ e x)
    (homogeneous_component_preserved_under_move : ∀ d (c : ℝ), c ≤ ∑ β ∈ gen_set_at_j dep T, (S.P.A + S.P.Δ - 3 - unitary_approximation_setup.height_data_distance S.p (alg_hom_rename dep) S.generator_difference d β) →
      (S.m.a.G.sub_2 {d}).map_algEndo (option_elim_selector S.m.a.T x) ≤ S.m.lift (Y c)) :
    (graded_ideal_witt_constructions.weight_le_submodule_graded_ideal_witt_constructions_3 S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T)
        (θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)).map (LinearMap.mulLeft (alg_closure_zmod_p_unitary_approximation_setup S.p) e) ≤
      valuation_counting_bounds.valuation_submodule_valuation_counting_bounds_2 S t (S.m.lift (S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P)) := by
  refine Submodule.map_le_iff_le_comap.2 (valuation_counting_bounds.restrict_support_le_submodule_valuation_counting_bounds_2 fun a ha => ?_)
  obtain ⟨J, left_kernel_of_one_minus_eps, err⟩ := pred_trace
  have main := (valuation_lift_bound S h x T homogeneous_component_preserved_under_move ha left_kernel_of_one_minus_eps).trans (valuation_counting_bounds.lift_submodule_inequality _)
  have small := (valuation_counting_bounds.valuation_le_lift_distinguished err ((S.stab_sup_pi t).map_algEndo (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P))
  rw [← Sub.map_algEndo_mul] at small
  have total := (Sub.map_algEndo_add_le _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

private theorem rank_bound_by_lift {t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ} {C₀ : ℝ} (h : S.span_relation_weighted_sum_generators t C₀) {y : ι → witt_vector_over_Zp S.p}
    {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : lift_data_structure S y T Y) (θ : ℝ) :
    S.submodule_from_submodule t (graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) S.P.N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) y (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T)
        (θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ))) ≤
      S.sub_with_lift t (S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P) := by
  obtain ⟨x, e, lifting_bound, tr, mv⟩ := hY.move
  rw [← lifting_bound.2 _ S.N_leq_prime]
  refine smul_submodule_le_iff_unitary_approximation_setup_2.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.submodule_rank_bound_frobenius_weighted_sandwich h φ le_sup_right (linear_map_image_bound S h T θ tr mv hφ)

private theorem monotone_in_theta {y : ι → witt_vector_over_Zp S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : lift_data_structure S y T Y)
    {θ θ' : ℝ} (hθ : θ ≤ θ') :
    graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) S.P.N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) y (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) θ) ≤
      graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) S.P.N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) y (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) θ') := by
  obtain ⟨x, e, lifting_bound, -⟩ := hY.move
  rw [← lifting_bound.2 _ S.N_leq_prime, ← lifting_bound.2 _ S.N_leq_prime]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans hθ))

private theorem finrank_formula (y : ι → witt_vector_over_Zp S.p) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) S.P.N
        (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) y (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) θ)) : ℝ) =
      valuation_counting_bounds.complexity_card_filter S (fun β => finset_sum_zf (gen_set_at_j dep T) β) θ := by
  rw [graded_ideal_witt_constructions.finrank_bounded_with_threshold, valuation_counting_bounds.complexity_card_filter]
  simp only [valuation_counting_bounds.truncation_coefficient_identity]
  exact congrArg (fun s : Set (graded_ideal_witt_constructions.grid_index_type dep) => (s.ncard : ℝ))
    (Set.ext fun a => (valuation_counting_bounds.mem_ball_iff_series_lt S _ θ a).symm)

private theorem rank_difference_bound_algebraic_number_theory_minkowski {y : ι → witt_vector_over_Zp S.p} {T : Finset ι} {Y : ℝ → S.Ω.Sub Unit} (hY : lift_data_structure S y T Y)
    (θ : ℝ) : log_cubed_bound (S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P) - log_cubed_bound (S.X.computable_with_exp_bound S.P) ≤
      (product_gaussian_measure (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (constrained_simplex (fun β => finset_sum_zf (gen_set_at_j dep T) β)
        (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) S.P.N)) := by
  rw [hY.len]
  exact valuation_counting_bounds.measure_difference_upper_bound_valuation_counting_bounds_2 S.X S.P (by linarith [S.delta_at_least_eight]) _ _ θ

theorem main_result_19 : main_theorem_hypotheses_algebraic_number_theory_minkowski_3 := by
  intro h_intro_var_4 h_count count_both_true_false ι _ _ dep C₀ S hε t h y T Y θ hT hY
  have hτ := valuation_counting_bounds.weighted_count_nonempty_bound_applied hT
  have wide : (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * 1 ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.delta_at_least_eight]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ with h_theta_2
  set Z := S.X.M S.P ⊓ Y ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P with morphism_evaluation_at_points
  set b := fun c : ℝ => graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) S.P.N
    (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 S.p) y (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) c) with hb
  have below : S.submodule_from_submodule t (b θ') ≤ S.sub_with_lift t Z := rank_bound_by_lift S h hY θ
  have volume_mono : S.submodule_from_submodule t (b θ') ≤ S.submodule_from_submodule t (b θ) :=
    valuation_counting_bounds.submodule_volume_monotone S t (monotone_in_theta S hY (show θ' ≤ θ by linarith))
  have triangular_map := valued_lattice.triangle_inequality_relation (S.sub_with_lift t Z) (S.submodule_from_submodule t (b θ')) (S.submodule_from_submodule t (b θ))
  rw [valued_lattice.dist_comm_modular_lattice_metric_2 _ (S.submodule_from_submodule t (b θ')), valued_lattice.dist_eq_rank_sub below, valued_lattice.dist_eq_rank_sub volume_mono] at triangular_map
  simp only [val_unfold, valuation_counting_bounds.volume_finrank_product, hb, finrank_formula] at triangular_map
  have len := (abs_le.1 (h_intro_var_4 dep C₀ S hε t h Z le_sup_right (sup_le inf_le_left S.x_bound_le_m))).2
  have extract_node_data := rank_difference_bound_algebraic_number_theory_minkowski S hY θ
  have flat := (abs_le.1 (valuation_counting_bounds.measure_real_part_approximation S (fun β => finset_sum_zf (gen_set_at_j dep T) β)
    (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ))).2
  have cut := (valuation_counting_bounds.counting_function_monotone S _ (c := θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_count dep S _ θ' hτ)
  have low := valuation_counting_bounds.counting_weight_upper_bound h hτ θ'
  have high := count_both_true_false dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : total_bound (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P = sum_of_bounds (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P +
      20 * (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P + scaled_exp_8b_alt (count_in_set dep) * S.P.ε * S.X.relative_measure_of_cell_submodule S.P +
      bound_with_abs_C0 (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P + 2 * (2 * |C₀| * S.P.ε * S.X.relative_measure_of_cell_submodule S.P) := by
    simp only [total_bound, bounded_height_framework.E.pair_correlation_complexity.count_in_set]; ring
  show _ ≤ total_bound (count_in_set dep) C₀ * S.P.ε * S.X.relative_measure_of_cell_submodule S.P
  rw [split]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski
