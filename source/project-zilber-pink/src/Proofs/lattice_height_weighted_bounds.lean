module

public import Proofs.subobject_measure_approximation
import Proofs.valuation_counting_bounds_3

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}


namespace full_setup_structure
variable (S : full_setup_structure dep)
theorem polytope_bounded_by_extremes (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ S.omega_sub_with_z z T θ ∧ S.omega_sub_with_z z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.leq_M⟩
theorem lattice_invariant_weighted_sandwich (ω : ι → ℝ≥0) (γ : ℝ) : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ S.omega_sub_with_weights ω γ ∧ S.omega_sub_with_weights ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.leq_M⟩
theorem height_bound_via_equivariant_map {t C₀} (h : S.field_data t C₀) (φ : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (peirce_condition S.p) dep)
    {Z : S.Ω.Sub Unit} (one_point_weighted_sum_probabilistic_independence_bounds : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z)
    (hφ : (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.div_nat_map t).vec_single_of_vanishing (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.sub_with_lift t Z := by
  have hk : φ - ∑ a, S.h.bas.equivFun (S.h.π S.P.N φ) a • MvPolynomial.monomial a.1 1 ∈
      LinearMap.ker (S.h.π S.P.N) := by
    simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, ← S.h.ad_action_injective_on_basis,
      S.h.bas.sum_equivFun, sub_self]
  rw [S.h.dist.ker _ S.N_leq_p] at hk
  exact valuation_counting_bounds.valuation_of_monomial_combination_valuation_counting_bounds_3 ((Submodule.sub_mem_iff_right _
    (show φ ∈ valuation_counting_bounds.exists_subalgebra_with_measure_equality S t (S.m.lift Z) from hφ)).1
    ((show (S.div_nat_map t).sub_map_by_endomorphism (S.h.ϱ _) ≤ _ from valuation_counting_bounds.ideal_le_valuation_submodule h hk).trans
      (S.m.mono one_point_weighted_sum_probabilistic_independence_bounds)))
private theorem submodule_height_bound_frobenius_weighted_sandwich {t C₀} (h : S.field_data t C₀)
    {U : Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (peirce_condition S.p) dep)}
    {Z : S.Ω.Sub Unit} (one_point_weighted_sum_probabilistic_independence_bounds : S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P ≤ Z) (hU : U ≤ valuation_counting_bounds.exists_subalgebra_with_measure_equality S t (S.m.lift Z)) :
    S.minimal_sub_object t (U.map (S.h.π S.P.N)) ≤ S.sub_with_lift t Z :=
  smul_submodule_le_iff_unitary_approximation_setup_3.2 <| by rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact S.height_bound_via_equivariant_map h φ one_point_weighted_sum_probabilistic_independence_bounds (hU hφ)
theorem shifted_lattice_height_bound {t C₀} (h : S.field_data t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.minimal_sub_object t (S.submodule_from_z_T_theta z T (θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)) ≤
      S.sub_with_lift t (S.omega_sub_with_z z T θ) := by
  rw [full_setup_structure.submodule_from_z_T_theta, ← S.h.dist.lifting_bound _ S.N_leq_p]
  exact S.submodule_height_bound_frobenius_weighted_sandwich h (S.polytope_bounded_by_extremes z T θ).1 (valuation_counting_bounds.mul_left_map_le_valuation_submodule h z T θ)
theorem weighted_height_bound {t C₀} (h : S.field_data t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    S.minimal_sub_object t (S.submodule_from_weights_gamma ω γ) ≤ S.sub_with_lift t (S.omega_sub_with_weights ω γ) := by
  rw [full_setup_structure.submodule_from_weights_gamma, ← S.h.dist.tail_span _ S.N_leq_p (fun l => ω l) fun l => (ω l).coe_nonneg]
  exact S.submodule_height_bound_frobenius_weighted_sandwich h (S.lattice_invariant_weighted_sandwich ω γ).1 (valuation_counting_bounds.entropy_bound_via_lift h ω γ)
theorem lattice_count_upper_bound (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    theta_log_map (S.omega_sub_with_z z T θ) - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) ≤ (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real
      (S.P.second_component_in_G (structure_morphism (fun β => Z_F_family (gen_set_at_j dep T) β)
        (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) S.P.N)) :=
  valuation_counting_bounds.measure_difference_upper_bound_valuation_counting_bounds_3 S.X S.P (by linarith [S.delta_at_least_eight]) (fun β => z β.1.1) (gen_set_at_j dep T) θ
theorem weighted_count_upper_bound_frobenius_weighted_sandwich (ω : ι → ℝ≥0) (γ : ℝ) : theta_log_map (S.omega_sub_with_weights ω γ) - theta_log_map (S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P) ≤
    S.X.p_adic_prime_nonzero S.P - (shifted_finsupp_construction (alg_hom_rename dep) S.κ).real (S.P.second_component_in_G (structure_morphism (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  valuation_counting_bounds.measure_difference_upper_bound_t S.X S.P (fun β => ω β.1.1) γ
end full_setup_structure
theorem bound_on_pair_distance_via_condition (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.field_data t C₀ → ∀ z T θ,
    (gen_set_at_j dep T).Nonempty →
    valued_lattice.D1_lt_d (S.sub_with_lift t (S.omega_sub_with_z z T θ)) (S.minimal_sub_object t (S.submodule_from_z_T_theta z T θ)) ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := transform_measure_approximation dep C₀
  obtain ⟨C₂, hC₂, min_remainder⟩ := valuation_counting_bounds.threshold_exists dep
  obtain ⟨C₃, nd_coeff_result, count⟩ := valuation_counting_bounds.scaled_counting_lower_bound dep C₀
  refine ⟨C₁ + 20 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + C₂ + C₃ + 4 * |C₀|, ε₁, by positivity,
    hε₁, fun S hS t ht z T θ hT => ?_⟩
  have h0 := Nat.cast_nonneg (α := ℝ) (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep))
  have hb := le_mul_of_one_le_right h0 (show 1 ≤ S.P.Δ by linarith [S.delta_at_least_eight])
  have wt := valuation_counting_bounds.weighted_count_nonneg hT
  obtain ⟨θ', h_theta_4⟩ : ∃ θ', θ' = θ - 3 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ := ⟨_, rfl⟩
  have low := S.shifted_lattice_height_bound ht z T θ
  rw [← h_theta_4] at low
  have e1 := dist_of_le low
  have e2 := (valued_lattice.dist_comm_modular_lattice_metric_3 _ _).trans (dist_of_le (valuation_counting_bounds.valuation_submodule_monotone_valuation_counting_bounds S t
    (valuation_counting_bounds.weighted_count_monotone_in_threshold S z T (show θ' ≤ θ by linarith))))
  rw [valuation_counting_bounds.valuation_submodule_finrank_multiplicative, valuation_counting_bounds.finrank_equals_weighted_count] at e1
  rw [valuation_counting_bounds.valuation_submodule_finrank_multiplicative, valuation_counting_bounds.valuation_submodule_finrank_multiplicative, valuation_counting_bounds.finrank_equals_weighted_count,
    valuation_counting_bounds.finrank_equals_weighted_count] at e2
  have m : valuation_counting_bounds.int_to_real_add_hom S (fun β => Z_F_family (gen_set_at_j dep T) β)
      (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ) S.P.N ≤ _ :=
    (valuation_counting_bounds.counting_monotone_in_c_and_N S _ (by linarith) (by linarith)).trans (min_remainder S _ θ' wt)
  linarith [valued_lattice.edist_triangle_inequality (S.sub_with_lift t (S.omega_sub_with_z z T θ)) (S.minimal_sub_object t (S.submodule_from_z_T_theta z T θ'))
      (S.minimal_sub_object t (S.submodule_from_z_T_theta z T θ)),
    abs_le.1 (hc S hS t ht _ (S.polytope_bounded_by_extremes z T θ).1 (S.polytope_bounded_by_extremes z T θ).2), S.lattice_count_upper_bound z T θ,
    abs_le.1 (valuation_counting_bounds.gaussian_integral_approx S (fun β => Z_F_family (gen_set_at_j dep T) β)
      (θ + Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) * S.P.Δ)),
    valuation_counting_bounds.counting_upper_with_scaling ht wt θ', count S t ht _ θ θ' wt (by linarith)]
theorem bound_on_pair_distance_with_weights (dep : ι → ℕ) (C₀ : ℝ) : uniformly_eventually_holds_unitary_approximation_setup dep fun S C => ∀ t, S.field_data t C₀ →
    ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, 1 / 2 ≤ ω β.1.1) →
    valued_lattice.D1_lt_d (S.sub_with_lift t (S.omega_sub_with_weights ω γ)) (S.minimal_sub_object t (S.submodule_from_weights_gamma ω γ)) ≤ C * S.P.ε * S.X.p_adic_prime_nonzero S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := transform_measure_approximation dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, tot⟩ := graph_inl_surjective dep C₀
  obtain ⟨C₃, nd_coeff_result, count⟩ := valuation_counting_bounds.scaled_counting_lower_bound dep C₀
  refine ⟨C₁ + 20 * Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) + C₂ + C₃, min ε₁ ε₂, by positivity,
    lt_min hε₁ hε₂, fun S hS t ht ω γ hω hβ => ?_⟩
  obtain ⟨β, hβ⟩ := hβ
  have h1 : (1 : ℝ) ≤ Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨β⟩)
  have hb := le_mul_of_one_le_right (zero_le_one.trans h1) (show 1 ≤ S.P.Δ by linarith [S.delta_at_least_eight])
  have wt : valuation_counting_bounds.p_adic_condition fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (ω β.1.1 : ℝ) :=
    ⟨fun _ => ⟨(ω _).coe_nonneg, by exact_mod_cast hω _⟩, β, by exact_mod_cast hβ⟩
  rw [dist_of_le (S.weighted_height_bound ht ω γ), valuation_counting_bounds.valuation_submodule_finrank_multiplicative]
  linarith [abs_le.1 (hc S (hS.trans (min_le_left ..)) t ht _ (S.lattice_invariant_weighted_sandwich ω γ).1
      (S.lattice_invariant_weighted_sandwich ω γ).2), S.weighted_count_upper_bound_frobenius_weighted_sandwich ω γ,
    abs_le.1 (valuation_counting_bounds.gaussian_integral_approx S (fun β => ω β.1.1) (γ - 1)),
    abs_le.1 (tot S (hS.trans (min_le_right ..)) t ht), count S t ht _ γ (γ - 1) wt (by linarith),
    mul_le_mul_of_nonneg_right (valuation_counting_bounds.cardinality_bound_finrank_plus_weighted S ω γ) (rank_nonneg_matrix_rank_submodule (S.div_nat_map t))]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
