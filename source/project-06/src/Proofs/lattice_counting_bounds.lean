import Proofs.seven_prop_conjunction
import Proofs.lifting_approximation_conditions

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup evaluation_continuity_factorization evaluation_continuity_factorization.main_theorem_framework

open E.pair_correlation_complexity in
theorem generalized_bounding_property_tower_exponent_height_bounds : main_theorem_statement_general :=
  have approximating_set : shifted_volume_bound := volume_growth_bound_implies_shifted_volume_bound hypothesis_a_volume_growth_bound
  have count : solution_count_bound := shifted_volume_bound_implies_solution_count_bound approximating_set
  have total : uniform_counting_error := counting_sandwich_implies_uniform_error (volume_growth_bound_implies_counting_volume_sandwich hypothesis_a_volume_growth_bound)
  have sub_with_lift : main_density_estimate_pair_correlation_complexity := implication_chain_to_main_density total (volume_approx_implies_lattice_index_error (volume_growth_bound_implies_volume_approximation_existence hypothesis_a_volume_growth_bound))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := main_result_conjunction_of_seven
  instance_main_theorem_framework h₃ (opaque_main_result_main_theorem_framework (trivial_proposition_instance_main_theorem_framework h₁ h₂ h₃ h₄ covering_family_existence_result lift_bound_inequality_result gl_lift_subring_meet_join_invariance frobenius_compatibility_existence)
    evaluation_compatibility_trivial s_eval_meets_bound is_main_theorem_framework
    (h₆ main_result_hypothesis_b (h₅ sub_with_lift approximating_set count) (theorem_E_main sub_with_lift approximating_set count) (theorem_E_secondary sub_with_lift total count) sub_with_lift total))

theorem existence_of_approximate_lattice_counting {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (kernel_nonzero : Nonempty ι)
    (not_indep_x : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : ultrafilter_data, s.A ≤ E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (w : G.almost_commutes_with_matrix dep → A → witt_vector_over_Zp p) {V : Type}
      (y : V → ι → witt_vector_over_Zp p), full_conditions_bundle ζ ξ (σ ^ 2) l → uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction (Matrix.of w) → E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a k * relative_ratio ξ Z w σ s ∧ ∀ x x' : boolean_formula (move_type ι V), x.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → x'.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) →
        expression_node_count x + expression_node_count x' ≤ k →
        |valued_lattice.rel (eval_step_composition ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (eval_step_composition ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relative_ratio ξ Z w σ s * normalized_eval_ratio p dep (s.N * σ) y x x'| ≤ 1 / k * relative_ratio ξ Z w σ s := by
  have hnum : E.pair_correlation_complexity.quantity_comparison_property := E.pair_correlation_complexity.main_result_3 E.pair_correlation_complexity.epsilon_bound_polynomial_property
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := kernel_nonzero
    exact le_trans (not_indep_x l).1 (not_indep_x l).2
  have : Nonempty (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    obtain ⟨l⟩ := kernel_nonzero
    exact ⟨⟨(l, 0), (not_indep_x l).1⟩⟩
  have hb1 : 1 ≤ E.pair_correlation_complexity.count_in_set dep := Fintype.card_pos
  have h_dim_bound : E.pair_correlation_complexity.count_in_set dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (not_indep_x β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.pair_correlation_complexity.count_in_set dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have add_order_eq_n : ∀ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, alg_hom_rename dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨hε0, epsilon_minus_one_mem, epsilon_bound_poly, h_eps_mul_le⟩ := E.pair_correlation_complexity.epsilon_bound_polynomial_property.2 (E.pair_correlation_complexity.count_in_set dep) k hk
  obtain ⟨hA1, hN, hAF, h_boolean_weight, sigma_2⟩ := hnum (E.pair_correlation_complexity.count_in_set dep) n k hb1 hn1 hk
  obtain ⟨hA, boolean_component_weight, par⟩ := E.pair_correlation_complexity.trivial_parameter_existence_with_volume (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (alg_hom_rename dep) n
    (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) hε0 epsilon_bound_poly hn1 add_order_eq_n
  have core := generalized_bounding_property_tower_exponent_height_bounds dep n k kernel_nonzero not_indep_x hk (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) hε0 epsilon_minus_one_mem epsilon_bound_poly h_eps_mul_le
    (E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    (E.pair_correlation_complexity.threshold_max_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    (E.pair_correlation_complexity.scaled_product_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    (E.pair_correlation_complexity.epsilon_factor (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k)) hA boolean_component_weight par
  have hmono : (E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n k : ℝ) ≤ E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a k := by
    exact_mod_cast E.pair_correlation_complexity.monotonicity_complexity_bound _ _ _ _ _ _ h_dim_bound hn le_rfl
  refine ⟨⟨E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k), E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k, hA, hε0⟩,
    hAF.trans hmono, epsilon_minus_one_mem, ?_, ?_, ?_⟩
  · show E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k / E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a k : ℝ) *
      (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k / E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_complex_sign⟩ := core p W ζ ξ σ l Z w y hC hU hw ((sigma_2.trans hmono).trans hσ) hp
    refine ⟨?_, h_complex_sign⟩
    calc (1 : ℝ) ≤ E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n k *
          (E.pair_correlation_complexity.scaled_product_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) / 2) := h_boolean_weight
      _ ≤ E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
