import Proofs.approximation_main_framework
import Proofs.measurable_cell_operations

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def support_of_assignment (y : V → ι → witt_vector_over_Zp p) : boolean_formula (move_type ι V) → Finset (ι → witt_vector_over_Zp p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => support_of_assignment y x ∪ support_of_assignment y x'
  | .inf x x' => support_of_assignment y x ∪ support_of_assignment y x'

private theorem support_subset_extension (y : V → ι → witt_vector_over_Zp p) {q : move_type ι V → Prop} {s : Finset (ι → witt_vector_over_Zp p)} :
    ∀ {x : boolean_formula (move_type ι V)}, x.holds_free_lattice_evaluation q → support_of_assignment y x ⊆ s →
      x.holds_free_lattice_evaluation fun a => q a ∧ ∀ v T θ, a = .t v T θ → y v ∈ s
  | .atom (.t v T θ), hx, hs => ⟨hx, fun v' T' θ' e => by
      cases e
      exact hs (by simp [support_of_assignment])⟩
  | .atom (.c _ _), hx, _ => ⟨hx, fun _ _ _ e => by cases e⟩
  | .sup _ _, hx, hs => ⟨support_subset_extension y hx.1 (fun _ h => hs (by simp [support_of_assignment, h])),
      support_subset_extension y hx.2 (fun _ h => hs (by simp [support_of_assignment, h]))⟩
  | .inf _ _, hx, hs => ⟨support_subset_extension y hx.1 (fun _ h => hs (by simp [support_of_assignment, h])),
      support_subset_extension y hx.2 (fun _ h => hs (by simp [support_of_assignment, h]))⟩
end Points

theorem opaque_main_result_main_theorem_framework : final_implication_to_goal := by
  classical
  intro h_kernel_bound house_zero_eq_zero_house_function_and_theta_polynomials complex_sign_to_zmod2 h_complex_sign analyticity_hyp_2 ι _ _ dep n k kernel_nonzero not_indep_x h_intro_86 ε hε epsilon_minus_one_mem h_extra_14 boolean_weight A ρ v₀ σ₀ hA boolean_component_weight par
  have hne' : Nonempty (G.partition_block dep) := ⟨⟨(kernel_nonzero.some, 0), (not_indep_x kernel_nonzero.some).1⟩⟩
  set b : ℝ := (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ)
  have epsilon_bound_3 : 100 * (b + 1) * ε ≤ 1 := h_extra_14
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, proportional_to_algebraic, auxiliary_type_unit_fin2_or_empty, congruence_sequence_property, h_par, ok, atom_2⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := bounded_height_framework.E.pair_correlation_complexity.cubic_inequality_bound (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have discriminant_eq_2 : P.Δ = ε * P.N := h_par ▸ ok.equiv_preserves_discriminant
  have h_k_g_snd : P.R + P.Δ + 3 ≤ p := by
    rw [congruence_sequence_property, discriminant_eq_2, auxiliary_type_unit_fin2_or_empty, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (not_indep_x i).2
  have base : ∀ (d : quaternion_structure ζ (σ ^ 2) (alg_hom_rename dep) E) (D : ℕ) (m : cell_lifting_data d.to_transfer_data P D) (h : p_adic_hodge_data p (dep := dep) m.a.T D P.N),
      relative_ratio ξ E (single_embedding_main_theorem_framework dep p) σ ⟨A, ε, hA, hε⟩ = (G.packaged_transference_data d ok h_k_g_snd h).X.p_adic_prime_nonzero (G.packaged_transference_data d ok h_k_g_snd h).P := by
    intro d D m h
    rw [(house_zero_eq_zero_house_function_and_theta_polynomials dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ valued_lattice.rel (G.transference_principle_main.eval_M_equals_dM_P d hne' proportional_to_algebraic) (G.transference_principle_main.eval_equals_P d hne' proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_2)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := h_kernel_bound dep p W n ζ ξ (σ ^ 2) l E P ok h_k_g_snd ∅ hp2 hdn hC hU
    let S := G.packaged_transference_data d ok h_k_g_snd h
    have Z_satisfies_relation := (abs_le.1 S.x_approximates_r_times_volume).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_par]; nlinarith
    have pos : 0 ≤ P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N) := boolean_component_weight.le.trans atom_2
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (simplex_x _ P.N))) ≤
      S.X.p_adic_prime_nonzero S.P - P.r * volume.real (simplex_x _ P.N) at Z_satisfies_relation
    nlinarith
  · obtain ⟨d, D, m, h, alg_hom_result⟩ := h_kernel_bound dep p W n ζ ξ (σ ^ 2) l E P ok h_k_g_snd (support_of_assignment y x ∪ support_of_assignment y x') hp2 hdn
      hC hU
    let S := G.packaged_transference_data d ok h_k_g_snd h
    have pr : ∀ a : move_type ι V, (a.base_change_data k ∧ ∀ v T θ, a = .t v T θ → y v ∈ support_of_assignment y x ∪ support_of_assignment y x') →
        good_pair_condition_simultaneous_vanishing_lift S ((G.sieve_parameter_context.S dep ⟨A, ε, hA, hε⟩ (G.map_2 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ)) (teichmuller_lift_algebraic_number_theory_minkowski p dep P.N y a) := fun a ha =>
      h_complex_sign dep p W n ζ ξ (σ ^ 2) l E d P ok h_k_g_snd D m h ⟨A, ε, hA, hε⟩ σ k y a house_zero_eq_zero_house_function_and_theta_polynomials complex_sign_to_zmod2 hC not_indep_x proportional_to_algebraic auxiliary_type_unit_fin2_or_empty discriminant_eq_2 ha.1
        fun v T θ e hT => alg_hom_result _ (ha.2 v T θ e) T hT
    have key := analyticity_hyp_2 dep S ((le_of_eq h_par).trans epsilon_minus_one_mem) (move_type ι V)
      (fun a => (G.sieve_parameter_context.S dep ⟨A, ε, hA, hε⟩ (G.map_2 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ)) (teichmuller_lift_algebraic_number_theory_minkowski p dep P.N y) x x'
      ((support_subset_extension y hx Finset.subset_union_left).mono pr)
      ((support_subset_extension y hx' Finset.subset_union_right).mono pr)
    have h_scale_eq_p : sieve_parameter_context.N ⟨A, ε, hA, hε⟩ * σ = P.N := auxiliary_type_unit_fin2_or_empty.symm
    simp only [eval_step_composition, normalized_eval_ratio, boolean_formula.eval_bind_eval]
    rw [h_scale_eq_p, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.x_of_p_strictly_positive.le)
    change bounded_height_framework.E.pair_correlation_complexity.max_bound_times_six (bounded_height_framework.E.pair_correlation_complexity.count_in_set dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_par]
    have hw' : ((expression_node_count x : ℝ) + expression_node_count x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (expression_node_count x : ℝ) + expression_node_count x' := by positivity
    rcases le_or_gt 0 (bounded_height_framework.E.pair_correlation_complexity.max_bound_times_six (bounded_height_framework.E.pair_correlation_complexity.count_in_set dep)) with valuation_compat_2 | valuation_compat_2
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' valuation_compat_2) hε.le).trans boolean_weight
    · have : bounded_height_framework.E.pair_correlation_complexity.max_bound_times_six (bounded_height_framework.E.pair_correlation_complexity.count_in_set dep) * ((expression_node_count x : ℝ) + expression_node_count x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg valuation_compat_2.le hw0) hε.le
      exact this.trans (by positivity)

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
