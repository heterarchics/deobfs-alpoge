import Proofs.approximation_main_framework
import Proofs.measurable_cell_operations

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

section Points
variable {ι V : Type} {p : ℕ} [Fact p.Prime]

open Classical in
private def support_of_assignment (y : V → ι → witt_vector_over_Zp p) : galois_setting (move_type ι V) → Finset (ι → witt_vector_over_Zp p)
  | .atom (.t v _ _) => {y v}
  | .atom (.c _ _) => ∅
  | .sup x x' => support_of_assignment y x ∪ support_of_assignment y x'
  | .inf x x' => support_of_assignment y x ∪ support_of_assignment y x'

private theorem support_subset_extension (y : V → ι → witt_vector_over_Zp p) {q : move_type ι V → Prop} {s : Finset (ι → witt_vector_over_Zp p)} :
    ∀ {x : galois_setting (move_type ι V)}, x.holds_free_lattice_evaluation q → support_of_assignment y x ⊆ s →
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
  intro h_kernel_bound house_zero_eq_zero_house_function_and_theta_polynomials complex_sign_to_zmod2 h_complex_sign analyticity_hyp_2 ι _ _ dep n k kernel_nonzero not_indep_x h_intro_104 ε hε epsilon_minus_one_mem h_extra_22 boolean_weight A ρ v₀ σ₀ hA ratio_le_sum_cross par
  have hne' : Nonempty (G.partition_block dep) := ⟨⟨(kernel_nonzero.some, 0), (not_indep_x kernel_nonzero.some).1⟩⟩
  set b : ℝ := (Fintype.card (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : ℝ)
  have epsilon_bound_4 : 100 * (b + 1) * ε ≤ 1 := h_extra_22
  intro p _ _ W ζ ξ σ l E V y hC hU hσ hp
  obtain ⟨P, diophantine_approximation_property_diophantine_inductive_bounds, auxiliary_type_unit_fin2_or_empty, gamma_matrix_symplectic_identities, h_par, ok, atom_2⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := bounded_height_framework_2.E.pair_correlation_complexity.cubic_inequality_bound (ρ := ρ) (a := ε * (ε / A)) σ ((le_max_right _ _).trans hσ)
  have discriminant_eq_3 : P.Δ = ε * P.N := h_par ▸ ok.equiv_preserves_discriminant
  have h_k_g_snd : P.R + P.Δ + 3 ≤ p := by
    rw [gamma_matrix_symplectic_identities, discriminant_eq_3, auxiliary_type_unit_fin2_or_empty, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  have hdn : ∀ i, dep i ≤ n := fun i => (not_indep_x i).2
  have base : ∀ (d : enriched_data ζ (σ ^ 2) (alg_hom_rename dep) E) (D : ℕ) (m : cell_lifting_data d.holds_commutation_under_algebra_map P D) (h : lifted_basis_structure p (dep := dep) m.a.T D P.N),
      relative_ratio ξ E (single_embedding_main_theorem_framework dep p) σ ⟨A, ε, hA, hε⟩ = (G.packaged_transference_data d ok h_k_g_snd h).X.integral_operator_analytic (G.packaged_transference_data d ok h_k_g_snd h).P := by
    intro d D m h
    rw [(house_zero_eq_zero_house_function_and_theta_polynomials dep p W n ζ ξ (σ ^ 2) l E hC hU σ ⟨A, ε, hA, hε⟩).2.2.1]
    exact congrArg₂ valued_lattice.rel (G.transference_principle_main.sM_eval d hne' diophantine_approximation_property_diophantine_inductive_bounds) (G.transference_principle_main.s_eval d hne' diophantine_approximation_property_diophantine_inductive_bounds auxiliary_type_unit_fin2_or_empty discriminant_eq_3)
  refine ⟨?_, fun x x' hx hx' hw => ?_⟩
  · obtain ⟨d, D, m, h, -⟩ := h_kernel_bound dep p W n ζ ξ (σ ^ 2) l E P ok h_k_g_snd ∅ hp2 hdn hC hU
    let S := G.packaged_transference_data d ok h_k_g_snd h
    have of_target := (abs_le.1 S.x_eval_volume_approx_bound).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [h_par]; nlinarith
    have pos : 0 ≤ P.r * volume.real (simplex_x (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) P.N) := ratio_le_sum_cross.le.trans atom_2
    rw [base d D m h]
    change -(10 * b * P.ε * (P.r * volume.real (simplex_x _ P.N))) ≤
      S.X.integral_operator_analytic S.P - P.r * volume.real (simplex_x _ P.N) at of_target
    nlinarith
  · obtain ⟨d, D, m, h, alg_hom_result⟩ := h_kernel_bound dep p W n ζ ξ (σ ^ 2) l E P ok h_k_g_snd (support_of_assignment y x ∪ support_of_assignment y x') hp2 hdn
      hC hU
    let S := G.packaged_transference_data d ok h_k_g_snd h
    have pr : ∀ a : move_type ι V, (a.density_condition_good_points_density k ∧ ∀ v T θ, a = .t v T θ → y v ∈ support_of_assignment y x ∪ support_of_assignment y x') →
        conjugate_form_structure S ((G.ultrafilter_limit_structure_reduction_valuation_roth.S dep ⟨A, ε, hA, hε⟩ (G.map_3 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
          (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ)) (teichmuller_lift_algebraic_number_theory_minkowski p dep P.N y a) := fun a ha =>
      h_complex_sign dep p W n ζ ξ (σ ^ 2) l E d P ok h_k_g_snd D m h ⟨A, ε, hA, hε⟩ σ k y a house_zero_eq_zero_house_function_and_theta_polynomials complex_sign_to_zmod2 hC not_indep_x diophantine_approximation_property_diophantine_inductive_bounds auxiliary_type_unit_fin2_or_empty discriminant_eq_3 ha.1
        fun v T θ e hT => alg_hom_result _ (ha.2 v T θ e) T hT
    have key := analyticity_hyp_2 dep S ((le_of_eq h_par).trans epsilon_minus_one_mem) (move_type ι V)
      (fun a => (G.ultrafilter_limit_structure_reduction_valuation_roth.S dep ⟨A, ε, hA, hε⟩ (G.map_3 (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
        (step_map_x ξ E (single_embedding_main_theorem_framework dep p) σ)) (teichmuller_lift_algebraic_number_theory_minkowski p dep P.N y) x x'
      ((support_subset_extension y hx Finset.subset_union_left).mono pr)
      ((support_subset_extension y hx' Finset.subset_union_right).mono pr)
    have h_scale_eq_p : ultrafilter_limit_structure_reduction_valuation_roth.N ⟨A, ε, hA, hε⟩ * σ = P.N := auxiliary_type_unit_fin2_or_empty.symm
    simp only [eval_step_composition, normalized_eval_ratio, galois_setting.eval_bind_one_eq_ev_compose]
    rw [h_scale_eq_p, base d D m h]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.x_positive_frobenius_weighted_sandwich.le)
    change bounded_height_framework_2.E.pair_correlation_complexity.max_bound_times_six (bounded_height_framework_2.E.pair_correlation_complexity.count_in_set dep) * _ * P.ε ≤ 1 / (k : ℝ)
    rw [h_par]
    have hw' : ((expression_node_count x : ℝ) + expression_node_count x') ≤ k := by exact_mod_cast hw
    have hw0 : (0 : ℝ) ≤ (expression_node_count x : ℝ) + expression_node_count x' := by positivity
    rcases le_or_gt 0 (bounded_height_framework_2.E.pair_correlation_complexity.max_bound_times_six (bounded_height_framework_2.E.pair_correlation_complexity.count_in_set dep)) with valuation_compat_3 | valuation_compat_3
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' valuation_compat_3) hε.le).trans boolean_weight
    · have : bounded_height_framework_2.E.pair_correlation_complexity.max_bound_times_six (bounded_height_framework_2.E.pair_correlation_complexity.count_in_set dep) * ((expression_node_count x : ℝ) + expression_node_count x') * ε ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg valuation_compat_3.le hw0) hε.le
      exact this.trans (by positivity)

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.main_theorem_framework
