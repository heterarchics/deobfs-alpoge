module

public import Proofs.approximation_transfer_2
public import Proofs.scalar_count_commute
public import Proofs.rounded_distance_bounds
public import Proofs.step_function_lipschitz_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.scaled_lattice_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open matrix_word_data independent_family_measure

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem dist_sum_of_mapped_points_bounded {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h_mul_le_16 : uniform_random_variable (shifted_pair A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hy' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' v) R')
    (hs : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, stabilizer_of_coloring A (y v)) (hX : ∀ v, stabilizer_of_coloring X (y' v)) :
    dist ((build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y R hy).mk_step_function_data.support_pair
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y' R' hy').mk_step_function_data.support_pair
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
    have h3 := existence_special_eigenvector.1
    rw [h.1, h.2] at h3
    simp at h3
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := h_mul_le_16.1
  have a_prod_dvd_j : DependsOn A (J : Set pair_index_type_entropy_decomposition_determinant) := by
    intro ω ω' h
    exact congrArg Prod.fst (left_kernel_of_one_minus_eps h)
  have term_fwmjwm : DependsOn X (J : Set pair_index_type_entropy_decomposition_determinant) := by
    intro ω ω' h
    exact congrArg Prod.snd (left_kernel_of_one_minus_eps h)
  obtain ⟨g₀, I', g_renaming, hex⟩ := exists_disjoint_extension J J
  have depends_on_reindexed : DependsOn (loc_action g₀ X) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
    have h := hex.depends_on_transfer_disjoint (J := ∅) (by simp) (Z := X) (by simpa using term_fwmjwm)
    simpa using h
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 g_renaming).1.symm
  have h_val_bound_6 : uniform_random_variable A := independent_family_measure.indep_fst h_mul_le_16
  have hUY : uniform_random_variable (loc_action g₀ X) := (independent_family_measure.pair_independent_snd h_mul_le_16).loc_action g₀
  have h_at_a_eq_y : uniform_random_variable (shifted_pair A (loc_action g₀ X)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_val_bound_6, hUY, indep_of_disjoint_index_sets a_prod_dvd_j depends_on_reindexed hdisj⟩
  obtain ⟨g, hgA, h_g_le_x⟩ := conj_pair_local h_mul_le_16.1 h_at_a_eq_y.1 (independent_implies_2 h_mul_le_16 h_at_a_eq_y)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, stabilizer_of_coloring (loc_action g₀ X) (g • y' v) := fun v => by
    rw [← h_g_le_x]
    exact (hX v).smul g
  have hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y v) R := fun v => measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_bounded (hy v) g
  have hint' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • y' v) R' := fun v => measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_bounded (hy' v) g
  have hints : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g • (y v ⊞₂ y' v)) (R + R') := fun v => measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_bounded (hs v) g
  have height_product_bound_height_invariance_and_dependence : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← height_product_bound_height_invariance_and_dependence v]
    exact hints v
  have key := rounded_distance_bounds.dist_sum_decomposition_bound_rounded_distance_bounds hν existence_special_eigenvector h_at_a_eq_y (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix a_prod_dvd_j depends_on_reindexed hdisj
  have approximation_step_frobenius_approximation_convergence : ∀ (u₁ sum_problem_instance_parameters : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (u₁ v) S)
      (h₂ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (sum_problem_instance_parameters v) S), u₁ = sum_problem_instance_parameters →
      (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) u₁ S h₁).mk_step_function_data.support_pair
          ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) sum_problem_instance_parameters S h₂).mk_step_function_data.support_pair
          ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ sum_problem_instance_parameters S h₁ h₂ e
    subst e
    rfl
  have modular_form_fourier_parity := scalar_count_commute.scalar_action_commutes_with_count (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
    (shear_rows_pairwise_independent hν) g (fun v => y v ⊞₂ y' v) (R + R') hs hints hp
  have E2 := scalar_count_commute.scalar_action_commutes_with_count (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
    (shear_rows_pairwise_independent hν) g y' R' hy' hint' hp
  have lie_adjugation_intertwining := scalar_count_commute.scalar_action_commutes_with_count (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v))
    (shear_rows_pairwise_independent hν) g y R hy hint hp
  have L1 := approximation_step_frobenius_approximation_convergence (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (height_product_bound_height_invariance_and_dependence v).symm)
  have pade_approximation_main := approximation_step_frobenius_approximation_convergence (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans modular_form_fourier_parity, E2, pade_approximation_main.symm.trans lie_adjugation_intertwining] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end spectral_character_approximation.scaled_lattice_approximation
