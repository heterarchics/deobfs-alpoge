module

public import Proofs.approximation_transfer_2
public import Proofs.setoid_kernel_lattice
import Proofs.involutive_renaming_permutation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.disjoint_stabilizer_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem exists_approx_disjoint_step {I A : Finset pair_index_type_entropy_decomposition_determinant} {y : w.A.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset pair_index_type_entropy_decomposition_determinant) (u : w.A.M.F), dist y u ≤ ε ∧ Disjoint J (A \ I) ∧
      ∀ t, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product w.A.F J) Unit (u.step t) := by
  classical
  obtain ⟨eisenstein_lambert_series, u0, moller_character_formula, -, hw0⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.finite_step_approximation_probabilistic_independence_bounds_3 y hε
  obtain ⟨σ, hσ1, -, approximation_bound_2, hfix⟩ := entropy_decomposition_determinant.v_exists_g_symmetry (eisenstein_lambert_series \ I) (A ∪ I)
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ n, class_with_size_at_least_two.size (σ n) = class_with_size_at_least_two.size n := by
    intro n
    have h1 := hσ1 n
    obtain ⟨a, b⟩ := n
    rcases hs : σ (a, b) with ⟨a', b'⟩
    rw [hs] at h1
    simp only at h1
    subst h1
    rfl
  have h_aeval_eq_5 : Renaming (renaming_permutation_actions.perm_action_on_bounded_functions σ log_height_upper_bound_height_bounds_and_monotonicity) ((eisenstein_lambert_series \ I) ∪ (eisenstein_lambert_series \ I).image σ) :=
    renaming_permutation_actions.identity_outside_finset_is_renaming log_height_upper_bound_height_bounds_and_monotonicity (fun n hn => hfix n hn)
  let g : probabilistic_independence_bounds.equiv_relabeling_as_monodromy_matrix := ⟨renaming_permutation_actions.perm_action_on_bounded_functions σ log_height_upper_bound_height_bounds_and_monotonicity, _, h_aeval_eq_5⟩
  have h_d_in_ideal : Disjoint I ((eisenstein_lambert_series \ I) ∪ (eisenstein_lambert_series \ I).image σ) :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff,
      (approximation_bound_2.mono_right (fun x hx => by simp [hx])).symm⟩
  have hgy : g • y = y := hy g _ h_aeval_eq_5 h_d_in_ideal
  refine ⟨eisenstein_lambert_series.image σ, g • u0, ?_, ?_, ?_⟩
  · calc dist y (g • u0) = dist (g • y) (g • u0) := by rw [hgy]
      _ = dist y u0 := dist_smul g y u0
      _ ≤ ε := moller_character_formula
  · rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_sdiff] at hnA
    by_cases h_def_6 : m ∈ I
    · have hm' : m ∉ (eisenstein_lambert_series \ I).image σ := fun h_not_in_image =>
        Finset.disjoint_left.1 approximation_bound_2 h_not_in_image (by simp [h_def_6])
      have : σ m = m := hfix m (by simp [h_def_6, hm'])
      exact hnA.2 (by rw [this]; exact h_def_6)
    · exact Finset.disjoint_left.1 approximation_bound_2
        (Finset.mem_image_of_mem σ (Finset.mem_sdiff.2 ⟨hm, h_def_6⟩)) (by simp [hnA.1])
  · intro t
    rw [step_commutes_with_action_probabilistic_independence_bounds]
    exact matroid_structure_entropy_decomposition_determinant_4.Hom.product_eval _ (fun U hU => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen (membership_preserved_under_move (renaming_permutation_actions.move_image_finset_renaming log_height_upper_bound_height_bounds_and_monotonicity eisenstein_lambert_series)
      (renaming_permutation_actions.move_image_finset_alt log_height_upper_bound_height_bounds_and_monotonicity eisenstein_lambert_series) hU)) (hw0 t)

end spectral_character_approximation.disjoint_stabilizer_approximation
