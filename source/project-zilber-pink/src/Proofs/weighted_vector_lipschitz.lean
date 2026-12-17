import Proofs.lipschitz_encoding_bound

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller (sub_equiv_mapped_inductive witt_congruence_pair transported_element)

namespace lipschitz_implication_statement

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}

theorem dist_single_point_bound (rule : encoding_properties ζ ξ κ) {l : ℝ≥0} (one : continuity_bound_property ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p))
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω) (hZ' : proper_analytic_action_data fun ω α => Z' α ω) (hw : matrix_factorization_of_submodule w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have neighbor_set_def : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have kernel_nonzero : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne kernel_nonzero 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) = (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : matrix_factorization_of_submodule (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ one_point_weighted_sum_probabilistic_independence_bounds hw neighbor_set_def, rule.sub Z' w i _ hZ' hw neighbor_set_def, restrict]
  exact one Z Z' _ x.2 one_point_weighted_sum_probabilistic_independence_bounds hZ' frame

theorem xi_zero_at_zero (rule : encoding_properties ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (hY : proper_analytic_action_data fun ω α => Y α ω) (hw : matrix_factorization_of_submodule w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem limit_is_lipschitz (rule : encoding_properties ζ ξ κ) {l : ℝ≥0} (one : continuity_bound_property ξ l) {A σ : Type} [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → saturation_set → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (a : σ × Fin n → ℝ≥0)
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω α => Z α ω) (hZ' : proper_analytic_action_data fun ω α => Z' α ω) (hw : matrix_factorization_of_submodule w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(probabilistic_independence_bounds.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, xi_zero_at_zero rule Z w one_point_weighted_sum_probabilistic_independence_bounds hw, xi_zero_at_zero rule Z' w hZ' hw, normed_smul_metric_space.dist_smul_nnreal]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ one_point_weighted_sum_probabilistic_independence_bounds hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ one_point_weighted_sum_probabilistic_independence_bounds hw, rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (normed_smul_metric_space.shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans ?_
      rw [normed_smul_metric_space.dist_smul_nnreal]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤ a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (dist_single_point_bound rule one Z Z' w one_point_weighted_sum_probabilistic_independence_bounds hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end lipschitz_implication_statement

theorem lipschitz_encoding_implication : lipschitz_implication_statement := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a one_point_weighted_sum_probabilistic_independence_bounds hZ' hw
  exact lipschitz_implication_statement.limit_is_lipschitz rule one Z Z' w a one_point_weighted_sum_probabilistic_independence_bounds hZ' hw

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.pair_nonvanishing_indexed_family
