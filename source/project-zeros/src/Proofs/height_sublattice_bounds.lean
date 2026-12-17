module

public import Proofs.entropy_degree_bounds
import Proofs.entropy_submodularity_inequalities
import Proofs.submodule_distance_matrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
    [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem height_submatrix_bound (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} {g : Matrix ι
    ι' ℚ} {N : ℝ}
    (hN : 0 < N) (hg : matrix_bounded_by_entropy_decomposition_determinant g N) (h₁ : (S'.map g : A.M.Sub ι) ≤ S) (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' -
      t * g) ⊥)
    (h₃ : (S'.map t' : A.M.Sub κ) = S.map t) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_adjusted_by_matrix S t + finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S.map t) * Real.log N +
      3 * entropy_bound_m (Fintype.card ι + Fintype.card ι') :=
  entropy_matrix_height_bounds.height_submatrix_bound d hS hS' hN hg h₁ h₂ h₃
theorem partial_unit_update (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ :
    Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.entropy_adjusted_by_matrix S t₁ + d.entropy_adjusted_by_matrix S' t₂ - entropy_bound_m (Fintype.card ι + Fintype.card ι') ≤
      d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  entropy_matrix_height_bounds.partial_unit_update d hS hS' t₃ h₁ h₂
theorem height_column_scaling_identity [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') (t : Matrix κ ι ℚ) (t'
    : Matrix κ ι' ℚ)
    {x : ℚ} (hx : x ≠ 0) :
    d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (Matrix.fromCols t (x • t')) +
        d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) =
      d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S') (Matrix.fromCols t t') +
        d.entropy_adjusted_by_matrix (add_bounded_sub_properties S S' ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) +
        finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S'.map t') * Real.log |(x : ℝ)| :=
  entropy_matrix_height_bounds.height_column_scaling_identity d hS hS' t t' hx
theorem rank_bound_identity_cols [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.sub_module_closure_inductive X) :
    d.entropy_adjusted_by_matrix X (Matrix.fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ entropy_bound_m (Fintype.card ι +
      Fintype.card ι') :=
  entropy_matrix_height_bounds.rank_bound_identity_cols d hX
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem height_bottom_zero_height_and_prime_bounds_3 (h₀ : A.sub_module_closure_inductive S₀) : d.entropy_with_trivial_index S₀ t ⊥ = 0 :=
  d.height_trivial_submodule_zero (entropy_matrix_height_bounds.inf_meet h₀ bottom_submodule_is_good) (eq_bot_iff.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2
    inf_le_right))
theorem height_top_equals : d.entropy_with_trivial_index S₀ t ⊤ = d.entropy_adjusted_by_matrix S₀ t := by
  simp [entropy_with_trivial_index]
theorem height_approximation_error (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.sub_module_closure_inductive U) {q :
    ℚ} (hq : 0 < q)
    (hn : matrix_bounded_by_entropy_decomposition_determinant t q) : |d.entropy_with_trivial_index S₀ t U - (d.entropy_adjusted_by_matrix S₀ t - d.entropy_adjusted_by_matrix (add_bounded_sub_properties S₀ U) (Matrix.fromCols t (q •
      1)) +
      finite_strict_complete_distance.is_pow_of_succ U * Real.log q)| ≤ 3 * entropy_bound_m (2 * Fintype.card ι + 1) :=
  entropy_matrix_height_bounds.height_approximation_error d h₀ ht hU hq hn
theorem height_sublattice_matrix_bound (h₀ : A.sub_module_closure_inductive S₀) (hS' : A.sub_module_closure_inductive S') {t' : Matrix Unit ι' ℚ} {g : Matrix ι
    ι' ℚ} {q : ℚ} (hq : q ≠ 0)
    (hg : matrix_bounded_by_entropy_decomposition_determinant g 1) (h₁ : (S'.map g : A.M.Sub ι) ≤ S₀) (h₂ : S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' - q • (t * g))
      ⊥) :
    d.entropy_adjusted_by_matrix S' t' ≤ d.entropy_with_trivial_index S₀ t (S'.map t') + finite_strict_complete_distance.is_pow_of_succ (M := A.M) (S'.map t') * Real.log |(q : ℝ)| +
      3 * entropy_bound_m (Fintype.card ι + Fintype.card ι') :=
  entropy_matrix_height_bounds.height_sublattice_matrix_bound d h₀ hS' hq hg h₁ h₂
theorem distance_degree_submodular_inequality (h₀ : A.sub_module_closure_inductive S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.sub_module_closure_inductive U)
    (hU' : A.sub_module_closure_inductive U') :
    (d.entropy_with_trivial_index S₀ t U + d.deg U) + (d.entropy_with_trivial_index S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ *
      A.prime_join_defect ℓ U U' -
      4 * Fintype.card ι ≤ (d.entropy_with_trivial_index S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.entropy_with_trivial_index S₀ t (U ⊓ U') + d.deg
        (U ⊓ U')) :=
  entropy_matrix_height_bounds.distance_degree_submodular_inequality d h₀ ht hU hU'
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.lattice_construction_is_lattice {z : A.M.F} (hz : A.finite_step_range_condition z) (R : ℕ) : A.sub_module_closure_inductive (step_submodule_from_function z R)
    :=
  fintype_submodule_property fun _ => hz.2 _
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.sub_module_map_is_top {z : A.M.F} {R : ℕ} (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) {x : ℚ} (hx : x ≠ 0)
    :
    ((step_submodule_from_function z R).map (power_matrix_unit_fin x R) : A.M.Sub Unit) = ⊤ :=
  entropy_matrix_height_bounds.sub_module_map_is_top hz hx
theorem distance_log_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.finite_step_range_condition z → matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R
    → 1 ≤ |x| →
    d.entropy_adjusted_by_matrix (step_submodule_from_function z R) (power_matrix_unit_fin x R) ≤ z.step_mean * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 *
      R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => entropy_matrix_height_bounds.distance_log_bound d hfin hz hx⟩
end entropy_structure
end entropy_decomposition_determinant
