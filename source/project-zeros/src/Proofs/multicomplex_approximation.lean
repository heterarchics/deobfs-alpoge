module

public import Proofs.approximation_transfer_2
public import Proofs.mapped_points_distance_bound
public import Proofs.scaled_approximation_bounds
public import Proofs.scaling_rounding_distance
public import Proofs.fibered_pigeonhole_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

section Points

variable {k : ℕ}

def mk_configured_data {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F) (R : ℕ)
    (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k :=
  build_diophantine_approx_data (fun v => matrix_from_fin3 (ν v)) (fun v => shear_matrix_det_one (ν v)) (shear_rows_pairwise_independent hν) y R hy

theorem dist_triangle_inequality_multicomplex {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) {A : product_finite_type → Γ} {X : product_finite_type → Δ} (h_mul_le_16 : uniform_random_variable (shifted_pair A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v) R) (hy' : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y' v) R')
    (hs : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, stabilizer_of_coloring A (y v)) (hX : ∀ v, stabilizer_of_coloring X (y' v)) :
    dist ((mk_configured_data hν (fun v => y v ⊞₂ y' v) (R + R') hs).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((mk_configured_data hν y R hy).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (mk_configured_data hν y' R' hy').mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
  scaled_lattice_approximation.dist_sum_of_mapped_points_bounded hν existence_special_eigenvector h_mul_le_16 hy hy' hs hA hX

end Points

section section_block_3

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem approximation_bound_single {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : approximation_data_field_sieve_construction w Γ) {o : ℝ} (hR : approximable_by_ball y (R / t) o) :
    corner_distance_structure (to_multilinear_map hν pt t R fun _ => y) y (2 * o + 22 / t) :=
  scaled_lattice_approximation.approximation_error_bound_scaled_lattice_approximation hν existence_special_eigenvector hk ht y hR

theorem approximation_bound_monotone_predicate_height_bounds {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_matrix_eq : R ≤ R') (z : Fin k → approximation_data_field_sieve_construction w Γ) {o : ℝ}
    (hz : ∀ v, approximable_by_ball (z v) (R / t) o) : corner_distance_structure (to_multilinear_map hν pt t R z) (to_multilinear_map hν pt t R' z) (4 * o + 4 / t) :=
  scaled_lattice_approximation.lattice_point_map_distance hν existence_special_eigenvector hk ht h_matrix_eq z hz

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]

theorem approximation_bound_composite {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_matrix_eq : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, approximation_data_field_sieve_construction w (Γ' α)) {o : ℝ} (hz : ∀ v α, approximable_by_ball (z v α) (R' / t) o) :
    corner_distance_structure (to_multilinear_map hν pt t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (z v)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => to_multilinear_map hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) :=
  scaled_lattice_approximation.fibered_pigeonhole_bound hν existence_special_eigenvector hk ht h_matrix_eq z hz

end section_block_3

end matrix_word_data

end spectral_character_approximation
