module
public import Proofs.prime_field_specialization
public import Proofs.interpolation_cocycle_bound
public import Proofs.reduction_map_congruence
public import Proofs.truncation_ergodic_convergence

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem coefficient_bound_via_matrix (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x) {y : M.F} {n : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y n) {q : ℕ}
    (hq : 2 * n ≤ q) :
    c.local_energy_density (toF g) y n ≤ martingale_type_via_monotone_linear_growth.derivation_image x (Z.field_map y) (Z.field_specialization_construction c) + Z.integrated c x q := by
  have hd : (one_point_matrix_matrix_step_filtration_foundations x).det ≠ 0 := by cases x <;> simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.det_fin_two]
  rw [Z.specialization_commutes, step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite hd (Z.field_construction_from_M c) (Z.preserves_congruence hy)]
  exact Z.cone_height_bound_det_one c hg hgx hy hq

theorem coefficient_bound_step_function (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1)
    {x : OnePoint (algebraic_closure_zmod P)} (hgx : g.map ι = one_point_matrix_matrix_step_filtration_foundations x) {z : M.F} {n : ℕ} (hlo : z.step (-(n : ℝ)) = ⊤)
    (hhi : z.step (n : ℝ) = ⊥) {q : ℕ} (hq : 2 * (n + 2) ≤ q) :
    c.derivation_image (toF g) z ≤ martingale_type_via_monotone_linear_growth.derivation_image x (Z.field_map z) (Z.field_specialization_construction c) + Z.integrated c x q := by
  rw [Z.specialization_commutes]
  exact Z.cocycle_bound_via_interpolation c hg hgx hlo hhi hq

end reduction_data_field_valuation_galois
end additive_combinatorics_sieve.Field
