import Proofs.filtration_null_space

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_poly_frobenius_coeff_zero

theorem coeff_zero_map_reindex (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    free_algebra_rename_map K n f ((teichm_ller_lift p (fun _ : ι => n) K l).coeff 0) = (teichm_ller_lift p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end witt_poly_frobenius_coeff_zero

theorem main_result_15 : variable_map_preserves_X := by
  intro p _ K _ ι ι' n f l
  rw [conjugate_tau, conjugate_tau, aeval_X, aeval_X, map_pow, witt_poly_frobenius_coeff_zero.coeff_zero_map_reindex]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3.filtration_height_bounds
