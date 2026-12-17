import Proofs.lie_algebra_complexification
import Proofs.adjugate_matrix_idempotent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y b : vec_2 D.n ℝ} {w : vec_2 D.n ℂ}

theorem matrix_eigenvalue_identity (h : y ∈ special_mu_set D.L) : D.filter_add_step y *ᵥ w = w ↔ D.embed_right_real y *ᵥ w = I • w := ⟨fun e => by
  have := p_adic_field_data.wt (real_vector_in_range h) (v := w) (via_exponential D y ▸ e :)
  rw [adjoin_matrix, smul_mulVec, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.embed_right_real y *ᵥ w, fun e => (eigenvector_pm_and e).2⟩
theorem negative_eigenvalue_identity (h : y ∈ special_mu_set D.L) (e : D.pm y *ᵥ w = w) : D.embed_right_real y *ᵥ w = -I • w := by
  have : adjoin_matrix D.L (unit_conjugate y) *ᵥ D.pm y *ᵥ w = D.pm y *ᵥ w := by rw [mulVec_mulVec, pm_via_exponential, h_times_p_plus_identity (real_vector_in_range h)]
  rw [e, adjoin_matrix, smul_mulVec, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.embed_right_real y *ᵥ w
theorem real_part_reconstruction (e : D.embed_right_real y *ᵥ w = -I • w) : eigenvector_equation D.L y (fun i => (w i).re) ∧ Lie.evaluated_family_in_kernel D.L y (fun i => (w i).re) = w := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = unit_conjugate u + I • unit_conjugate v := ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by
    simp [unit_conjugate, mul_comm I]⟩
  rw [mulVec_add, mulVec_smul, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie] at e
  have a : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [unit_conjugate] using congrArg re (congrFun e i)
  have c : ad D.L ℝ y *ᵥ v = -u := funext fun i => by simpa [unit_conjugate] using congrArg im (congrFun e i)
  rw [show (fun i => ((unit_conjugate u + I • unit_conjugate v) i).re) = u from funext fun i => by simp [unit_conjugate], anti_commutation_iff, Lie.evaluated_family_in_kernel, Lie.commutator_x, a]
  exact ⟨c, rfl⟩

end almost_complex_lattice_automorphic.L
