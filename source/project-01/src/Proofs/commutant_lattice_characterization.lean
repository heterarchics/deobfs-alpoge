import Proofs.empty_placeholder_2
import Proofs.matrix_eigenvalue_map
import Proofs.lattice_basis_extension
import Proofs.eigenform_lattice_structure
import Proofs.matrix_theta_equivalence
import Proofs.symplectic_sigma_decomposition

namespace generic_point_structure

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : field_structure_def} [NumberField M]
  {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n)} {θ' : pair_of_rational_vectors n' → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {Φ' : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n' ⧸ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n')} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

def commutant_of_matrix (Ω : Matrix n n ℂ) (y : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n) : Prop :=
  ∀ φ : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n, linear_constraints Ω φ → Commute φ y

section
omit [DecidableEq n] [DecidableEq n']

end

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → pair_of_rational_vectors n' →ₗ[ℚ] pair_of_rational_vectors n'}

theorem hermitian_structure.commutant_of_basis_element (h : hermitian_structure Ω P J j) (l) : commutant_of_matrix Ω (j l) := fun _ k =>
  LinearMap.ext ((h.linear_map_preserves_reduction h).1 k l)

theorem norm_le_one_clears_denominator (y : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n') : ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n, N • y a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n' := by
  obtain ⟨-, b, -, hb⟩ := exists_integer_basis (n := n)
  choose m m0 hm using fun i => integral_lattice_valuation.norm_le_one_clears_denominator (y (b i))
  refine ⟨∏ i, m i, Finset.prod_ne_zero_iff.2 fun i _ => m0 i, fun a ha => ?_⟩
  rw [← b.sum_repr a, map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := hb a ha i
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [hz, map_smul, Int.cast_smul_eq_zsmul, smul_comm, hc, mul_comm, mul_smul]
  exact zsmul_mem (nsmul_mem (hm i) _) _

theorem commutant_characterization_sigma_decomposition_and_lattice (h : symmetric_positive_definite_imaginary Ω) {φ : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n} (k : ∀ y, commutant_of_matrix Ω y → Commute φ y) : linear_constraints Ω φ := by
  obtain ⟨P, J, j, t⟩ := hermitian_structure_exists h
  exact (t.linear_map_preserves_reduction t).2 fun l => LinearMap.congr_fun (k _ (t.commutant_of_basis_element l)).eq

end generic_point_structure
