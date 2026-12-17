import Proofs.pseudo_inverse_lattice_transfer
import Proofs.tau_matrix_decomposition
import Proofs.kronecker_submatrix_hom

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.block_diagonal_submatrix_identities
open Matrix
open scoped Kronecker
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem block_diagonal_as_kronecker {R : Type} [CommRing R] {m n : Type} (A : Matrix m n R) :
    blockDiagonal (fun _ : κ => A) = A ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [blockDiagonal_apply, one_apply, mul_ite]

theorem block_diagonal_submatrix_equiv {R : Type} [CommRing R] {μ m : Type} [Fintype μ] [DecidableEq μ] [Fintype m] [DecidableEq m]
    (e : μ ≃ m × κ) (A : Matrix m m R) : almost_complex_lattice_automorphic.T_structure.matrix_det_factorization e R A = (blockDiagonal fun _ : κ => A).submatrix e e := by
  rw [almost_complex_lattice_automorphic.T_structure.log_deriv_equals_smul_deriv, block_diagonal_as_kronecker]

theorem matrix_mul_submatrix_col {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (c : o → n) : X * Y.submatrix id c = (X * Y).submatrix id c := submatrix_mul_equiv X Y id (Equiv.refl m) c

theorem matrix_submatrix_row_mul {R : Type} [Semiring R] {l m n o : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) : X.submatrix r id * Y = (X * Y).submatrix r id := submatrix_mul_equiv X Y r (Equiv.refl m) id

theorem matrix_submatrix_row_col_mul {R : Type} [Semiring R] {l m n o p : Type} [Fintype m] (X : Matrix l m R) (Y : Matrix m n R)
    (r : o → l) (c : p → n) : X.submatrix r id * Y.submatrix id c = (X * Y).submatrix r c :=
  submatrix_mul_equiv X Y r (Equiv.refl m) c

theorem map_commutes_block_diagonal_submatrix {R : Type} [Ring R] {n o : Type} (a : Matrix ι n ℤ) (c : o → n × κ) :
    integer_matrix_cocycle R ((blockDiagonal fun _ : κ => a).submatrix id c) = (blockDiagonal fun _ : κ => integer_matrix_cocycle R a).submatrix id c := by
  ext; simp only [integer_matrix_cocycle, map_apply, submatrix_apply, blockDiagonal_apply, id]; split_ifs <;> simp

theorem pow (k : field_structure_def) (L : graded_system (lie_algebra_slice_axioms_bundle k) ι) (hm : nested_sum_type_x k L) : nested_sum_type_x k (L.pow κ) := by
  obtain ⟨h, τ, E, φ, hh, hs, hE, left_kernel_of_one_minus_eps, hj, hρ⟩ := hm
  let ε : Fin (4 * card (ι × κ)) ≃ Fin h × κ :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, hh, mul_assoc])
  obtain ⟨hs', hcx⟩ := almost_complex_lattice_automorphic.T_structure.tau_membership_and_trace_preservation ε hs
  refine ⟨_, almost_complex_lattice_automorphic.T_structure.matrix_det_factorization ε ℂ τ, blockDiagonal fun _ : κ => E,
    fun i => (blockDiagonal fun _ : κ => φ i).submatrix id (almost_complex_lattice_automorphic.T_structure.e_anticommutation ε), rfl, hs', ?_, ?_, ?_, ?_⟩
  · rw [blockDiagonal_transpose]; simp only [hE]; exact blockDiagonal_neg _
  · rw [← almost_complex_lattice_automorphic.T_structure.J_matrix_commutes_with_map ε ℚ, ← left_kernel_of_one_minus_eps, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [block_diagonal_submatrix_equiv, map_commutes_block_diagonal_submatrix, transpose_submatrix, blockDiagonal_transpose, matrix_submatrix_row_mul, matrix_submatrix_row_col_mul]
    simp only [blockDiagonal_mul]
  · intro i
    have hp : (L.pow κ).j = blockDiagonal fun _ : κ => L.j := rfl
    dsimp only; rw [hp]
    rw [hcx, block_diagonal_submatrix_equiv, map_commutes_block_diagonal_submatrix, Matrix.mul_neg, submatrix_mul_equiv, matrix_mul_submatrix_col]
    simp only [← blockDiagonal_mul]
    have hk : (fun _ : κ => L.j * integer_matrix_cocycle ℝ (φ i)) = -(fun _ : κ => integer_matrix_cocycle ℝ (φ i) * matrix_quadratic_form_bounds.cast_to_complex τ) :=
      funext fun _ => by rw [← hj i, Matrix.mul_neg]; rfl
    rw [hk, blockDiagonal_neg]; rfl
  · intro σ
    obtain ⟨u, ⟨u', hM, hr⟩, hu⟩ := hρ σ
    refine ⟨almost_complex_lattice_automorphic.T_structure.matrix_det_factorization (almost_complex_lattice_automorphic.T_structure.e_anticommutation ε) modular_family_torsion u, ⟨fun N => almost_complex_lattice_automorphic.T_structure.matrix_det_factorization (almost_complex_lattice_automorphic.T_structure.e_anticommutation ε) ℤ (u' N),
      almost_complex_lattice_automorphic.T_structure.functional_relation_lift_under_complex_map ε matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds hM, fun N => ?_⟩, fun i => ?_⟩
    · show (almost_complex_lattice_automorphic.T_structure.matrix_det_factorization _ modular_family_torsion u).map (fun x : modular_family_torsion => x.1 N) = (almost_complex_lattice_automorphic.T_structure.matrix_det_factorization _ ℤ (u' N)).map (Int.cast : ℤ → ZMod (N : ℕ))
      rw [almost_complex_lattice_automorphic.T_structure.alg_hom_kronecker_submatrix_map_commutes (almost_complex_lattice_automorphic.T_structure.e_anticommutation ε) (fun x : modular_family_torsion => x.1 N) rfl u, almost_complex_lattice_automorphic.T_structure.alg_hom_kronecker_submatrix_map_commutes (almost_complex_lattice_automorphic.T_structure.e_anticommutation ε) _ Int.cast_zero (u' N)]
      exact congrArg (almost_complex_lattice_automorphic.T_structure.matrix_det_factorization (almost_complex_lattice_automorphic.T_structure.e_anticommutation ε) (ZMod (N : ℕ))) (hr N)
    · have hp : (L.pow κ).ρ σ = blockDiagonal fun _ : κ => L.ρ σ := rfl
      dsimp only; rw [hp]
      rw [block_diagonal_submatrix_equiv, map_commutes_block_diagonal_submatrix, submatrix_mul_equiv, matrix_mul_submatrix_col]
      simp only [← blockDiagonal_mul, hu i]

end complex_torus_lattice.P.block_diagonal_submatrix_identities

theorem complex_torus_lattice.P.implies_2_2 (restricted_product_properties_main : complex_torus_lattice.restricted_product_properties) : complex_torus_lattice.lattice_sublattice_and_power_closure := fun k _ _ _ _ _ _ L =>
  ⟨fun L' hi hm => complex_torus_lattice.P.block_diagonal_submatrix_identities.gl_element_in_hom restricted_product_properties_main k L L' hi hm, complex_torus_lattice.P.block_diagonal_submatrix_identities.pow k L⟩
