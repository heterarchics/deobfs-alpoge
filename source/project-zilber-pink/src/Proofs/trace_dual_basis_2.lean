module
public import Proofs.galois_matrix_unramified_prime

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field.trace_dual_basis_galois_matrices
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]

def trace_dual_basis_2 (b : Module.Basis D ℚ L) : Module.Basis D ℚ L :=
  (Algebra.traceForm ℚ L).dualBasis (traceForm_nondegenerate ℚ L) b

def scaled_length (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (L ≃ₐ[ℚ] L)) ((Unit × D) × (Unit × D)) ℚ :=
  fun p q => b.repr (p.2 (b q.2.2) * b q.1.2) p.1.2

def trace_dual_matrix (b : Module.Basis D ℚ L) :
    Matrix ((Unit × D) × (Unit × D)) ((Unit × D) × (L ≃ₐ[ℚ] L)) ℚ :=
  fun q p => b.repr (p.2 (trace_dual_basis_2 b q.2.2) * b p.1.2) q.1.2

theorem basis_multiplication_sum (b : Module.Basis D ℚ L) (a z : L) (i : D) :
    ∑ p, b.repr z p * b.repr (a * b p) i = b.repr (a * z) i := by
  conv_rhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finset_sum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]

theorem trace_dual_orthogonality_trace_dual_basis_galois_matrices (b : Module.Basis D ℚ L) (c c' : D) :
    Algebra.trace ℚ L (trace_dual_basis_2 b c * b c') = if c' = c then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

theorem galois_sum_orthogonality (b : Module.Basis D ℚ L) (c c' i j : D) :
    ∑ σ : L ≃ₐ[ℚ] L, b.repr (σ (trace_dual_basis_2 b c) * (σ (b c') * b j)) i =
      (if c' = c then 1 else 0) * (if j = i then 1 else 0) := by
  have h : ∑ σ : L ≃ₐ[ℚ] L, σ (trace_dual_basis_2 b c) * (σ (b c') * b j) =
      algebraMap ℚ L (Algebra.trace ℚ L (trace_dual_basis_2 b c * b c')) * b j := by
    rw [trace_eq_sum_automorphisms, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, mul_assoc]
  rw [← Finsupp.finset_sum_apply, ← map_sum, h, trace_dual_orthogonality_trace_dual_basis_galois_matrices, ← Algebra.smul_def, map_smul,
    Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]

theorem trace_matrix_left_inverse (b : Module.Basis D ℚ L) : trace_dual_matrix b * scaled_length b = 1 := by
  ext ⟨⟨u, i⟩, ⟨u', c⟩⟩ ⟨⟨v, j⟩, ⟨v', c'⟩⟩
  simp only [Matrix.mul_apply, scaled_length, trace_dual_matrix, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (b.repr (_ * b _) i), basis_multiplication_sum, galois_sum_orthogonality]
  cases u; cases u'; cases v; cases v'
  by_cases hij : j = i <;> by_cases hc : c' = c <;> simp [hij, hc] <;> aesop

open Classical in
theorem trace_matrix_right_inverse (b : Module.Basis D ℚ L) : scaled_length b * trace_dual_matrix b = 1 := by
  have hcard : Fintype.card ((Unit × D) × (L ≃ₐ[ℚ] L)) = Fintype.card ((Unit × D) × (Unit × D)) := by
    simp only [Fintype.card_prod, Fintype.card_unit, one_mul]
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis b]
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ ℚ hcard).mpr (trace_matrix_left_inverse b)

end additive_combinatorics_sieve.Field.trace_dual_basis_galois_matrices
