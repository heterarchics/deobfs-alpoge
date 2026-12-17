module

public import Proofs.anticommuting_trace_zero
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

theorem Matrix.matrix_trace_adjugate_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {A₁ A₂ Y ψ : Matrix (Fin 2) (Fin 2) F} (hψ : ψ.det ≠ 0) (h_psi_eq_phi : ψ * A₁ = A₂ * ψ)
    (y_in_z_set : Y * A₁ = (A₂.trace • 1 - A₂) * Y) (hB : (2 • A₂ - A₂.trace • 1).det ≠ 0) :
    (Y * ψ.adjugate).trace = 0 := by
  set t := A₂.trace
  have hadj : ψ.adjugate * A₂ = A₁ * ψ.adjugate := by
    have key : ψ.det • (ψ.adjugate * A₂) = ψ.det • (A₁ * ψ.adjugate) := by
      calc ψ.det • (ψ.adjugate * A₂) = ψ.adjugate * A₂ * (ψ * ψ.adjugate) := by
            rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
        _ = ψ.adjugate * (ψ * A₁) * ψ.adjugate := by
            rw [h_psi_eq_phi]; simp only [Matrix.mul_assoc]
        _ = ψ.det • (A₁ * ψ.adjugate) := by
            rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_mul]
    exact smul_right_injective _ hψ key
  set M := Y * ψ.adjugate with matrix_def_proof
  have hM : M * A₂ = (t • 1 - A₂) * M := by
    rw [matrix_def_proof, Matrix.mul_assoc, hadj, ← Matrix.mul_assoc, y_in_z_set, Matrix.mul_assoc]
  have hM' : M * A₂ = t • M - A₂ * M := by
    rw [hM, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  refine Matrix.anticommuting_matrix_trace_zero h2 hB ?_
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]
  rw [hM']
  abel
