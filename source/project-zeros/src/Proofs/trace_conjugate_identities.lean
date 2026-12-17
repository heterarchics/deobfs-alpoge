module

public import Proofs.induced_character_orthogonality_2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace spectral_character_approximation

open scoped Classical ComplexOrder

open Module Matrix

namespace matrix_trace_identities

theorem trace_outer_product_identity {n : Type*} [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) :
    (A * vecMulVec x (star x)).trace = star x ⬝ᵥ (A *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.star_apply]
  ring

theorem conjugate_row_product_identity {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    ∑ j, (star v ᵥ* (A * B)) j * starRingEnd ℂ ((star v ᵥ* B) j) =
      star v ⬝ᵥ ((A * (B * Bᴴ)) *ᵥ v) := by
  have h1 : (fun j => starRingEnd ℂ ((star v ᵥ* B) j)) = Bᴴ *ᵥ v := by
    have := star_vecMul B (star v)
    rw [star_star] at this
    rw [← this]
    rfl
  have h2 : ∑ j, (star v ᵥ* (A * B)) j * starRingEnd ℂ ((star v ᵥ* B) j) =
      (star v ᵥ* (A * B)) ⬝ᵥ (fun j => starRingEnd ℂ ((star v ᵥ* B) j)) := rfl
  rw [h2, h1, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]

end matrix_trace_identities

open matrix_trace_identities in
theorem restatement_of_prior_result : positive_definite_character_nonneg := by
  intro G _ _ V _ _ _ ρ θ hθ
  let b := Module.finBasis ℂ V
  let M : G → Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    fun g => LinearMap.toMatrix b b (ρ g)
  have hM : ∀ g h, M (g * h) = M g * M h := by
    intro g h
    simp only [M, map_mul, Module.End.mul_eq_comp]
    exact LinearMap.toMatrix_comp b b b _ _
  have hM1 : M 1 = 1 := by
    simp only [M, map_one, LinearMap.toMatrix_one]
  have hχ : ∀ g, ρ.character g = (M g).trace := fun g => LinearMap.trace_eq_matrix_trace ℂ b (ρ g)
  let P : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ := ∑ τ, M τ * (M τ)ᴴ
  have hP : P.PosDef := by
    refine Matrix.posDef_sum Finset.univ_nonempty fun τ _ => ?_
    have hinj : Function.Injective (M τ).vecMul := by
      intro x y hxy
      change x ᵥ* M τ = y ᵥ* M τ at hxy
      have hx : x ᵥ* M τ ᵥ* M τ⁻¹ = y ᵥ* M τ ᵥ* M τ⁻¹ := by rw [hxy]
      simpa only [vecMul_vecMul, ← hM, mul_inv_cancel, hM1, vecMul_one] using hx
    simpa only [Matrix.mul_one] using PosDef.one.mul_mul_conjTranspose_same hinj
  obtain ⟨m, v, boolean_component_weight⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP.inv.posSemidef
  have h_inv_eq_product : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  let φ : Fin m → Fin (finrank ℂ V) → G → ℂ := fun k j τ => (star (v k) ᵥ* M τ) j
  have key : ∀ σ, ∑ k, ∑ j, ∑ τ, φ k j (σ * τ) * starRingEnd ℂ (φ k j τ) = (M σ).trace := by
    intro σ
    have e : (M σ).trace = (M σ * P * P⁻¹).trace := by rw [Matrix.mul_assoc, h_inv_eq_product, Matrix.mul_one]
    rw [e, boolean_component_weight, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [trace_outer_product_identity, Finset.sum_comm]
    simp only [φ, hM, conjugate_row_product_identity]
    rw [← dotProduct_sum]
    congr 1
    rw [← Matrix.sum_mulVec]
    congr 1
    simp only [P, Matrix.mul_sum]
  have hsum : ∑ g, θ g * ρ.character g =
      ∑ k, ∑ j, ∑ σ, θ σ * ∑ τ, φ k j (σ * τ) * starRingEnd ℂ (φ k j τ) := by
    simp_rw [hχ, ← key, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
  rw [hsum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun j _ => hθ (φ k j)

end spectral_character_approximation
