import Mathlib
import Proofs.quadratic_form_bounds_7
import Proofs.tau_matrix_decomposition
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def commutes_with_lie_algebra (𝔩 : Lie g) (w : matrix_over g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma commutes_with_lie_algebra.commutes_with_span {𝔩 : Lie g} {w : matrix_over g ℝ} (hw : commutes_with_lie_algebra 𝔩 w) :
    ∀ Y ∈ real_span_lie 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY one_point_weighted_sum_probabilistic_independence_bounds => rw [mul_add, add_mul, hY, one_point_weighted_sum_probabilistic_independence_bounds]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma commutes_with_lie_algebra.add {𝔩 : Lie g} {v w : matrix_over g ℝ} (boolean_component_weight : commutes_with_lie_algebra 𝔩 v) (hw : commutes_with_lie_algebra 𝔩 w) :
    commutes_with_lie_algebra 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, boolean_component_weight A hA, hw A hA]

private lemma commutes_with_lie_algebra.neg_2 {𝔩 : Lie g} {w : matrix_over g ℝ} (hw : commutes_with_lie_algebra 𝔩 w) : commutes_with_lie_algebra 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma commutes_with_lie_algebra.smul {𝔩 : Lie g} {w : matrix_over g ℝ} (c : ℝ) (hw : commutes_with_lie_algebra 𝔩 w) : commutes_with_lie_algebra 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma commutes_with_lie_algebra.commutator_preserves_commuting {𝔩 : Lie g} {τ : triplet_structure g} (hN : compatible_tau_lie 𝔩 τ) {w : matrix_over g ℝ} (hw : commutes_with_lie_algebra 𝔩 w) :
    commutes_with_lie_algebra 𝔩 (cast_to_complex τ * w - w * cast_to_complex τ) := by
  intro A hA
  have h := hw.commutes_with_span _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (cast_to_complex τ * w - w * cast_to_complex τ) * toR A
      = cast_to_complex τ * (w * toR A) - w * (cast_to_complex τ * toR A - toR A * cast_to_complex τ) - w * toR A * cast_to_complex τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (cast_to_complex τ * w - w * cast_to_complex τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma toR_map_jordan_block : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma antisym_matrix_symplectic_left {A : matrix_over g ℚ} (hA : anti_commutes_with_J A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : matrix_over g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have etale_and_subring : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, toR_map_jordan_block, etale_and_subring] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma antisym_matrix_symplectic_right {A : matrix_over g ℚ} (hA : anti_commutes_with_J A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := antisym_matrix_symplectic_left hA
  have left_kernel_of_one_minus_eps := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [left_kernel_of_one_minus_eps, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, left_kernel_of_one_minus_eps, mul_one]

private lemma commutes_with_lie_algebra.val_adjugate {𝔩 : Lie g} (exists_integer_valued_element_sharing_kernel : anti_commuting_with_J 𝔩) {z : matrix_over g ℝ} (hz : commutes_with_lie_algebra 𝔩 z) :
    commutes_with_lie_algebra 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := antisym_matrix_symplectic_right (exists_integer_valued_element_sharing_kernel A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := antisym_matrix_symplectic_left (exists_integer_valued_element_sharing_kernel A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma conjugation_identity_symplectic {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (z : matrix_over g ℝ) :
    (neg_j_times_tau τ)⁻¹ * zᵀ * neg_j_times_tau τ = cast_to_complex τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * cast_to_complex τ := by
  have hc := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (neg_j_times_tau τ)⁻¹ = -(cast_to_complex τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(cast_to_complex τ * J (Fin g) ℝ) * neg_j_times_tau τ = cast_to_complex τ * (J (Fin g) ℝ * J (Fin g) ℝ) * cast_to_complex τ := by
          simp only [neg_j_times_tau, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [neg_j_times_tau, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma sandwich_decomposition {J u : matrix_over g ℝ} (left_kernel_of_one_minus_eps : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, left_kernel_of_one_minus_eps, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, left_kernel_of_one_minus_eps, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem central_element_conjugation_invariance_holds : valuation_subring_integrality_5 := by
  intro g 𝔩 τ₀ z hN hz
  have hu : commutes_with_lie_algebra 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := commutes_with_lie_algebra.val_adjugate hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ₀ hN.1).1
  have hD : commutes_with_lie_algebra 𝔩 (cast_to_complex τ₀ * u - u * cast_to_complex τ₀) := hu.commutator_preserves_commuting hN
  have h_d_mul_d_inv := hD.commutator_preserves_commuting hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [conjugation_identity_symplectic hN.1, sandwich_decomposition hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add h_d_mul_d_inv.neg_2).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨h_tendsto_12, hL⟩ := hτ
    have left_kernel_of_one_minus_eps := ((period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 τ h_tendsto_12).1
    have h_sum_le_tower : ∀ w, commutes_with_lie_algebra 𝔩 w → cast_to_complex τ * w - w * cast_to_complex τ = cast_to_complex τ₀ * w - w * cast_to_complex τ₀ := by
      intro w hw
      have := hw.commutes_with_span _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc cast_to_complex τ * w - w * cast_to_complex τ - (cast_to_complex τ₀ * w - w * cast_to_complex τ₀)
          = -(w * cast_to_complex τ - w * cast_to_complex τ₀ - (cast_to_complex τ * w - cast_to_complex τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [conjugation_identity_symplectic h_tendsto_12, conjugation_identity_symplectic hN.1, sandwich_decomposition left_kernel_of_one_minus_eps, sandwich_decomposition hJ₀, h_sum_le_tower u hu, h_sum_le_tower _ hD]

end matrix_quadratic_form_bounds
