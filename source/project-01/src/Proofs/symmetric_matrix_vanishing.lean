import Mathlib
import Proofs.analytic_growth_lattice
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private lemma eval_zero_implies_coeff_zero (hJ1 : galois_sum_bound) {g : ℕ} {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g)
    {a : real_matrix g ℝ} (ha : a ∈ pp (complex_structure_I τ)) (aeval_homogeneous_scaling_independence_valuation : ev τ (a.map ofReal) = 0) : a = 0 := by
  obtain ⟨hcx, -, hinj⟩ := hJ1 g τ hτ
  apply hinj
  set P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ := fromRows τ (1 : valuation_ring_structure g) with hP
  set M := a.map ofReal * P with matrix_def_proof
  have hanti : a * complex_structure_I τ + complex_structure_I τ * a = 0 := by simpa [pp] using ha
  have h_anti_comm : (complex_structure_I τ).map ofReal * a.map ofReal = -(a.map ofReal * (complex_structure_I τ).map ofReal) := by
    have h := congrArg ofRealHom.mapMatrix hanti
    rw [map_add, map_mul, map_mul, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have htop : M.toRows₁ = τ * M.toRows₂ := by
    have h : fromCols (1 : valuation_ring_structure g) (-τ) * fromRows M.toRows₁ M.toRows₂ = 0 := by
      rw [fromRows_toRows, matrix_def_proof, ← Matrix.mul_assoc]
      exact aeval_homogeneous_scaling_independence_valuation
    rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul] at h
    exact sub_eq_zero.mp h
  have hM : M = P * M.toRows₂ := by
    conv_lhs => rw [← fromRows_toRows M, htop]
    rw [hP, fromRows_mul, Matrix.one_mul]
  have h1 : (complex_structure_I τ).map ofReal * M = -(I • M) := by
    rw [matrix_def_proof, ← Matrix.mul_assoc, h_anti_comm, Matrix.neg_mul, Matrix.mul_assoc, hcx, Matrix.mul_smul]
  have h2 : (complex_structure_I τ).map ofReal * M = I • M := by
    calc (complex_structure_I τ).map ofReal * M = (complex_structure_I τ).map ofReal * (P * M.toRows₂) := by rw [← hM]
      _ = I • (P * M.toRows₂) := by rw [← Matrix.mul_assoc, hcx, Matrix.smul_mul]
      _ = I • M := by rw [← hM]
  have h3 : (2 * I) • M = 0 := by
    rw [mul_smul, two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

theorem instance_symmetric_matrix_foundation_3 : dim_bound_implication := by
  intro hJ1 g τ hτ L E hL hE
  let φ : L →ₗ[ℝ] E :=
    { toFun := fun a => ⟨ev τ ((a : real_matrix g ℝ).map ofReal), hE a a.2⟩
      map_add' := fun a b => by
        ext1
        simp [ev, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c a => by
        ext1
        have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ((c • (a : real_matrix g ℝ)).map ofReal) = (c : ℂ) • (a : real_matrix g ℝ).map ofReal := by
          ext i j
          simp
        show ev τ (((c • a : L) : real_matrix g ℝ).map ofReal) = c • ev τ ((a : real_matrix g ℝ).map ofReal)
        rw [Submodule.coe_smul, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ev, ev, Matrix.mul_smul, Matrix.smul_mul, Complex.coe_smul] }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have aeval_homogeneous_scaling_independence_valuation : ev τ ((a : real_matrix g ℝ).map ofReal) = 0 := congrArg Subtype.val ha
    exact Subtype.ext (eval_zero_implies_coeff_zero hJ1 hτ (hL a.2) aeval_homogeneous_scaling_independence_valuation)
  calc Module.finrank ℝ L ≤ Module.finrank ℝ E := LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank ℝ ℂ * Module.finrank ℂ E := (Module.finrank_mul_finrank ℝ ℂ E).symm
    _ = 2 * Module.finrank ℂ E := by rw [Complex.finrank_real_complex]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
