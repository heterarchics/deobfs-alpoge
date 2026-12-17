module
public import Proofs.fourier_modular_equivariance

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sl2z_det_mod_p (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2] at h
  simpa [RingHom.mapMatrix_apply] using h.symm

private lemma sl2_int_adjugate_right_inv_mod_p (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate = 1 := by
  rw [mul_adjugate, sl2z_det_mod_p, one_smul]

private lemma sl2_int_adjugate_left_inv_mod_p (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [adjugate_mul, sl2z_det_mod_p, one_smul]

private def sl2_to_gl_fin2_zmod_p (g : SL(2, ℤ)) : GL (Fin 2) (ZMod p) :=
  ⟨g.1.map ((↑) : ℤ → ZMod p), (g.1.map ((↑) : ℤ → ZMod p)).adjugate,
    sl2_int_adjugate_right_inv_mod_p g, sl2_int_adjugate_left_inv_mod_p g⟩

private lemma theta_transform_under_sl2 (hW : theta_modular_covariance) (i : Fin 3) (g : SL(2, ℤ)) (u : Fin 2 → ZMod p)
    (τ : ℍ) :
    scaled_weierstrass_triple i p u (g • τ) =
      scaled_weierstrass_triple i p ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ := by
  have h := hW i p g ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ
  rwa [mulVec_mulVec, sl2_int_adjugate_right_inv_mod_p, one_mulVec] at h

private lemma transform_under_sl2 (hW : theta_modular_covariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (g : SL(2, ℤ)) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    gl2_orbit_sum f Y₀ k Y (g • τ) = gl2_orbit_sum f Y₀ k (Y * g.1.map ((↑) : ℤ → ZMod p)) τ := by
  unfold gl2_orbit_sum
  refine Fintype.sum_equiv (Equiv.mulRight (sl2_to_gl_fin2_zmod_p g)) _ _ fun h => ?_
  have complex_sign_to_zmod2 : ((Equiv.mulRight (sl2_to_gl_fin2_zmod_p g) h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p) := rfl
  rw [complex_sign_to_zmod2]
  have hiff : Y * g.1.map ((↑) : ℤ → ZMod p) = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p)) ↔ Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mul_assoc]⟩
    calc Y = Y * g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate := by
          rw [Matrix.mul_assoc, sl2_int_adjugate_right_inv_mod_p, Matrix.mul_one]
      _ = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, sl2_int_adjugate_right_inv_mod_p, Matrix.mul_one]
  simp only [hiff, det_mul, sl2z_det_mod_p, mul_one]
  split_ifs
  · congr 1
    refine congrArg (fun φ => MvPolynomial.aeval φ f) (funext fun zmod_to_int_lift => ?_)
    rw [theta_transform_under_sl2 hW, adjugate_mul_distrib, mulVec_mulVec]
  · rfl

theorem S_action (hW : theta_modular_covariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    transformed_orbit_sum f Y₀ k X (ModularGroup.S • τ) =
      fourier_transform_on_matrices (fun Y => transformed_orbit_sum f Y₀ k Y τ) X :=
  fourier_transform_S_equivariance (fun Y τ => gl2_orbit_sum f Y₀ k Y τ)
    (fun Y τ => transform_under_sl2 hW f Y₀ k ModularGroup.S Y τ) X τ

theorem T_action (hW : theta_modular_covariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    transformed_orbit_sum f Y₀ k X (ModularGroup.T • τ) =
      ZMod.stdAddChar (-X.det) * transformed_orbit_sum f Y₀ k X τ :=
  fourier_transform_T_equivariance (fun Y τ => gl2_orbit_sum f Y₀ k Y τ)
    (fun Y τ => transform_under_sl2 hW f Y₀ k ModularGroup.T Y τ) X τ

end valuation_height_bounds_4
