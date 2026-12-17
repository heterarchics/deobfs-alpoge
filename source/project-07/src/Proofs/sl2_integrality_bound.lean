module
public import Proofs.cyclotomic_integrality

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma sl2_mulVec_nonzero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_bound_divisibility, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma sl2_mulVec_mul {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private def sl2_perm_nonzero_zmod (p : ℕ) (g : SL(2, ℤ)) : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0} where
  toFun b := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, sl2_mulVec_nonzero g b.2⟩
  invFun b := ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, sl2_mulVec_nonzero g⁻¹ b.2⟩
  left_inv b := Subtype.ext (by simp only [← sl2_mulVec_mul, inv_mul_cancel]; simp)
  right_inv b := Subtype.ext (by simp only [← sl2_mulVec_mul, mul_inv_cancel]; simp)

theorem integrality_of_special_value (hT : axiom_bundle_for_modular_invariant_program) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {τ₀ : ℍ} (hj : IsIntegral ℤ (modular_j_invariant_ratio τ₀)) {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) :
    IsIntegral ℤ ((power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p v τ₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  classical
  let F : {b : Fin 2 → ZMod p // b ≠ 0} → ℍ → ℂ :=
    fun b τ => (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p b.1 τ
  have hE := fun b : {b : Fin 2 → ZMod p // b ≠ 0} => hT.beta_seq_height_bound_5 k p b.1 b.2
  have dg_deg_bot_eq : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0},
      ∀ i τ, F i (γ • τ) = F (e i) τ := by
    intro γ
    refine ⟨(sl2_perm_nonzero_zmod p γ).symm, fun i τ => ?_⟩
    have hi : (γ.1.map ((↑) : ℤ → ZMod p)).mulVec (((sl2_perm_nonzero_zmod p γ).symm i).1) = i.1 :=
      congrArg Subtype.val ((sl2_perm_nonzero_zmod p γ).apply_symm_apply i)
    simp only [F]
    rw [← hT.theta_covariance k p γ ((sl2_perm_nonzero_zmod p γ).symm i).1 τ, hi]
  exact integrality_preservation_valuation_height_bounds_5 hT.q_expansion_val F p (fun b => (hE b).choose) dg_deg_bot_eq
    (fun b => (hE b).choose_spec.1) (fun b => (hE b).choose_spec.2) hj ⟨v, boolean_component_weight⟩

theorem height_one_valuation_bound_valuation_height_bounds_5 (hT : axiom_bundle_for_modular_invariant_program) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) {l : ℕ} (hl : l.Prime)
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_tau_pos : perm_preserves_agreement_sets A τ₀ τ₀) (k : Fin 3)
    (v : Fin 2 → ZMod p) (boolean_component_weight : v ≠ 0) (x : M) (hx : ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀) :
    w'.valuation M x ≤ 1 := by
  have hC : IsIntegral ℤ (ιM.toIntAlgHom x) := by
    rw [RingHom.toIntAlgHom_apply, hx]
    exact integrality_of_special_value hT k p (integral_j_invariant_from_matrix hT hl hA h_tau_pos) boolean_component_weight
  have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff _ ιM.injective).1 hC
  exact w'.valuation_le_one (K := M) (⟨x, hxi⟩ : 𝓞 M)

end valuation_height_bounds_4
