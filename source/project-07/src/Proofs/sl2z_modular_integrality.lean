module
public import Proofs.cyclotomic_integrality

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma padic_shift_extension {p A B : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ} (h : qparam_expansion_property p A f β)
    (hAB : A ≤ B) : qparam_expansion_property p B f (fun n => if n < B - A then 0 else β (n - (B - A))) := by
  refine ⟨h.1, fun τ => ?_⟩
  set q := Function.Periodic.qParam p τ
  set d := B - A
  have hB : B = d + A := by omega
  have h2 := (h.2 τ).mul_left (q ^ d)
  refine (hasSum_nat_add_iff' d).mp ?_
  have hz : ∑ i ∈ Finset.range d, (if i < d then 0 else β (i - d)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.1 hi]
  rw [hz, sub_zero, hB, pow_add, mul_assoc]
  convert h2 using 1
  funext n
  simp only [show ¬ n + d < d by omega, ite_false, Nat.add_sub_cancel, pow_add]
  ring

private lemma sl2Z_action_injective_mod_p {p : ℕ} (γ : SL(2, ℤ)) :
    Function.Injective (γ.1.map ((↑) : ℤ → ZMod p)).mulVec := by
  intro v w hvw
  have h := congrArg ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec hvw
  have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
    have := (Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom (ZMod p))).symm
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.map_one _ (map_zero _) (map_one _)] at this
    simpa only [Int.coe_castRingHom] using this
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.one_mulVec] at h
theorem integrality_of_coeff_div_prime (hT : axiom_bundle_for_modular_invariant_program) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (h_log_bound_17 : ¬ l ∣ 6 * p) {τ₀ : ℍ} (hj : IsIntegral ℤ (modular_j_invariant_ratio τ₀))
    (m : Option (Fin 2 → ZMod p) →₀ ℕ) : IsIntegral ℤ ((modular_polynomial_product k p l τ₀).coeff m / l) := by
  classical
  obtain ⟨analyticity_hyp, exp_nilpotent_intertiner⟩ := hT.kronecker k p l hl h_log_bound_17
  have h_last_bound : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have hinj : ∀ γ : SL(2, ℤ), Function.Injective
      (Option.map ((γ.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) := fun γ =>
    Option.map_injective (sl2Z_action_injective_mod_p γ)
  let e : SL(2, ℤ) → Equiv.Perm (Option (Fin 2 → ZMod p)) := fun γ =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj γ))
  let F : Equiv.Perm (Option (Fin 2 → ZMod p)) → ℍ → ℂ := fun σ τ =>
    (modular_polynomial_product k p l τ).coeff (m.mapDomain σ) / l
  have dg_deg_bot_eq : ∀ γ : SL(2, ℤ), ∃ e' : Equiv.Perm (Equiv.Perm (Option (Fin 2 → ZMod p))),
      ∀ σ τ, F σ (γ • τ) = F (e' σ) τ := by
    intro γ
    refine ⟨Equiv.mulLeft (e γ)⁻¹, fun σ τ => ?_⟩
    have hm : m.mapDomain σ = (m.mapDomain ⇑((e γ)⁻¹ * σ)).mapDomain (e γ) := by
      rw [← Finsupp.mapDomain_comp]
      congr 1
      funext x
      simp
    simp only [F, analyticity_hyp, Equiv.coe_mulLeft]
    rw [hm]
    exact congrArg (· / (l : ℂ)) (MvPolynomial.coeff_rename_mapDomain _ (hinj γ) _ _)
  choose A β hβ hA using fun σ : Equiv.Perm (Option (Fin 2 → ZMod p)) => exp_nilpotent_intertiner (m.mapDomain σ) 1
  choose c hcR h_beta_bound_2 using hβ
  set b := Finset.univ.sup A
  have h_psi_bound : ∀ σ, qparam_expansion_property p (A σ) (F σ) (c σ) := by
    intro σ
    obtain ⟨hd, hs⟩ := hA σ
    simp only [one_smul] at hd hs
    refine ⟨?_, fun τ => ?_⟩
    · convert hd.const_smul ((l : ℂ)⁻¹) using 1
      funext τ
      simp [F, div_eq_inv_mul]
    convert (hs τ).div_const (l : ℂ) using 1
    · funext n
      rw [h_beta_bound_2]
      field_simp
    · simp only [F]
      ring
  have := integrality_preservation_valuation_height_bounds_5 hT.q_expansion_val F b
    (fun σ n => if n < b - A σ then 0 else c σ (n - (b - A σ))) dg_deg_bot_eq
    (fun σ n => by split_ifs; exacts [zero_mem _, hcR σ _])
    (fun σ => padic_shift_extension (h_psi_bound σ) (Finset.le_sup (Finset.mem_univ σ))) hj 1
  simpa [F, Finsupp.mapDomain_id] using this

end valuation_height_bounds_4
