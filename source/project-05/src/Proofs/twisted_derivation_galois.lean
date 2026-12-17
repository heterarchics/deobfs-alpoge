module
public import Proofs.algebraic_independence_approx

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open bounded_height_framework.V.algebraic_independence_bounding

namespace galois_valuation_approximation_2

variable {S : number_field_setup} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem aeval_zero_implies_algebraic (σ : Ω ≃ₐ[S.k] Ω) (e : S.E) :
    ∃ e', algebraMap S.E Ω e' = σ (algebraMap S.E Ω e) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hint : IsIntegral S.k e := Algebra.IsIntegral.isIntegral e
  have rational_in_zmultiples_implies_zero : (minpoly S.k e).map (algebraMap S.k S.E) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  refine Polynomial.Splits.mem_range_of_isRoot (IsAlgClosed.splits _) rational_in_zmultiples_implies_zero ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.IsRoot, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algHom_apply, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero, map_zero]

private def conjugate_derivation_galois_torsion_and_derivations (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ.symm (D (σ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    obtain ⟨c', hc'⟩ := aeval_zero_implies_algebraic σ c
    have h1 : σ.symm (algebraMap S.E Ω c') = algebraMap S.E Ω c := by rw [hc', AlgEquiv.symm_apply_apply]
    simp only [Algebra.smul_def, map_mul, RingHom.id_apply, ← hc']
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, h1]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ.symm (D (σ (x * y))) = x * σ.symm (D (σ y)) + y * σ.symm (D (σ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

private theorem twisted_derivation_apply_galois_valuation_approximation_3 (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (x : Ω) :
    conjugate_derivation_galois_torsion_and_derivations σ D x = σ.symm (D (σ x)) := rfl

private theorem conj_equiv_commutes_map (σ : Ω ≃ₐ[S.k] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.pointed_stalk_hom Ω)
    (b : Fin S.ω.g) :
    S.derivation_component D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b = σ (S.derivation_component (conjugate_derivation_galois_torsion_and_derivations σ D) Q b) :=
  S.G.monic_preserved_under_field_map S.homogeneous (σ : Ω →ₐ[S.k] Ω) b ((conjugate_derivation_galois_torsion_and_derivations σ D).restrictScalars S.k)
    (D.restrictScalars S.k) (fun t => by
      show D (σ t) = σ (σ.symm (D (σ t)))
      rw [AlgEquiv.apply_symm_apply]) Q

private theorem linear_dependence_criterion_transcendence_setup {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_poly_witness : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_poly_witness b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_poly_witness b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_poly_witness b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_poly_witness b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v boolean_component_weight => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at boolean_component_weight
    rw [LinearMap.mem_ker, hK]
    exact h v boolean_component_weight
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

theorem invariant_sum_under_automorphism {S : number_field_setup} {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C) (σ : Ω ≃ₐ[S.k] Ω) (hσ : ∀ l, σ (ξ l) = ξ l)
    (a : S.G.pointed_stalk_hom Ω)
    (ha : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.derivation_component D a b = ∑ b, Γ.lam i b • S.derivation_component D P b)
    (D : Derivation S.E Ω Ω) (i : Fin Γ.p) :
    ∑ b, Γ.lam i b • S.derivation_component D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) a) b =
      ∑ b, Γ.lam i b • S.derivation_component D P b := by
  classical
  have hP : S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) P = P := by
    have h := S.G.base_change_map_ideal_hom_spec S.homogeneous (σ : Ω →ₐ[S.k] Ω) Γ.map_4
    have e : (fun l => (σ : Ω →ₐ[S.k] Ω) (ξ l)) = ξ := funext fun l => hσ l
    rw [e] at h
    exact h.ext Γ.map_4
  choose μ hμ using aeval_zero_implies_algebraic (S := S) σ.symm
  choose ν hν using aeval_zero_implies_algebraic (S := S) σ
  have hconj : ∀ Q : S.G.pointed_stalk_hom Ω, ∑ b, Γ.lam i b • S.derivation_component D (S.G.map S.homogeneous (σ : Ω →ₐ[S.k] Ω) Q) b =
      σ (∑ b, μ (Γ.lam i b) • S.derivation_component (conjugate_derivation_galois_torsion_and_derivations σ D) Q b) := by
    intro Q
    simp only [conj_equiv_commutes_map, Algebra.smul_def, map_sum, map_mul, hμ, AlgEquiv.apply_symm_apply]
  have existence_of_differentiable_determinant_function : ∀ v : Fin S.ω.g → S.E, (∀ j, ∑ b, Γ.lam j b * v b = 0) → ∑ b, μ (Γ.lam i b) * v b = 0 := by
    intro v boolean_component_weight
    obtain ⟨D₀, h_eventually_2⟩ := (Γ.constant v).1 boolean_component_weight
    have h_rk_apply : conjugate_derivation_galois_torsion_and_derivations σ (conjugate_derivation_galois_torsion_and_derivations σ.symm D₀) = D₀ :=
      Derivation.ext fun x => by simp [twisted_derivation_apply_galois_valuation_approximation_3]
    have hv' : ∀ j, ∑ b, Γ.lam j b * ν (v b) = 0 := by
      refine (Γ.constant _).2 ⟨conjugate_derivation_galois_torsion_and_derivations σ.symm D₀, funext fun b => ?_⟩
      rw [← hP, conj_equiv_commutes_map, h_rk_apply, h_eventually_2, hν]
    apply (algebraMap S.E Ω).injective
    apply σ.injective
    calc σ (algebraMap S.E Ω (∑ b, μ (Γ.lam i b) * v b)) = algebraMap S.E Ω (∑ b, Γ.lam i b * ν (v b)) := by
          simp only [map_sum, map_mul, hμ, hν, AlgEquiv.apply_symm_apply]
      _ = σ (algebraMap S.E Ω 0) := by rw [hv' i]; simp
  obtain ⟨c, hc⟩ := linear_dependence_criterion_transcendence_setup Γ.lam (fun b => μ (Γ.lam i b)) existence_of_differentiable_determinant_function
  have h_linear_map_2 : ∀ w : Fin S.ω.g → Ω, ∑ b, μ (Γ.lam i b) • w b = ∑ j, c j • ∑ b, Γ.lam j b • w b := by
    intro w
    simp only [hc, Finset.sum_smul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm
  have hPc := hconj P
  rw [hP] at hPc
  rw [hconj, hPc, h_linear_map_2, h_linear_map_2]
  simp only [ha]

end galois_valuation_approximation_2

end valuation_height_bounds_4.derivation_height_main
