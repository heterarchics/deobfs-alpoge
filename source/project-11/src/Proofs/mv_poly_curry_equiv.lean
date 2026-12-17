import Proofs.valuation_integral_transfer

section

noncomputable section

namespace multivariate_polynomial_homogeneous.recursive_system_structure

open MvPolynomial

private theorem mv_polynomial_ring_hom_ext_integral_over_ideal {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) : f = g :=
  ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

private def mv_polynomial_sum_curry_alg_equiv (γ ι : Type) :
    MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

private theorem aeval_via_curry_eval2 {γ ι S : Type} [CommRing S] (c : γ → S)
    (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f = (mv_polynomial_sum_curry_alg_equiv γ ι f).eval₂ (aeval c).toRingHom x := by
  have h : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x =
      (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
        (mv_polynomial_sum_curry_alg_equiv γ ι).toRingHom :=
    mv_polynomial_ring_hom_ext_integral_over_ideal fun i => by cases i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, mv_polynomial_sum_curry_alg_equiv]
  exact RingHom.congr_fun h f

theorem finite_dimensional_adjoin_extension (X : differential_algebra_data) (γ : Type) (c : γ →
    X.K)
    (hc : X.κ = IntermediateField.adjoin ℚ (Set.range c)) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K := by
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))
  have alg_map_compat : X.κ ≤ L := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _
      (by rw [Set.Sum.elim_range]; exact Set.subset_union_left)
  have h_tl_upper_bound : ∀ i, X.T i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
  have hle : (Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ ≤ L.toSubalgebra :=
    fun _ hz => (Algebra.adjoin_le (S := (IntermediateField.extendScalars alg_map_compat).toSubalgebra)
      (Set.range_subset_iff.2 h_tl_upper_bound)) hz
  have hint : ∀ y : X.K, IsIntegral L y := fun y => by
    have h : IsAlgebraic ((Algebra.adjoin X.κ (Set.range X.T)).restrictScalars ℚ) y :=
      X.basis.isAlgebraic.isAlgebraic y
    exact (IsAlgebraic.tower_top_of_subalgebra_le hle h).isIntegral
  obtain ⟨S, hS⟩ := X.fg
  have htop : IntermediateField.adjoin L (S : Set X.K) = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top, eq_top_iff]
    have h_kappa_le_s : (IntermediateField.adjoin X.κ (S : Set X.K)).restrictScalars ℚ = ⊤ := by
      rw [hS, IntermediateField.restrictScalars_top]
    rw [← h_kappa_le_s, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono _ _ _
      (Set.union_subset_union_left _ (SetLike.coe_subset_coe.2 alg_map_compat))
  have := IntermediateField.finiteDimensional_adjoin (K := L) (S := (S : Set X.K))
    fun y _ => hint y
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem algebraic_independence_preservation_step : algebraic_independence_preservation_integral_over_ideal := by
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_t_mem_invariant f hf
  set F := mv_polynomial_sum_curry_alg_equiv γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c).toRingHom :=
    mv_polynomial_ring_hom_ext_integral_over_ideal fun g => by simp [φ]
  have is_unit_preserved_under_ring_map : map φ.toRingHom F = 0 := by
    refine algebraicIndependent_iff.mp hx _ ?_
    rw [aeval_def, eval₂_map, hcomp, hF, ← aeval_via_curry_eval2]
    exact hf
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := fun m => by
    have h := RingHom.congr_fun hcomp (F.coeff m)
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      simpa [coeff_map] using congrArg (fun p => p.coeff m) is_unit_preserved_under_ring_map
    rw [RingHom.comp_apply, h1, map_zero] at h
    exact h.symm
  have house_zero_eq_zero_house_function_and_theta_polynomials : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    simpa [coeff_map] using h_t_mem_invariant _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [aeval_via_curry_eval2, eval₂_eq_eval_map, ← hF, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]

end multivariate_polynomial_homogeneous.recursive_system_structure
