module
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section

namespace bounded_height_framework.bounded_integral_presentation
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem minimal_poly_linear_combination {K : Type} [Field K] [CharZero K] {r : ℕ} {u : Fin r → K}
    (hu : AlgebraicIndependent ℚ u) {ι : Type} [Fintype ι] (x : ι → K) (m : ι → ℤ)
    (P : ι → Polynomial (MvPolynomial (Fin r) ℤ)) (hP : ∀ l, (P l).Monic)
    (hPx : ∀ l, (P l).eval₂ (aeval u).toRingHom (x l) = 0) :
    ∃ M : Polynomial (MvPolynomial (Fin r) ℤ), M.Monic ∧
      ∀ q : Polynomial (MvPolynomial (Fin r) ℤ),
        q.eval₂ (aeval u).toRingHom (∑ l, (m l : K) * x l) = 0 ↔ M ∣ q := by
  let _ : Algebra (MvPolynomial (Fin r) ℤ) K := (aeval u).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) ℤ) K) :=
    (hu.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ)) :)
  have : Module.IsTorsionFree (MvPolynomial (Fin r) ℤ) K :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hinj
  have hx : ∀ l, IsIntegral (MvPolynomial (Fin r) ℤ) (x l) := fun l => ⟨P l, hP l, hPx l⟩
  have hm : ∀ l, IsIntegral (MvPolynomial (Fin r) ℤ) ((m l : ℤ) : K) := by
    intro l
    have h := isIntegral_algebraMap (R := MvPolynomial (Fin r) ℤ) (A := K)
      (x := MvPolynomial.C (m l))
    have he : algebraMap (MvPolynomial (Fin r) ℤ) K (MvPolynomial.C (m l)) = ((m l : ℤ) : K) := by
      simp [RingHom.algebraMap_toAlgebra]
    rwa [he] at h
  have hs : IsIntegral (MvPolynomial (Fin r) ℤ) (∑ l, (m l : K) * x l) :=
    IsIntegral.sum _ fun l _ => (hm l).mul (hx l)
  refine ⟨minpoly (MvPolynomial (Fin r) ℤ) (∑ l, (m l : K) * x l), minpoly.monic hs, fun q => ?_⟩
  rw [← minpoly.isIntegrallyClosed_dvd_iff hs]
  rfl

theorem degree_bound_scaled_root {K : Type} [Field K] {r : ℕ} (u : Fin r → K)
    (M : Polynomial (MvPolynomial (Fin r) ℤ)) (θ : K)
    (hM : ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q)
    (P : Polynomial (MvPolynomial (Fin r) ℤ)) (hP : P.Monic) (N : ℕ) (hN : N ≠ 0)
    (h_eval_zero_3 : P.eval₂ (aeval u).toRingHom ((N : K) * θ) = 0) : M.natDegree ≤ P.natDegree := by
  have h_linear_map_3 : (Polynomial.C (N : MvPolynomial (Fin r) ℤ) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ (by exact_mod_cast hN)
  have hQ : P.comp (Polynomial.C (N : MvPolynomial (Fin r) ℤ) * Polynomial.X) ≠ 0 := by
    intro h0
    have h1 := congrArg Polynomial.leadingCoeff h0
    rw [Polynomial.leadingCoeff_comp (by rw [h_linear_map_3]; exact one_ne_zero), hP.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_zero, Polynomial.leadingCoeff_C_mul_X] at h1
    exact pow_ne_zero _ (by exact_mod_cast hN) h1
  have hdvd : M ∣ P.comp (Polynomial.C (N : MvPolynomial (Fin r) ℤ) * Polynomial.X) := by
    rw [← hM, Polynomial.eval₂_comp]
    simpa using h_eval_zero_3
  have := Polynomial.natDegree_le_of_dvd hdvd hQ
  rwa [Polynomial.natDegree_comp, h_linear_map_3, mul_one] at this

theorem monic_poly_root_expansion {K : Type} [Field K] {r : ℕ} (u : Fin r → K)
    (M : Polynomial (MvPolynomial (Fin r) ℤ)) (hM : M.Monic) (θ : K)
    (h_eval_zero_5 : M.eval₂ (aeval u).toRingHom θ = 0) :
    θ ^ M.natDegree = -∑ j : Fin M.natDegree, aeval u (M.coeff j) * θ ^ (j : ℕ) := by
  have h := h_eval_zero_5
  rw [hM.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum] at h
  simp only [Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow] at h
  rw [Finset.sum_range (fun i => (aeval u).toRingHom (M.coeff i) * θ ^ i)] at h
  exact eq_neg_of_add_eq_zero_left h

private def mv_poly_to_adjoin_ring_hom {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) :
    MvPolynomial (Fin r) ℤ →+* gen u :=
  (MvPolynomial.aeval fun i =>
    (⟨u i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : gen u)).toRingHom

private theorem mv_poly_eval_commutes {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) :
    (algebraMap (gen u) K).comp (mv_poly_to_adjoin_ring_hom u) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro n
    simp [mv_poly_to_adjoin_ring_hom]
  · intro i
    simp [mv_poly_to_adjoin_ring_hom]

theorem adjoin_element_in_span_powers_order_integral_closure {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K)
    (M : Polynomial (MvPolynomial (Fin r) ℤ)) (hM : M.Monic) (θ : K)
    (h_eval_zero_5 : M.eval₂ (aeval u).toRingHom θ = 0) (N : ℕ) (hN : N ≠ 0) (ϑ : K) (hθ : θ = N * ϑ)
    (x : K) (hx : x ∈ IntermediateField.adjoin (gen u) {ϑ}) :
    x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) := by
  have hcomp := mv_poly_eval_commutes u
  have aeval_map_eq_zero : Polynomial.aeval θ (M.map (mv_poly_to_adjoin_ring_hom u)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact h_eval_zero_5
  have hint : IsIntegral (gen u) θ := ⟨M.map (mv_poly_to_adjoin_ring_hom u), hM.map _, aeval_map_eq_zero⟩
  have total_coeff_degree : (M.map (mv_poly_to_adjoin_ring_hom u)).natDegree = M.natDegree := hM.natDegree_map _
  have hne1 : M.map (mv_poly_to_adjoin_ring_hom u) ≠ 1 := by
    intro h1
    rw [h1, map_one] at aeval_map_eq_zero
    exact one_ne_zero aeval_map_eq_zero
  have hle : IntermediateField.adjoin (gen u) {ϑ} ≤ IntermediateField.adjoin (gen u) {θ} := by
    rw [IntermediateField.adjoin_simple_le_iff]
    have hN' : (N : K) ≠ 0 := by exact_mod_cast hN
    have h_threshold_pos : ϑ = (N : K)⁻¹ * θ := by
      rw [hθ, inv_mul_cancel_left₀ hN']
    rw [h_threshold_pos]
    exact mul_mem (inv_mem (natCast_mem _ N)) (IntermediateField.mem_adjoin_simple_self _ θ)
  have hx' : x ∈ Algebra.adjoin (gen u) {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hle hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨g, rfl⟩ := hx'
  have hg : Polynomial.aeval θ g = Polynomial.aeval θ (g %ₘ M.map (mv_poly_to_adjoin_ring_hom u)) := by
    rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_mul, aeval_map_eq_zero, zero_mul,
      sub_zero]
  change Polynomial.aeval θ g ∈ _
  rw [hg, Polynomial.aeval_eq_sum_range' (n := M.natDegree)
    (by rw [← total_coeff_degree]; exact Polynomial.natDegree_modByMonic_lt _ (hM.map _) hne1), Finset.sum_range]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem linear_independence_powers_root {K : Type} [Field K] {r : ℕ} (u : Fin r → K)
    (M : Polynomial (MvPolynomial (Fin r) ℤ)) (m_le_threshold : M.Monic) (θ : K)
    (hM : ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q)
    (e : Fin M.natDegree → K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ)
    (hq : ∀ j, aeval u (q j) ≠ 0) (he : ∀ j, aeval u (q j) * e j = aeval u (p j))
    (hsum : ∑ j, e j * θ ^ (j : ℕ) = 0) : ∀ j, e j = 0 := by
  let c : Fin M.natDegree → MvPolynomial (Fin r) ℤ := fun j => p j * ∏ i ∈ Finset.univ.erase j, q i
  have hc : ∀ j, aeval u (c j) = e j * ∏ i, aeval u (q i) := by
    intro j
    simp only [c, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => aeval u (q i)) (Finset.mem_univ j), ← he j]
    ring
  let R : Polynomial (MvPolynomial (Fin r) ℤ) :=
    ∑ j : Fin M.natDegree, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have h_eval_zero_13 : R.eval₂ (aeval u).toRingHom θ = 0 := by
    simp only [R, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hc]
    have hfac : ∑ j : Fin M.natDegree, e j * (∏ i, aeval u (q i)) * θ ^ (j : ℕ) =
        (∏ i, aeval u (q i)) * ∑ j, e j * θ ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, hsum, mul_zero]
  have r_nonneg : R = 0 := by
    by_contra h0
    have h1 := Polynomial.degree_le_of_dvd ((hM R).1 h_eval_zero_13) h0
    have h2 := Polynomial.degree_sum_fin_lt c
    rw [Polynomial.degree_eq_natDegree m_le_threshold.ne_zero] at h1
    exact lt_irrefl _ (h1.trans_lt h2)
  intro j
  have hcj : c j = 0 := by
    have h := congrArg (fun R => Polynomial.coeff R (j : ℕ)) r_nonneg
    simpa [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using h
  have h := hc j
  rw [hcj, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (Finset.prod_ne_zero_iff.2 fun i _ => hq i)

end bounded_height_framework.bounded_integral_presentation
