module
public import Proofs.poly_coeff_bounds

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K]

theorem charpoly_lmul_factors_over_alg_closed (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (u : K) :
    (Algebra.lmul k K u).charpoly.map (algebraMap k Ω) = ∏ σ : K →ₐ[k] Ω, (X - C (σ u)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap k Ω).injective)
  rintro _ ⟨c, rfl⟩
  have det_bound_divisibility : Algebra.lmul k K (algebraMap k K c - u) = algebraMap k (Module.End k K) c - Algebra.lmul k K u := by
    ext x
    simp [Algebra.smul_def]
  change eval _ _ = eval _ _
  rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, LinearMap.eval_charpoly, ← det_bound_divisibility,
    ← Algebra.norm_apply, Algebra.norm_eq_prod_embeddings k Ω, eval_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [map_sub, AlgHom.commutes, eval_sub, eval_X, eval_C]

private theorem charpoly_coeff_map_eq_product_coeff (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (u : K) (m : ℕ) :
    algebraMap k Ω ((Algebra.lmul k K u).charpoly.coeff m) = (∏ σ : K →ₐ[k] Ω, (X - C (σ u))).coeff m := by
  rw [← charpoly_lmul_factors_over_alg_closed Ω u, coeff_map]

theorem newton_identity_charpoly_trace (u : K) {j : ℕ} (hj : j ≤ finrank k K) :
    ∑ i ∈ Finset.range j, (Algebra.lmul k K u).charpoly.coeff (finrank k K - i) * Algebra.trace k K (u ^ (j - i)) =
      -(j : k) * (Algebra.lmul k K u).charpoly.coeff (finrank k K - j) := by
  apply (algebraMap k (AlgebraicClosure k)).injective
  have hcard := AlgHom.card k K (AlgebraicClosure k)
  have hN := coeff_power_sum_identity (fun σ : K →ₐ[k] AlgebraicClosure k ↦ σ u) (hcard ▸ hj)
  simp only [hcard] at hN
  rw [map_sum, map_mul, map_neg, map_natCast, charpoly_coeff_map_eq_product_coeff, ← hN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, charpoly_coeff_map_eq_product_coeff, trace_eq_sum_embeddings]
  simp only [map_pow]

theorem trace_powers_vanishing_implies_zero {u : K} (h : ∀ j, j < finrank k K → Algebra.trace k K (u ^ (j + 1)) = 0) :
    u = 0 := by
  have ideal_restriction_norm_bound : ∀ j, 1 ≤ j → j ≤ finrank k K → (Algebra.lmul k K u).charpoly.coeff (finrank k K - j) = 0 := by
    intro j hj1 hjn
    have hs := newton_identity_charpoly_trace u hjn
    rw [Finset.sum_eq_zero] at hs
    · have hj0 : (j : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [hj0] using hs.symm
    · intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
      rw [hm, h m (by omega), mul_zero]
  have hp : (Algebra.lmul k K u).charpoly = X ^ finrank k K := by
    ext i
    rw [coeff_X_pow]
    rcases lt_trichotomy i (finrank k K) with hi | hi | hi
    · simp only [hi.ne, ↓reduceIte]
      simpa [Nat.sub_sub_self hi.le] using ideal_restriction_norm_bound (finrank k K - i) (by omega) (by omega)
    · simp only [hi, ↓reduceIte]
      rw [← LinearMap.charpoly_natDegree]
      exact (LinearMap.charpoly_monic _).coeff_natDegree
    · simp only [hi.ne', ↓reduceIte]
      exact coeff_eq_zero_of_natDegree_lt (by rwa [LinearMap.charpoly_natDegree])
  have h0 := Algebra.aeval_self_charpoly_lmul (R := k) u
  rw [hp, map_pow, aeval_X] at h0
  exact (pow_eq_zero_iff Module.finrank_pos.ne').mp h0

theorem charpoly_coeff_integral {A : Type*} [CommRing A] [Algebra A k] [Algebra A K] [IsScalarTower A k K]
    {u : K} (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul k K u).charpoly.coeff j) := by
  let S := integralClosure A (AlgebraicClosure k)
  have hσ : ∀ σ : K →ₐ[k] AlgebraicClosure k, IsIntegral A (σ u) := fun σ ↦ hu.map (σ.restrictScalars A)
  have H_product_rule : ∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (σ u)) =
      (∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (⟨σ u, hσ σ⟩ : S))).map (algebraMap S _) := by
    simp [Polynomial.map_prod]
  have hmem : algebraMap S _ ((∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (⟨σ u, hσ σ⟩ : S))).coeff j) ∈ S :=
    ((∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (⟨σ u, hσ σ⟩ : S))).coeff j).2
  rw [← coeff_map, ← H_product_rule, ← charpoly_coeff_map_eq_product_coeff] at hmem
  exact isIntegral_algebraMap_iff.mp hmem

theorem charpoly_coeff_scalar_mul (c : k) (u : K) (j : ℕ) :
    (Algebra.lmul k K (c • u)).charpoly.coeff j =
      c ^ (finrank k K - j) * (Algebra.lmul k K u).charpoly.coeff j := by
  classical
  apply (algebraMap k (AlgebraicClosure k)).injective
  have homogeneous_scaling_identity : ∀ s : Finset (K →ₐ[k] AlgebraicClosure k),
      (∏ σ ∈ s, (X - C (σ u))).scaleRoots (algebraMap k _ c) = ∏ σ ∈ s, (X - C (σ (c • u))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
        X_sub_C_scaleRoots, map_smul, Algebra.smul_def c (a u), mul_comm (a u)]
  have total_coeff_degree : (∏ σ : K →ₐ[k] AlgebraicClosure k, (X - C (σ u))).natDegree = finrank k K := by
    rw [← charpoly_lmul_factors_over_alg_closed, natDegree_map, LinearMap.charpoly_natDegree]
  rw [map_mul, map_pow, charpoly_coeff_map_eq_product_coeff, charpoly_coeff_map_eq_product_coeff, ← homogeneous_scaling_identity, coeff_scaleRoots, total_coeff_degree,
    mul_comm]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
