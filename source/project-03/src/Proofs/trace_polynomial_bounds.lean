module
public import Proofs.integral_element_wronskian
public import Proofs.symplectic_integral_eval

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem adjoin_eq_span_2 {a : K} (ha : a ∈ Algebra.adjoin F {η.T}) : a ∈ F⟮η.T⟯ :=
  algebra_adjoin_le_adjoin F {η.T} ha

private theorem is_integral_over_adjoin.trace {u : K} (hu : η.is_integral_over_adjoin u) :
    η.is_integral_over_adjoin (Algebra.trace F⟮η.T⟯ K u : K) :=
  trace_preserves_integrality_Frame (η := η) (Algebra.adjoin F {η.T}).toSubring (fun _ ha => adjoin_eq_span_2 ha) hu

private theorem aeval_gen_eq (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  (AdjoinSimple.coe_aeval_gen_apply F η.T Q).symm

theorem is_integral_over_adjoin.trace_eq_aeval_minpoly {u : K} (hu : η.is_integral_over_adjoin u) :
    Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) (η.trace_polynomial u) := by
  
  exact (aeval_gen_inverse_roundtrip hu.trace).symm

theorem trace_determines_poly {u : K} {Q : F[X]}
    (h : Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) Q) : η.trace_polynomial u = Q := by
  
  rw [trace_polynomial, h, inverse_aeval_gen_roundtrip]

theorem frame_condition_D.poly_degree_bound_Frame {D : ℕ} {u : K} (hu : η.frame_condition_D D u) :
    (η.trace_polynomial u).natDegree ≤ D := by
  
  refine algebraic_degree_bound (η := η) ⟨?_, ?_⟩
  · rw [aeval_gen_eq, ← hu.1.trace_eq_aeval_minpoly]; exact hu.1.trace
  rw [aeval_gen_eq, ← hu.1.trace_eq_aeval_minpoly]
  have hT : ((AdjoinSimple.gen F η.T ^ D)⁻¹ : F⟮η.T⟯) • u = u / η.T ^ D := by
    rw [Algebra.smul_def, map_inv₀, map_pow, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]
  have hA : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha =>
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (F⟮η.T⟯.inv_mem (mem_adjoin_simple_self F η.T))) ha
  have h := trace_preserves_integrality_Frame _ hA (u := u / η.T ^ D) hu.2
  rw [← hT, map_smul, smul_eq_mul, IntermediateField.coe_mul] at h
  rwa [div_eq_inv_mul, ← AdjoinSimple.algebraMap_gen F η.T, ← map_pow, ← map_inv₀]

theorem poly_map_additive {u w : K} (hu : η.is_integral_over_adjoin u) (hw : η.is_integral_over_adjoin w) :
    η.trace_polynomial (u + w) = η.trace_polynomial u + η.trace_polynomial w := by
  
  apply trace_determines_poly
  rw [map_add, hu.trace_eq_aeval_minpoly, hw.trace_eq_aeval_minpoly, map_add]

theorem poly_map_mul_polynomial {u : K} (hu : η.is_integral_over_adjoin u) (Q : F[X]) :
    η.trace_polynomial (aeval η.T Q * u) = Q * η.trace_polynomial u := by
  
  apply trace_determines_poly
  rw [aeval_gen_eq, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def, map_smul, hu.trace_eq_aeval_minpoly, smul_eq_mul, map_mul]

theorem poly_map_smul {u : K} (hu : η.is_integral_over_adjoin u) (c : F) : η.trace_polynomial (c • u) = c • η.trace_polynomial u := by
  
  have h : c • u = aeval η.T (C c) * u := by rw [aeval_C, Algebra.smul_def]
  rw [h, poly_map_mul_polynomial hu, smul_eq_C_mul]

theorem poly_map_finite_sum {ι : Type*} (s : Finset ι) (c : ι → F) {u : ι → K} (hu : ∀ i ∈ s, η.is_integral_over_adjoin (u i)) :
    η.trace_polynomial (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • η.trace_polynomial (u i) := by
  
  apply trace_determines_poly
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.map_smul_of_tower, (hu i hi).trace_eq_aeval_minpoly, map_smul]

theorem poly_map_power_expansion {m : ℕ} (c : Fin m → F) {u : Fin m → K} (hu : ∀ a, η.is_integral_over_adjoin (u a)) {w : K}
    (hw : η.is_integral_over_adjoin w) (j : ℕ) :
    η.trace_polynomial (w * (∑ a, c a • u a) ^ j) =
      ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
        η.trace_polynomial (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
  
  classical
  have h : w * (∑ a, c a • u a) ^ j = ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
      (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.prod_smul, ← Finset.prod_const, Finset.prod_fiberwise' Finset.univ τ u]
    rw [mul_smul_comm]
  rw [h, poly_map_finite_sum]
  intro τ _
  exact hw.mul (IsIntegral.prod _ fun a _ => (hu a).pow _)

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
