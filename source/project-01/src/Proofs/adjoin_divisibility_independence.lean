module
public import Proofs.adjoin_integral_closure
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.adjoin_linear_independence_valuation
open IntermediateField MvPolynomial

theorem clear_rational_denominators {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {g : ℕ} (t : Fin g → Ω)
    {ι : Type} [Fintype ι] (s : ι → Ω) (hs : ∀ i, s i ∈ adjoin k (Set.range t)) :
    ∃ Q : MvPolynomial (Fin g) k, aeval t Q ≠ 0 ∧
      ∀ i, ∃ P : MvPolynomial (Fin g) k, aeval t Q * s i = aeval t P := by
  classical
  have h1 : ∀ i, ∃ Q : MvPolynomial (Fin g) k, aeval t Q ≠ 0 ∧
      ∃ P : MvPolynomial (Fin g) k, aeval t Q * s i = aeval t P := by
    intro i
    obtain ⟨r, hr, q, hq, hrq⟩ := mem_adjoin_iff_div.mp (hs i)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨R', rfl⟩ := hr
    obtain ⟨Q', rfl⟩ := hq
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hrq
    by_cases h0 : aeval t Q' = 0
    · refine ⟨1, by simp, 0, ?_⟩
      rw [hrq, h0]; simp
    · exact ⟨Q', h0, R', by rw [hrq, mul_div_cancel₀ _ h0]⟩
  choose Q hQ P hP using h1
  refine ⟨∏ i, Q i, ?_, fun i => ⟨P i * ∏ l ∈ Finset.univ.erase i, Q l, ?_⟩⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => hQ i
  · rw [map_prod, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun l => aeval t (Q l))
      (Finset.mem_univ i), mul_assoc, mul_comm _ (s i), ← mul_assoc, hP i, mul_comm]

theorem linear_independence_preserved_under_field_extension_adjoin_linear_independence_valuation : linear_independence_preservation_adjoin_linear_independence_valuation := by
  intro k E Ω _ _ _ _ _ _ _ g t hind n d c hc h_linear_map e he
  obtain ⟨Q, hQ, hP⟩ := clear_rational_denominators (k := k) t (fun p : Fin n × Fin d => c p.1 p.2)
    (fun p => hc p.1 p.2)
  choose P hP using hP
  have hcoeff : ∀ j (m : Fin g →₀ ℕ), ∑ i, e i * algebraMap k E ((P (i, j)).coeff m) = 0 := by
    intro j m
    have hH : aeval t (∑ i, C (e i) * map (algebraMap k E) (P (i, j))) = 0 := by
      simp only [map_sum, map_mul, aeval_C, aeval_map_algebraMap]
      have h := congrArg (aeval t Q * ·) (he j)
      simp only [mul_zero, Finset.mul_sum] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP (i, j)]; ring
    have h_alg_indep_apply := (algebraicIndependent_iff.mp hind) _ hH
    have h := congrArg (fun p : MvPolynomial (Fin g) E => p.coeff m) h_alg_indep_apply
    simpa [coeff_sum, coeff_C_mul, coeff_map] using h
  let b := Module.Basis.ofVectorSpace k E
  funext i
  apply b.repr.injective
  ext β
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have coefficients_realizable_as_mvpolynomials : ∀ j, ∑ i, b.repr (e i) β • P (i, j) = 0 := by
    intro j; ext m
    have h := congrArg (fun y => b.repr y β) (hcoeff j m)
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    show _ = (0 : k)
    rw [← h]
    simp only [coeff_sum, coeff_smul, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (e i), ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have hl : ∀ j, ∑ i, b.repr (e i) β • c i j = 0 := by
    intro j
    have h := congrArg (aeval t) (coefficients_realizable_as_mvpolynomials j)
    rw [map_zero, map_sum] at h
    simp only [map_smul, ← hP, ← mul_smul_comm, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hQ
  exact Fintype.linearIndependent_iff.mp h_linear_map (fun i => b.repr (e i) β)
    (funext fun j => by simpa [Finset.sum_apply] using hl j) i

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.adjoin_linear_independence_valuation
