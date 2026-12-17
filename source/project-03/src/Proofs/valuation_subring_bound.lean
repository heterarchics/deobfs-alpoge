module
public import Proofs.tangent_approximation_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.tangent_approximation_valuation_bounds
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace valuation_subring_evaluation

theorem weighted_homogeneous_aeval_scaling_valuation_subring_evaluation_2 {σ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {w : σ → ℕ} {m : ℕ}
    {G : MvPolynomial σ R} (hG : G.IsWeightedHomogeneous w m) (t : S) {x z : σ → S}
    (hx : ∀ i, x i = t ^ w i * z i) : aeval x G = t ^ m * aeval z G := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hG (mem_support_iff.mp hd)
  have H_product_rule : ∏ i ∈ d.support, x i ^ d i = t ^ (∑ i ∈ d.support, d i * w i) * ∏ i ∈ d.support, z i ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hx i]
    ring
  have hm : ∑ i ∈ d.support, d i * w i = m := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    rfl
  rw [H_product_rule, hm]
  ring

theorem aeval_t_in_adjoin_t {σ R S : Type} [CommRing R] [Field S] [Algebra R S] (O : ValuationSubring S)
    (hR : ∀ r : R, algebraMap R S r ∈ O) {z : σ → S} (hz : ∀ i, z i ∈ O) (G : MvPolynomial σ R) :
    aeval z G ∈ O := by
  induction G using MvPolynomial.induction_on
  next r => rw [aeval_C]; exact hR r
  next G H hG hH => rw [map_add]; exact add_mem hG hH
  next G i hG => rw [map_mul, aeval_X]; exact mul_mem hG (hz i)

theorem monic_poly_root_in_valuation_subring_valuation_subring_evaluation_2 {R S : Type} [CommRing R] [Field S] (O : ValuationSubring S) (φ : R →+* S)
    {q : Polynomial R} (hq : q.Monic) (hc : ∀ i, φ (q.coeff i) ∈ O) {u : S} (hu : q.eval₂ φ u = 0) :
    u ∈ O := by
  by_contra hO
  rw [← O.valuation_le_one_iff, not_le] at hO
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, hq.leadingCoeff,
    map_one, one_mul] at hu
  have hn : q.natDegree ≠ 0 := by
    intro h
    rw [h, Finset.sum_range_zero, pow_zero, zero_add] at hu
    exact one_ne_zero hu
  have hle : O.valuation (u ^ q.natDegree) ≤ O.valuation u ^ (q.natDegree - 1) := by
    have h_product_bound_8 : u ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, φ (q.coeff i) * u ^ i := by
      linear_combination hu
    rw [h_product_bound_8, Valuation.map_neg]
    refine Valuation.map_sum_le _ fun i hi => ?_
    rw [map_mul, map_pow, ← one_mul (O.valuation u ^ (q.natDegree - 1))]
    exact mul_le_mul' ((O.valuation_le_one_iff _).2 (hc i))
      (pow_le_pow_right₀ hO.le (by rw [Finset.mem_range] at hi; omega))
  rw [map_pow] at hle
  exact absurd hle (not_le.mpr (pow_lt_pow_right₀ hO (by omega)))

end valuation_subring_evaluation

open valuation_subring_evaluation

public theorem p_adic_valuation_bound_theorem : p_adic_valuation_bound_tangent_approximation_valuation_bounds := by
  intro p _ S _ _ O t
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [O.valuation_le_one_iff]
  have ht : IsIntegral (ZMod p) t := Algebra.IsIntegral.isIntegral t
  refine monic_poly_root_in_valuation_subring_valuation_subring_evaluation_2 O ((algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).comp (algebraMap (ZMod p) _))
    (minpoly.monic ht) (fun i => ?_) ?_
  · rw [RingHom.comp_apply, ← ZMod.natCast_zmod_val ((minpoly (ZMod p) t).coeff i), map_natCast, map_natCast]
    exact natCast_mem O _
  · rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

public theorem weighted_homogeneous_valuation_bound_theorem : valuation_subring_evaluation := by
  intro 𝒞 g 𝓗 b p _ P hP S _ _ O x ξ a hI h_congruence hR l f e
  obtain ⟨ht, hR⟩ := hR
  simp only [Function.comp_apply] at ht hR
  have hK : ∀ r : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, algebraMap _ S r ∈ O :=
    fun r => (O.valuation_le_one_iff _).1 (p_adic_valuation_bound_theorem p S O r)
  have morphism_evaluation_at_points : ∀ r : ℤ, algebraMap ℤ S r ∈ O := fun r => by rw [eq_intCast]; exact intCast_mem O r
  let z : 𝒞.θ ⊕ 𝒞.η → S := fun i => x i / x (.inl a) ^ 𝒞.action_2 i
  have hxz : ∀ i, x i = x (.inl a) ^ 𝒞.action_2 i * z i := fun i => by
    simp only [z]
    field_simp
  have h_theta_last : ∀ c, z (.inl c) ∈ O := fun c => by
    simpa [z, Cone.action_2] using (hR c).1
  have hzI : ∀ G ∈ 𝒞.I, aeval z G = 0 := by
    intro G hG
    rw [← sum_weightedHomogeneousComponent 𝒞.action_2 G,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h0 : aeval x (weightedHomogeneousComponent 𝒞.action_2 m G) = 0 := hI _ (𝒞.cohomology_at_zero G hG m)
    rw [weighted_homogeneous_aeval_scaling_valuation_subring_evaluation_2 (weightedHomogeneousComponent_isWeightedHomogeneous (w := 𝒞.action_2) m G) _ hxz] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ht)
  have h_exists_root : ∀ y, z (.inr y) ∈ O := by
    intro y
    obtain ⟨q, hq, h_q_bound_2⟩ := 𝒞.integral y
    have h : (aeval z).toRingHom (q.eval₂ (rename Sum.inl).toRingHom (X (.inr y))) = 0 := hzI _ h_q_bound_2
    rw [Polynomial.hom_eval₂] at h
    have hc : ∀ i, ((aeval z).toRingHom.comp (rename Sum.inl).toRingHom) (q.coeff i) ∈ O := fun i => by
      show aeval z (rename Sum.inl (q.coeff i)) ∈ O
      rw [aeval_rename]
      exact aeval_t_in_adjoin_t O morphism_evaluation_at_points (fun c => h_theta_last c) _
    simpa using monic_poly_root_in_valuation_subring_valuation_subring_evaluation_2 O _ hq hc h
  have hz : ∀ i, z i ∈ O := by
    rintro (c | y)
    · exact h_theta_last c
    · exact h_exists_root y
  have hconst := weighted_homogeneous_aeval_scaling_valuation_subring_evaluation_2 (hP l f e).1 (x (.inl a)) hxz
  have h_linear_map_3 := fun c => weighted_homogeneous_aeval_scaling_valuation_subring_evaluation_2 ((hP l f e).2 c) (x (.inl a)) hxz
  have he := h_congruence l f e
  have key : ∀ c, aeval x (P.lin l f e c) * ξ c = x (.inl a) ^ (p * (𝒞.k₁ + 1) + b) *
      (aeval z (P.lin l f e c) * ((x (.inl a) ^ p * ξ c - x (.inl c) ^ p * ξ a) / x (.inl a) ^ (2 * p))) +
      ξ a / x (.inl a) ^ p * (aeval x (P.lin l f e c) * x (.inl c) ^ p) := by
    intro c
    rw [h_linear_map_3 c]
    field_simp
    ring
  have complex_sign_to_zmod2 : P.branch_scalar x ξ l f e = x (.inl a) ^ (p * (𝒞.k₁ + 1) + b) * (aeval z (P.const l f e) +
      ∑ c, aeval z (P.lin l f e c) * ((x (.inl a) ^ p * ξ c - x (.inl c) ^ p * ξ a) / x (.inl a) ^ (2 * p))) := by
    have hs : ∑ c, ξ a / x (.inl a) ^ p * (aeval x (P.lin l f e c) * x (.inl c) ^ p) = 0 := by
      rw [← Finset.mul_sum, he, mul_zero]
    rw [cone_polynomial_data.labeling_data.branch_scalar, hconst, Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, hs, add_zero,
      ← Finset.mul_sum]
    ring
  rw [complex_sign_to_zmod2, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (aeval_t_in_adjoin_t O hK hz _)
    (sum_mem fun c _ => mul_mem (aeval_t_in_adjoin_t O hK hz _) (hR c).2)))

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.tangent_approximation_valuation_bounds
