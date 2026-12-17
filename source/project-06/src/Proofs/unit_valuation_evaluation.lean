module
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

private theorem unit_valuation_is_one_transcendence_basis_existence_3 {K : Type} [Field K] (O : ValuationSubring K) {x : K}
    (hx : x ≠ 0) (h₁ : x ∈ O) (h₂ : x⁻¹ ∈ O) : O.valuation x = 1 :=
  (O.valuation_eq_one_iff ⟨x, h₁⟩).1 <|
    isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, h₂⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

private theorem eval_mul_is_multiplicative (P : Pair) (b : Fin (P.M + 1)) (p q : MvPolynomial (Fin (P.M + 1)) ℤ) :
    height_bound_specialization.eval_ratio_polynomial P b (p * q) = height_bound_specialization.eval_ratio_polynomial P b p * height_bound_specialization.eval_ratio_polynomial P b q := by
  simp only [height_bound_specialization.eval_ratio_polynomial, map_mul]

theorem eval_in_valuation_ring (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hb : ∀ i, P.x i / P.x b ∈ O) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    height_bound_specialization.eval_ratio_polynomial P b p ∈ O := by
  unfold height_bound_specialization.eval_ratio_polynomial
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hb i)

theorem exists_unit_valuation_coefficient {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f)
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O)
    (hb : ∀ i, P.x i / P.x b ∈ O) :
    ∃ p, 𝒞.adjoin_subalgebra p = b ∧ O.valuation (height_bound_specialization.eval_ratio_polynomial P b (𝒞.s p)) = 1 := by
  have hden : O.valuation (𝒞.den : P.K) = 1 := by
    refine unit_valuation_is_one_transcendence_basis_existence_3 O (Nat.cast_ne_zero.2 𝒞.den_pos.ne') (by simp) ?_
    simpa using hQ (𝒞.den : ℚ)⁻¹
  by_contra h
  simp only [not_exists, not_and] at h
  have hlt : O.valuation (∑ t with 𝒞.adjoin_subalgebra t = b, height_bound_specialization.eval_ratio_polynomial P b (𝒞.r t * 𝒞.s t)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun t ht => ?_
    have hct : 𝒞.adjoin_subalgebra t = b := (Finset.mem_filter.1 ht).2
    rw [eval_mul_is_multiplicative, map_mul]
    have hs : O.valuation (height_bound_specialization.eval_ratio_polynomial P b (𝒞.s t)) < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (eval_in_valuation_ring P O b hb _)) (h t hct)
    calc O.valuation (height_bound_specialization.eval_ratio_polynomial P b (𝒞.r t)) * O.valuation (height_bound_specialization.eval_ratio_polynomial P b (𝒞.s t))
        ≤ 1 * O.valuation (height_bound_specialization.eval_ratio_polynomial P b (𝒞.s t)) :=
          by gcongr; exact (O.valuation_le_one_iff _).2 (eval_in_valuation_ring P O b hb _)
      _ < 1 := by rwa [one_mul]
  rw [𝒞.partition b, hden] at hlt
  exact lt_irrefl _ hlt

theorem valuation_of_u_eq_one {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f)
    (O : ValuationSubring P.K) (p : Fin 𝒞.finsupp_from_box) (hb : ∀ i, P.x i / P.x (𝒞.adjoin_subalgebra p) ∈ O)
    (hs : O.valuation (height_bound_specialization.eval_ratio_polynomial P (𝒞.adjoin_subalgebra p) (𝒞.s p)) = 1) (j : Fin P.r)
    (hj : O.valuation (aeval (fun i => P.x i / P.x (𝒞.adjoin_subalgebra p)) (P.g j)) = 1) (a : Fin 𝒞.eval_sum_or_single)
    (l : Fin m)
    (i : Fin P.n) : O.valuation (𝒞.u p a l i) = 1 := by
  obtain ⟨hu, hunit⟩ := 𝒞.unit p a l i
  obtain ⟨n, q, q', h₁, h₂⟩ := hunit j
  have hw : O.valuation (height_bound_specialization.eval_ratio_polynomial P (𝒞.adjoin_subalgebra p) (𝒞.s p * P.g j ^ n)) = 1 := by
    rw [eval_mul_is_multiplicative, map_mul, hs, one_mul]
    simp only [height_bound_specialization.eval_ratio_polynomial, map_pow]
    rw [hj, one_pow]
  have key : ∀ y : P.K,
      O.valuation (height_bound_specialization.eval_ratio_polynomial P (𝒞.adjoin_subalgebra p) (𝒞.s p * P.g j ^ n) * y) ≤ 1 → y ∈ O := by
    intro y hy
    rw [map_mul, hw, one_mul] at hy
    exact (O.valuation_le_one_iff y).1 hy
  refine unit_valuation_is_one_transcendence_basis_existence_3 O hu (key _ ?_) (key _ ?_)
  · rw [h₁]; exact (O.valuation_le_one_iff _).2 (eval_in_valuation_ring P O _ hb q)
  · rw [h₂]; exact (O.valuation_le_one_iff _).2 (eval_in_valuation_ring P O _ hb q')

end bounded_height_framework.height_bound_counting_lift.existence_of_type_and_map
