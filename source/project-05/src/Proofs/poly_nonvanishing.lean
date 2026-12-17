module
public import Proofs.derivation_ideal_preserve

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial derivation_ideal_preservation polynomial_derivations_and_radical_ideals

theorem gluing_data_structure_derivation_height_main.multivariate_polynomial_nonvanishing {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : aeval_scaling_coefficients ρ) {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.good_basis_structure_derivation_height_main o ξ) (hΛ : ∀ b, ω.Λ b = ∅) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : aeval_scaling_coefficients σ) (h_is_pull_family_4 : ∃ i, aeval ξ (σ i) ≠ 0) :
    ω.derivation_valuation_condition_good_points_derivations o ξ σ := by
  classical
  obtain ⟨i₀, hi₀⟩ := h_is_pull_family_4
  intro O b hk tail_in_ball h_x_ne_zero
  obtain ⟨h, hh⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup Φ (hΛ b)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  have hδ : ∀ i y, aeval x (derivation_from_polynomials (h i) y) = Φ.D i (aeval x y) :=
    fun i y => aeval_commutes_with_derivation (Φ.D i) (hh i) y
  let word : List (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k → MvPolynomial (Fin (r + 1)) k :=
    fun l y => l.foldr (fun j y => derivation_from_polynomials (h j) y) y
  have h_intro_56 : ∀ l y, aeval x (word l y) = (l.map Φ.D).foldr (fun D f => D f) (aeval x y) := by
    intro l y
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [word, List.foldr_cons, List.map_cons] at ih ⊢
      rw [hδ, ih]
  by_contra hno
  push_neg at hno
  have hlt : ∀ i l, O.valuation (aeval x (word l (σ i))) < 1 := by
    intro i l
    rw [h_intro_56]
    refine hno i (l.map Φ.D) fun D hD a => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hD
    exact ⟨Φ.e j a, (Φ.coloring_product_expansion j a).symm⟩
  have hx0 : aeval x (σ i₀) ≠ 0 := by
    obtain ⟨e, he⟩ := hσ i₀
    have hxs : x = (ξ b)⁻¹ • ξ := funext fun l => by simp [x, div_eq_inv_mul]
    rw [hxs, tensor_product_transcendence_degree.aeval_homogeneous_scaling_valuation_subring_evaluation_bounds he]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero tail_in_ball)) hi₀
  let φ : MvPolynomial (Fin (r + 1)) k →+* O :=
    eval₂Hom ((algebraMap k K).codRestrict O.toSubring hk) fun l => ⟨x l, h_x_ne_zero l⟩
  have hφ : ∀ y, (φ y : K) = aeval x y := by
    intro y
    rw [aeval_def]
    exact eval₂_comp_left O.toSubring.subtype _ _ y
  set P0 := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) with hP0
  set I : Ideal (MvPolynomial (Fin (r + 1)) k) :=
    P0 ⊔ Ideal.span (Set.range fun q : ι' × List (Fin Φ.n) => word q.2 (σ q.1))
  have h_derivation_stability : ∀ i, ∀ y ∈ P0, derivation_from_polynomials (h i) y ∈ P0 := by
    intro i y hy
    rw [hP0, RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  have h_derivation_in_i : ∀ i, ∀ y ∈ I, derivation_from_polynomials (h i) y ∈ I := by
    intro i y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine add_mem (Ideal.mem_sup_left (h_derivation_stability i a ha)) (Ideal.mem_sup_right ?_)
    refine derivation_preserves_span_derivation_ideal_preservation (derivation_from_polynomials (h i)) ?_ c hc
    rintro _ ⟨q, rfl⟩
    exact Ideal.subset_span ⟨(q.1, i :: q.2), rfl⟩
  set Q := Ideal.comap φ (IsLocalRing.maximalIdeal O) with hQ
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hIQ : I ≤ Q := by
    refine sup_le (fun y hy => ?_) (Ideal.span_le.2 ?_)
    · have h0 : φ y = 0 := Subtype.ext (by rw [hφ]; exact RingHom.mem_ker.1 hy)
      rw [hQ, Ideal.mem_comap, h0]
      exact zero_mem _
    · rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, hQ, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hφ]
      exact hlt q.1 q.2
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.IsPrime.radical_le_iff ‹Q.IsPrime›).2 hIQ)
  haveI : p.IsPrime := hp.1.1
  have pderiv_in_p : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
    rw [← derivation_from_polynomials_apply]
    exact derivation_preserves_minimal_primes (derivation_from_polynomials (h i)) (derivation_preserves_radical _ (h_derivation_in_i i))
      (Ideal.radical_isRadical I) hp y hy
  have h_ker_le : P0 ≤ p := fun y hy => hp.1.2 (Ideal.le_radical (Ideal.mem_sup_left hy))
  have hle := transcendence_degree_linear_independence.prime_ideal_kernel_equality hρ Φ (hΛ b) tail_in_ball (fun i l => (hh i l).symm) p h_ker_le pderiv_in_p
  have hpq_result : σ i₀ ∈ p :=
    hp.1.2 (Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨(i₀, []), rfl⟩)))
  exact hx0 (RingHom.mem_ker.1 (hle hpq_result))

end valuation_height_bounds_4.derivation_height_main
