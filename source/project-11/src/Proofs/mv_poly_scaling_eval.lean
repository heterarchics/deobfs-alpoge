import Proofs.polynomial_system_height

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open MvPolynomial

theorem mv_poly_eval_sum_inl_inr {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (X v) = Sum.elim c x v := by
  simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

private theorem mv_poly_eval_sum_const {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x (C a) = a := by
  simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

private theorem mv_poly_scaling_existence {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : secondary_index_type ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x Q = (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, mv_poly_eval_sum_inl_inr, mv_poly_eval_sum_const, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨alg_closure_zmod_p_unitary_approximation_setup, h_eta⟩ := hp
    obtain ⟨rho_lift_mul, h_rho_cond_2⟩ := hq
    refine ⟨max alg_closure_zmod_p_unitary_approximation_setup rho_lift_mul, fun K hK => ?_⟩
    obtain ⟨rational_pauli_element, hQp⟩ := h_eta K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := h_rho_cond_2 K ((le_max_right _ _).trans hK)
    refine ⟨rational_pauli_element + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr, hx]
      ring

private theorem mv_poly_family_scaling_existence {γ ι φ κ : Type} [Finite κ]
    (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : secondary_index_type ι φ → R) (c : γ → R)
        (t : ι → R), (∀ g, c' (some g) = c' none * c g) →
        (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (Q k) = (c' none * x (.inl none)) ^ K * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t (P
              k) := by
  have := Fintype.ofFinite κ
  choose K₀ hK₀ using fun k => mv_poly_scaling_existence (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem linear_polynomial_eval_substitution {γ ι ζ φ : Type} (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1) {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R)
    (h : polynomial_eval_via_hom c t Θ 𝒜.W = 0) (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    polynomial_eval_via_hom c t Θ q = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t (-𝒜.W.coeff 0) := by
    rw [polynomial_eval_via_hom, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, polynomial_eval_via_hom, Polynomial.eval₂_at_apply]

theorem unit_cancellation_mul {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d)
    (hu : IsUnit u) (hn : u * n = d * b) : d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem unit_linear_diophantine_equiv {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s)) (hn : u * s * n = d * (m * s - u * v)) :
    d * a = n ↔ m * s = u * (v + a * s) := by
  rw [unit_cancellation_mul hd hus hn]
  constructor <;> intro h <;> linear_combination -h

theorem existence_denominator_cofactor_numerator {γ ι ζ φ : Type} [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ ι ζ φ) (A e
    : ℕ)
    (hW : 𝒜.W.natDegree = 1) : ∃ den cof num, unit_equivalence_and_divisibility_condition 𝒜 A e den cof num := by
  classical
  set θ := -𝒜.W.coeff 0
  obtain ⟨K₁, h₁⟩ := mv_poly_scaling_existence (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := mv_poly_scaling_existence (φ := φ) (∏ f, (𝒜.β f).eval θ)
  obtain ⟨K₃, h₃⟩ := mv_poly_family_scaling_existence (φ := φ) fun f => (𝒜.β f).eval θ
  obtain ⟨field_data, h₄⟩ := mv_poly_family_scaling_existence (φ := φ) fun proper_subgroup_existence : φ × ζ =>
    (𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval θ
  obtain ⟨h_divisibility_lift, h₅⟩ := mv_poly_family_scaling_existence (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval θ
  set K := K₁ + K₂ + K₃ + field_data + h_divisibility_lift
  obtain ⟨complexified_derivative_map, hD⟩ := h₁ K (by omega)
  obtain ⟨is_real_differentiable, hP⟩ := h₂ K (by omega)
  obtain ⟨germ_at_zero, hB⟩ := h₃ K (by omega)
  obtain ⟨modular_family_torsion, morphism_evaluation_at_points⟩ := h₄ K (by omega)
  obtain ⟨poly_map, hE⟩ := h₅ K (by omega)
  set N : MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ := X (.inl none) * X (.inr (.inl none))
  set n : MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ :=
    ∏ f, X (.inr (secondary_index_type.secondary_index_pair f true)) * X (.inr (secondary_index_type.secondary_index_pair f false))
  set S : Fin 4 → Bool → MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ := fun j s =>
    ∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (secondary_index_type.secondary_index_pair f s)) ^ A * poly_map f
  set U : Fin 2 → MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ := fun j => X (.inr (.inr (.inr j)))
  set y : MvPolynomial (Option γ ⊕ secondary_index_type ι φ) ℤ := X (.inr (.inl none)) ^ A
  refine ⟨N ^ (K + 1) * (y * complexified_derivative_map * (∏ f, germ_at_zero f) * n * U 0 * U 1 * S 2 true),
    N * is_real_differentiable * complexified_derivative_map * (∏ f, germ_at_zero f) * n * U 0 * N ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      (N ^ (K + 1) * (y * complexified_derivative_map * (∏ f, germ_at_zero f) * n * U 1) * (U 1 * S 2 true - U 0 * S 3 false))
      fun h_hyp => N ^ (K + 1) * (y * (∏ f, germ_at_zero f) * n * U 0 * U 1 * S 2 true) *
        (X (.inr (secondary_index_type.secondary_index_pair h_hyp.1 h_hyp.2.1)) * modular_family_torsion (h_hyp.1, h_hyp.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [N, map_mul, map_pow, mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have bounded_integral_power_and_root := linear_polynomial_eval_substitution 𝒜 hW c t Θ hΘ
    have hS : ∀ j s, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (S j s) = (c' none * x (.inl none)) ^ K *
        weighted_sum_expression_height_function_properties A x (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D)
            (fun f => mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t ((𝒜.β f).eval θ)) j s := by
      intro j s
      simp only [S, map_sum, map_mul, map_pow, mv_poly_eval_sum_inl_inr, Sum.elim_inr, hE R c' x c t hc hx,
        map_prod, weighted_sum_expression_height_function_properties, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [bounded_integral_power_and_root, N, n, U, y, map_mul, map_pow, map_prod, mv_poly_eval_sum_inl_inr, Sum.elim_inl,
      Sum.elim_inr, hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hS]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
          h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2,
        h2.pow A, true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, morphism_evaluation_at_points R c' x c t hc hx, hS] at h'
          exact (unit_cancellation_mul hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS] at h'
          exact (unit_linear_diophantine_equiv hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hS]
          exact (unit_linear_diophantine_equiv hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, mv_poly_eval_sum_inl_inr, Sum.elim_inl, Sum.elim_inr,
            hB R c' x c t hc hx, morphism_evaluation_at_points R c' x c t hc hx, hS]
          exact (unit_cancellation_mul hu hD' (by ring)).mpr (hs f s i)

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
