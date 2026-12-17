module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open MvPolynomial

namespace polynomial_divisibility_lift_2

theorem aeval_sum_var {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    eval_at_derivation c x (X v) = Sum.elim c x v := by
  simp [eval_at_derivation]

theorem aeval_constant {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    eval_at_derivation c x (C a) = a := by
  simp [eval_at_derivation]

theorem polynomial_divisibility_lift {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          eval_at_derivation c' x Q = (c' none * x (.inl none)) ^ K * eval_at_derivation c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, aeval_sum_var, aeval_constant, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨peirce_condition, h_eta_3⟩ := hp
    obtain ⟨rho_lift_mul, h_rho_cond_2⟩ := hq
    refine ⟨max peirce_condition rho_lift_mul, fun K hK => ?_⟩
    obtain ⟨rational_pauli_element, hQp⟩ := h_eta_3 K ((le_max_left _ _).trans hK)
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
      simp only [map_mul, hQ R c' x c t hc hx, aeval_sum_var, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, aeval_sum_var, Sum.elim_inl, Sum.elim_inr, hx]
      ring

theorem polynomial_family_divisibility_lift {γ ι φ κ : Type} [Fintype κ] (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ independent_pair_structure ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : independent_pair_structure ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, eval_at_derivation c' x (Q k) = (c' none * x (.inl none)) ^ K * eval_at_derivation c t (P k) := by
  choose K₀ hK₀ using fun k => polynomial_divisibility_lift (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem linear_polynomial_evaluation {γ ι ζ φ : Type} (𝒜 : group_action_separation_structure γ ι ζ φ) (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : poly_eval_via_split_hom c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c t Θ q = eval_at_derivation c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = eval_at_derivation c t (-𝒜.W.coeff 0) := by
    rw [poly_eval_via_split_hom, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, poly_eval_via_split_hom, Polynomial.eval₂_at_apply]

theorem unit_scaling_equivalence {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u) (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem unit_scaling_equation_rearrangement {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d) (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [unit_scaling_equivalence hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end polynomial_divisibility_lift_2

open polynomial_divisibility_lift_2 in
theorem existence_unit_criterion_instance : existence_of_unit_criterion := by
  intro γ ι ζ φ _ _ 𝒜 A e hW
  classical
  obtain ⟨K₁, h₁⟩ := polynomial_divisibility_lift (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := polynomial_divisibility_lift (φ := φ) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0))
  obtain ⟨K₃, h₃⟩ := polynomial_family_divisibility_lift (φ := φ) fun f => (𝒜.β f).eval (-𝒜.W.coeff 0)
  obtain ⟨field_data_2, h₄⟩ := polynomial_family_divisibility_lift (φ := φ) fun proper_subgroup_existence : φ × ζ =>
    (𝒜.z proper_subgroup_existence.1 proper_subgroup_existence.2).eval (-𝒜.W.coeff 0)
  obtain ⟨h_divisibility_lift, h₅⟩ := polynomial_family_divisibility_lift (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)
  set K := K₁ + K₂ + K₃ + field_data_2 + h_divisibility_lift with hK
  obtain ⟨valuation_ratio_condition_etale_subring_valuation, hD⟩ := h₁ K (by omega)
  obtain ⟨approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition, hP⟩ := h₂ K (by omega)
  obtain ⟨germ_at_zero_2, hB⟩ := h₃ K (by omega)
  obtain ⟨modular_family_torsion, one_point_weighted_sum_probabilistic_independence_bounds⟩ := h₄ K (by omega)
  obtain ⟨poly_map_2, hE⟩ := h₅ K (by omega)
  refine ⟨(X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
      (X (.inr (.inl none)) ^ A * valuation_ratio_condition_etale_subring_valuation * (∏ f, germ_at_zero_2 f) *
        (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
        X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
        ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map_2 f),
    X (.inl none) * X (.inr (.inl none)) * approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition * valuation_ratio_condition_etale_subring_valuation * (∏ f, germ_at_zero_2 f) *
      (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
      X (.inr (.inr (.inr 0))) * (X (.inl none) * X (.inr (.inl none))) ^ K * X (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      ((X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * valuation_ratio_condition_etale_subring_valuation * (∏ f, germ_at_zero_2 f) *
          (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
          X (.inr (.inr (.inr 1)))) *
        (X (.inr (.inr (.inr 1))) *
            ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map_2 f -
          X (.inr (.inr (.inr 0))) *
            ∑ f, X (.inr (.inr (.inl (f, 3)))) * X (.inr (independent_pair_structure.mk_n_pair f false)) ^ A * poly_map_2 f))
      fun h_hyp => (X (.inl none) * X (.inr (.inl none))) ^ (K + 1) *
        (X (.inr (.inl none)) ^ A * (∏ f, germ_at_zero_2 f) *
          (∏ f, (X (.inr (independent_pair_structure.mk_n_pair f true)) * X (.inr (independent_pair_structure.mk_n_pair f false)))) *
          X (.inr (.inr (.inr 0))) * X (.inr (.inr (.inr 1))) *
          ∑ f, X (.inr (.inr (.inl (f, 2)))) * X (.inr (independent_pair_structure.mk_n_pair f true)) ^ A * poly_map_2 f) *
        (X (.inr (independent_pair_structure.mk_n_pair h_hyp.1 h_hyp.2.1)) * modular_family_torsion (h_hyp.1, h_hyp.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [map_mul, map_pow, aeval_sum_var, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have bounded_integral_power_and_root := linear_polynomial_evaluation 𝒜 hW c t Θ hΘ
    have h_tau_3 : ∀ j s, eval_at_derivation c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (independent_pair_structure.mk_n_pair f s)) ^ A * poly_map_2 f) =
        (c' none * x (.inl none)) ^ K *
          weighted_sum_expression_number_field_p_adic_transfer A x (eval_at_derivation c t 𝒜.D) (fun f => eval_at_derivation c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, aeval_sum_var, Sum.elim_inr, hE R c' x c t hc hx, map_prod, weighted_sum_expression_number_field_p_adic_transfer,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [bounded_integral_power_and_root, map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, h_tau_3]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            one_point_weighted_sum_probabilistic_independence_bounds R c' x c t hc hx, h_tau_3] at h'
          exact (unit_scaling_equivalence hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_3] at h'
          exact (unit_scaling_equation_rearrangement hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, aeval_sum_var, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, h_tau_3]
          exact (unit_scaling_equation_rearrangement hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, aeval_sum_var, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            one_point_weighted_sum_probabilistic_independence_bounds R c' x c t hc hx, h_tau_3]
          exact (unit_scaling_equivalence hu hD' (by ring)).mpr (hs f s i)

end bounded_height_framework.V.number_field_p_adic_transfer
