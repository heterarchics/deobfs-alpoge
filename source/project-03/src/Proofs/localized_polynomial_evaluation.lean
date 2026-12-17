module
public import Proofs.gaussian_theta_degree_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

section h_section_3

private theorem aeval_shifted_by_predicate {ι W : Type} [CommRing W] (T : ι → Prop)
    [DecidablePred T] (n : ι) (f : ι → W) (u : W) (hu : f n * u = 1) (E : MvPolynomial ι ℤ) :
    aeval f (shift_degree_to_sup_n T n E) = f n ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)) *
      aeval (fun i => if T i then f i * u else f i) E := by
  classical
  set D := E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)
  conv_rhs => rw [E.as_sum]
  simp only [shift_degree_to_sup_n, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ D := Finset.le_sup hm
  rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp)]
  have H_product_rule : (m.prod fun i k => (if T i then f i * u else f i) ^ k) =
      (m.prod fun i k => f i ^ k) * u ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
    simp only [Finsupp.prod, weighted_sum_of_finsupp_gaussian_theta_transformations, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp [mul_pow]
  rw [H_product_rule]
  have hD : f n ^ D = f n ^ (D - weighted_sum_of_finsupp_gaussian_theta_transformations T m) * f n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hu' : f n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m * u ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [hD]
  linear_combination (-(algebraMap ℤ W (E.coeff m)) * (m.prod fun i k => f i ^ k) *
    f n ^ (D - weighted_sum_of_finsupp_gaussian_theta_transformations T m)) * hu'

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def localized_eval_map {R : Type} [CommRing R] (f : height_bound_roth_theorem 𝒞 d₀ d' → R)
    (t : height_bound_roth_theorem 𝒞 d₀ d') : R :=
  if matches_bool_inl true t then f t * Ring.inverse (f (den true))
  else if matches_bool_inl false t then f t * Ring.inverse (f (den false))
  else if is_fin_dprime_subcase t then f t * Ring.inverse (f inject_unit) else f t

private theorem aeval_localized_up_to_unit {R : Type} [CommRing R] (f : height_bound_roth_theorem 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f inject_unit))
    (E : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ∃ U, IsUnit U ∧ aeval f (lift_element_gaussian_theta_transformations E) = U * aeval (localized_eval_map f) E := by
  classical
  unfold lift_element_gaussian_theta_transformations
  rw [aeval_shifted_by_predicate _ _ f _ (Ring.mul_inverse_cancel _ h₁)]
  rw [aeval_shifted_by_predicate _ _ _ (Ring.inverse (f (den false))) (by
    simpa [matches_bool_inl, den] using Ring.mul_inverse_cancel _ h₂)]
  rw [aeval_shifted_by_predicate _ _ _ (Ring.inverse (f inject_unit)) (by
    simpa [matches_bool_inl, inject_unit] using Ring.mul_inverse_cancel _ h₃)]
  have e₁ : ¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false) := by
    simp [matches_bool_inl, den]
  have e₂ : ¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true inject_unit := by
    simp [matches_bool_inl, inject_unit]
  have e₃ : ¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false inject_unit := by
    simp [matches_bool_inl, inject_unit]
  simp only [e₁, e₂, e₃, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg₂ (· * ·) rfl ?_⟩
  congr 2
  funext t
  rcases t with ⟨_ | _, _ | _⟩ | (_ | _) | _ <;>
    simp [localized_eval_map, matches_bool_inl, is_fin_dprime_subcase, den, inject_unit]

end h_section_3

section Relations

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem den_poly_monic_degree (c : Bool) :
    (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (index_d1_inj c k) : base_ring_multivariate_polynomial 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [monic_polynomial_degree_dprime, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem mv_poly_aeval_map_endo_eq {R : Type} [CommRing R] (ψ : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G).map ψ =
      aeval (fun v => (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG]

private theorem coeff_vanishing_ideal_membership {R : Type} [CommRing R] (ψ : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* R)
    (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (∀ k, ψ (extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      G ∈ Ideal.comap (aeval fun v => (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
        (Ideal.span {(monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := by
  have hc := den_poly_monic_degree (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← Polynomial.modByMonic_eq_zero_iff_dvd
    (hc.1.map ψ), ← mv_poly_aeval_map_endo_eq, ← Polynomial.map_modByMonic ψ hc.1]
  set r := aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G %ₘ monic_polynomial_degree_dprime c
  have hr : ∀ n, d' ≤ n → r.coeff n = 0 := fun n hn => by
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    refine (Polynomial.degree_modByMonic_lt _ hc.1).trans_le ?_
    rw [Polynomial.degree_eq_natDegree hc.1.ne_zero, hc.2]
    exact_mod_cast hn
  change (∀ k : Fin d', ψ (r.coeff k) = 0) ↔ r.map ψ = 0
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact h ⟨n, hn⟩
    · rw [hr n (not_lt.1 hn), map_zero]
  · intro h k
    simpa [Polynomial.coeff_map] using congrArg (fun q => q.coeff (k : ℕ)) h

private theorem coeff_vanishing_ideal_span_independent {R : Type} [CommRing R] (ψ : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* R)
    (c : Bool) (s t : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (hst : Ideal.span (s : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = Ideal.span (t : Set _)) :
    (∀ G ∈ s, ∀ k, ψ (extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      ∀ G ∈ t, ∀ k,
        ψ (extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0 := by
  have key : ∀ u : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ),
      (∀ G ∈ u, ∀ k,
        ψ (extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k) = 0) ↔
      Ideal.span (u : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
        Ideal.comap (aeval fun v => (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c v).map ψ)
          (Ideal.span {(monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map ψ}) := fun u => by
    rw [Ideal.span_le]
    constructor
    · intro h G hG
      exact (coeff_vanishing_ideal_membership ψ c G).1 (h G (Finset.mem_coe.1 hG))
    · intro h G hG
      exact (coeff_vanishing_ideal_membership ψ c G).2 (h (Finset.mem_coe.2 hG))
  rw [key, key, hst]

private theorem aeval_vanishing_ideal_equiv {R : Type} [CommRing R] (f : height_bound_roth_theorem 𝒞 d₀ d' → R)
    (h₁ : IsUnit (f (den true))) (h₂ : IsUnit (f (den false))) (h₃ : IsUnit (f inject_unit))
    (coeff_invert_map : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
    (h_subspace_bound : Ideal.span (coeff_invert_map : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I) (g e a a' : ℕ) :
    (∀ i, aeval f (all_generators_lifted (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ↔
      ∀ i, aeval f (lift_polynomial_by_case (d₀ := d₀) (d' := d') coeff_invert_map g e a a' i) = 0 := by
  have hz : ∀ E : base_ring_multivariate_polynomial 𝒞 d₀ d',
      aeval f (lift_element_gaussian_theta_transformations E) = 0 ↔ (aeval (localized_eval_map f)).toRingHom E = 0 := fun E => by
    obtain ⟨U, hU, hE⟩ := aeval_localized_up_to_unit f h₁ h₂ h₃ E
    rw [hE, hU.mul_right_eq_zero]
    rfl
  have hrel : Ideal.span (𝒞.noetherian_basis : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  have key : ∀ c, (∀ G ∈ 𝒞.noetherian_basis, ∀ k, aeval f (lift_element_gaussian_theta_transformations
        (extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0) ↔
      ∀ G ∈ coeff_invert_map, ∀ k, aeval f (lift_element_gaussian_theta_transformations
        (extract_coefficients_gaussian_theta_transformations c (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) G) k)) = 0 := fun c => by
    simp only [hz]
    exact coeff_vanishing_ideal_span_independent _ c _ _ (hrel.trans h_subspace_bound.symm)
  constructor
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).1 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))
  · intro h i
    rcases i with ⟨c, k | ⟨G, k⟩ | k⟩ | i | i
    · exact h (Sum.inl (c, Sum.inl k))
    · exact (key c).2 (fun G hG k => h (Sum.inl (c, Sum.inr (Sum.inl (⟨G, hG⟩, k))))) G.1 G.2 k
    · exact h (Sum.inl (c, Sum.inr (Sum.inr k)))
    · exact h (Sum.inr (Sum.inl i))
    · exact h (Sum.inr (Sum.inr i))

private theorem aeval_int_to_rat_eq_eval_witt_vector_weight_filtration (ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ) (E : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    aeval (fun t => (ζ t : ℚ)) E = ((eval ζ E : ℤ) : ℚ) := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add E F hE hF => simp [hE, hF]
  | mul_X E v hE => simp [hE]

end Relations

theorem equivalence_of_vanishing_conditions : equivalence_of_vanishing_prop := by
  intro 𝒞 d₀ d' g e a a' a₀ α coeff_invert_map h_subspace_bound
  refine ⟨fun ζ h₁ h₂ h₃ => ?_, fun p _ S _ _ x hunit => ?_⟩
  · have hcast : ∀ E : base_ring_multivariate_polynomial 𝒞 d₀ d',
        eval ζ E = 0 ↔ aeval (fun t => (ζ t : ℚ)) E = 0 := fun E => by
      rw [aeval_int_to_rat_eq_eval_witt_vector_weight_filtration, Int.cast_eq_zero]
    simp only [hcast]
    exact aeval_vanishing_ideal_equiv _ (isUnit_iff_ne_zero.2 (by exact_mod_cast h₁))
      (isUnit_iff_ne_zero.2 (by exact_mod_cast h₂)) (isUnit_iff_ne_zero.2 (by exact_mod_cast h₃))
      coeff_invert_map h_subspace_bound g e a a'
  · have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have hu := isUnit_iff_ne_zero.mp hunit
    simp only [discriminant_element, map_mul, aeval_X, WittVector.mul_coeff_zero, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, -⟩, -⟩, -⟩ := hu
    exact aeval_vanishing_ideal_equiv x (WittVector.isUnit_of_coeff_zero_ne_zero _ h₁)
      (WittVector.isUnit_of_coeff_zero_ne_zero _ h₂) (WittVector.isUnit_of_coeff_zero_ne_zero _ h₃)
      coeff_invert_map h_subspace_bound g e a a'

end bounded_height_framework.gaussian_theta_transformations
