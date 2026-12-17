module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

section h_section_4

variable {ι A : Type} [CommRing A]

private lemma finprod_unit_factorization (T : ι → Prop) [DecidablePred T] (f : ι → A) (n : ι)
    (hu : IsUnit (f n)) (m : ι →₀ ℕ) :
    (m.prod fun i e => f i ^ e) = f n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m *
      m.prod fun i e => (if T i then f i * Ring.inverse (f n) else f i) ^ e := by
  simp only [Finsupp.prod, weighted_sum_of_finsupp_gaussian_theta_transformations, Finsupp.sum]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rw [← mul_pow, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one]
  · rw [pow_zero, one_mul]

private lemma eval2_full_trunc (T : ι → Prop) [DecidablePred T] (n : ι) (E : MvPolynomial ι ℤ)
    (f g : ι → A) (hu : IsUnit (f n))
    (hg : ∀ i, g i = if T i then f i * Ring.inverse (f n) else f i) :
    MvPolynomial.eval₂ (Int.castRingHom A) f (shift_degree_to_sup_n T n E) =
      f n ^ E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) * MvPolynomial.eval₂ (Int.castRingHom A) g E := by
  have hg' : g = fun i => if T i then f i * Ring.inverse (f n) else f i := funext hg
  subst hg'
  conv_rhs => enter [2]; rw [E.as_sum]
  simp only [shift_degree_to_sup_n, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), finprod_unit_factorization T f n hu m]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Finset.le_sup (f := weighted_sum_of_finsupp_gaussian_theta_transformations T) hm)
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end h_section_4

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private lemma qualifying_implies_not {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'}
    (h : matches_bool_inl c t) : ¬ is_fin_dprime_subcase t := by
  rcases t with ⟨c', v⟩ | t
  · simp [is_fin_dprime_subcase]
  · simp [matches_bool_inl] at h

private lemma witt_vector_den_exclusive {t : height_bound_roth_theorem 𝒞 d₀ d'} (h : matches_bool_inl true t) :
    ¬ matches_bool_inl false t := by
  rcases t with ⟨c', _ | v⟩ | t
  · simp [matches_bool_inl] at h
  · simp only [matches_bool_inl] at h ⊢
    simp [h]
  · simp [matches_bool_inl] at h

private lemma den_not_labeled (c c' : Bool) :
    ¬ matches_bool_inl c (den c' : height_bound_roth_theorem 𝒞 d₀ d') := by
  simp [matches_bool_inl, den]

private lemma witt_vector_den_neq_zero (c : Bool) :
    ¬ matches_bool_inl c (inject_unit : height_bound_roth_theorem 𝒞 d₀ d') := by
  simp [matches_bool_inl, inject_unit]

private lemma witt_vector_zero_not_special : ¬ is_fin_dprime_subcase (inject_unit : height_bound_roth_theorem 𝒞 d₀ d') := by
  simp [is_fin_dprime_subcase, inject_unit]

private lemma unit_factor_of_aeval (x : valuation_ring_structure p (height_bound_roth_theorem 𝒞 d₀ d') S) (ht : IsUnit (x (den true)))
    (hf : IsUnit (x (den false))) (hc : IsUnit (x inject_unit)) (E : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ∃ k, MvPolynomial.aeval x (lift_element_gaussian_theta_transformations E) = k * eval_ring_hom_to_witt x E := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : height_bound_roth_theorem 𝒞 d₀ d' → WittVector p S,
      g = fun t => if matches_bool_inl true t then normalized_coefficient_map x t else x t := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : height_bound_roth_theorem 𝒞 d₀ d' → WittVector p S,
      g = fun t => if is_fin_dprime_subcase t then x t else normalized_coefficient_map x t := ⟨_, rfl⟩
  have v₁ : g₁ (den false) = x (den false) := by
    rw [hg₁]; simp only [den_not_labeled, ↓reduceIte]
  have v₂ : g₂ inject_unit = x inject_unit := by
    rw [hg₂]
    simp only [witt_vector_zero_not_special, normalized_coefficient_map, witt_vector_den_neq_zero, ↓reduceIte]
  have e₁ : ∀ t, g₁ t =
      if matches_bool_inl true t then x t * Ring.inverse (x (den true)) else x t := by
    intro t
    rw [hg₁]
    by_cases h : matches_bool_inl true t
    · simp only [h, normalized_coefficient_map, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have e₂ : ∀ t, g₂ t =
      if matches_bool_inl false t then g₁ t * Ring.inverse (g₁ (den false)) else g₁ t := by
    intro t
    rw [v₁, hg₁, hg₂]
    by_cases h : matches_bool_inl false t
    · have h₁ := qualifying_implies_not h
      have h₂ : ¬ matches_bool_inl true t := fun h' => witt_vector_den_exclusive h' h
      simp only [h, h₁, h₂, normalized_coefficient_map, ↓reduceIte]
    · by_cases h' : is_fin_dprime_subcase t
      · have h₂ : ¬ matches_bool_inl true t := fun h'' => qualifying_implies_not h'' h'
        simp only [h', h, h₂, ↓reduceIte]
      · by_cases h₂ : matches_bool_inl true t
        · simp only [h', h, h₂, ↓reduceIte]
        · simp only [h', h, h₂, normalized_coefficient_map, ↓reduceIte]
  have e₃ : ∀ t, normalized_coefficient_map x t =
      if is_fin_dprime_subcase t then g₂ t * Ring.inverse (g₂ inject_unit) else g₂ t := by
    intro t
    rw [v₂, hg₂]
    by_cases h : is_fin_dprime_subcase t
    · have h₁ : ¬ matches_bool_inl true t := fun h' => qualifying_implies_not h' h
      have h₂ : ¬ matches_bool_inl false t := fun h' => qualifying_implies_not h' h
      simp only [h, h₁, h₂, normalized_coefficient_map, ↓reduceIte]
    · simp only [h, ↓reduceIte]
  have u₁ : IsUnit (g₁ (den false)) := v₁ ▸ hf
  have sum_problem_instance_parameters : IsUnit (g₂ inject_unit) := v₂ ▸ hc
  rw [MvPolynomial.aeval_def, algebraMap_int_eq, lift_element_gaussian_theta_transformations, eval2_full_trunc _ _ _ x g₁ ht e₁,
    eval2_full_trunc _ _ _ g₁ g₂ u₁ e₂, eval2_full_trunc _ _ _ g₂ (normalized_coefficient_map x) sum_problem_instance_parameters e₃,
    ← mul_assoc, ← mul_assoc]
  exact ⟨_, rfl⟩

private lemma witt_vector_unit_coeff_zero_product_gaussian_theta_transformations {a b : WittVector p S} (h : IsUnit ((a * b).coeff 0)) :
    IsUnit (a.coeff 0) ∧ IsUnit (b.coeff 0) := by
  rw [WittVector.mul_coeff_zero] at h
  exact IsUnit.mul_iff.mp h

private lemma resultant_commutes_with_ring_map_gaussian_theta_transformations {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (discriminant_of_polynomial c d h) = discriminant_of_polynomial (c.map f) d (h.map f) := by
  unfold discriminant_of_polynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, multiplication_matrix, remainder_coeff_vector,
    Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma pseudo_division_vanishing {K : Type*} [Field K] {c q h : K[X]} (hc : c.Monic)
    (hq : q ≠ 0) (h_fourth_component_4 : q.natDegree < c.natDegree) (hdvd : c ∣ q * h) :
    discriminant_of_polynomial c c.natDegree h = 0 := by
  unfold discriminant_of_polynomial
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => q.coeff j, fun h0 => hq ?_, ?_⟩
  · have := congr_fun h0 ⟨q.natDegree, h_fourth_component_4⟩
    exact leadingCoeff_eq_zero.mp this
  · have key : (q * h) %ₘ c =
        ∑ j : Fin c.natDegree, q.coeff j • ((X ^ (j : ℕ) * h) %ₘ c) := by
      conv_lhs => rw [q.as_sum_range' c.natDegree h_fourth_component_4]
      rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => monomial j (q.coeff j) * h)]
      simp only [← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul]
    funext i
    have hz := congr_arg (fun r => r.coeff (i : ℕ)) key
    simp only [(modByMonic_eq_zero_iff_dvd hc).mpr hdvd, coeff_zero, finsetSum_coeff,
      coeff_smul, smul_eq_mul] at hz
    simp only [Matrix.mulVec, dotProduct, multiplication_matrix, remainder_coeff_vector, Matrix.of_apply,
      Pi.zero_apply, hz, mul_comm]

private lemma monic_pseudo_deriv_separable {K : Type*} [Field K] [IsAlgClosed K] {c : K[X]}
    (hc : c.Monic) (h : discriminant_of_polynomial c c.natDegree (derivative c) ≠ 0) : c.Separable := by
  classical
  by_contra hns
  rw [← nodup_roots_iff_of_splits hc.ne_zero (IsAlgClosed.splits c),
    Multiset.nodup_iff_count_le_one] at hns
  push Not at hns
  obtain ⟨r, hr⟩ := hns
  rw [count_roots] at hr
  obtain ⟨hr₀, hr₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hc.ne_zero).mp hr
  have cq_ne_zero : (X - C r) * (c /ₘ (X - C r)) = c := mul_divByMonic_eq_iff_isRoot.mpr hr₀
  have hq : c /ₘ (X - C r) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at cq_ne_zero
    exact hc.ne_zero cq_ne_zero.symm
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hr₁
  refine h (pseudo_division_vanishing hc hq ?_ ⟨s, ?_⟩)
  · conv_rhs => rw [← cq_ne_zero]
    rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
    omega
  · conv_rhs => rw [← cq_ne_zero]
    rw [hs]
    ring

private lemma monic_splits_into_linear_factors_gaussian_theta_transformations {R : Type*} [CommRing R] [IsDomain R] {c : R[X]} {d : ℕ}
    (hc : c.Monic) (hd : c.natDegree = d) (ρ : Fin d → R) (hρ : Function.Injective ρ)
    (bounded_integral_power_and_root : ∀ σ, c.eval (ρ σ) = 0) : c = ∏ σ, (X - C (ρ σ)) := by
  have hsub : Finset.univ.val.map ρ ≤ c.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hρ Finset.univ.nodup)]
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.mp hr
    exact (mem_roots hc.ne_zero).mpr (bounded_integral_power_and_root σ)
  have heq : Finset.univ.val.map ρ = c.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hd] using card_roots' c)
  have H_product_rule := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := c) (by rw [← heq]; simp [hd])
  rw [hc.leadingCoeff, C_1, one_mul, ← heq, Multiset.map_map] at H_product_rule
  rw [← H_product_rule]
  rfl

private lemma char_poly_monic_gaussian_theta_transformations (c : Bool) :
    (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private lemma constructed_poly_nat_degree (c : Bool) :
    (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  unfold monic_polynomial_degree_dprime
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem main_result_150 : root_factorization_implication := by
  intro hroots 𝒞 d₀ d' a₀ α c p _ S _ _ _ x hunit
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.alg_closure p) S).injective p
  simp only [discriminant_element, map_mul, MvPolynomial.aeval_X, Fintype.prod_bool] at hunit
  obtain ⟨hunit, -⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hunit
  obtain ⟨hunit, -⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hunit
  obtain ⟨hunit, -⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hunit
  obtain ⟨hden, hnorm⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hunit
  obtain ⟨hden, h_shift_degree_eq⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hden
  obtain ⟨h_eval_eq_3, hfalse⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hden
  obtain ⟨hnt, submodule_bounded_integer_generator⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hnorm
  obtain ⟨hnt, -⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hnt
  obtain ⟨hnt, -⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hnt
  obtain ⟨submodule_bounded_integer_generator, -⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations submodule_bounded_integer_generator
  obtain ⟨submodule_bounded_integer_generator, -⟩ := witt_vector_unit_coeff_zero_product_gaussian_theta_transformations submodule_bounded_integer_generator
  have hdisc : IsUnit ((MvPolynomial.aeval x (lift_element_gaussian_theta_transformations (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d'
      (derivative (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c))))).coeff 0) := by
    cases c
    exacts [submodule_bounded_integer_generator, hnt]
  obtain ⟨k, hk⟩ := unit_factor_of_aeval x
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_eval_eq_3.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ hfalse.ne_zero)
    (WittVector.isUnit_of_coeff_zero_ne_zero _ h_shift_degree_eq.ne_zero)
    (discriminant_of_polynomial (monic_polynomial_degree_dprime c) d' (derivative (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)))
  rw [hk] at hdisc
  have complex_sign_to_zmod2 := (witt_vector_unit_coeff_zero_product_gaussian_theta_transformations hdisc).2
  have h_nat_degree_bound_3 := (char_poly_monic_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)
  have total_coeff_degree :
      ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).natDegree = d' := by
    rw [(char_poly_monic_gaussian_theta_transformations c).natDegree_map, constructed_poly_nat_degree]
  rw [resultant_commutes_with_ring_map_gaussian_theta_transformations _ (char_poly_monic_gaussian_theta_transformations c), ← derivative_map] at complex_sign_to_zmod2
  change IsUnit (WittVector.constantCoeff _) at complex_sign_to_zmod2
  rw [resultant_commutes_with_ring_map_gaussian_theta_transformations _ h_nat_degree_bound_3, ← derivative_map] at complex_sign_to_zmod2
  have hsep := monic_pseudo_deriv_separable (h_nat_degree_bound_3.map _)
    (by rw [h_nat_degree_bound_3.natDegree_map WittVector.constantCoeff, total_coeff_degree]; exact complex_sign_to_zmod2.ne_zero)
  obtain ⟨ρ, bounded_integral_power_and_root, hinj, term_bwdzne⟩ := hroots p S d' _ h_nat_degree_bound_3 total_coeff_degree hsep
  refine ⟨ρ, monic_splits_into_linear_factors_gaussian_theta_transformations h_nat_degree_bound_3 total_coeff_degree ρ ?_ bounded_integral_power_and_root, hinj, term_bwdzne⟩
  intro σ τ hστ
  exact hinj (congr_arg (fun w : WittVector p S => w.coeff 0) hστ)

end bounded_height_framework_2.gaussian_theta_transformations
