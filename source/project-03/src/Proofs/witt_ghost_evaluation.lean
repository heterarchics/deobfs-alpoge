module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.witt_ghost_evaluation

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

section valuation_linear_combination_transcendence

theorem aeval_weighted_homogeneous_scaling_witt_ghost_evaluation {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ω : σ → ℕ} {m : ℕ} {Q : MvPolynomial σ R} (hQ : Q.IsWeightedHomogeneous ω m) (c : A)
    (z : σ → A) : aeval (fun v => c ^ ω v * z v) Q = c ^ m * aeval z Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight ω d = m := hQ (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show (∑ i ∈ d.support, ω i * d i) = ∑ i ∈ d.support, d i * ω i from
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _]
  ring

theorem teichmuller_witt_coeff_one {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] (a : k) (y : WittVector p k) :
    (WittVector.teichmuller p a * y).coeff 1 = a ^ p * y.coeff 1 := by
  obtain ⟨F, hF⟩ := WittVector.nth_mul_coeff p k 0
  have key : ∀ z : WittVector p k, (WittVector.teichmuller p a * z).coeff 1 =
      z.coeff 1 * a ^ p + F (WittVector.truncateFun 1 (WittVector.teichmuller p a))
        (WittVector.truncateFun 1 z) := by
    intro z
    have := hF (WittVector.teichmuller p a) z
    simp only [zero_add, pow_one, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p a 1 one_pos, zero_mul] at this
    exact this
  have pred_trace : WittVector.truncateFun 1 y =
      WittVector.truncateFun 1 (WittVector.teichmuller p (y.coeff 0)) := by
    ext i
    fin_cases i
    simp [WittVector.coeff_truncateFun, WittVector.teichmuller_coeff_zero]
  have h0 := key (WittVector.teichmuller p (y.coeff 0))
  rw [← map_mul, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
    WittVector.teichmuller_coeff_pos p _ 1 one_pos, zero_mul, zero_add] at h0
  rw [key y, pred_trace, ← h0, add_zero, mul_comm]

theorem resultant_commutes_with_ring_map_gaussian_theta_transformations {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    f (discriminant_of_polynomial c d h) = discriminant_of_polynomial (c.map f) d (h.map f) := by
  unfold discriminant_of_polynomial multiplication_matrix remainder_coeff_vector
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]
  simp

theorem roots_determine_multiset {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a b : Fin d → R) (hb : Function.Injective b)
    (bounded_integral_power_and_root : ∀ σ, (∏ τ, (Polynomial.X - Polynomial.C (a τ))).eval (b σ) = 0) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hq : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) =
      ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hroots : (∏ τ, (Polynomial.X - Polynomial.C (a τ))).roots = Finset.univ.val.map a := by
    rw [hq, Polynomial.roots_multiset_prod_X_sub_C]
  have kernel_nonzero : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (a τ)).ne_zero
  have hle : Finset.univ.val.map b ≤ Finset.univ.val.map a := by
    rw [← hroots]
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hb Finset.univ.nodup)).2 ?_
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (Polynomial.mem_roots kernel_nonzero).2 (bounded_integral_power_and_root σ)
  exact (Multiset.eq_of_le_of_card_le hle (by simp)).symm

end valuation_linear_combination_transcendence

section h_section_3

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem additive_witt_ghost_evaluation (a b : ι →₀ ℕ) :
    weighted_sum_of_finsupp_gaussian_theta_transformations T (a + b) = weighted_sum_of_finsupp_gaussian_theta_transformations T a + weighted_sum_of_finsupp_gaussian_theta_transformations T b := by
  unfold weighted_sum_of_finsupp_gaussian_theta_transformations
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun i _ _ => by split_ifs <;> simp)

theorem single_zero_witt_ghost_evaluation {n : ι} (hn : ¬ T n) (k : ℕ) :
    weighted_sum_of_finsupp_gaussian_theta_transformations T (Finsupp.single n k) = 0 := by
  unfold weighted_sum_of_finsupp_gaussian_theta_transformations
  rw [Finsupp.sum_single_index (by simp)]
  simp [hn]

theorem support_weight_preserved (T' : ι → Prop) [DecidablePred T'] {n : ι}
    (hn : ¬ T' n) (D : ℕ) (E : MvPolynomial ι ℤ) {m' : ι →₀ ℕ}
    (hm' : m' ∈ (mv_bounded_trunc T n D E).support) :
    ∃ m ∈ E.support, weighted_sum_of_finsupp_gaussian_theta_transformations T' m' = weighted_sum_of_finsupp_gaussian_theta_transformations T' m := by
  classical
  unfold mv_bounded_trunc at hm'
  obtain ⟨m, hm, h_m_lt_z⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm')
  have h := MvPolynomial.support_monomial_subset h_m_lt_z
  rw [Finset.mem_singleton] at h
  exact ⟨m, hm, by rw [h, additive_witt_ghost_evaluation, single_zero_witt_ghost_evaluation T' hn, add_zero]⟩

theorem aeval_factorization_witt_ghost_evaluation (n : ι) {A : Type*} [CommRing A] (x : ι → A)
    (hx : IsUnit (x n)) (D : ℕ) (E : MvPolynomial ι ℤ)
    (hD : ∀ m ∈ E.support, weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ D) :
    aeval x (mv_bounded_trunc T n D E) =
      x n ^ D * aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  classical
  set v := Ring.inverse (x n)
  have boolean_component_weight : x n * v = 1 := Ring.mul_inverse_cancel _ hx
  have hy : (fun i => if T i then x i * v else x i) = fun i => x i * (if T i then v else 1) := by
    funext i; split_ifs <;> simp
  rw [hy]
  conv_rhs => rw [E.as_sum]
  simp only [mv_bounded_trunc, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpd := hD m hm
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  have H_product_rule : (m.prod fun i k => (x i * (if T i then v else 1)) ^ k) =
      (m.prod fun i k => x i ^ k) * v ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, weighted_sum_of_finsupp_gaussian_theta_transformations, Finsupp.sum]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [H_product_rule]
  have hD' : x n ^ D * v ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m = x n ^ (D - weighted_sum_of_finsupp_gaussian_theta_transformations T m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd, pow_add]
    rw [mul_assoc, ← mul_pow, boolean_component_weight, one_pow, mul_one]
  rw [← hD']
  ring

end h_section_3

section entropy_method_data

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem negations_of_opaque_case_predicates :
    (¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false)) ∧
    (¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den true)) ∧
    (¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true inject_unit) ∧
    (¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den false)) ∧
    (¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den true)) ∧
    (¬ matches_bool_inl (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false inject_unit) ∧
    (¬ is_fin_dprime_subcase (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den false)) ∧
    (¬ is_fin_dprime_subcase (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den true)) ∧
    (¬ is_fin_dprime_subcase (𝒞 := 𝒞) (d₀ := d₀) (d' := d') inject_unit) := by
  simp [matches_bool_inl, is_fin_dprime_subcase, den, inject_unit]

theorem opaque_predicates_mutually_exclusive (t : height_bound_roth_theorem 𝒞 d₀ d') :
    (matches_bool_inl true t → ¬ matches_bool_inl false t) ∧ (matches_bool_inl true t → ¬ is_fin_dprime_subcase t) ∧
    (matches_bool_inl false t → ¬ is_fin_dprime_subcase t) := by
  rcases t with ⟨c, _ | _⟩ | ((_ | _) | _) <;> simp [matches_bool_inl, is_fin_dprime_subcase]

theorem ghost_component_product_formulas (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (t : height_bound_roth_theorem 𝒞 d₀ d') :
    ((if is_fin_dprime_subcase t then
        (if matches_bool_inl false t then
          (if matches_bool_inl true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if matches_bool_inl true t then x t * Ring.inverse (x (den true)) else x t)) *
            Ring.inverse (x inject_unit)
      else
        (if matches_bool_inl false t then
          (if matches_bool_inl true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if matches_bool_inl true t then x t * Ring.inverse (x (den true)) else x t))) =
      normalized_coefficient_map x t) ∧
    ((if matches_bool_inl true t then
        (if matches_bool_inl false t then
          (if is_fin_dprime_subcase t then x t * Ring.inverse (x inject_unit) else x t) *
            Ring.inverse (x (den false))
          else (if is_fin_dprime_subcase t then x t * Ring.inverse (x inject_unit) else x t)) *
            Ring.inverse (x (den true))
      else
        (if matches_bool_inl false t then
          (if is_fin_dprime_subcase t then x t * Ring.inverse (x inject_unit) else x t) *
            Ring.inverse (x (den false))
          else (if is_fin_dprime_subcase t then x t * Ring.inverse (x inject_unit) else x t))) =
      normalized_coefficient_map x t) := by
  obtain ⟨h12, h13, h23⟩ := opaque_predicates_mutually_exclusive t
  unfold normalized_coefficient_map
  by_cases h1 : matches_bool_inl true t
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : matches_bool_inl false t
    · simp [h1, h2, h23 h2]
    · by_cases h3 : is_fin_dprime_subcase t <;> simp [h1, h2, h3]

theorem ghost_map_equals_aeval (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (E : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    eval_ring_hom_to_witt x E = aeval (normalized_coefficient_map x) E := by
  simp [eval_ring_hom_to_witt, aeval_def, algebraMap_int_eq]

theorem unit_factor_of_aeval (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inject_unit)) (E : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (lift_element_gaussian_theta_transformations E) = u * eval_ring_hom_to_witt x E := by
  obtain ⟨ceiling_quotient_formula, -, unit_shift_lemma, -, -, bounded_isotropic_set_cardinality, -, -, -⟩ := negations_of_opaque_case_predicates (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have hI : ∀ {T : height_bound_roth_theorem 𝒞 d₀ d' → Prop} [DecidablePred T] (n : height_bound_roth_theorem 𝒞 d₀ d')
      (F : base_ring_multivariate_polynomial 𝒞 d₀ d'), shift_degree_to_sup_n T n F = mv_bounded_trunc T n (F.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)) F :=
    fun _ _ => rfl
  unfold lift_element_gaussian_theta_transformations
  rw [hI, aeval_factorization_witt_ghost_evaluation _ _ _ h₁ _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_factorization_witt_ghost_evaluation _ _ _ (by simpa [ceiling_quotient_formula] using h₂) _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_factorization_witt_ghost_evaluation _ _ _ (by simpa [unit_shift_lemma, bounded_isotropic_set_cardinality] using h₃) _ _ (fun m hm => Finset.le_sup hm)]
  simp only [ceiling_quotient_formula, unit_shift_lemma, bounded_isotropic_set_cardinality, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, ghost_map_equals_aeval]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg (fun w => _ * w)
    (congrArg (fun f => aeval f E) (funext fun t => ?_))⟩
  simpa [ceiling_quotient_formula, unit_shift_lemma, bounded_isotropic_set_cardinality] using (ghost_component_product_formulas x t).1

theorem ghost_map_cross_unit_multiple (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x inject_unit)) (E E' : base_ring_multivariate_polynomial 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (combine_with_max_degree E E') = u * eval_ring_hom_to_witt x E ∧
      aeval x (combine_with_max_degree E' E) = u * eval_ring_hom_to_witt x E' := by
  obtain ⟨-, -, -, -, pair_five_eq_inv, -, ackermann_7_realization, ackermann_8_realization, -⟩ := negations_of_opaque_case_predicates (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have key : ∀ (F F' : base_ring_multivariate_polynomial 𝒞 d₀ d'), aeval x (combine_with_max_degree F F') =
      x inject_unit ^ max (max_degree_under_predicate is_fin_dprime_subcase F) (max_degree_under_predicate is_fin_dprime_subcase F') *
      (x (den false) ^ max (max_degree_under_predicate (matches_bool_inl false) F)
          (max_degree_under_predicate (matches_bool_inl false) F') *
        (x (den true) ^ max (max_degree_under_predicate (matches_bool_inl true) F)
          (max_degree_under_predicate (matches_bool_inl true) F') * eval_ring_hom_to_witt x F)) := by
    intro F F'
    unfold combine_with_max_degree
    have h1 : ∀ m ∈ F.support, weighted_sum_of_finsupp_gaussian_theta_transformations (matches_bool_inl true) m ≤
        max (max_degree_under_predicate (matches_bool_inl true) F) (max_degree_under_predicate (matches_bool_inl true) F') :=
      fun m hm => le_max_of_le_left (Finset.le_sup hm)
    have h2 : ∀ m ∈ (mv_bounded_trunc (matches_bool_inl true) (den true)
        (max (max_degree_under_predicate (matches_bool_inl true) F) (max_degree_under_predicate (matches_bool_inl true) F'))
          F).support, weighted_sum_of_finsupp_gaussian_theta_transformations (matches_bool_inl false) m ≤
        max (max_degree_under_predicate (matches_bool_inl false) F)
          (max_degree_under_predicate (matches_bool_inl false) F') := by
      intro m hm
      obtain ⟨m₀, hm₀, he⟩ := support_weight_preserved _ _ pair_five_eq_inv _ _ hm
      rw [he]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    have h3 : ∀ m ∈ (mv_bounded_trunc (matches_bool_inl false) (den false)
        (max (max_degree_under_predicate (matches_bool_inl false) F) (max_degree_under_predicate (matches_bool_inl false) F'))
        (mv_bounded_trunc (matches_bool_inl true) (den true)
          (max (max_degree_under_predicate (matches_bool_inl true) F) (max_degree_under_predicate (matches_bool_inl true) F'))
            F)).support, weighted_sum_of_finsupp_gaussian_theta_transformations is_fin_dprime_subcase m ≤
        max (max_degree_under_predicate is_fin_dprime_subcase F) (max_degree_under_predicate is_fin_dprime_subcase F') := by
      intro m hm
      obtain ⟨m₁, hm₁, he⟩ := support_weight_preserved _ _ ackermann_7_realization _ _ hm
      obtain ⟨m₀, hm₀, coroot_commutes_with_other_e⟩ := support_weight_preserved _ _ ackermann_8_realization _ _ hm₁
      rw [he, coroot_commutes_with_other_e]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    rw [aeval_factorization_witt_ghost_evaluation _ _ _ h₃ _ _ h3, aeval_factorization_witt_ghost_evaluation _ _ _ (by simpa [ackermann_7_realization] using h₂) _ _ h2,
      aeval_factorization_witt_ghost_evaluation _ _ _ (by simpa [ackermann_8_realization, pair_five_eq_inv] using h₁) _ _ h1, ghost_map_equals_aeval]
    simp only [pair_five_eq_inv, ackermann_7_realization, ackermann_8_realization, ↓reduceIte]
    exact congrArg (fun w => _ * (_ * (_ * w)))
      (congrArg (fun f => aeval f F) (funext fun t => by
        simpa [pair_five_eq_inv, ackermann_7_realization, ackermann_8_realization] using (ghost_component_product_formulas x t).2))
  refine ⟨x inject_unit ^ max (max_degree_under_predicate is_fin_dprime_subcase E) (max_degree_under_predicate is_fin_dprime_subcase E') *
      (x (den false) ^ max (max_degree_under_predicate (matches_bool_inl false) E)
        (max_degree_under_predicate (matches_bool_inl false) E') *
      x (den true) ^ max (max_degree_under_predicate (matches_bool_inl true) E)
        (max_degree_under_predicate (matches_bool_inl true) E')),
    (h₃.pow _).mul ((h₂.pow _).mul (h₁.pow _)), ?_, ?_⟩
  · rw [key]; ring
  · rw [key, max_comm (max_degree_under_predicate is_fin_dprime_subcase E'),
      max_comm (max_degree_under_predicate (matches_bool_inl false) E'),
      max_comm (max_degree_under_predicate (matches_bool_inl true) E')]
    ring

theorem char_poly_monic_gaussian_theta_transformations (c : Bool) : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold monic_polynomial_degree_dprime
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

def ghost_eval_ring_hom (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d') →+* WittVector p S :=
  (Polynomial.evalRingHom ρ).comp (Polynomial.mapRingHom (eval_ring_hom_to_witt x))

theorem ghost_eval_vanishes_on_ideal (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (c : Bool)
    (h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) (ρ : WittVector p S)
    (hh : ∀ k, eval_ring_hom_to_witt x (extract_coefficients_gaussian_theta_transformations c h k) = 0)
    (hρ : ((monic_polynomial_degree_dprime c).map (eval_ring_hom_to_witt x)).eval ρ = 0) : ghost_eval_ring_hom x ρ h = 0 := by
  have hm := char_poly_monic_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have total_coeff_degree : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree = d' := by
    unfold monic_polynomial_degree_dprime
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  have house_zero_eq_zero_house_function_and_theta_polynomials : (h %ₘ monic_polynomial_degree_dprime c).map (eval_ring_hom_to_witt x) = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < d'
    · exact hh ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      calc _ < _ := Polynomial.degree_modByMonic_lt h hm
        _ = d' := total_coeff_degree
        _ ≤ i := by exact_mod_cast not_lt.1 hi
  have hsplit := Polynomial.modByMonic_add_div h (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  simp only [ghost_eval_ring_hom, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [← hsplit, Polynomial.map_add, Polynomial.map_mul, house_zero_eq_zero_house_function_and_theta_polynomials, Polynomial.eval_add,
    Polynomial.eval_mul, hρ]
  simp

end entropy_method_data

section Sections

variable {𝒞 : Cone} {p : ℕ} [Fact p.Prime] {g e b : ℕ} {P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth}

theorem aeval_power_scaling {A : Type*} [CommRing A] (μ : A) (y : 𝒞.θ ⊕ 𝒞.η → A) (f : 𝒞.Φ) :
    aeval (fun l => μ ^ 𝒞.action_2 l * y l) (𝒞.W f) = μ ^ 𝒞.k₁ * aeval y (𝒞.W f) :=
  aeval_weighted_homogeneous_scaling_witt_ghost_evaluation (𝒞.is_weighted_homogeneous_2 f) μ y

theorem teichmuller_ev_scaling_witt_ghost_evaluation (hP : 𝒞.weighted_homogeneity_condition p g e b P) (f : 𝒞.Φ) {S : Type}
    [CommRing S] [CharP S p] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (u : S) (z : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (fun l => WittVector.teichmuller p u ^ 𝒞.action_2 l * z l) (P f) =
      u ^ (p * e + b) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth z (P f) := by
  have hcoeff : ∀ v : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule 𝒞.depth,
      (WittVector.teichmuller p u ^ 𝒞.action_2 v.1.1 * z v.1.1).coeff v.1.2 =
        u ^ (𝒞.action_2 v.1.1 * p ^ v.1.2) * (z v.1.1).coeff v.1.2 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have hj2 : j < 2 := lt_of_lt_of_le hj (by rcases l with l | l <;> simp [Cone.depth])
    simp only
    interval_cases j
    · rw [WittVector.mul_coeff_zero, ← map_pow, WittVector.teichmuller_coeff_zero]
      simp
    · rw [← map_pow, teichmuller_witt_coeff_one, ← pow_mul]
      simp
  have h := aeval_weighted_homogeneous_scaling_witt_ghost_evaluation (hP.1 f).1 u
    (fun v : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule 𝒞.depth => (z v.1.1).coeff v.1.2)
  rwa [← funext hcoeff] at h

theorem field_ev_mu_scaling (hP : 𝒞.weighted_homogeneity_condition p g e b P) (f : 𝒞.Φ) {S : Type} [Field S]
    [CharP S p] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.cone_good_point y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (fun l => μ ^ 𝒞.action_2 l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f) := by
  have ht : (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ hμ]
  have hμt : μ = WittVector.teichmuller p (μ.coeff 0) *
      (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hμ, map_one, mul_one]
  have existence_special_eigenvector : (fun l => μ ^ 𝒞.action_2 l * y l) = fun l =>
      WittVector.teichmuller p (μ.coeff 0) ^ 𝒞.action_2 l *
        ((μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) ^ 𝒞.action_2 l * y l) := by
    funext l
    conv_lhs => rw [hμt]
    rw [mul_pow, mul_assoc]
  rw [existence_special_eigenvector, teichmuller_ev_scaling_witt_ghost_evaluation hP f, (hP.2 S y hy).2 f _ ht]

theorem cross_evaluation_identity (hP : 𝒞.weighted_homogeneity_condition p g e b P) {S : Type} [Field S]
    [CharP S p] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (y : tree_truncation_data p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.cone_good_point y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) (A A' : 𝒞.Φ → WittVector p S)
    (G G' : WittVector p S) (hG : G.coeff 0 ≠ 0)
    (hA : ∑ f, A f * aeval y (𝒞.W f) ^ g = G ^ g)
    (hA' : ∑ f, A' f * aeval (fun l => μ ^ 𝒞.action_2 l * y l) (𝒞.W f) ^ g = G' ^ g) :
    (∑ f, (A' f).coeff 0 ^ p * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (fun l => μ ^ 𝒞.action_2 l * y l) (P f)) *
        G.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      (∑ f, (A f).coeff 0 ^ p * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f)) * G'.coeff 0 ^ (p * g) *
        μ.coeff 0 ^ (p * e + b) := by
  classical
  have hT : ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f') :=
    (hP.2 S y hy).1
  have hE : ∀ f, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (fun l => μ ^ 𝒞.action_2 l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f) :=
    fun f => field_ev_mu_scaling hP f y hy μ hμ
  have h0 : ∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g = G.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have k_nonneg : ∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g =
      G'.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA'
    simp only [aeval_power_scaling] at this
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hp0 : ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) =
      G.coeff 0 ^ (p * g) := by
    calc ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p :=
          Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p := (sum_pow_char _ _ _).symm
      _ = G.coeff 0 ^ (p * g) := by rw [h0, ← pow_mul']
  have h_pos_log_nonneg : μ.coeff 0 ^ (p * g * 𝒞.k₁) *
      ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) = G'.coeff 0 ^ (p * g) := by
    calc μ.coeff 0 ^ (p * g * 𝒞.k₁) *
          ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p :=
          (sum_pow_char _ _ _).symm
      _ = G'.coeff 0 ^ (p * g) := by rw [k_nonneg, ← pow_mul']
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset 𝒞.Φ),
      (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    apply pow_ne_zero (p * g) hG
    rw [← hp0]
    exact Finset.sum_eq_zero fun f hf => by rw [hcon f hf, mul_zero]
  have cross_product_proportionality : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      ∑ f, (A f).coeff 0 ^ p * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f) =
      G.coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f₀) := by
    rw [← hp0, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by linear_combination (A f).coeff 0 ^ p * hT f f₀
  have graded_eigenvector_fixed : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      (∑ f, (A' f).coeff 0 ^ p * (μ.coeff 0 ^ (p * e + b) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f))) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      μ.coeff 0 ^ (p * e + b) * G'.coeff 0 ^ (p * g) * ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth y (P f₀) := by
    rw [← h_pos_log_nonneg]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      linear_combination (A' f).coeff 0 ^ p * μ.coeff 0 ^ (p * e + b) *
        μ.coeff 0 ^ (p * g * 𝒞.k₁) * hT f f₀
  apply mul_left_cancel₀ hf₀
  simp only [hE]
  linear_combination G.coeff 0 ^ (p * g) * graded_eigenvector_fixed -
    G'.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * e + b) * cross_product_proportionality

end Sections

end bounded_height_framework.gaussian_theta_transformations.witt_ghost_evaluation
