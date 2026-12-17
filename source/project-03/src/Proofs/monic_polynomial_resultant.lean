module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

section h_section_3

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem substitution_fixes_supported (n : ι) (E : MvPolynomial ι ℤ)
    (h : ∀ m ∈ E.support, ∀ i ∈ m.support, ¬ T i) : shift_degree_to_sup_n T n E = E := by
  have h0 : ∀ m ∈ E.support, weighted_sum_of_finsupp_gaussian_theta_transformations T m = 0 := by
    intro m hm
    simp only [weighted_sum_of_finsupp_gaussian_theta_transformations, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi => by simp [h m hm i hi]
  have hsup : E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (h0 m hm).le)
  unfold shift_degree_to_sup_n
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, h0 m hm, Nat.sub_zero, Finsupp.single_zero, add_zero]

private theorem aeval_shifted_variable_identity {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ)
    (y z : ι → R) (u : Rˣ) (hn : y n = u)
    (hz : ∀ m ∈ E.support, ∀ i ∈ m.support, z i = if T i then y i * ↑u⁻¹ else y i) :
    aeval y (shift_degree_to_sup_n T n E) = (u : R) ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)) * aeval z E := by
  have hE : aeval z E = ∑ m ∈ E.support, aeval z (monomial m (E.coeff m)) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
  unfold shift_degree_to_sup_n
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) := Finset.le_sup hm
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _), hn]
  have H_product_rule : (m.prod fun i k => z i ^ k) =
      (m.prod fun i k => y i ^ k) * (↑u⁻¹ : R) ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
    simp only [weighted_sum_of_finsupp_gaussian_theta_transformations, Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hz m hm i hi]
    split_ifs <;> simp [mul_pow]
  rw [H_product_rule]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  have hu : (u : R) ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m * (↑u⁻¹ : R) ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (-(algebraMap ℤ R (E.coeff m) * (m.prod fun i k => y i ^ k) *
    (u : R) ^ k)) * hu

end h_section_3

section section_main_2

open Polynomial

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem coeff_map_commutes_ring_hom (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X])
    (i : Fin d) : remainder_coeff_vector (c.map f) d (h.map f) i = f (remainder_coeff_vector c d h i) := by
  simp [remainder_coeff_vector, ← Polynomial.map_modByMonic f hc, Polynomial.coeff_map]

private theorem resultant_commutes_with_ring_hom_gaussian_theta_transformations_3 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X]) :
    discriminant_of_polynomial (c.map f) d (h.map f) = f (discriminant_of_polynomial c d h) := by
  rw [discriminant_of_polynomial, discriminant_of_polynomial, RingHom.map_det]
  congr 1
  ext i j
  have : (Polynomial.X ^ (j : ℕ) * h.map f) = (Polynomial.X ^ (j : ℕ) * h).map f := by simp
  simp only [multiplication_matrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, coeff_map_commutes_ring_hom f hc]

private theorem monic_root_implies_positive_degree [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hc (hd.trans h0), eval_one] at hr
    exact absurd hr one_ne_zero
  · exact h0

private theorem eval_expansion_via_coefficients [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X]) :
    h.eval r = ∑ i : Fin d, remainder_coeff_vector c d h i * r ^ (i : ℕ) := by
  have moller_character_formula := monic_root_implies_positive_degree hc hd hr
  have h1 : h.eval r = (h %ₘ c).eval r := by
    conv_lhs => rw [← modByMonic_add_div h c]
    simp [hr]
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have total_coeff_degree : (h %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt h hc hc1
  rw [h1, eval_eq_sum_range' total_coeff_degree, Finset.sum_range]
  rfl

private theorem eval_isUnit_of_resultant_isUnit [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (hN : IsUnit (discriminant_of_polynomial c d h)) : IsUnit (h.eval r) := by
  have moller_character_formula := monic_root_implies_positive_degree hc hd hr
  let M := multiplication_matrix c d h
  let e : Fin d → R := fun i => if (i : ℕ) = 0 then 1 else 0
  let v := Matrix.mulVec M⁻¹ e
  have boolean_component_weight : Matrix.mulVec M v = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hN, Matrix.one_mulVec]
  let g : R[X] := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hj : ∀ j : Fin d,
      (Polynomial.X ^ (j : ℕ) * h).eval r = ∑ i : Fin d, M i j * r ^ (i : ℕ) :=
    fun j => eval_expansion_via_coefficients hc hd hr _
  suffices key : g.eval r * h.eval r = 1 from
    ⟨⟨h.eval r, g.eval r, by rw [mul_comm]; exact key, key⟩, rfl⟩
  calc g.eval r * h.eval r = ∑ j : Fin d, v j * (Polynomial.X ^ (j : ℕ) * h).eval r := by
        simp [g, eval_finsetSum, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin d, v j * ∑ i : Fin d, M i j * r ^ (i : ℕ) := by simp_rw [hj]
    _ = ∑ i : Fin d, r ^ (i : ℕ) * Matrix.mulVec M v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by
        rw [boolean_component_weight, Finset.sum_eq_single ⟨0, moller_character_formula⟩]
        · simp [e]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [e, this]
        · simp

private theorem eval_zero_of_all_coeffs_zero [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (h0 : ∀ i, remainder_coeff_vector c d h i = 0) : h.eval r = 0 := by
  rw [eval_expansion_via_coefficients hc hd hr]
  simp [h0]

end section_main_2

section entropy_method_data

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def graded_algebra_endomorphism : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  (aeval fun t : height_bound_roth_theorem 𝒞 d₀ d' =>
    if matches_bool_inl true t then (X t : base_ring_multivariate_polynomial 𝒞 d₀ d') else 0).toRingHom

@[simp] private theorem graded_endo_on_generator (t : height_bound_roth_theorem 𝒞 d₀ d') :
    graded_algebra_endomorphism (X t) = if matches_bool_inl true t then (X t : base_ring_multivariate_polynomial 𝒞 d₀ d') else 0 := by
  simp [graded_algebra_endomorphism]

private theorem fixed_element_support_predicate {E : base_ring_multivariate_polynomial 𝒞 d₀ d'} (hE : graded_algebra_endomorphism E = E) :
    ∀ m ∈ E.support, ∀ i ∈ m.support, matches_bool_inl true i := by
  have hmem : E ∈ supported ℤ {t : height_bound_roth_theorem 𝒞 d₀ d' | matches_bool_inl true t} := by
    rw [← hE, supported_eq_adjoin_X]
    have h1 : graded_algebra_endomorphism E ∈ (aeval fun t : height_bound_roth_theorem 𝒞 d₀ d' =>
        if matches_bool_inl true t then (X t : base_ring_multivariate_polynomial 𝒞 d₀ d') else 0).range := ⟨E, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs with ht
    · exact Algebra.subset_adjoin ⟨t, ht, rfl⟩
    · exact Subalgebra.zero_mem _
  intro m hm i hi
  exact (mem_supported.1 hmem) ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)

private theorem labeled_not_den {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_inl true t) :
    ¬ is_fin_dprime_subcase t := by
  rcases t with ⟨c, s⟩ | s <;> simp_all [matches_bool_inl, is_fin_dprime_subcase]

private theorem witt_vector_den_exclusive {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_inl true t) :
    ¬ matches_bool_inl false t := by
  rcases t with ⟨c, _ | s⟩ | s <;> simp_all [matches_bool_inl]

private theorem den_poly_monic_degree (c : Bool) :
    (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (index_d1_inj c k) : base_ring_multivariate_polynomial 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [monic_polynomial_degree_dprime, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem ideal_map_endo_eq :
    (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map graded_algebra_endomorphism = monic_polynomial_degree_dprime true := by
  simp [monic_polynomial_degree_dprime, Polynomial.map_sum, matches_bool_inl, index_d1_inj]

private theorem module_map_endo_eq :
    (poly_from_X_values (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map graded_algebra_endomorphism = poly_from_X_values true := by
  simp [poly_from_X_values, poly_from_coefficients_gaussian_theta_transformations, Polynomial.map_sum, matches_bool_inl, index_d2_inj]

private theorem evaluation_map_endo_eq (v : 𝒞.θ ⊕ 𝒞.η) :
    (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true v).map graded_algebra_endomorphism = evaluation_pair true v := by
  rcases v with a | j
  · simp [evaluation_pair, poly_eval_in_base, Polynomial.map_sum, module_map_endo_eq, matches_bool_inl, inject_theta_fin_d0]
  · simp [evaluation_pair, poly_from_coefficients_gaussian_theta_transformations, Polynomial.map_sum, matches_bool_inl, inject_eta_fin_dprime]

private theorem mv_poly_aeval_map_endo_eq (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map graded_algebra_endomorphism =
      aeval (evaluation_pair true) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG, evaluation_map_endo_eq]

private theorem coeff_aeval_map_endo_eq (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (k : Fin d') :
    graded_algebra_endomorphism (remainder_coeff_vector (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (evaluation_pair true) G) k) =
      remainder_coeff_vector (monic_polynomial_degree_dprime true) d' (aeval (evaluation_pair true) G) k := by
  rw [← coeff_map_commutes_ring_hom _ (den_poly_monic_degree true).1, ideal_map_endo_eq, mv_poly_aeval_map_endo_eq]

private theorem aeval_commutes_with_projection_gaussian_theta_transformations (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    graded_algebra_endomorphism (discriminant_of_polynomial (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (evaluation_pair true) G)) = discriminant_of_polynomial (monic_polynomial_degree_dprime true) d' (aeval (evaluation_pair true) G) := by
  rw [← resultant_commutes_with_ring_hom_gaussian_theta_transformations_3 _ (den_poly_monic_degree true).1, ideal_map_endo_eq, mv_poly_aeval_map_endo_eq]

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_map_eval_identity (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (mapped_evaluation true x ρ) G = ((aeval (evaluation_pair true) G).map (eval_ring_hom_to_witt x)).eval ρ := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG, mapped_evaluation]

private theorem unit_factor_of_aeval (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (u : (WittVector p S)ˣ)
    (hu : x (den true) = u) (E : base_ring_multivariate_polynomial 𝒞 d₀ d') (hE : graded_algebra_endomorphism E = E) :
    aeval x (lift_element_gaussian_theta_transformations E) =
      (u : WittVector p S) ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations (matches_bool_inl true))) *
        eval_ring_hom_to_witt x E := by
  have boolean_component_weight := fixed_element_support_predicate hE
  unfold lift_element_gaussian_theta_transformations
  rw [substitution_fixes_supported is_fin_dprime_subcase inject_unit E fun m hm i hi => labeled_not_den (boolean_component_weight m hm i hi),
    substitution_fixes_supported (matches_bool_inl false) (den false) E
      fun m hm i hi => witt_vector_den_exclusive (boolean_component_weight m hm i hi),
    aeval_shifted_variable_identity (matches_bool_inl true) (den true) E x (normalized_coefficient_map x) u hu]
  · congr 1
  · intro m hm i hi
    have hi' := boolean_component_weight m hm i hi
    simp [normalized_coefficient_map, hi', hu]

end entropy_method_data

private theorem witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [CharP S p] (w : WittVector p S) (h : IsUnit (w.coeff 0)) : IsUnit w := by
  obtain ⟨a, ha⟩ := h
  exact ⟨WittVector.mkUnit ha.symm, WittVector.coe_mkUnit ha.symm⟩

private theorem vanishing_on_generators_implies_vanishing_on_ideal (𝒞 : Cone) {R : Type} [CommRing R]
    (y : 𝒞.θ ⊕ 𝒞.η → R) (h : ∀ G ∈ 𝒞.noetherian_basis, aeval y G = 0) : ∀ G ∈ 𝒞.I, aeval y G = 0 := by
  intro G hG
  have h_deformation : Submodule.span _ (𝒞.noetherian_basis : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← h_deformation] at hG
  have hle : Ideal.span (𝒞.noetherian_basis : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
      RingHom.ker (aeval y).toRingHom :=
    Ideal.span_le.2 fun G hG => by simpa using h G hG
  simpa using hle hG

theorem cone_admissibility_from_vanishing_gaussian_theta_transformations_2 : cone_admissibility_from_vanishing_gaussian_theta_transformations_3 := by
  intro 𝒞 d₀ d' g α p _ S _ _ x ρ q_exists hden hΔ hρ
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S) :=
      ⟨fun a b => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun G _ => Subsingleton.elim _ _, α, isUnit_of_subsingleton _⟩
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  have : Nontrivial (WittVector p S) :=
    ⟨⟨0, 1, fun h => by simpa using congrArg (fun w : WittVector p S => w.coeff 0) h⟩⟩
  obtain ⟨u, hu⟩ := witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 _ hden
  have hc := den_poly_monic_degree (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true
  have h_dim_bound_5 : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).Monic :=
    hc.1.map _
  have h_mapped_poly_degree : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (eval_ring_hom_to_witt x)).natDegree = d' := by
    rw [hc.1.natDegree_map, hc.2]
  refine ⟨vanishing_on_generators_implies_vanishing_on_ideal 𝒞 _ fun G hG => ?_, α, ?_⟩
  · have h0 : ∀ k : Fin d', remainder_coeff_vector ((monic_polynomial_degree_dprime true).map (eval_ring_hom_to_witt x)) d'
        ((aeval (evaluation_pair (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map (eval_ring_hom_to_witt x)) k = 0 := by
      intro k
      have h1 := q_exists (Sum.inr (Sum.inl (⟨G, hG⟩, k)))
      have h2 : gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true
          (Sum.inr (Sum.inl (⟨G, hG⟩, k))) =
          remainder_coeff_vector (monic_polynomial_degree_dprime true) d' (aeval (evaluation_pair true) G) k := rfl
      rw [h2, unit_factor_of_aeval x u hu.symm _ (coeff_aeval_map_endo_eq G k)] at h1
      rw [coeff_map_commutes_ring_hom _ hc.1]
      exact ((u ^ _).isUnit.mul_right_eq_zero).1 (by simpa using h1)
    rw [aeval_map_eval_identity]
    exact eval_zero_of_all_coeffs_zero h_dim_bound_5 h_mapped_poly_degree hρ _ h0
  · have hW := witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 _ hΔ
    rw [unit_factor_of_aeval x u hu.symm _ (aeval_commutes_with_projection_gaussian_theta_transformations _)] at hW
    have hN := isUnit_of_mul_isUnit_right hW
    rw [← resultant_commutes_with_ring_hom_gaussian_theta_transformations_3 _ hc.1] at hN
    have h4 := eval_isUnit_of_resultant_isUnit h_dim_bound_5 h_mapped_poly_degree hρ _ hN
    rw [aeval_map_eval_identity]
    exact h4.map (WittVector.constantCoeff (p := p) (R := S))

end bounded_height_framework.gaussian_theta_transformations
