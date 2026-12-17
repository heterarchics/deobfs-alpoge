module
public import Proofs.gaussian_theta_polynomials_2
public import Proofs.witt_vector_cross_terms

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Product

variable {p : ℕ} [hp : Fact p.Prime]

private theorem multivar_poly_ne_zero (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

private theorem witt_mul_expansion_gaussian_theta_transformations :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

private theorem witt_vector_mul_coeff_one_gaussian_theta_transformations {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (multivar_poly_ne_zero _) witt_mul_expansion_gaussian_theta_transformations
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private theorem witt_vector_inverse_coefficients {S : Type} [Field S] [CharP S p] (n : WittVector p S)
    (hu : IsUnit (n.coeff 0)) :
    (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ ∧
      (Ring.inverse n).coeff 1 = -(n.coeff 1 * ((n.coeff 0)⁻¹) ^ (2 * p)) := by
  have hn : IsUnit n := WittVector.isUnit_of_coeff_zero_ne_zero n hu.ne_zero
  have h := Ring.mul_inverse_cancel n hn
  have h0 : n.coeff 0 * (Ring.inverse n).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]
  have h1 : n.coeff 0 ^ p * (Ring.inverse n).coeff 1 + (Ring.inverse n).coeff 0 ^ p * n.coeff 1 =
      0 := by
    rw [← witt_vector_mul_coeff_one_gaussian_theta_transformations, h, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
  have kernel_nonzero : n.coeff 0 ≠ 0 := hu.ne_zero
  have cons_le_sum_pairs : (Ring.inverse n).coeff 0 = (n.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right h0
  refine ⟨cons_le_sum_pairs, ?_⟩
  rw [cons_le_sum_pairs] at h1
  have e : (Ring.inverse n).coeff 1 =
      (n.coeff 0)⁻¹ ^ p * (n.coeff 0 ^ p * (Ring.inverse n).coeff 1) := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ kernel_nonzero, one_pow, one_mul]
  rw [e, show n.coeff 0 ^ p * (Ring.inverse n).coeff 1 = -((n.coeff 0)⁻¹ ^ p * n.coeff 1) by
    linear_combination h1]
  ring

end Product

section bivariate_transcendence_valuation

variable {p : ℕ} [Fact p.Prime]

private theorem quotient_witt_vector_coefficient {S : Type} [CommRing S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (h : matches_bool_inl c t) :
    normalized_coefficient_map x t = x t * Ring.inverse (x (den c)) := by
  rcases t with ⟨c', _ | u⟩ | u
  · simp [matches_bool_inl] at h
  · simp only [matches_bool_inl] at h
    subst h
    cases c' <;> simp [normalized_coefficient_map, matches_bool_inl, den]
  · simp [matches_bool_inl] at h

private theorem quotient_witt_vector_coefficients {S : Type} [Field S] [CharP S p] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (h : matches_bool_inl c t)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    (normalized_coefficient_map x t).coeff 0 = (x t).coeff 0 * ((x (den c)).coeff 0)⁻¹ ∧
      (normalized_coefficient_map x t).coeff 1 = (x t).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ p -
        (x t).coeff 0 ^ p * (x (den c)).coeff 1 * ((x (den c)).coeff 0)⁻¹ ^ (2 * p) := by
  obtain ⟨h0, h1⟩ := witt_vector_inverse_coefficients (x (den c)) hu
  rw [quotient_witt_vector_coefficient x h]
  refine ⟨by rw [WittVector.mul_coeff_zero, h0], ?_⟩
  rw [witt_vector_mul_coeff_one_gaussian_theta_transformations, h0, h1]
  ring

end bivariate_transcendence_valuation

section weighted_homogenization_evaluation

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem eval_coeff_zero_eq_map_coeff (h : Polynomial (WittVector p R)) (w : WittVector p R) :
    (h.eval w).coeff 0 =
      (h.map (WittVector.constantCoeff (p := p) (R := R))).eval (w.coeff 0) := by
  show WittVector.constantCoeff (h.eval w) =
    (h.map WittVector.constantCoeff).eval (WittVector.constantCoeff w)
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

end weighted_homogenization_evaluation

section option_equiv_degree_valuation

variable {p : ℕ} [Fact p.Prime]

private theorem polynomial_coeff_from_fin_sum {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro k _
    rw [ite_eq_right]
    intro hk
    exact h (hk ▸ k.2)

private theorem monic_poly_coeff_formula_gaussian_theta_transformations {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R)
    (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, polynomial_coeff_from_fin_sum]
  split_ifs <;> first | omega | simp

private theorem char_poly_monic_gaussian_theta_transformations (c : Bool) :
    (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem eq_locus_lifts_map_equal {R T : Type*} [CommRing R] [CommRing T]
    {f₁ f₂ : R →+* T} {h : Polynomial R}
    (hh : h ∈ Polynomial.lifts (RingHom.eqLocus f₁ f₂).subtype) : h.map f₁ = h.map f₂ := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  rw [Polynomial.map_map, Polynomial.map_map]
  congr 1
  ext a
  exact a.2

private theorem derivative_preserves_lifts {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) {h : Polynomial T} (hh : h ∈ Polynomial.lifts f) :
    Polynomial.derivative h ∈ Polynomial.lifts f := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 hh
  exact (Polynomial.mem_lifts _).2 ⟨Polynomial.derivative q, (Polynomial.derivative_map q f).symm⟩

private theorem finite_sum_in_lifts {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {n : ℕ} (v : Fin n → T) (boolean_component_weight : ∀ k, v k ∈ Set.range f) :
    ∑ k : Fin n, Polynomial.C (v k) * Polynomial.X ^ (k : ℕ) ∈ Polynomial.lifts f := by
  refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ ?_ (Polynomial.X_pow_mem_lifts f _)
  obtain ⟨a, ha⟩ := boolean_component_weight k
  exact ha ▸ Polynomial.C_mem_lifts f a

variable {S : Type} [Field S] [CharP S p] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

private def witt_vector_eq_locus_subring (c : Bool) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (r : S) :
    Subring (base_ring_multivariate_polynomial 𝒞 d₀ d') :=
  RingHom.eqLocus ((aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r).toRingHom.comp
    (ring_hom_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c))
    ((WittVector.constantCoeff (p := p) (R := S)).comp (eval_ring_hom_to_witt x))

private theorem ghost_component_in_lift_ideal {c : Bool} {x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S} (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_inl c t) :
    X t ∈ witt_vector_eq_locus_subring c x r := by
  change (aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r) (ring_hom_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c (X t)) =
    WittVector.constantCoeff (eval_ring_hom_to_witt x (X t))
  rw [ring_hom_eval, eval₂Hom_X', ite_eq_left ht, phi_t, x_var, y_true, map_mul, aeval_alg_hom_gaussian_theta_transformations,
    aeval_X, aeval_X, eval_ring_hom_to_witt, eval₂Hom_X', WittVector.constantCoeff_apply,
    (quotient_witt_vector_coefficients x ht hu).1]
  rfl

end option_equiv_degree_valuation

section h_section_22

variable {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [CharP S p] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

omit [CharP S p] in
private theorem lift_ideal_eval_commutes {c : Bool} {x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S} {r : S}
    {h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')}
    (hh : h ∈ Polynomial.lifts (witt_vector_eq_locus_subring c x r).subtype)
    (w : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (s : S) (hw : aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r w = s) :
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r ((h.map (ring_hom_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c)).eval w) =
      ((h.map (eval_ring_hom_to_witt x)).map (WittVector.constantCoeff (p := p) (R := S))).eval s := by
  have e := eq_locus_lifts_map_equal hh
  have h1 : aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r ((h.map (ring_hom_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c)).eval w) =
      ((h.map (ring_hom_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c)).map
        (aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r).toRingHom).eval s := by
    have e2 := Polynomial.eval₂_hom (p := h.map (ring_hom_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c))
      (aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r).toRingHom w
    rw [← Polynomial.eval_map] at e2
    rw [← hw]
    exact e2.symm
  rw [h1, Polynomial.map_map, e, ← Polynomial.map_map]

private theorem poly_from_ghosts_in_lift_ideal {c : Bool} {x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S} {r : S}
    (hu : IsUnit ((x (den c)).coeff 0)) {n : ℕ} (t : Fin n → height_bound_roth_theorem 𝒞 d₀ d')
    (ht : ∀ k, matches_bool_inl c (t k)) :
    ∑ k : Fin n, Polynomial.C (X (t k) : base_ring_multivariate_polynomial 𝒞 d₀ d') * Polynomial.X ^ (k : ℕ) ∈
      Polynomial.lifts (witt_vector_eq_locus_subring c x r).subtype :=
  finite_sum_in_lifts _ _ fun k => ⟨⟨X (t k), ghost_component_in_lift_ideal r hu (ht k)⟩, rfl⟩

end h_section_22

section section_name_47

variable {p : ℕ} [Fact p.Prime]

private theorem eval2_hom_eq_aeval_int {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (F : MvPolynomial σ ℤ) :
    φ (eval₂Hom (Int.castRingHom A) g F) = MvPolynomial.aeval (fun i => φ (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X f i hf => simp only [map_mul, hf, eval₂Hom_X', aeval_X]

private theorem monic_poly_nat_degree_gaussian_theta_transformations {R : Type*} [CommRing R] [Nontrivial R] (d : ℕ)
    (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree =
      d := by
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _), Polynomial.natDegree_X_pow]

private theorem lower_degree_poly_nat_degree_bound {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_le_of_degree_le (le_of_lt (Polynomial.degree_sum_fin_lt _))

variable {S : Type} [Field S] [CharP S p] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

private theorem ghost_zero_coeff_evaluation {c : Bool} (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_inl c t) :
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r (phi_t (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) t) = (normalized_coefficient_map x t).coeff 0 := by
  rw [(quotient_witt_vector_coefficients x ht hu).1, phi_t, x_var, y_true, map_mul, aeval_alg_hom_gaussian_theta_transformations, aeval_X, aeval_X]
  rfl

private theorem ghost_one_coeff_evaluation {c : Bool} (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_inl c t) :
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r (frob_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c t) = (normalized_coefficient_map x t).coeff 1 := by
  rw [(quotient_witt_vector_coefficients x ht hu).2, frob_poly, x_var, x_var, x_var, y_true]
  simp only [map_sub, map_mul, map_pow, aeval_alg_hom_gaussian_theta_transformations, aeval_X]
  rfl

private theorem ghost_k_coeff_evaluation_pair {c : Bool} (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (k : Fin (d₀ + 1)) :
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r (coeff_poly (𝒞 := 𝒞) (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c k) =
      (((monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).coeff k).coeff 0 ∧
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r (frob_coeff (𝒞 := 𝒞) (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c k) =
      (((monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, monic_polynomial_degree_d0, monic_poly_coeff_formula_gaussian_theta_transformations, coeff_poly, frob_coeff]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [eval_ring_hom_to_witt, eval₂Hom_X']
    exact ⟨ghost_zero_coeff_evaluation x r hu rfl, ghost_one_coeff_evaluation x r hu rfl⟩
  · have hk : (k : ℕ) = d₀ := by omega
    simp [dite_eq_right h, ite_eq_left hk, WittVector.one_coeff_eq_of_pos]

private theorem ghost_theta_k_coeff_evaluation_pair {c : Bool} (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (r : S)
    (hu : IsUnit ((x (den c)).coeff 0)) (a : 𝒞.θ) (k : Fin (d₀ + 1)) :
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r (eval_coeff_gaussian_theta_transformations (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c a k) =
      (((interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (eval_ring_hom_to_witt x)).coeff k).coeff 0 ∧
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x r (coeff_indexed_element (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c a k) =
      (((interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (eval_ring_hom_to_witt x)).coeff k).coeff 1 := by
  rw [Polynomial.coeff_map, interp_poly_gaussian_theta_transformations, polynomial_coeff_from_fin_sum, eval_coeff_gaussian_theta_transformations, coeff_indexed_element]
  by_cases h : (k : ℕ) < d₀
  · simp only [dite_eq_left h]
    rw [eval_ring_hom_to_witt, eval₂Hom_X']
    exact ⟨ghost_zero_coeff_evaluation x r hu rfl, ghost_one_coeff_evaluation x r hu rfl⟩
  · simp [dite_eq_right h]

end section_name_47

section Homogenize

private theorem aeval_weighted_ghost_power {K S ι : Type} [CommRing K] [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (g : ℕ) (P : computable_with_exp_bound K dep)
    (hP : ∀ m ∈ P.support, weighted_degree_sum_gaussian_theta_transformations m ≤ g) (B : S) (z : tree_node_tree_pullback_submodule dep → S) :
    aeval (Sum.elim (fun v => B ^ v.1.2 * z v) fun _ => B) (homogenize_polynomial_gaussian_theta_transformations_2 K g P) =
      B ^ g * aeval z P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [homogenize_polynomial_gaussian_theta_transformations_2, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  simp only [Finsupp.prod_single_index, pow_zero]
  have key : (m.prod fun v k => (Sum.elim (fun v => B ^ v.1.2 * z v) (fun _ => B)
      (Sum.inl v : tree_node_tree_pullback_submodule dep ⊕ Unit)) ^ k) = B ^ weighted_degree_sum_gaussian_theta_transformations m * m.prod fun v k => z v ^ k := by
    simp only [Sum.elim_inl, mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [Finsupp.prod, weighted_degree_sum_gaussian_theta_transformations, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [key]
  simp only [Sum.elim_inr]
  have hB : B ^ g = B ^ weighted_degree_sum_gaussian_theta_transformations m * B ^ (g - weighted_degree_sum_gaussian_theta_transformations m) := by
    rw [← pow_add, Nat.add_sub_cancel' (hP m hm)]
  rw [hB]
  ring

end Homogenize

theorem main_witt_evaluation_identity {p : ℕ} [Fact p.Prime] {g e a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth} (hP : 𝒞.weighted_homogeneity_condition p g e b P)
    {S : Type} [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (ρ : WittVector p S)
    (log_height_rational_bound : ∀ i, eval_ring_hom_to_witt x (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0)
    (hu : IsUnit ((x (den c)).coeff 0))
    (hρ : ((monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval ρ = 0) :
    aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x (ρ.coeff 0) (main_composite_expression (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p g a b a₀ c P) =
      key_scalar_expression g a b a₀ c P x ρ := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  set φ := aeval_alg_hom_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c x (ρ.coeff 0) with hφ
  have bounded_integral_power_and_root : φ (y_false (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = ρ.coeff 0 := by
    rw [hφ, aeval_alg_hom_gaussian_theta_transformations, y_false, aeval_X]
    rfl
  set sc_nnreal := ((poly_from_X_values (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval ρ with coeff_true_val
  have hprim : poly_from_X_values (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (witt_vector_eq_locus_subring c x (ρ.coeff 0)).subtype :=
    poly_from_ghosts_in_lift_ideal hu _ fun _ => rfl
  have h_coefficient_nonneg : φ (f_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) = sc_nnreal.coeff 0 := by
    rw [f_poly, lift_ideal_eval_commutes hprim _ _ bounded_integral_power_and_root, eval_coeff_zero_eq_map_coeff]
  have h_monic_deg : monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈
      Polynomial.lifts (witt_vector_eq_locus_subring c x (ρ.coeff 0)).subtype :=
    Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts _ _) (poly_from_ghosts_in_lift_ideal hu _ fun _ => rfl)
  have hA : φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) =
      ((Polynomial.derivative ((monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x))).eval
        sc_nnreal).coeff 0 := by
    rw [f_prime_poly, lift_ideal_eval_commutes (derivative_preserves_lifts _ h_monic_deg) _ _ h_coefficient_nonneg,
      eval_coeff_zero_eq_map_coeff (Polynomial.derivative ((monic_polynomial_degree_d0 c).map (eval_ring_hom_to_witt x))) sc_nnreal,
      Polynomial.derivative_map]
  have h_eval_zero_9 : ((monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)).eval sc_nnreal = 0 := by
    set M := (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x) with hM
    set Q := ((monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).comp (poly_from_X_values c)).map (eval_ring_hom_to_witt x)
      with hQ
    have m_le_threshold : M.Monic := (char_poly_monic_gaussian_theta_transformations c).map _
    have h_det_eq_3 : M.natDegree = d' := by
      rw [hM, (char_poly_monic_gaussian_theta_transformations c).natDegree_map, monic_polynomial_degree_dprime, monic_poly_nat_degree_gaussian_theta_transformations]
    have hR : Q %ₘ M = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_zero]
      by_cases hk : k < d'
      · have := log_height_rational_bound (Sum.inl ⟨k, hk⟩)
        rw [gen_family_A, extract_coefficients_gaussian_theta_transformations, remainder_coeff_vector, ← Polynomial.coeff_map,
          Polynomial.map_modByMonic _ (char_poly_monic_gaussian_theta_transformations c)] at this
        simpa using this
      · apply Polynomial.coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ m_le_threshold) ?_
        rw [Polynomial.degree_eq_natDegree m_le_threshold.ne_zero, h_det_eq_3]
        exact_mod_cast not_lt.1 hk
    have hsplit := Polynomial.modByMonic_add_div Q M
    rw [hR, zero_add] at hsplit
    have h_eval_zero : Q.eval ρ = 0 := by
      rw [← hsplit, Polynomial.eval_mul, hρ, zero_mul]
    rwa [hQ, Polynomial.map_comp, Polynomial.eval_comp] at h_eval_zero
  have hy : ∀ a, mapped_evaluation c x ρ (Sum.inl a) =
      ((interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (eval_ring_hom_to_witt x)).eval sc_nnreal := by
    intro a
    simp only [mapped_evaluation, evaluation_pair, Sum.elim_inl, poly_eval_in_base, interp_poly_gaussian_theta_transformations, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, coeff_true_val]
  have h_theta_in_set : ∀ a, interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a ∈
      Polynomial.lifts (witt_vector_eq_locus_subring c x (ρ.coeff 0)).subtype :=
    fun a => poly_from_ghosts_in_lift_ideal hu _ fun _ => rfl
  have nonneg_product_8 : ∀ a, φ (poly_eval_mapped (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c a) = (mapped_evaluation c x ρ (Sum.inl a)).coeff 0 := by
    intro a
    rw [poly_eval_mapped, lift_ideal_eval_commutes (h_theta_in_set a) _ _ h_coefficient_nonneg, hy,
      eval_coeff_zero_eq_map_coeff ((interp_poly_gaussian_theta_transformations c a).map (eval_ring_hom_to_witt x)) sc_nnreal]
  have h_ideal_restriction_norm : ∀ a, φ (derivative_frobenius_expression (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c a) =
      φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ p * (mapped_evaluation c x ρ (Sum.inl a)).coeff 1 := by
    intro a
    obtain ⟨-, -, complex_sign_to_zmod2⟩ := Classical.choose_spec (witt_coefficient_formula_holds d₀ p)
    set power_of_two_bound_approximation_framework := (monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (eval_ring_hom_to_witt x)
    set hW := (interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).map (eval_ring_hom_to_witt x) with h_log_height_eval
    have hcd : power_of_two_bound_approximation_framework.natDegree ≤ d₀ :=
      Polynomial.natDegree_map_le.trans (by rw [monic_polynomial_degree_d0, monic_poly_nat_degree_gaussian_theta_transformations])
    have h_div_case : hW.natDegree ≤ d₀ := Polynomial.natDegree_map_le.trans (lower_degree_poly_nat_degree_bound _ _)
    have e_map_i_idempotent := complex_sign_to_zmod2 S power_of_two_bound_approximation_framework sc_nnreal hcd
    have algebra_extension_property_valuation_approximation_main := complex_sign_to_zmod2 S hW sc_nnreal h_div_case
    rw [h_eval_zero_9, WittVector.zero_coeff] at e_map_i_idempotent
    have hD : φ (((Polynomial.derivative (interp_poly_gaussian_theta_transformations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (ring_hom_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c)).eval (f_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c)) =
        ((Polynomial.derivative hW).eval sc_nnreal).coeff 0 := by
      rw [lift_ideal_eval_commutes (derivative_preserves_lifts _ (h_theta_in_set a)) _ _ h_coefficient_nonneg,
        eval_coeff_zero_eq_map_coeff (Polynomial.derivative hW) sc_nnreal, h_log_height_eval, Polynomial.derivative_map]
    have height_sum_bound_3 : φ (frobenius_twist_hom (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (power_of_two_bound_approximation_framework.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (power_of_two_bound_approximation_framework.coeff k).coeff 1)) fun _ => sc_nnreal.coeff 0)
          (Classical.choose (witt_coefficient_formula_holds d₀ p)) := by
      rw [frobenius_twist_hom, chosen_poly]
      refine (eval2_hom_eq_aeval_int (φ : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (witt_coefficient_formula_holds d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (ghost_k_coeff_evaluation_pair x (ρ.coeff 0) hu k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (ghost_k_coeff_evaluation_pair x (ρ.coeff 0) hu k).2
      · simpa using h_coefficient_nonneg
    have h_shift_le_out_2 : φ (frobenius_twist_hom_with_point (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c a) =
        MvPolynomial.aeval (Sum.elim (Sum.elim (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 0)
          (fun k : Fin (d₀ + 1) => (hW.coeff k).coeff 1)) fun _ => sc_nnreal.coeff 0)
          (Classical.choose (witt_coefficient_formula_holds d₀ p)) := by
      rw [frobenius_twist_hom_with_point, chosen_poly]
      refine (eval2_hom_eq_aeval_int (φ : poly_ring_gaussian_theta_transformations 𝒞 d₀ d' (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* S) _ _).trans
        (congrArg (fun f => MvPolynomial.aeval f (Classical.choose (witt_coefficient_formula_holds d₀ p)))
          (funext fun w => ?_))
      rcases w with (k | k) | u
      · simp only [Sum.elim_inl, RingHom.coe_coe]
        exact (ghost_theta_k_coeff_evaluation_pair x (ρ.coeff 0) hu a k).1
      · simp only [Sum.elim_inl, Sum.elim_inr, RingHom.coe_coe]
        exact (ghost_theta_k_coeff_evaluation_pair x (ρ.coeff 0) hu a k).2
      · simpa using h_coefficient_nonneg
    rw [derivative_frobenius_expression, map_add, map_mul, map_mul, map_pow, map_pow, map_neg, hD, height_sum_bound_3, h_shift_le_out_2, hA, hy a]
    linear_combination (-(((Polynomial.derivative power_of_two_bound_approximation_framework).eval sc_nnreal).coeff 0 ^ p)) * algebra_extension_property_valuation_approximation_main +
      (((Polynomial.derivative hW).eval sc_nnreal).coeff 0 ^ p) * e_map_i_idempotent
  have h_pow_bound_7 : ∀ j,
      φ (eta_variable_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c j) = (mapped_evaluation c x ρ (Sum.inr j)).coeff 0 := by
    intro j
    rw [eta_variable_eval, lift_ideal_eval_commutes
      (h := poly_from_coefficients_gaussian_theta_transformations fun k => X (inject_eta_fin_dprime c j k))
      (poly_from_ghosts_in_lift_ideal hu (fun k => inject_eta_fin_dprime c j k) fun _ => rfl) _ _ bounded_integral_power_and_root,
      ← eval_coeff_zero_eq_map_coeff]
    rfl
  have h_bezout : ∀ f, φ (phi_polynomial_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c f) =
      (((poly_from_phi c f).map (eval_ring_hom_to_witt x)).eval ρ).coeff 0 := by
    intro f
    rw [phi_polynomial_eval, lift_ideal_eval_commutes
      (h := poly_from_phi c f)
      (poly_from_ghosts_in_lift_ideal hu (fun k => inject_phi_fin_dprime c f k) fun _ => rfl) _ _ bounded_integral_power_and_root,
      eval_coeff_zero_eq_map_coeff]
  have hhom : ∀ f,
      φ (aeval (variable_assignment_map_gaussian_theta_transformations (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c) (homogenize_polynomial_gaussian_theta_transformations_2 (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) g (P f))) =
        φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ (p * g) *
          ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth (mapped_evaluation c x ρ) (P f) := by
    intro f
    have total_coeff_degree : ∀ m ∈ (P f).support, weighted_degree_sum_gaussian_theta_transformations m ≤ g := by
      intro m hm
      have h1 := le_weightedTotalDegree (fun v : tree_node_tree_pullback_submodule 𝒞.depth => v.1.2) hm
      have h2 := (hP.1 f).2.2
      have h3 : weighted_degree_sum_gaussian_theta_transformations m = Finsupp.weight (fun v : tree_node_tree_pullback_submodule 𝒞.depth => v.1.2) m := by
        rw [weighted_degree_sum_gaussian_theta_transformations, Finsupp.weight_apply]
        exact Finsupp.sum_congr fun v _ => by simp [mul_comm]
      omega
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hsub : (fun i => φ (variable_assignment_map_gaussian_theta_transformations (d₀ := d₀) (d' := d') (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c i)) =
        Sum.elim (fun v => (φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ p) ^ v.1.2 *
          (mapped_evaluation c x ρ v.1.1).coeff v.1.2) fun _ => φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ p := by
      funext w
      rcases w with ⟨⟨a | j, l⟩, hl⟩ | u
      · rcases l with _ | _ | l
        · show φ (if (0 : ℕ) = 0 then poly_eval_mapped (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c a
              else derivative_frobenius_expression (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c a) =
            (φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ p) ^ 0 * (mapped_evaluation c x ρ (Sum.inl a)).coeff 0
          rw [ite_eq_left rfl, nonneg_product_8, pow_zero, one_mul]
        · show φ (if (1 : ℕ) = 0 then poly_eval_mapped (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c a
              else derivative_frobenius_expression (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p c a) =
            (φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ p) ^ 1 * (mapped_evaluation c x ρ (Sum.inl a)).coeff 1
          rw [ite_eq_right one_ne_zero, h_ideal_restriction_norm, pow_one]
        · exact absurd (show l + 2 < 2 from hl) (by omega)
      · rcases l with _ | l
        · show φ (eta_variable_eval (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c j) =
            (φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ p) ^ 0 * (mapped_evaluation c x ρ (Sum.inr j)).coeff 0
          rw [h_pow_bound_7, pow_zero, one_mul]
        · exact absurd (show l + 1 < 1 from hl) (by omega)
      · show φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c ^ p) = φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ p
        rw [map_pow]
    rw [hsub, aeval_weighted_ghost_power g (P f) total_coeff_degree, ← pow_mul]
    rfl
  have hA' : φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) =
      (((Polynomial.derivative (monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)).map (eval_ring_hom_to_witt x)).eval
        sc_nnreal).coeff 0 := by
    rw [hA, Polynomial.derivative_map]
  rw [main_composite_expression, map_mul, map_pow, map_pow, map_sum, nonneg_product_8, key_scalar_expression, ← hA']
  simp only [map_mul, map_pow, h_bezout, hhom,
    mul_left_comm _ (φ (f_prime_poly (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) c) ^ (p * g)), ← Finset.mul_sum, mul_pow,
    ← pow_mul]

end bounded_height_framework.gaussian_theta_transformations
