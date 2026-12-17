module
public import Proofs.diophantine_approx_polynomials
public import Proofs.linear_recurrence_poly_bounds
public import Proofs.localized_ring_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

section subalgebra_extension_existence

variable {α R : Type} [Fintype α] [CommRing R] {c : ℕ}

private abbrev configuration_type_transcendence_size_parameter_2 (n : ℕ) : Type := {p : Fin (n + 1) × Fin n // (p.1 : ℕ) + p.2 ≤ n}

private def linear_form_linear_recurrence_and_polynomial_bounds (l : α → Fin (c + 1)) : MvPolynomial α R :=
  ∑ a, MvPolynomial.C ((l a : ℕ) : R) * MvPolynomial.X a

private def monomial_from_composition (la : Fin 3 → α → Fin (c + 1)) (n : ℕ) (p : configuration_type_transcendence_size_parameter_2 n) : MvPolynomial α R :=
  linear_form_linear_recurrence_and_polynomial_bounds (la 1) ^ (p.1.1 : ℕ) * linear_form_linear_recurrence_and_polynomial_bounds (la 2) ^ (p.1.2 : ℕ) * linear_form_linear_recurrence_and_polynomial_bounds (la 0) ^ (n - p.1.1 - p.1.2)

private def substitute_into_bivariate (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) : MvPolynomial α R :=
  ∑ j ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - j),
    MvPolynomial.C ((q.coeff j).coeff i) * linear_form_linear_recurrence_and_polynomial_bounds (la 1) ^ i * linear_form_linear_recurrence_and_polynomial_bounds (la 2) ^ j * linear_form_linear_recurrence_and_polynomial_bounds (la 0) ^ (d - i - j)

private def bivariate_from_compositions {n : ℕ} (f : configuration_type_transcendence_size_parameter_2 n → R) : R[X][Y] :=
  ∑ p, C (C (f p) * X ^ (p.1.1 : ℕ)) * Y ^ (p.1.2 : ℕ)

private theorem linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (l : α → Fin (c + 1)) :
    (linear_form_linear_recurrence_and_polynomial_bounds l : MvPolynomial α R).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => by
    simpa using (MvPolynomial.isHomogeneous_C α ((l a : ℕ) : R)).mul (MvPolynomial.isHomogeneous_X R a)

private theorem monomial_from_composition_is_homogeneous (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : configuration_type_transcendence_size_parameter_2 n) :
    (monomial_from_composition la n p : MvPolynomial α R).IsHomogeneous n := by
  have h := (((linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (R := R) (la 1)).pow p.1.1).mul
    ((linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (la 2)).pow p.1.2)).mul ((linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (la 0)).pow (n - p.1.1 - p.1.2))
  rwa [show 1 * (p.1.1 : ℕ) + 1 * p.1.2 + 1 * (n - p.1.1 - p.1.2) = n by have := p.2; omega] at h

private theorem substitute_into_bivariate_is_homogeneous (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    (substitute_into_bivariate la d q).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => by
    have h := (((MvPolynomial.isHomogeneous_C α ((q.coeff j).coeff i)).mul
      ((linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (R := R) (la 1)).pow i)).mul ((linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (la 2)).pow j)).mul
        ((linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (la 0)).pow (d - i - j))
    rw [Finset.mem_range] at hi hj
    rwa [show 0 + 1 * i + 1 * j + 1 * (d - i - j) = d by omega] at h

private theorem bivariate_from_compositions_degree_bound {n : ℕ} (f : configuration_type_transcendence_size_parameter_2 n → R) : (bivariate_from_compositions f).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [mem_degreeLT, C_mul_X_pow_eq_monomial]
  exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

private theorem bivariate_from_compositions_satisfies_degree_bound {n : ℕ} (f : configuration_type_transcendence_size_parameter_2 n → R) : poly_degree_le n (bivariate_from_compositions f) :=
  poly_degree_le.finsum_x _ fun p _ => ((C_degree_bound (natDegree_C_mul_X_pow_le _ _)).mul (Y_degree_one.pow _)).mono
    (by have := p.2; simp only [mul_one]; omega)

private theorem power_y_satisfies_degree_bound (n : ℕ) : poly_degree_le n (Y ^ n : R[X][Y]) :=
  ((Y_degree_one (R := R)).pow n).mono (by simp)

private theorem bivariate_from_compositions_map_ring_hom {S : Type} [CommRing S] (φ : R →+* S) {n : ℕ} (f : configuration_type_transcendence_size_parameter_2 n → R) :
    (bivariate_from_compositions f).map (mapRingHom φ) = bivariate_from_compositions (φ ∘ f) := by
  simp [bivariate_from_compositions, Polynomial.map_sum]

variable {F' K' : Type} [Field F'] [Field K'] [Algebra F' K']

private theorem aeval_linear_form_map (φ : R →+* F') (e : α → K') (l : α → Fin (c + 1)) :
    MvPolynomial.aeval e ((linear_form_linear_recurrence_and_polynomial_bounds l : MvPolynomial α R).map φ) = weighted_sum_eval_linear_recurrence_and_polynomial_bounds e l := by
  simp [linear_form_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds]

private theorem aeval_monomial_from_composition_map (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) {n : ℕ} (p : configuration_type_transcendence_size_parameter_2 n) :
    MvPolynomial.aeval e ((monomial_from_composition la n p : MvPolynomial α R).map φ) =
      triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1 ^ (p.1.1 : ℕ) * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2 ^ (p.1.2 : ℕ) * triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ^ (n - p.1.1 - p.1.2) := by
  simp [monomial_from_composition, aeval_linear_form_map, triple_weighted_sum_linear_recurrence_and_polynomial_bounds]

private theorem aeval_substitute_into_bivariate_map (φ : R →+* F') (e : α → K') (la : Fin 3 → α → Fin (c + 1)) (d : ℕ) (q : R[X][Y]) :
    MvPolynomial.aeval e ((substitute_into_bivariate la d q).map φ) =
      poly_homogeneous_eval d (q.map (mapRingHom φ)) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2) := by
  simp [substitute_into_bivariate, poly_homogeneous_eval, aeval_linear_form_map, triple_weighted_sum_linear_recurrence_and_polynomial_bounds, Polynomial.coeff_map]

private theorem evaluation_in_span_of_monomials {n : ℕ} (q : F'[X][Y]) (hq : q.coeff n = 0) (s : Fin 3 → K') :
    poly_homogeneous_eval n q (s 0) (s 1) (s 2) ∈ Submodule.span F' (Set.range fun p : configuration_type_transcendence_size_parameter_2 n =>
      s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hjn | rfl
  · rw [show algebraMap F' K' ((q.coeff j).coeff i) * s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j) =
      (q.coeff j).coeff i • (s 1 ^ i * s 2 ^ j * s 0 ^ (n - i - j)) by rw [Algebra.smul_def]; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(⟨i, by omega⟩, ⟨j, hjn⟩), by simp; omega⟩, rfl⟩)
  · simp [hq]

private theorem aeval_expansion_formula_linear_recurrence_and_polynomial_bounds {n : ℕ} (f : configuration_type_transcendence_size_parameter_2 n → F') (s : Fin 3 → K') (h0 : s 0 ≠ 0) :
    s 0 ^ n * aevalAeval (ratio_first_second s) (ratio_first_third s) (bivariate_from_compositions f) =
      ∑ p, f p • (s 1 ^ (p.1.1 : ℕ) * s 2 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2)) := by
  simp only [bivariate_from_compositions, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hk : s 0 ^ n = s 0 ^ (p.1.1 : ℕ) * s 0 ^ (p.1.2 : ℕ) * s 0 ^ (n - p.1.1 - p.1.2) := by
    rw [← pow_add, ← pow_add]; congr 1; have := p.2; omega
  simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.aeval_C, Polynomial.aeval_X, ratio_first_second,
    ratio_first_third, Algebra.smul_def, hk, div_pow]
  field_simp

private theorem field_mul_pow_rearrangement {K'' : Type} [Field K''] {s : K''} (hs : s ≠ 0) (m : ℕ) (a b : K'') :
    a * (s ^ m * b) = s ^ m * s * (a / s * b) := by
  field_simp

end subalgebra_extension_existence

variable {g d : ℕ} {Ω : Type} {X : Ω → geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : Ω → ℝ} {e : ∀ o, Fin (quadratic_in_m_t g d) → (X o).K} {c : ℕ}
  {la : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)}

theorem existence_monic_polynomial_family (hg : 2 ≤ g) (he : ∀ o, (X o).bounded_generation_structure (J o) (e o))
    (h : ∀ o, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G) :
    ∃ G : (bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J)[X][Y], G.Monic ∧ poly_degree_le (8 * g - 8) G ∧
      ∀ o, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la (G.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.branch_scalar o))) := by
  classical
  choose G₀ hG₀ using h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn]
  have hs0 : ∀ o, triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 ≠ 0 := fun o => (hG₀ o).ne_zero_of_equiv.1
  have logHeight_nat_bound : ∀ o, (G₀ o).natDegree = n := fun o => hn ▸ (hG₀ o).nat_degree_equals_A_degree hg
  have h_sum_bound_11 : ∀ o, poly_degree_le n (G₀ o) := fun o => hn ▸ (hG₀ o).good_polynomial_divisibility hg
  have hΨ : (-(linear_form_linear_recurrence_and_polynomial_bounds (R := bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J) (la 2) ^ n)).IsHomogeneous n := by
    have := ((linear_form_is_homogeneous_one_linear_recurrence_and_polynomial_bounds (R := bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J) (la 2)).pow n).neg
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.span_coefficient_lift e (fun o => hn ▸ (he o).bounded_gen_prop)
    (fun p : configuration_type_transcendence_size_parameter_2 n => monomial_from_composition la n p) _ (fun p => monomial_from_composition_is_homogeneous la p) hΨ (fun o => by
      have hP := (hG₀ o).poly_c_g_satisfies_condition
      have hq : (G₀ o - Y ^ n).coeff n = 0 := by
        rw [coeff_sub, coeff_X_pow_self, ← logHeight_nat_bound o, hP.monic.coeff_natDegree, sub_self]
      have heq : poly_homogeneous_eval n (G₀ o - Y ^ n) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 2) =
          -(triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 2 ^ n) := by
        have h0 := hP.aeval_eq_zero
        simp only [ratio_first_second, ratio_first_third] at h0
        rw [((h_sum_bound_11 o).sub_2 (power_y_satisfies_degree_bound n)).homogeneous_to_aevalAeval (hs0 o), map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
          mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      have boolean_component_weight : MvPolynomial.aeval (e o) ((-(linear_form_linear_recurrence_and_polynomial_bounds (R := bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (X o).F) J) (la 2) ^ n)).map (bounded_subring_linear_recurrence_and_polynomial_bounds.branch_scalar o)) =
          -(triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 2 ^ n) := by
        simp [aeval_linear_form_map, triple_weighted_sum_linear_recurrence_and_polynomial_bounds]
      simp only [aeval_monomial_from_composition_map]
      rw [boolean_component_weight, ← heq]
      exact evaluation_in_span_of_monomials _ hq _)
  refine ⟨Y ^ n + bivariate_from_compositions c, monic_X_pow_add (bivariate_from_compositions_degree_bound c), (power_y_satisfies_degree_bound n).add (bivariate_from_compositions_satisfies_degree_bound c), fun o => ?_⟩
  have hP := (hG₀ o).poly_c_g_satisfies_condition
  have is_unit_preserved_under_ring_map : (Y ^ n + bivariate_from_compositions c).map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.branch_scalar o)) =
      Y ^ n + bivariate_from_compositions fun p => (c p).1 o := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, bivariate_from_compositions_map_ring_hom]
    rfl
  rw [is_unit_preserved_under_ring_map]
  convert hG₀ o
  rw [← sub_eq_zero]
  refine hP.power_basis_linear_independence ?_ ?_
  · have kernel_nonzero := hP.monic.ne_zero
    have total_coeff_degree : (G₀ o - Y ^ n).degree < (n : WithBot ℕ) := by
      have := degree_sub_lt_left (p := G₀ o) (q := Y ^ n) (by
        rw [degree_eq_natDegree kernel_nonzero, logHeight_nat_bound o, degree_X_pow]) kernel_nonzero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_eq_natDegree kernel_nonzero, logHeight_nat_bound o] at this
    rw [logHeight_nat_bound o, show Y ^ n + bivariate_from_compositions (fun p => (c p).1 o) - G₀ o =
      bivariate_from_compositions (fun p => (c p).1 o) - (G₀ o - Y ^ n) by ring]
    exact (degree_sub_le _ _).trans_lt (max_lt (bivariate_from_compositions_degree_bound _) total_coeff_degree)
  · have key := aeval_expansion_formula_linear_recurrence_and_polynomial_bounds (fun p => (c p).1 o) _ (hs0 o)
    have co_intertwining := hc o
    simp only [map_neg, map_pow, aeval_linear_form_map, aeval_monomial_from_composition_map] at co_intertwining
    rw [← co_intertwining] at key
    have h1 : triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 ^ n * aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
        (Y ^ n + bivariate_from_compositions fun p => (c p).1 o) = 0 := by
      rw [map_add, mul_add, key, map_pow, aevalAeval_Y, ratio_first_third, div_pow,
        mul_div_cancel₀ _ (pow_ne_zero _ (hs0 o))]
      simp [triple_weighted_sum_linear_recurrence_and_polynomial_bounds]
    rw [map_sub, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (hs0 o)), hP.aeval_eq_zero, sub_zero]

theorem normalized_coefficient_membership (hg : 2 ≤ g) (he : ∀ o, (X o).bounded_generation_structure (J o) (e o))
    (h : ∀ o, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G) (a : Fin (quadratic_in_m_t g d)) :
    (fun o => e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) ∈ localized_ring_of_ratios (fun o => (X o).F) J
      (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la) := by
  classical
  obtain ⟨G, -, h_aeval_ne_zero, hG⟩ := existence_monic_polynomial_family hg he h
  obtain ⟨n, hn⟩ : ∃ n, n = 8 * g - 8 := ⟨_, rfl⟩
  rw [← hn] at h_aeval_ne_zero
  have hs0 : ∀ o, triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 ≠ 0 := fun o => (hG o).ne_zero_of_equiv.1
  have complex_sign_to_zmod2 : ∀ o, MvPolynomial.aeval (e o) ((MvPolynomial.X a * substitute_into_bivariate la (n - 1) (derivative G)).map
      (bounded_subring_linear_recurrence_and_polynomial_bounds.branch_scalar o)) = triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 ^ n * (e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 *
        aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
          (derivative (G.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.branch_scalar o))))) := fun o => by
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [aeval_substitute_into_bivariate_map, ← derivative_map,
      ((h_aeval_ne_zero.map _).bounded_poly_derivative).homogeneous_to_aevalAeval (hs0 o), ← pow_sub_one_mul (by omega : n ≠ 0)]
    exact field_mul_pow_rearrangement (hs0 o) _ _ _
  have hΨ : (MvPolynomial.X a * substitute_into_bivariate la (n - 1) (derivative G)).IsHomogeneous n := by
    have := (MvPolynomial.isHomogeneous_X _ a).mul (substitute_into_bivariate_is_homogeneous la (n - 1) (derivative G))
    rwa [show 1 + (n - 1) = n by omega] at this
  obtain ⟨c, hc⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.span_coefficient_lift e (fun o => hn ▸ (he o).bounded_gen_prop)
    (fun p : configuration_type_transcendence_size_parameter_2 n => monomial_from_composition la n p) _ (fun p => monomial_from_composition_is_homogeneous la p) hΨ (fun o => by
      obtain ⟨A, normalized_cross_term, h_extra_27, hA⟩ := (hG o).exists_r_mu_bound hg (s := e o a)
        ((he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩)
      rw [← hn] at normalized_cross_term h_extra_27
      rw [complex_sign_to_zmod2, hA]
      simp only [ratio_first_second, ratio_first_third]
      rw [← h_extra_27.homogeneous_to_aevalAeval (hs0 o)]
      simpa only [aeval_monomial_from_composition_map, triple_weighted_sum_linear_recurrence_and_polynomial_bounds] using
        evaluation_in_span_of_monomials A (coeff_eq_zero_of_degree_lt normalized_cross_term) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la))
  refine ⟨bivariate_from_compositions c, derivative G, fun o => ⟨?_, ?_⟩⟩
  · rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, ← derivative_map]
    exact (hG o).ne_zero_of_equiv.2.1
  · rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, ← derivative_map]
    refine mul_left_cancel₀ (pow_ne_zero n (hs0 o)) ?_
    rw [← complex_sign_to_zmod2, hc o, bivariate_from_compositions_map_ring_hom, aeval_expansion_formula_linear_recurrence_and_polynomial_bounds _ _ (hs0 o)]
    simp only [aeval_monomial_from_composition_map]
    rfl

theorem evaluation_pair_membership (hg : 2 ≤ g) (he : ∀ o, (X o).bounded_generation_structure (J o) (e o))
    (h : ∀ o, ∃ G, (X o).good_polynomial_condition_diophantine_approximation_bounds_5 (e o) la G) {c' : ℕ} (la' : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c' + 1)) :
    (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) ∈ localized_ring_of_ratios (fun o => (X o).F) J
        (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) ∧
      (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la')) ∈ localized_ring_of_ratios (fun o => (X o).F) J
        (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la) := by
  have hs0 : ∀ o, triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 ≠ 0 := fun o => (h o).choose_spec.ne_zero_of_equiv.1
  have hw : ∀ k, (fun o => triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la' k / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) ∈ localized_ring_of_ratios
      (fun o => (X o).F) J (fun o => ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) (fun o => ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la)) := by
    intro k
    have : (fun o => triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la' k / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) =
        ∑ a, ((la' k a : ℕ) : ∀ o, (X o).K) * fun o => e o a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 := by
      funext o
      simp [triple_weighted_sum_linear_recurrence_and_polynomial_bounds, weighted_sum_eval_linear_recurrence_and_polynomial_bounds, Finset.sum_div, mul_div_assoc]
    rw [this]
    exact sum_mem fun a _ => mul_mem (natCast_mem _ _) (normalized_coefficient_membership hg he h a)
  have hq : ∀ k k', (fun o => triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la' k / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la' k') =
      fun o => triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la' k / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0 / (triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la' k' / triple_weighted_sum_linear_recurrence_and_polynomial_bounds (e o) la 0) :=
    fun k k' => funext fun o => (div_div_div_cancel_right₀ (hs0 o) _ _).symm
  exact ⟨by simpa only [ratio_first_second, hq] using localized_ring_of_ratios.division_in_ring (hw 1) (hw 0),
    by simpa only [ratio_first_third, hq] using localized_ring_of_ratios.division_in_ring (hw 2) (hw 0)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
