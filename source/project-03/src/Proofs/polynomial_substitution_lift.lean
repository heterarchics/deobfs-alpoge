module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions height_bound_roth_theorem

variable {𝒞 : Cone} {d₀ d' : ℕ}

section section_scope_8

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem substitution_eval_zero_on_unsupported (m : ι →₀ ℕ) (h : ∀ i ∈ m.support, ¬ T i) :
    weighted_sum_of_finsupp_gaussian_theta_transformations T m = 0 := by
  unfold weighted_sum_of_finsupp_gaussian_theta_transformations
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

private theorem substitution_fixes_supported (n : ι) (E : MvPolynomial ι ℤ) (h : ∀ t ∈ E.vars, ¬ T t) :
    shift_degree_to_sup_n T n E = E := by
  have hz : ∀ m ∈ E.support, weighted_sum_of_finsupp_gaussian_theta_transformations T m = 0 := fun m hm =>
    substitution_eval_zero_on_unsupported T m fun i hi => h i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have hD : E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  unfold shift_degree_to_sup_n
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hD, hz m hm]
  simp

private theorem substitution_vars_subset_gaussian_theta_transformations (n : ι) (E : MvPolynomial ι ℤ) :
    ∀ t ∈ (shift_degree_to_sup_n T n E).vars, t ∈ E.vars ∨ t = n := by
  classical
  intro t ht
  unfold shift_degree_to_sup_n at ht
  obtain ⟨m, hm, ht'⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ ht)
  rw [vars_monomial (mem_support_iff.1 hm)] at ht'
  rcases Finset.mem_union.1 (Finsupp.support_add ht') with h1 | h1
  · exact Or.inl ((mem_vars_iff_mem_support t).2 ⟨m, hm, h1⟩)
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h1))

private theorem aeval_shifted_variable_identity {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ) (x y : ι → R)
    (hT : ∀ t ∈ E.vars, T t) (hxy : ∀ t, T t → x t = y t * x n) :
    aeval x (shift_degree_to_sup_n T n E) =
      x n ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)) * eval₂ (Int.castRingHom R) y E := by
  unfold shift_degree_to_sup_n
  rw [map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) := Finset.le_sup hm
  have hsupp : ∀ i ∈ m.support, T i := fun i hi => hT i ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)
  have H_product_rule : m.prod (fun i k => x i ^ k) =
      (∏ i ∈ m.support, y i ^ m i) * x n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m := by
    rw [Finsupp.prod, weighted_sum_of_finsupp_gaussian_theta_transformations, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [hsupp i hi, ite_true]
    rw [hxy i (hsupp i hi), mul_pow]
  rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_single_index (by simp), H_product_rule]
  have house_pow_le_pow_house : x n ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T)) = x n ^ weighted_sum_of_finsupp_gaussian_theta_transformations T m *
      x n ^ (E.support.sup (weighted_sum_of_finsupp_gaussian_theta_transformations T) - weighted_sum_of_finsupp_gaussian_theta_transformations T m) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [house_pow_le_pow_house]
  simp only [algebraMap_int_eq, eq_intCast]
  ring

end section_scope_8

section section_name_30

open Polynomial in
private def supported_ring_hom_from_bool_condition (c : Bool) :
    MvPolynomial.supported ℤ {t : height_bound_roth_theorem 𝒞 d₀ d' | matches_bool_inl c t} →+* base_ring_multivariate_polynomial 𝒞 d₀ d' :=
  (MvPolynomial.supported ℤ {t : height_bound_roth_theorem 𝒞 d₀ d' | matches_bool_inl c t}).val.toRingHom

private def lifted_subring_gaussian_theta_transformations (c : Bool) : Subring (Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) :=
  Polynomial.liftsRing (supported_ring_hom_from_bool_condition c)

private theorem C_X_mem_lifted_subring {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (h : matches_bool_inl c t) :
    Polynomial.C (X t) ∈ lifted_subring_gaussian_theta_transformations c := by
  rw [lifted_subring_gaussian_theta_transformations, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.C_mem_lifts (supported_ring_hom_from_bool_condition c) ⟨X t, MvPolynomial.X_mem_supported.2 h⟩

private theorem X_mem_lifted_subring (c : Bool) :
    (Polynomial.X : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')) ∈ lifted_subring_gaussian_theta_transformations c := by
  rw [lifted_subring_gaussian_theta_transformations, ← Polynomial.lifts_iff_liftsRing]
  exact Polynomial.X_mem_lifts _

private theorem product_X_mem_lifted_subring {c : Bool} {t : Fin d' → height_bound_roth_theorem 𝒞 d₀ d'}
    (h : ∀ k, matches_bool_inl c (t k)) : poly_from_coefficients_gaussian_theta_transformations (fun k => X (t k)) ∈ lifted_subring_gaussian_theta_transformations c :=
  Subring.sum_mem _ fun k _ =>
    Subring.mul_mem _ (C_X_mem_lifted_subring (h k)) (Subring.pow_mem _ (X_mem_lifted_subring c) _)

private theorem mem_lifted_subring (c : Bool) :
    poly_from_X_values (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ lifted_subring_gaussian_theta_transformations c :=
  product_X_mem_lifted_subring fun _ => rfl

private theorem eval_X_family_in_ideal {c : Bool} {t : Fin d₀ → height_bound_roth_theorem 𝒞 d₀ d'}
    (h : ∀ k, matches_bool_inl c (t k)) : poly_eval_in_base c (fun k => X (t k)) ∈ lifted_subring_gaussian_theta_transformations c :=
  Subring.sum_mem _ fun k _ => Subring.mul_mem _ (C_X_mem_lifted_subring (h k))
    (Subring.pow_mem _ (mem_lifted_subring c) _)

private theorem witt_poly_in_ideal (c : Bool) :
    monic_polynomial_degree_d0 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ lifted_subring_gaussian_theta_transformations c :=
  Subring.add_mem _ (Subring.pow_mem _ (X_mem_lifted_subring c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (C_X_mem_lifted_subring rfl) (Subring.pow_mem _ (X_mem_lifted_subring c) _))

private theorem char_poly_in_ideal (c : Bool) :
    monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c ∈ lifted_subring_gaussian_theta_transformations c :=
  Subring.add_mem _ (Subring.pow_mem _ (X_mem_lifted_subring c) _) (Subring.sum_mem _ fun _ _ =>
    Subring.mul_mem _ (C_X_mem_lifted_subring rfl) (Subring.pow_mem _ (X_mem_lifted_subring c) _))

private theorem char_poly_monic_gaussian_theta_transformations (c : Bool) : (monic_polynomial_degree_dprime (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem specialized_poly_in_ideal (c : Bool) (v : 𝒞.θ ⊕ 𝒞.η) :
    evaluation_pair (d₀ := d₀) (d' := d') c v ∈ lifted_subring_gaussian_theta_transformations c := by
  rcases v with a | j
  · exact eval_X_family_in_ideal fun _ => rfl
  · exact product_X_mem_lifted_subring fun _ => rfl

private theorem aeval_specialized_poly_in_ideal (c : Bool) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (evaluation_pair (d₀ := d₀) (d' := d') c) G ∈ lifted_subring_gaussian_theta_transformations c :=
  MvPolynomial.eval₂_mem (fun _ _ => by rw [eq_intCast]; exact intCast_mem _ _)
    (specialized_poly_in_ideal c)

private theorem ideal_closed_under_comp {c : Bool} {q r : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')}
    (hq : q ∈ lifted_subring_gaussian_theta_transformations c) (hr : r ∈ lifted_subring_gaussian_theta_transformations c) : q.comp r ∈ lifted_subring_gaussian_theta_transformations c := by
  rw [lifted_subring_gaussian_theta_transformations, ← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts] at hq hr ⊢
  obtain ⟨q', rfl⟩ := hq
  obtain ⟨r', rfl⟩ := hr
  exact ⟨q'.comp r', Polynomial.map_comp _ _ _⟩

private theorem coeff_supported_on_qualifying_vars {c : Bool} {h : Polynomial (base_ring_multivariate_polynomial 𝒞 d₀ d')}
    (hh : h ∈ lifted_subring_gaussian_theta_transformations c) (k : Fin d') :
    extract_coefficients_gaussian_theta_transformations c h k ∈ MvPolynomial.supported ℤ {t : height_bound_roth_theorem 𝒞 d₀ d' | matches_bool_inl c t} := by
  have hm := char_poly_in_ideal (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  rw [lifted_subring_gaussian_theta_transformations, ← Polynomial.lifts_iff_liftsRing] at hh hm
  obtain ⟨q', hq', -, h_nat_degree_bound_3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hm (char_poly_monic_gaussian_theta_transformations c)
  obtain ⟨h', rfl⟩ := (Polynomial.mem_lifts _).1 hh
  unfold extract_coefficients_gaussian_theta_transformations remainder_coeff_vector
  rw [← hq', ← Polynomial.map_modByMonic _ h_nat_degree_bound_3, Polynomial.coeff_map]
  exact ((h' %ₘ q').coeff k).2

private theorem vars_of_satisfy_predicate (g : ℕ) (c : Bool) (i : index_type_A 𝒞 d') :
    ∀ t ∈ (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i).vars, matches_bool_inl c t := by
  have key : gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i ∈
      MvPolynomial.supported ℤ {t : height_bound_roth_theorem 𝒞 d₀ d' | matches_bool_inl c t} := by
    rcases i with k | ⟨G, k⟩ | k
    · exact coeff_supported_on_qualifying_vars (ideal_closed_under_comp (witt_poly_in_ideal c)
        (mem_lifted_subring c)) k
    · exact coeff_supported_on_qualifying_vars (aeval_specialized_poly_in_ideal c _) k
    · refine coeff_supported_on_qualifying_vars (Subring.sub_mem _ (Subring.sum_mem _ fun f _ =>
        Subring.mul_mem _
          (product_X_mem_lifted_subring (t := fun k => inject_phi_fin_dprime c f k) fun _ => rfl)
          (Subring.pow_mem _ (aeval_specialized_poly_in_ideal c _) _))
        (Subring.pow_mem _
          (product_X_mem_lifted_subring (t := fun k => inject_fin_dprime c k) fun _ => rfl) _)) k
  intro t ht
  exact (MvPolynomial.mem_supported.1 key) ht

private theorem qualifying_implies_not {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'}
    (h : matches_bool_inl c t) : ¬ is_fin_dprime_subcase t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [matches_bool_inl, is_fin_dprime_subcase]

private theorem unique_complement_index {c c' : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'}
    (h : matches_bool_inl c t) (hc : c' ≠ c) : ¬ matches_bool_inl c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [matches_bool_inl]; try exact fun h' => hc h'.symm)

private theorem den_not_labeled (c c' : Bool) :
    ¬ matches_bool_inl c' (den c : height_bound_roth_theorem 𝒞 d₀ d') := by
  simp [matches_bool_inl, den]

private theorem eq_on_qualifying_vars {c : Bool} (E : base_ring_multivariate_polynomial 𝒞 d₀ d')
    (hE : ∀ t ∈ E.vars, matches_bool_inl c t) :
    lift_element_gaussian_theta_transformations E = shift_degree_to_sup_n (matches_bool_inl c) (den c) E := by
  unfold lift_element_gaussian_theta_transformations
  rw [substitution_fixes_supported _ _ E fun t ht => qualifying_implies_not (hE t ht)]
  cases c
  · refine substitution_fixes_supported _ _ _ fun t ht => ?_
    rcases substitution_vars_subset_gaussian_theta_transformations _ _ E t ht with h | rfl
    · exact unique_complement_index (hE t h) (by decide)
    · exact den_not_labeled _ _
  · rw [substitution_fixes_supported (matches_bool_inl false) _ E fun t ht =>
      unique_complement_index (hE t ht) (by decide)]

end section_name_30

def main_witt_vector_identity (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d')) :
    Prop :=
  ∀ (S : Type) [Field S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, eval_ring_hom_to_witt x (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (monic_polynomial_degree_dprime c).map (eval_ring_hom_to_witt x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, key_scalar_expression g a b a₀ c P x (ρ σ)

section Shape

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

private theorem witt_mul_coeff_one_char_p {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  have hm : WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
    mul_left_cancel₀ (multivar_poly_ne_zero _) witt_mul_expansion_gaussian_theta_transformations
  rw [WittVector.mul_coeff, hm]
  simp [WittVector.peval, Function.uncurry]

private def teichmuller_twist_gaussian_theta_transformations {S : Type} [CommRing S] (c : Bool) (l : S)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) :
    tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S :=
  fun t => if matches_bool_top c t then WittVector.teichmuller p l * x t else x t

private theorem unit_mul_ring_inverse_cancel {W : Type} [CommRing W] {u : W} (hu : IsUnit u) (a n : W) :
    u * a * Ring.inverse (u * n) = a * Ring.inverse n := by
  rw [Ring.mul_inverse_rev]
  have h := Ring.mul_inverse_cancel u hu
  linear_combination (a * Ring.inverse n) * h

private theorem teichmuller_twist_preserves_eval_away {S : Type} [CommRing S] (c : Bool) {l : S} (hl : IsUnit l)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (t : height_bound_roth_theorem 𝒞 d₀ d') (ht : t ≠ den c) :
    normalized_coefficient_map (teichmuller_twist_gaussian_theta_transformations c l x) t = normalized_coefficient_map x t := by
  have hT : IsUnit (WittVector.teichmuller p l) := hl.map _
  rcases t with ⟨c', _ | u⟩ | u
  · have hc : c' ≠ c := fun h => ht (by subst h; rfl)
    cases c <;> cases c' <;> simp_all [normalized_coefficient_map, teichmuller_twist_gaussian_theta_transformations, matches_bool_inl, matches_bool_top, is_fin_dprime_subcase]
  · by_cases hc : c' = c
    · subst hc
      cases c' <;> simp [normalized_coefficient_map, teichmuller_twist_gaussian_theta_transformations, matches_bool_inl, matches_bool_top, den,
        unit_mul_ring_inverse_cancel hT]
    · cases c <;> cases c' <;> simp_all [normalized_coefficient_map, teichmuller_twist_gaussian_theta_transformations, matches_bool_inl, matches_bool_top, den]
  · cases c <;> simp [normalized_coefficient_map, teichmuller_twist_gaussian_theta_transformations, matches_bool_inl, matches_bool_top, is_fin_dprime_subcase, inject_unit]

end Shape

section Blocks

variable {W : Type} [CommRing W] (f₁ f₂ : base_ring_multivariate_polynomial 𝒞 d₀ d' →+* W) (c : Bool)
  (hX : ∀ t, t ≠ den c → f₁ (X t) = f₂ (X t))
include hX

private theorem map_eq_away_from_den {v : Fin d' → height_bound_roth_theorem 𝒞 d₀ d'} (boolean_component_weight : ∀ k, v k ≠ den c) :
    (poly_from_coefficients_gaussian_theta_transformations fun k => X (v k)).map f₁ = (poly_from_coefficients_gaussian_theta_transformations fun k => X (v k)).map f₂ := by
  simp only [poly_from_coefficients_gaussian_theta_transformations, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, hX _ (boolean_component_weight _)]

private theorem map_eq_specific_poly : (poly_from_X_values c).map f₁ = (poly_from_X_values c).map f₂ :=
  map_eq_away_from_den f₁ f₂ c hX fun k => by simp [index_d2_inj, den]

private theorem map_eq_away_from_den_d0 {v : Fin d₀ → height_bound_roth_theorem 𝒞 d₀ d'} (boolean_component_weight : ∀ k, v k ≠ den c) :
    (poly_eval_in_base c fun k => X (v k)).map f₁ = (poly_eval_in_base c fun k => X (v k)).map f₂ := by
  simp only [poly_eval_in_base, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, map_eq_specific_poly f₁ f₂ c hX, hX _ (boolean_component_weight _)]

private theorem map_eq_poly_gaussian_theta_transformations_2 : (monic_polynomial_degree_d0 c).map f₁ = (monic_polynomial_degree_d0 c).map f₂ := by
  simp only [monic_polynomial_degree_d0, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (index_d0_inj c k) (by simp [index_d0_inj, den])]

private theorem map_eq_poly_gaussian_theta_transformations_3 : (monic_polynomial_degree_dprime c).map f₁ = (monic_polynomial_degree_dprime c).map f₂ := by
  simp only [monic_polynomial_degree_dprime, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    fun k => hX (index_d1_inj c k) (by simp [index_d1_inj, den])]

private theorem map_eq_derivative :
    (Polynomial.derivative (monic_polynomial_degree_d0 c)).map f₁ = (Polynomial.derivative (monic_polynomial_degree_d0 c)).map f₂ := by
  rw [← Polynomial.derivative_map, ← Polynomial.derivative_map, map_eq_poly_gaussian_theta_transformations_2 f₁ f₂ c hX]

private theorem map_eq_phi_poly (f : 𝒞.Φ) :
    (poly_from_phi c f).map f₁ = (poly_from_phi c f).map f₂ :=
  map_eq_away_from_den f₁ f₂ c hX fun k => by simp [inject_phi_fin_dprime, den]

private theorem map_eq_theta_eta_poly (v : 𝒞.θ ⊕ 𝒞.η) :
    (evaluation_pair c v).map f₁ = (evaluation_pair c v).map f₂ := by
  rcases v with a | j
  · exact map_eq_away_from_den_d0 f₁ f₂ c hX fun k => by simp [inject_theta_fin_d0, den]
  · exact map_eq_away_from_den f₁ f₂ c hX fun k => by simp [inject_eta_fin_dprime, den]

end Blocks

section scaled_metric_space

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem teichmuller_twist_preserves_gaussian_theta_transformations_2 (c : Bool) {l : S} (hl : IsUnit l)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (t : height_bound_roth_theorem 𝒞 d₀ d') (ht : t ≠ den c) :
    eval_ring_hom_to_witt (teichmuller_twist_gaussian_theta_transformations c l x) (X t) = eval_ring_hom_to_witt x (X t) := by
  simp only [eval_ring_hom_to_witt, eval₂Hom_X']
  exact teichmuller_twist_preserves_eval_away c hl x t ht

private theorem teichmuller_twist_preserves_gaussian_theta_transformations_3 (c : Bool) {l : S} (hl : IsUnit l)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S) :
    mapped_evaluation c (teichmuller_twist_gaussian_theta_transformations c l x) ρ = mapped_evaluation c x ρ := by
  funext v
  simp only [mapped_evaluation]
  rw [map_eq_theta_eta_poly _ _ c (teichmuller_twist_preserves_gaussian_theta_transformations_2 c hl x)]

private theorem teichmuller_twist_preserves_gaussian_theta_transformations_4 [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth) {l : S} (hl : IsUnit l)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (ρ : WittVector p S) :
    key_scalar_expression g a b a₀ c P (teichmuller_twist_gaussian_theta_transformations c l x) ρ = key_scalar_expression g a b a₀ c P x ρ := by
  have hX := teichmuller_twist_preserves_gaussian_theta_transformations_2 c hl x
  simp only [key_scalar_expression, teichmuller_twist_preserves_gaussian_theta_transformations_3 c hl x ρ, map_eq_derivative _ _ c hX,
    map_eq_specific_poly _ _ c hX, map_eq_phi_poly _ _ c hX]

end scaled_metric_space

section Homogeneous

variable {p : ℕ} [hp : Fact p.Prime]

private def depth_to_nat_pow (𝒞 : Cone) (d₀ d' p : ℕ) : tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d') → ℕ := fun v => p ^ v.1.2

private theorem den_ne_of_valid {c : Bool} {t : height_bound_roth_theorem 𝒞 d₀ d'} (ht : matches_bool_inl c t) :
    t ≠ den c := by
  rintro rfl
  cases c <;> simp [matches_bool_inl, den] at ht

private theorem scaled_poly_coeff {S : Type} [CommRing S] [CharP S p] (c : Bool) (l : S)
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (v : tree_node_tree_pullback_submodule (fixed_degree_two 𝒞 d₀ d')) (boolean_component_weight : matches_bool_top c v.1.1) :
    (teichmuller_twist_gaussian_theta_transformations c l x v.1.1).coeff v.1.2 = l ^ depth_to_nat_pow 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2 := by
  obtain ⟨⟨t, j⟩, hj⟩ := v
  have hj' : j = 0 ∨ j = 1 := by simp [fixed_degree_two] at hj; omega
  simp only [teichmuller_twist_gaussian_theta_transformations, boolean_component_weight, ↓reduceIte, depth_to_nat_pow]
  rcases hj' with rfl | rfl
  · simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  · rw [witt_mul_coeff_one_char_p, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p l 1 one_pos]
    simp

private def eval_to_polynomial {S : Type} [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d')) : Polynomial S :=
  ∑ m ∈ R.support, Polynomial.C (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (monomial m (R.coeff m))) *
    Polynomial.X ^ Finsupp.weight (depth_to_nat_pow 𝒞 d₀ d' p) m

private theorem eval_eq_poly_eval {S : Type} [CommRing S] [CharP S p]
    [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (c : Bool) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d'))
    (boolean_component_weight : ∀ v ∈ R.vars, matches_bool_top c v.1.1) (l : S) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (teichmuller_twist_gaussian_theta_transformations c l x) R = (eval_to_polynomial x R).eval l := by
  conv_lhs => rw [R.as_sum]
  simp only [eval_to_polynomial, map_sum, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [ev, aeval_monomial]
  have hm' : ∀ v ∈ m.support, matches_bool_top c v.1.1 := fun v hvm =>
    boolean_component_weight v ((mem_vars_iff_mem_support v).2 ⟨m, hm, hvm⟩)
  rw [Finsupp.prod_congr (g2 := fun v e => (l ^ depth_to_nat_pow 𝒞 d₀ d' p v * (x v.1.1).coeff v.1.2) ^ e)
    (fun v hvm => by rw [scaled_poly_coeff c l x v (hm' v hvm)])]
  simp only [mul_pow, Finsupp.prod_mul]
  have hl : (m.prod fun v e => (l ^ depth_to_nat_pow 𝒞 d₀ d' p v) ^ e) =
      l ^ Finsupp.weight (depth_to_nat_pow 𝒞 d₀ d' p) m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hl]
  ring

private theorem poly_coeff_weighted_component {S : Type} [CommRing S] [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S) (R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d')) (n : ℕ) :
    (eval_to_polynomial x R).coeff n =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (weightedHomogeneousComponent (depth_to_nat_pow 𝒞 d₀ d' p) n R) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, eval_to_polynomial, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight (depth_to_nat_pow 𝒞 d₀ d' p) m = n
  · simp [h]
  · simp [h, Ne.symm h]

private theorem valuation_of_one_gaussian_theta_transformations (m : grid_index_type (fixed_degree_two 𝒞 d₀ d')) :
    field_extension_degree p (1 : height_bound_roth_theorem 𝒞 d₀ d' → ℝ) m = (Finsupp.weight (depth_to_nat_pow 𝒞 d₀ d' p) m : ℝ) / p := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, monomial_weight, depth_to_nat_pow, fixed_degree_two, Pi.one_apply,
    one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

end Homogeneous

private theorem aeval_zero_implies_w_zero {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (g : ℕ) (c : Bool) (x : tree_truncation_data p (height_bound_roth_theorem 𝒞 d₀ d') S)
    (h : ∀ i, aeval x (lift_element_gaussian_theta_transformations (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit ((x (den c)).coeff 0)) :
    ∀ i, eval_ring_hom_to_witt x (gen_family_A (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
  have hunit : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  intro i
  have boolean_component_weight := vars_of_satisfy_predicate (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i
  have hxy : ∀ t, matches_bool_inl c t → x t = normalized_coefficient_map x t * x (den c) := by
    intro t ht
    have complex_sign_to_zmod2 : normalized_coefficient_map x t = x t * Ring.inverse (x (den c)) := by
      cases c
      · have h1 : ¬ matches_bool_inl true t := unique_complement_index ht (by decide)
        simp [normalized_coefficient_map, h1, ht]
      · simp [normalized_coefficient_map, ht]
    rw [complex_sign_to_zmod2, mul_assoc, Ring.inverse_mul_cancel _ hunit, mul_one]
  have h1 := h i
  rw [eq_on_qualifying_vars _ boolean_component_weight, aeval_shifted_variable_identity _ _ _ x (normalized_coefficient_map x) boolean_component_weight hxy] at h1
  exact (hunit.pow _).mul_right_eq_zero.1 h1

theorem exists_reduced_form {p : ℕ} [Fact p.Prime] {g a b a' : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 𝒞.depth} {R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fixed_degree_two 𝒞 d₀ d')}
    (hR : main_witt_vector_identity p g a b a' a₀ c P R) (boolean_component_weight : ∀ v ∈ R.vars, matches_bool_top c v.1.1) :
    ∃ R', factorization_property_gaussian_theta_transformations (d₀ := d₀) (d' := d') p g a b a' a₀ c P R' := by
  classical
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨weightedHomogeneousComponent (depth_to_nat_pow 𝒞 d₀ d' p) (p * a') R, ?_, ?_, ?_⟩
  · rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff]
    intro m hm
    have hw : Finsupp.weight (depth_to_nat_pow 𝒞 d₀ d' p) m = p * a' := by
      by_contra h
      exact (mem_support_iff.1 hm) (by simp [coeff_weightedHomogeneousComponent, h])
    simp only [Set.mem_ofPred_eq, valuation_of_one_gaussian_theta_transformations, hw]
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
  · intro v hv'
    apply boolean_component_weight
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).1 hv'
    refine (mem_vars_iff_mem_support v).2 ⟨m, ?_, hvm⟩
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hm
    rw [mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  · intro S _ _ x ρ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu hsplit
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective p
    have : Infinite S := Infinite.of_injective _ (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S).injective
    have log_height_rational_bound := aeval_zero_implies_w_zero g c x nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu
    set T := ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, key_scalar_expression g a b a₀ c P x (ρ σ) with hT
    have complex_sign_to_zmod2 : ∀ l : S, l ≠ 0 → (eval_to_polynomial x R).eval l = l ^ (p * a') * T := by
      intro l hl
      have hlu : IsUnit l := hl.isUnit
      have hX := teichmuller_twist_preserves_gaussian_theta_transformations_2 c hlu x
      have hden : (teichmuller_twist_gaussian_theta_transformations c l x (den c)).coeff 0 = l * (x (den c)).coeff 0 := by
        have : matches_bool_top c (den c : height_bound_roth_theorem 𝒞 d₀ d') := by cases c <;> simp [matches_bool_top, den]
        simp [teichmuller_twist_gaussian_theta_transformations, this, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
      rw [← eval_eq_poly_eval c x R boolean_component_weight l, hR S (teichmuller_twist_gaussian_theta_transformations c l x) ρ ?_ ?_ ?_]
      · simp only [teichmuller_twist_preserves_gaussian_theta_transformations_4 g a b a₀ c P hlu x, hT, hden]
        ring
      · intro i
        rw [← log_height_rational_bound i]
        simp only [eval_ring_hom_to_witt]
        exact eval₂Hom_congr' rfl (fun t ht _ => teichmuller_twist_preserves_eval_away c hlu x t
          (den_ne_of_valid (vars_of_satisfy_predicate g c i t ht))) rfl
      · rw [hden]
        exact hlu.mul hu
      · rw [map_eq_poly_gaussian_theta_transformations_3 _ _ c hX, hsplit]
    have hQ : eval_to_polynomial x R - Polynomial.C T * Polynomial.X ^ (p * a') = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : S)).infinite_compl
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hl
      change Polynomial.IsRoot _ l
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, complex_sign_to_zmod2 l hl, mul_comm, sub_self]
    have hc := congrArg (fun q => Polynomial.coeff q (p * a')) hQ
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
      sub_eq_zero] at hc
    rw [← poly_coeff_weighted_component, hc]
    simp

end bounded_height_framework.gaussian_theta_transformations
