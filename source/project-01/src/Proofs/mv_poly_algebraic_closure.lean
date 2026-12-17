module
public import Proofs.polynomial_division_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

private abbrev algebraic_closure_mv_frac (y : ι) (K : Type) [Field K] : Type :=
  AlgebraicClosure (FractionRing (MvPolynomial {v // v ≠ y} K))

private def mv_poly_to_algebraic_closure_ring_hom (y : ι) :
    MvPolynomial {v // v ≠ y} K →+* algebraic_closure_mv_frac y K :=
  (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K)) (algebraic_closure_mv_frac y K)).comp
    (algebraMap (MvPolynomial {v // v ≠ y} K) (FractionRing (MvPolynomial {v // v ≠ y} K)))

omit [DecidableEq ι] in
private lemma mv_poly_to_closure_injective (y : ι) :
    Function.Injective (mv_poly_to_algebraic_closure_ring_hom (K := K) y) := by
  unfold mv_poly_to_algebraic_closure_ring_hom
  rw [RingHom.coe_comp]
  exact (algebraMap (FractionRing (MvPolynomial {v // v ≠ y} K))
    (algebraic_closure_mv_frac y K)).injective.comp (IsFractionRing.injective (MvPolynomial {v // v ≠ y} K) _)

private def base_field_to_closure_ring_hom (y : ι) : K →+* algebraic_closure_mv_frac y K :=
  (mv_poly_to_algebraic_closure_ring_hom y).comp C

private def mv_poly_to_univariate_poly_ring_hom (y : ι) : MvPolynomial ι K →+* Polynomial (algebraic_closure_mv_frac y K) :=
  (Polynomial.mapRingHom (mv_poly_to_algebraic_closure_ring_hom y)).comp
    ((optionEquivLeft K {v // v ≠ y}).toRingEquiv.toRingHom.comp
      (rename (Equiv.optionSubtypeNe y).symm).toRingHom)

private lemma mv_to_univariate_poly_injective (y : ι) : Function.Injective (mv_poly_to_univariate_poly_ring_hom (K := K) y) :=
  (Polynomial.map_injective _ (mv_poly_to_closure_injective y)).comp
    ((optionEquivLeft K _).injective.comp (rename_injective _ (Equiv.injective _)))

private lemma univariate_degree_bound_gaussian_theta_transformations (y : ι) (p : MvPolynomial ι K) :
    (mv_poly_to_univariate_poly_ring_hom y p).natDegree ≤ p.degreeOf y := by
  rw [degreeOf_eq_natDegree y p]
  exact Polynomial.natDegree_map_le

private lemma variable_maps_to_polynomial_x (y : ι) :
    mv_poly_to_univariate_poly_ring_hom y (X y : MvPolynomial ι K) = Polynomial.X := by
  simp [mv_poly_to_univariate_poly_ring_hom, optionEquivLeft_X_none]

private lemma erase_var_X_neq {y v : ι} (h : v ≠ y) :
    mv_poly_to_univariate_poly_ring_hom y (X v : MvPolynomial ι K) = Polynomial.C (mv_poly_to_algebraic_closure_ring_hom y (X ⟨v, h⟩)) := by
  simp [mv_poly_to_univariate_poly_ring_hom, Equiv.optionSubtypeNe_symm_of_ne h, optionEquivLeft_X_some]

private lemma erase_var_C (y : ι) (a : K) :
    mv_poly_to_univariate_poly_ring_hom y (C a : MvPolynomial ι K) = Polynomial.C (base_field_to_closure_ring_hom y a) := by
  simp [mv_poly_to_univariate_poly_ring_hom, base_field_to_closure_ring_hom, optionEquivLeft_C]

private def alg_indep_generators (y : ι) (ρ : algebraic_closure_mv_frac y K) (v : ι) : algebraic_closure_mv_frac y K :=
  if h : v = y then ρ else mv_poly_to_algebraic_closure_ring_hom y (X ⟨v, h⟩)

private lemma erase_var_eval_eq_eval2 (y : ι) (ρ : algebraic_closure_mv_frac y K) (p : MvPolynomial ι K) :
    (mv_poly_to_univariate_poly_ring_hom y p).eval ρ = eval₂Hom (base_field_to_closure_ring_hom y) (alg_indep_generators y ρ) p := by
  have key : (Polynomial.evalRingHom ρ).comp (mv_poly_to_univariate_poly_ring_hom y) =
      eval₂Hom (base_field_to_closure_ring_hom y) (alg_indep_generators y ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [erase_var_C]
    · intro v
      by_cases h : v = y
      · subst h
        simp [variable_maps_to_polynomial_x, alg_indep_generators]
      · simp [erase_var_X_neq h, alg_indep_generators, h]
  exact RingHom.congr_fun key p

private lemma erase_var_derivative (y : ι) (p : MvPolynomial ι K) :
    Polynomial.derivative (mv_poly_to_univariate_poly_ring_hom y p) = mv_poly_to_univariate_poly_ring_hom y (pderiv y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [erase_var_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, pderiv_X]
    by_cases h : v = y
    · subst h
      simp [variable_maps_to_polynomial_x]
      ring
    · simp [erase_var_X_neq h, Ne.symm h]
      ring

private lemma erase_var_eval_ne_zero (y : ι) {p : MvPolynomial ι K} (hy : y ∉ p.vars)
    (hp : p ≠ 0) (ρ : algebraic_closure_mv_frac y K) : (mv_poly_to_univariate_poly_ring_hom y p).eval ρ ≠ 0 := by
  have h0 : (mv_poly_to_univariate_poly_ring_hom y p).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((univariate_degree_bound_gaussian_theta_transformations y p).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact hy (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero h0
  intro he
  rw [hc, Polynomial.eval_C] at he
  rw [he, map_zero, ← map_zero (mv_poly_to_univariate_poly_ring_hom (K := K) y)] at hc
  exact hp (mv_to_univariate_poly_injective y hc)

omit [DecidableEq ι] in
private lemma eval2_hom_congr_vars {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : ι → S} {p : MvPolynomial ι R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂Hom f g₁ p = eval₂Hom f g₂ p :=
  eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

omit [DecidableEq ι] in
private lemma aeval_int_eq_eval2_hom {S : Type*} [CommRing S] {_ : Algebra ℤ S} (x : ι → S)
    (q : MvPolynomial ι ℤ) : aeval x q = eval₂Hom (Int.castRingHom S) x q := by
  rw [aeval_def, coe_eval₂Hom, RingHom.ext_int (algebraMap ℤ S) (Int.castRingHom S)]

omit [DecidableEq ι] in
private lemma eval2_hom_map_int_cast (y : ι) (x : ι → algebraic_closure_mv_frac y K) (q : MvPolynomial ι ℤ) :
    eval₂Hom (base_field_to_closure_ring_hom y) x (map (Int.castRingHom K) q) =
      eval₂Hom (Int.castRingHom (algebraic_closure_mv_frac y K)) x q := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
private lemma map_degreeOf_le {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (v : ι) (p : MvPolynomial ι R) : (map f p).degreeOf v ≤ p.degreeOf v := by
  classical
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ degrees_map_le

theorem algebraic_independence_criterion_gaussian_theta_transformations_3 : algebraic_independence_criterion_gaussian_theta_transformations_2 := by
  intro ι _ V P K _ r hrv hrd hΔ h_homogeneous_in_set
  classical
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ q : MvPolynomial ι ℤ, q ∣ V.Δ → map (Int.castRingHom K) q ≠ 0 := by
    intro q hq h0
    apply hΔ
    have := map_dvd (map (Int.castRingHom K)) hq
    rw [h0] at this
    exact zero_dvd_iff.mp this
  have h_generic : ∀ q : MvPolynomial ι ℤ, (∀ v ∈ q.vars, v ∉ V.dependent) →
      P.is_scalar_tower_map ∉ (map (Int.castRingHom K) q).vars :=
    fun q hq hy => hq _ (vars_map (p := q) (f := Int.castRingHom K) hy) P.sequence_membership
  have hG := P.eqn_decomp
  set G := V.eqn ⟨P.is_scalar_tower_map, P.sequence_membership⟩ with h_zero
  set g := mv_poly_to_univariate_poly_ring_hom P.is_scalar_tower_map (map (Int.castRingHom K) G) with g_def_2
  have hlead := erase_var_eval_ne_zero P.is_scalar_tower_map (h_generic _ P.h_vars_indep)
    (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ P.leading_dvd_discriminant)
  have h_nat_degree_zero : (mv_poly_to_univariate_poly_ring_hom P.is_scalar_tower_map (map (Int.castRingHom K) P.leading)).natDegree = 0 := by
    refine Nat.eq_zero_of_le_zero ((univariate_degree_bound_gaussian_theta_transformations _ _).trans (le_of_eq ?_))
    rw [degreeOf_def, Multiset.count_eq_zero]
    intro hm
    exact h_generic _ P.h_vars_indep (by rw [vars_def]; exact Multiset.mem_toFinset.2 hm)
  have hlc := Polynomial.eq_C_of_natDegree_eq_zero h_nat_degree_zero
  have hc0 : (mv_poly_to_univariate_poly_ring_hom P.is_scalar_tower_map (map (Int.castRingHom K) P.leading)).coeff 0 ≠ 0 := by
    have h := hlead 0
    rwa [hlc, Polynomial.eval_C] at h
  have h_nat_degree_le_p : g.natDegree = P.degree := by
    rw [g_def_2, hG, map_add, map_mul, map_pow, map_add, map_mul, map_pow, hlc, map_X,
      variable_maps_to_polynomial_x, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X_pow _ _ hc0
    · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc0]
      exact (univariate_degree_bound_gaussian_theta_transformations _ _).trans_lt
        ((map_degreeOf_le _ _ _).trans_lt P.remainder_degree_lt)
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at h_nat_degree_le_p
    exact P.degree_pos.ne h_nat_degree_le_p
  have h_valuation_prop_3 : ∀ ρ, g.IsRoot ρ → ¬ (Polynomial.derivative g).IsRoot ρ := by
    intro ρ hρ hd
    have hb := congrArg (fun q => (mv_poly_to_univariate_poly_ring_hom P.is_scalar_tower_map (map (Int.castRingHom K) q)).eval ρ)
      P.bezout_identity_for_norm_derivative
    simp only [map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at hb
    rw [← pderiv_map, ← erase_var_derivative, ← g_def_2] at hb
    rw [Polynomial.IsRoot.def] at hρ hd
    rw [hρ, hd, mul_zero, mul_zero, add_zero] at hb
    exact erase_var_eval_ne_zero P.is_scalar_tower_map (h_generic _ P.vars_not_dependent)
      (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ P.disc_dvd_delta) ρ hb.symm
  have roots_nodup : g.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h0, h1⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hg0).1 (not_le.1 h)
    exact h_valuation_prop_3 t h0 h1
  have hcard : g.roots.toFinset.card = P.degree := by
    rw [Multiset.toFinset_card_of_nodup roots_nodup, IsAlgClosed.card_roots_eq_natDegree, h_nat_degree_le_p]
  have h_pderiv_zero_2 : ∀ ρ ∈ g.roots.toFinset, (mv_poly_to_univariate_poly_ring_hom P.is_scalar_tower_map r).eval ρ = 0 := by
    intro ρ hρ
    have bounded_integral_power_and_root : g.eval ρ = 0 := (Polynomial.mem_roots hg0).1 (Multiset.mem_toFinset.1 hρ)
    set pt := alg_indep_generators P.is_scalar_tower_map ρ with existence_special_eigenvector
    set ev := eval₂Hom (Int.castRingHom (algebraic_closure_mv_frac P.is_scalar_tower_map K)) with aeval_homogeneous_scaling_independence_valuation
    let x : ι → algebraic_closure_mv_frac P.is_scalar_tower_map K := fun v =>
      if v ∈ V.dependent ∧ v ≠ P.is_scalar_tower_map then ev pt (P.cramer_vector v) / ev pt P.denominator
      else pt v
    have h_log_height_bound_16 : ∀ v, (v ∉ V.dependent ∨ v = P.is_scalar_tower_map) → x v = pt v := by
      intro v ratio_le_sum_cross
      simp only [x]
      rw [ite_eq_right (by tauto)]
    have hden : ev pt P.denominator ≠ 0 := by
      rw [aeval_homogeneous_scaling_independence_valuation, ← eval2_hom_map_int_cast, ← erase_var_eval_eq_eval2]
      exact erase_var_eval_ne_zero P.is_scalar_tower_map (h_generic _ P.non_dependent_vars)
        (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ P.denominator_divides_discriminant) ρ
    have heq : ∀ i, eval₂Hom (Int.castRingHom (algebraic_closure_mv_frac P.is_scalar_tower_map K)) x (V.eqn i) = 0 := by
      rintro ⟨i, hi⟩
      by_cases integral_in_alg_closure : i = P.is_scalar_tower_map
      · have hsub : (⟨i, hi⟩ : V.dependent) = ⟨P.is_scalar_tower_map, P.sequence_membership⟩ := Subtype.ext integral_in_alg_closure
        rw [hsub, eval2_hom_congr_vars _ (g₂ := pt)
          (fun v ratio_le_sum_cross => h_log_height_bound_16 v (P.var_not_dependent v ratio_le_sum_cross)), ← h_zero, ← eval2_hom_map_int_cast,
          ← erase_var_eval_eq_eval2, ← g_def_2]
        exact bounded_integral_power_and_root
      · rw [P.h_elimination ⟨i, hi⟩ integral_in_alg_closure, map_sub, map_mul, eval₂Hom_X',
          eval2_hom_congr_vars _ (g₂ := pt)
            (fun v ratio_le_sum_cross => h_log_height_bound_16 v (Or.inl (P.non_dependent_vars v ratio_le_sum_cross))),
          eval2_hom_congr_vars _ (g₂ := pt) (p := P.cramer_vector i)
            (fun v ratio_le_sum_cross => h_log_height_bound_16 v (P.cramer_vars_bound i hi integral_in_alg_closure v ratio_le_sum_cross))]
        simp only [x, ite_eq_left (And.intro hi integral_in_alg_closure)]
        rw [← aeval_homogeneous_scaling_independence_valuation, mul_div_cancel₀ _ hden, sub_self]
    have hr := @h_homogeneous_in_set (algebraic_closure_mv_frac P.is_scalar_tower_map K) _ (base_field_to_closure_ring_hom P.is_scalar_tower_map).toAlgebra x
      (fun i => by rw [aeval_int_eq_eval2_hom]; exact heq i)
    rw [erase_var_eval_eq_eval2, ← eval2_hom_congr_vars _ (fun v ratio_le_sum_cross => h_log_height_bound_16 v (hrv v ratio_le_sum_cross))]
    exact hr
  have house_zero_eq_zero_house_function_and_theta_polynomials := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (mv_poly_to_univariate_poly_ring_hom P.is_scalar_tower_map r)
    g.roots.toFinset h_pderiv_zero_2 (by rw [hcard]; exact (univariate_degree_bound_gaussian_theta_transformations _ r).trans_lt hrd)
  exact mv_to_univariate_poly_injective P.is_scalar_tower_map (house_zero_eq_zero_house_function_and_theta_polynomials.trans (map_zero _).symm)

end bounded_height_framework_2.gaussian_theta_transformations
