module
public import Proofs.prime_ideal_split_conditions

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial valuation_height_bounds_3.heights_valuations_kahler IntermediateField

namespace adjoin_eval_coefficients

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

def quotient_alg_hom_cyclotomic_quotient_ring_construction (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem adjoin_simple_eval_algebra_map_compat (p : k[X]) : algebraMap k⟮t⟯ K (quotient_alg_hom_cyclotomic_quotient_ring_construction t p) = aeval t p := by
  rw [quotient_alg_hom_cyclotomic_quotient_ring_construction, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

theorem polynomial_map_eval_identity (P : k[X][X]) :
    aeval y (P.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) = P.eval₂ (aeval t).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext adjoin_simple_eval_algebra_map_compat

theorem quotient_alg_hom_injective (ht : Transcendental k t) : Function.Injective (quotient_alg_hom_cyclotomic_quotient_ring_construction (k := k) t) := by
  intro p q h
  have := congrArg (algebraMap k⟮t⟯ K) h
  rw [adjoin_simple_eval_algebra_map_compat, adjoin_simple_eval_algebra_map_compat] at this
  exact (transcendental_iff_injective.mp ht) this

theorem aeval_t_nonzero (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h =>
  hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

theorem finite_dimensional_extension_adjoin_eval_coefficients (hM : entropy_axioms_full G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem adjoin_conjugate_ranges_is_top (hM : entropy_axioms_full G t y) : adjoin k⟮t⟯ {y} = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union]
  exact hM.adjoin_eq

theorem minpoly_degree_eq_G_degree (hM : entropy_axioms_full G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := finite_dimensional_extension_adjoin_eval_coefficients hM
  rw [hM.natDegree_eq, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮t⟯ y),
    adjoin_conjugate_ranges_is_top hM, IntermediateField.finrank_top']

theorem eval_X_zero_implies_zero (hM : entropy_axioms_full G t y) {P : k[X][X]} (hP : P.natDegree < G.natDegree)
    (h0 : P.eval₂ (aeval t).toRingHom y = 0) : P = 0 := by
  have := finite_dimensional_extension_adjoin_eval_coefficients hM
  have hinj := quotient_alg_hom_injective hM.transcendental
  have h1 : aeval y (P.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) = 0 := by rw [polynomial_map_eval_identity]; exact h0
  by_contra kernel_nonzero
  have hne' : P.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr kernel_nonzero
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h1) hne'
  rw [minpoly_degree_eq_G_degree hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem denominator_clearing_polynomial_identity (p : k⟮t⟯[X]) :
    ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧ P.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) = C (quotient_alg_hom_cyclotomic_quotient_ring_construction t b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, b₁, hb₁, h₁⟩ := hp
    obtain ⟨P₂, b₂, hb₂, h₂⟩ := hq
    refine ⟨P₁ * C b₂ + P₂ * C b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h₁, h₂, map_mul]
    ring
  | monomial m a =>
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : K)).mp a.2
    have hs : aeval t s ≠ 0 := by
      intro h
      apply ha
      have : (a : K) = 0 := by rw [hrs, h, div_zero]
      exact_mod_cast this
    refine ⟨monomial m r, s, ?_, ?_⟩
    · rintro rfl
      simp at hs
    · rw [Polynomial.map_monomial, C_mul_monomial]
      congr 1
      apply (algebraMap k⟮t⟯ K).injective
      rw [map_mul, adjoin_simple_eval_algebra_map_compat, adjoin_simple_eval_algebra_map_compat, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem exists_low_degree_representing_element (hM : entropy_axioms_full G t y) (x : K) : ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧
    P.natDegree < G.natDegree ∧ P.eval₂ (aeval t).toRingHom y = aeval t b * x := by
  have := finite_dimensional_extension_adjoin_eval_coefficients hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := quotient_alg_hom_injective hM.transcendental
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    show x ∈ adjoin k⟮t⟯ {y}
    rw [adjoin_conjugate_ranges_is_top hM]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hm : (minpoly k⟮t⟯ y).Monic := minpoly.monic hint
  have hm1 : minpoly k⟮t⟯ y ≠ 1 := by
    intro h
    have := minpoly_degree_eq_G_degree hM
    rw [h, natDegree_one] at this
    exact hM.natDegree_pos.ne this
  obtain ⟨P, b, hb, hP⟩ := denominator_clearing_polynomial_identity (p %ₘ minpoly k⟮t⟯ y)
  have hb' : quotient_alg_hom_cyclotomic_quotient_ring_construction t b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨P, b, hb, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hb', ← minpoly_degree_eq_G_degree hM]
    exact natDegree_modByMonic_lt _ hm hm1
  · rw [← polynomial_map_eval_identity, hP, map_mul, aeval_C, aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _),
      adjoin_simple_eval_algebra_map_compat]
    rfl

theorem pointwise_divisibility_lift (hM : entropy_axioms_full G t y) {H : k[X][X]} (hH : H.eval₂ (aeval t).toRingHom y = 0) :
    ∃ (E : k[X]) (Q : k[X][X]), E ≠ 0 ∧ C E * H = G * Q := by
  have := finite_dimensional_extension_adjoin_eval_coefficients hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := quotient_alg_hom_injective hM.transcendental
  set c := (G.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)).leadingCoeff with hc
  have hG : G.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t) = C c * minpoly k⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (minpoly.dvd _ _ (by rw [polynomial_map_eval_identity]; exact hM.root))
      (by rw [natDegree_map_eq_of_injective hinj, minpoly_degree_eq_G_degree hM])
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt hM.natDegree_pos
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y (p := H.map (quotient_alg_hom_cyclotomic_quotient_ring_construction t)) (by rw [polynomial_map_eval_identity]; exact hH)
  obtain ⟨Q, E, hE, hQ⟩ := denominator_clearing_polynomial_identity (C c⁻¹ * q)
  refine ⟨E, Q, hE, ?_⟩
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hQ, hq, hG]
  have : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  linear_combination (-(C (quotient_alg_hom_cyclotomic_quotient_ring_construction t E) * minpoly k⟮t⟯ y * q)) * this

end Model


section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

def scaled_polynomial (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range (r + 1), C (C (μ.coeff i)) * P ^ i * C b ^ (r - i)

theorem weighted_polynomial_sum_map_commutes (f : R →+* S) (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) :
    (scaled_polynomial μ P b r).map (mapRingHom f) = scaled_polynomial (μ.map f) (P.map (mapRingHom f)) (b.map f) r := by
  simp [scaled_polynomial, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

def submatrix_deletion (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) : R :=
  (P.coeff j).coeff i * b.coeff i₀ - (P.coeff 0).coeff i₀ * ((C b).coeff j).coeff i

theorem cross_coefficient_map_commutes (f : R →+* S) (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) :
    submatrix_deletion (P.map (mapRingHom f)) (b.map f) j i i₀ = f (submatrix_deletion P b j i i₀) := by
  simp only [submatrix_deletion, coeff_map, coeff_C, coe_mapRingHom, map_sub, map_mul]
  split_ifs <;> simp [coeff_map]

theorem cross_coefficient_of_constant_times_poly_vanishes (c : R) (b : R[X]) (j i i₀ : ℕ) : submatrix_deletion (C (C c * b)) b j i i₀ = 0 := by
  simp only [submatrix_deletion, coeff_C]
  split_ifs <;> simp
  ring

def build_poly_from_coefficient_matrix {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → R) : R[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1), C (C (c p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem build_poly_from_coefficient_matrix_map_commutes {n : ℕ} (f : R →+* S) (c : Fin (n + 1) × Fin (n + 1) → R) :
    (build_poly_from_coefficient_matrix c).map (mapRingHom f) = build_poly_from_coefficient_matrix (fun p => f (c p)) := by
  simp [build_poly_from_coefficient_matrix, Polynomial.map_sum]

theorem build_poly_from_coefficient_matrix_roundtrip {n : ℕ} {G : R[X][X]} (hG : G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n) :
    build_poly_from_coefficient_matrix (coeff_pair_eval n G) = G := by
  ext j i
  have log_height_bound_2 : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((C (C (coeff_pair_eval n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) : R[X][X]).coeff j).coeff i =
        if (p.2 : ℕ) = j ∧ (p.1 : ℕ) = i then (G.coeff j).coeff i else 0 := by
    intro p
    rw [coeff_mul_X_pow', ← C_mul, coeff_C]
    by_cases h2 : (p.2 : ℕ) = j
    · subst h2
      simp only [le_refl, ite_true, Nat.sub_self, C_mul_X_pow_eq_monomial, coeff_monomial, true_and, coeff_pair_eval]
      split_ifs with h1 <;> simp_all
    · have kernel_nonzero : ¬ ((p.2 : ℕ) = j ∧ (p.1 : ℕ) = i) := fun h => h2 h.1
      simp only [kernel_nonzero, ite_false]
      split_ifs with h3 h4
      · exact absurd (by omega) h2
      · simp
      · rfl
  simp only [build_poly_from_coefficient_matrix, finsetSum_coeff, log_height_bound_2]
  by_cases hj : j ≤ n
  · by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single (⟨⟨i, by omega⟩, ⟨j, by omega⟩⟩ : Fin (n + 1) × Fin (n + 1))]
      · simp
      · rintro ⟨a, b⟩ _ kernel_nonzero
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) kernel_nonzero
      · simp
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt ((hG.2 j).trans_lt (by omega))]
      rintro ⟨a, b⟩ _
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      have := a.isLt
      omega
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt (by omega)), coeff_zero]
    rintro ⟨a, b⟩ _
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    have := b.isLt
    omega

def coeff_range [DecidableEq R] (P : R[X][X]) : Finset R := P.support.biUnion fun j => (P.coeff j).coeffs

theorem nonzero_coefficient_in_finset [DecidableEq R] {P : R[X][X]} {j i : ℕ} (h : (P.coeff j).coeff i ≠ 0) :
    (P.coeff j).coeff i ∈ coeff_range P := by
  refine Finset.mem_biUnion.mpr ⟨j, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

theorem coefficients_in_finset_are_nonzero [DecidableEq R] {P : R[X][X]} {z : R} (hz : z ∈ coeff_range P) : z ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hj
  exact mem_support_iff.mp hi

theorem gen_sub_iterate (f : R →+* S) (p : S[X]) (h : ∀ i, p.coeff i ∈ Set.range f) : ∃ q : R[X], q.map f = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr h)

theorem exists_lift_poly_from_support (f : R →+* S) (P : S[X][X]) (h : ∀ j i, (P.coeff j).coeff i ∈ Set.range f) :
    ∃ Q : R[X][X], Q.map (mapRingHom f) = P :=
  gen_sub_iterate (mapRingHom f) P fun j => by
    obtain ⟨q, hq⟩ := gen_sub_iterate f (P.coeff j) (h j)
    exact ⟨q, hq⟩

theorem unit_coeff_implies_map_ne_zero [Nontrivial S] (f : R →+* S) {p : R[X]} {m : ℕ} (h : IsUnit (p.coeff m)) :
    p.map f ≠ 0 := fun h0 => (h.map f).ne_zero (by rw [← coeff_map, h0, coeff_zero])

end Algebra

section h_section_3
variable {A k : Type} [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]

def degree_bound_gaussian_theta_transformations_2 (S : Finset k) : A :=
  ∏ z ∈ S, ((IsLocalization.sec (nonZeroDivisors A) z).1 * (IsLocalization.sec (nonZeroDivisors A) z).2)

theorem localization_away_denominator_product_ne_zero {S : Finset k} (hS : ∀ z ∈ S, z ≠ 0) : degree_bound_gaussian_theta_transformations_2 (A := A) S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_ (nonZeroDivisors.coe_ne_zero _)
  intro h0
  have := IsLocalization.sec_spec (nonZeroDivisors A) z
  rw [h0, map_zero] at this
  have hs : algebraMap A k (IsLocalization.sec (nonZeroDivisors A) z).2 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsLocalization.sec (nonZeroDivisors A) z).2.prop
  exact mul_ne_zero (hS z hz) hs this

variable (S : Finset k) (hS : ∀ z ∈ S, z ≠ 0) (R : Type) [CommRing R] [Algebra A R]
  [IsLocalization.Away (degree_bound_gaussian_theta_transformations_2 (A := A) S) R] (h : IsUnit (algebraMap A k (degree_bound_gaussian_theta_transformations_2 S)))
include hS

theorem localization_away_lift_injective : Function.Injective (IsLocalization.Away.lift (degree_bound_gaussian_theta_transformations_2 S) h : R →+* k) := by
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (localization_away_denominator_product_ne_zero hS))).eq_iff,
    (IsFractionRing.injective A k).eq_iff]

omit hS in
theorem localization_away_lift_surjective_on_S {z : k} (hz : z ∈ S) :
    ∃ u : R, IsUnit u ∧ IsLocalization.Away.lift (degree_bound_gaussian_theta_transformations_2 S) h u = z := by
  set a := (IsLocalization.sec (nonZeroDivisors A) z).1
  set s := (IsLocalization.sec (nonZeroDivisors A) z).2
  have hdvd : a * (s : A) ∣ degree_bound_gaussian_theta_transformations_2 S := Finset.dvd_prod_of_mem _ hz
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := R) (degree_bound_gaussian_theta_transformations_2 (A := A) S)
  have ha : IsUnit (algebraMap A R a) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_right a _).trans hdvd)) hunit
  have hs : IsUnit (algebraMap A R s) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_left _ a).trans hdvd)) hunit
  refine ⟨algebraMap A R a * ↑hs.unit⁻¹, ha.mul (Units.isUnit _), ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← IsLocalization.sec_spec (nonZeroDivisors A) z, mul_inv_cancel_right₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop

theorem localization_away_lift_preimage_in_S_is_unit {u : R} (hu : IsLocalization.Away.lift (degree_bound_gaussian_theta_transformations_2 S) h u ∈ S) : IsUnit u := by
  obtain ⟨v, boolean_component_weight, hvu⟩ := localization_away_lift_surjective_on_S S R h hu
  rwa [← localization_away_lift_injective S hS R h hvu]

end h_section_3

theorem homogenize_eval_scales {k K : Type} [Field k] [Field K] [Algebra k K] (μ : k[X]) (P : k[X][X]) (b : k[X]) {r : ℕ}
    (hr : μ.natDegree ≤ r) {t y x : K} (hx : P.eval₂ (aeval t).toRingHom y = aeval t b * x) :
    (scaled_polynomial μ P b r).eval₂ (aeval t).toRingHom y = aeval t b ^ r * aeval x μ := by
  rw [aeval_eq_sum_range' (n := r + 1) (by omega) x, Finset.mul_sum]
  simp only [scaled_polynomial, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, r = i + m := ⟨r - i, by simp at hi; omega⟩
  rw [Nat.add_sub_cancel_left, Algebra.smul_def]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  ring

theorem nonconstant_coefficient_existence {k : Type} [Field k] {P : k[X][X]} {b : k[X]} (hb : b ≠ 0)
    (h : ∀ c, P ≠ C (C c * b)) : ∃ j i, submatrix_deletion P b j i b.natDegree ≠ 0 := by
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  have hi₀ : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  apply h ((P.coeff 0).coeff b.natDegree / b.coeff b.natDegree)
  ext j i
  have key := cubic_diophantine_bound_for_helper_fn j i
  rw [submatrix_deletion, sub_eq_zero] at key
  have hC : ∀ c : k, (C (C c * b)).coeff j = C c * (C b).coeff j := by
    intro c
    simp only [coeff_C]
    split_ifs <;> simp
  rw [hC, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact key

end adjoin_eval_coefficients

open adjoin_eval_coefficients in
theorem main_theorem_47 : adjoin_eval_coefficients := by
  classical
  intro n ℘ _ K _ _ t y hM hnc
  obtain ⟨x, gen_is_alg, not_in_vanishing⟩ : ∃ x : K, IsAlgebraic (algebraic_closure_mv_frac ℘) x ∧ ∀ c, algebraMap _ K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, finite_dimensional_extension_adjoin_eval_coefficients hM⟩, hcon⟩
  obtain ⟨μ, hμ0, h_aeval_nonzero_2⟩ := gen_is_alg
  obtain ⟨P, b, corollary_Q, hPdeg, hPx⟩ := exists_low_degree_representing_element hM x
  obtain ⟨E, Q, h_e_eq_zero, h_adjoin_le_q⟩ := pointwise_divisibility_lift hM (H := scaled_polynomial μ P b μ.natDegree)
    (by rw [homogenize_eval_scales μ P b le_rfl hPx, h_aeval_nonzero_2, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply not_in_vanishing c
    have hb' := aeval_t_nonzero hM.transcendental corollary_Q
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := nonconstant_coefficient_existence corollary_Q hPb
  set G₀ := generic_polynomial ℘ with hG₀
  set d := G₀.natDegree
  have hlc : (G₀.coeff d).coeff (G₀.coeff d).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hM.natDegree_pos))
  set S : Finset (algebraic_closure_mv_frac ℘) := coeff_range P ∪ coeff_range (C b) ∪ coeff_range (C μ) ∪ coeff_range (C E) ∪
    coeff_range Q ∪ {submatrix_deletion P b j i b.natDegree, (G₀.coeff d).coeff (G₀.coeff d).natDegree} with h_s_def_2
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    simp only [h_s_def_2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((((h | h) | h) | h) | h) | h | h)
    all_goals first
      | exact coefficients_in_finset_are_nonzero h
      | (subst h; assumption)
  have rational_in_zmultiples_implies_zero := localization_away_denominator_product_ne_zero (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) hS
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S)
  refine ⟨f, fun hw_z_multiples => rational_in_zmultiples_implies_zero ?_, ?_⟩
  · rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hw_z_multiples
  have h_is_unit_6 : IsUnit (algebraMap (mv_poly_ring_valuation_transcendence_main n ⧸ ℘) (algebraic_closure_mv_frac ℘) (degree_bound_gaussian_theta_transformations_2 S)) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr rational_in_zmultiples_implies_zero).isUnit
  have h_injective_8 := localization_away_lift_injective S hS (Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S)) h_is_unit_6
  have hrange := fun {z : algebraic_closure_mv_frac ℘} (hz : z ∈ S) =>
    localization_away_lift_surjective_on_S S (Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S)) h_is_unit_6 hz
  have hU := fun {u : Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S)} (hu : _ ∈ S) =>
    localization_away_lift_preimage_in_S_is_unit S hS (Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S)) h_is_unit_6 (u := u) hu
  have h_algebra_map_id := IsLocalization.Away.lift_eq (S := Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S))
    (degree_bound_gaussian_theta_transformations_2 S) h_is_unit_6
  set ι := IsLocalization.Away.lift (S := Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S))
    (degree_bound_gaussian_theta_transformations_2 S) h_is_unit_6
  have norm_inv_two_real_le_one : ∀ T : (algebraic_closure_mv_frac ℘)[X][X], coeff_range T ⊆ S → ∀ j i, (T.coeff j).coeff i ∈ Set.range ι := by
    intro T hT j i
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · obtain ⟨u, -, hu⟩ := hrange (hT (nonzero_coefficient_in_finset h0))
      exact ⟨u, hu⟩
  have hr1 : ∀ p : (algebraic_closure_mv_frac ℘)[X], coeff_range (C p) ⊆ S → ∀ i, p.coeff i ∈ Set.range ι := by
    intro p hp i
    simpa using norm_inv_two_real_le_one (C p) hp 0 i
  have h_support_subset_7 : coeff_range P ⊆ S := fun z hz => by simp [h_s_def_2, hz]
  have h_coeff_support : coeff_range (C b) ⊆ S := fun z hz => by simp [h_s_def_2, hz]
  have coeff_support_subset : coeff_range (C μ) ⊆ S := fun z hz => by simp [h_s_def_2, hz]
  have h_coeff_support_2 : coeff_range (C E) ⊆ S := fun z hz => by simp [h_s_def_2, hz]
  have h_support_subset_5 : coeff_range Q ⊆ S := fun z hz => by simp [h_s_def_2, hz]
  obtain ⟨P', hP'⟩ := exists_lift_poly_from_support ι P (norm_inv_two_real_le_one P h_support_subset_7)
  obtain ⟨Q', hQ'⟩ := exists_lift_poly_from_support ι Q (norm_inv_two_real_le_one Q h_support_subset_5)
  obtain ⟨b', hb'⟩ := gen_sub_iterate ι b (hr1 b h_coeff_support)
  obtain ⟨μ', hμ'⟩ := gen_sub_iterate ι μ (hr1 μ coeff_support_subset)
  obtain ⟨E', h_k_exists_2⟩ := gen_sub_iterate ι E (hr1 E h_coeff_support_2)
  obtain ⟨G', away_poly_exists⟩ : ∃ G' : (Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S))[X][X],
      G' = build_poly_from_coefficient_matrix (fun p => algebraMap (mv_poly_ring_valuation_transcendence_main n ⧸ ℘) _ (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) := ⟨_, rfl⟩
  have hG' : G'.map (mapRingHom ι) = G₀ := by
    rw [away_poly_exists, build_poly_from_coefficient_matrix_map_commutes, hG₀, generic_polynomial, build_poly_from_coefficient_matrix]
    simp only [h_algebra_map_id]
  have mv_poly_map_injective : Function.Injective (Polynomial.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ h_injective_8)
  have fiber_product_construction : C E' * scaled_polynomial μ' P' b' μ.natDegree = G' * Q' := by
    apply mv_poly_map_injective
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, weighted_polynomial_sum_map_commutes, coe_mapRingHom, h_k_exists_2, hμ', hP', hb', hG', hQ',
      h_adjoin_le_q]
  have hUp : ∀ (p' : (Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S))[X]) (p : (algebraic_closure_mv_frac ℘)[X]),
      p'.map ι = p → p ≠ 0 → coeff_range (C p) ⊆ S → IsUnit (p'.coeff p.natDegree) := by
    rintro p' p rfl hp hsub
    apply hU
    rw [← coeff_map]
    have hmem := nonzero_coefficient_in_finset (P := C (p'.map ι)) (j := 0) (i := (p'.map ι).natDegree)
      (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
    rw [coeff_C_zero] at hmem
    exact hsub hmem
  have e_mul_u_eq_zero := hUp E' E h_k_exists_2 h_e_eq_zero h_coeff_support_2
  have h_exists_4 := hUp b' b hb' corollary_Q h_coeff_support
  have hμU := hUp μ' μ hμ' hμ0 coeff_support_subset
  have h_intro_61 : IsUnit (submatrix_deletion P' b' j i b.natDegree) := by
    apply hU
    rw [← cross_coefficient_map_commutes, hP', hb']
    simp [h_s_def_2]
  have coeff_is_unit : IsUnit ((G'.coeff d).coeff (G₀.coeff d).natDegree) := by
    apply hU
    rw [show ι ((G'.coeff d).coeff (G₀.coeff d).natDegree) =
      ((G'.map (mapRingHom ι)).coeff d).coeff (G₀.coeff d).natDegree by simp [coeff_map], hG']
    simp [h_s_def_2]
  intro F _ _ K' _ _ G t' y' h_separation_3 hM' total_coeff_degree second_component
  let φ : mv_poly_ring_valuation_transcendence_main n ⧸ ℘ →+* F :=
    Ideal.Quotient.lift ℘ (MvPolynomial.aeval (coeff_pair_eval n G)).toRingHom (fun p hp => second_component.1 p hp)
  have hφ : ∀ p, φ (Ideal.Quotient.mk ℘ p) = MvPolynomial.aeval (coeff_pair_eval n G) p := fun p => rfl
  have h_phi_exists : IsUnit (φ (degree_bound_gaussian_theta_transformations_2 S)) := by
    rw [← hf, hφ]
    exact second_component.2.isUnit
  have h_psi_eq_phi := IsLocalization.Away.lift_eq (S := Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S))
    (degree_bound_gaussian_theta_transformations_2 S) h_phi_exists
  set ψ := IsLocalization.Away.lift (S := Localization.Away (degree_bound_gaussian_theta_transformations_2 (A := mv_poly_ring_valuation_transcendence_main n ⧸ ℘) S))
    (degree_bound_gaussian_theta_transformations_2 S) h_phi_exists
  have h_comp_kronecker : G'.map (mapRingHom ψ) = G := by
    rw [away_poly_exists, build_poly_from_coefficient_matrix_map_commutes]
    conv_rhs => rw [← build_poly_from_coefficient_matrix_roundtrip (G := G) total_coeff_degree]
    congr 1
    funext p
    rw [h_psi_eq_phi, hφ, MvPolynomial.aeval_X]
  have h_log_height_bound_17 : G.coeff d ≠ 0 := by
    intro h0
    apply (coeff_is_unit.map ψ).ne_zero
    rw [← coeff_map, ← coe_mapRingHom, ← coeff_map, h_comp_kronecker, h0, coeff_zero]
  have h_level_set : C (E'.map ψ) * scaled_polynomial (μ'.map ψ) (P'.map (mapRingHom ψ)) (b'.map ψ) μ.natDegree =
      G * Q'.map (mapRingHom ψ) := by
    have := congrArg (Polynomial.map (mapRingHom ψ)) fiber_product_construction
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, weighted_polynomial_sum_map_commutes, h_comp_kronecker, coe_mapRingHom] at this
  have h_lift_compat := unit_coeff_implies_map_ne_zero ψ e_mul_u_eq_zero
  have h_second_component_2 := unit_coeff_implies_map_ne_zero ψ h_exists_4
  have h_intro_21 := unit_coeff_implies_map_ne_zero ψ hμU
  have homogeneous_form_eval_diophantine_approximation_main_2 := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') h_level_set
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at homogeneous_form_eval_diophantine_approximation_main_2
  have hbt := aeval_t_nonzero hM'.transcendental h_second_component_2
  set x' := (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map ψ)
  have hx' : (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map ψ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have h_measure : (μ'.map ψ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective h_injective_8])
  rw [homogenize_eval_scales _ _ _ h_measure hx'] at homogeneous_form_eval_diophantine_approximation_main_2
  have bounded_integral_power_and_root : aeval x' (μ'.map ψ) = 0 := by
    rcases mul_eq_zero.mp homogeneous_form_eval_diophantine_approximation_main_2 with h | h
    · exact absurd h (aeval_t_nonzero hM'.transcendental h_lift_compat)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := h_separation_3.2 x' ⟨μ'.map ψ, h_intro_21, bounded_integral_power_and_root⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : P'.map (mapRingHom ψ) - C (C c * b'.map ψ) = 0 := by
    apply eval_X_zero_implies_zero hM'
    · calc (P'.map (mapRingHom ψ) - C (C c * b'.map ψ)).natDegree
          ≤ max (P'.map (mapRingHom ψ)).natDegree (C (C c * b'.map ψ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom ψ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective (Polynomial.map_injective _ h_injective_8)]
        _ < d := hPdeg
        _ ≤ G.natDegree := le_natDegree_of_ne_zero h_log_height_bound_17
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  apply (h_intro_61.map ψ).ne_zero
  rw [← cross_coefficient_map_commutes, sub_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials, cross_coefficient_of_constant_times_poly_vanishes]

end bounded_height_framework.valuation_transcendence_main
