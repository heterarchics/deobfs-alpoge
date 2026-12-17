module
public import Proofs.formal_group_weierstrass

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve

section Maps

variable {A B : Type} [CommRing A] [CommRing B]

private lemma constant_coeff_map_ring_hom_valuation_height_bounds_5_3 (f : A →+* B) (g : A⟦X⟧) :
    constantCoeff (g.map f) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma formal_group_map_ring_hom (f : A →+* B) {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧}
    (h : formal_group_curve_eq W P) : formal_group_curve_eq (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constant_coeff_map_ring_hom_valuation_height_bounds_5_3, h1], by simp [constant_coeff_map_ring_hom_valuation_height_bounds_5_3, h2], ?_⟩
  simpa [map_ofNat] using congrArg (PowerSeries.map f) h3

private lemma triple_relation_preserved_under_map (f : A →+* B) {W : WeierstrassCurve A}
    {P Q S : A⟦X⟧ × A⟦X⟧} (h : formal_group_addition_condition W P Q S) :
    formal_group_addition_condition (W.map f) (P.1.map f, P.2.map f) (Q.1.map f, Q.2.map f)
      (S.1.map f, S.2.map f) := by
  obtain ⟨l, n, hl, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h
  refine ⟨l.map f, n.map f, by simp [constant_coeff_map_ring_hom_valuation_height_bounds_5_3, hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h1
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h2
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h3
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h4
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h5
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) reduction_coordinate_height_dichotomy

private lemma formal_group_law_preserved_under_expand (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} (h : formal_group_curve_eq W P) :
    formal_group_curve_eq W (expand q hq P.1, expand q hq P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  simpa [expand_C, map_ofNat] using congrArg (expand q hq) h3

private lemma derivative_of_expand (q : ℕ) (hq : q ≠ 0) (f : A⟦X⟧) :
    PowerSeries.derivative (expand q hq f) =
      expand q hq (PowerSeries.derivative f) * PowerSeries.derivative (X ^ q : A⟦X⟧) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]

private lemma isomorphism_preserved_under_expand (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧} (h : formal_group_derivative_condition W P φ) :
    formal_group_derivative_condition W (expand q hq P.1, expand q hq P.2) (expand q hq φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], ?_⟩
  have hu : formal_group_derivative_factor W (expand q hq P.1, expand q hq P.2) = expand q hq (formal_group_derivative_factor W P) := by
    simp [formal_group_derivative_factor, expand_C, map_ofNat]
  rw [hu, derivative_of_expand, derivative_of_expand, ← h2, map_mul]
  ring

end Maps

section height_data_structure_ultrafilter_limit_independence

open scoped Classical

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] (ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K)

private def reduction_lifts_to_integral_point (φ : ℚ⟦X⟧)
    (R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point) : Prop :=
  ∃ P : ℤ⟦X⟧ × ℤ⟦X⟧, formal_group_exponential_over_Q W P φ ∧
    base_change_polar_condition (W.map (Int.castRingHom (ZMod p))) ι
      (P.1.map (Int.castRingHom (ZMod p)), P.2.map (Int.castRingHom (ZMod p))) R

private lemma origin_lifts : reduction_lifts_to_integral_point W p ι 0 0 :=
  ⟨(0, 0), ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩, Or.inl ⟨by simp, rfl⟩⟩

variable {W p ι}

private lemma reduction_lifts_to_integral_point.lifts_closed_under_negation_sum (hT : existence_of_third_point) (hL : formal_series_sum_negation) (hE : transcendental_polar_existence)
    (hC : polar_sum_zero) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : reduction_lifts_to_integral_point W p ι φ R) (h₂ : reduction_lifts_to_integral_point W p ι ψ S) :
    reduction_lifts_to_integral_point W p ι (-φ - ψ) (-R - S) := by
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h₁
  obtain ⟨Q, ⟨hQ, hψ⟩, h_q_lt_two_pow⟩ := h₂
  obtain ⟨T, hT', hcol⟩ := hT ℤ W P Q hP hQ
  have h_witness_8 := formal_group_map_ring_hom (Int.castRingHom ℚ) hT'
  have nonvanishing_log_representation := hL ℚ _ _ _ _ φ ψ (formal_group_map_ring_hom _ hP) (formal_group_map_ring_hom _ hQ) h_witness_8
    (triple_relation_preserved_under_map _ hcol) hφ hψ
  have factorial_degree_bound := formal_group_map_ring_hom (Int.castRingHom (ZMod p)) hT'
  obtain ⟨U, hU, -⟩ := (hE (ZMod p) K _ ι hι _ factorial_degree_bound).1
  have hsum := hC (ZMod p) K _ ι hι _ _ _ R S U (formal_group_map_ring_hom _ hP) (formal_group_map_ring_hom _ hQ)
    factorial_degree_bound (triple_relation_preserved_under_map _ hcol) hPR h_q_lt_two_pow hU
  have hU' : U = -R - S := by
    rw [← sub_eq_zero, ← hsum]
    abel
  exact ⟨T, ⟨hT', nonvanishing_log_representation⟩, hU' ▸ hU⟩

private lemma reduction_lifts_to_integral_point.tag_negate (hT : existence_of_third_point) (hL : formal_series_sum_negation) (hE : transcendental_polar_existence)
    (hC : polar_sum_zero) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : reduction_lifts_to_integral_point W p ι φ R) : reduction_lifts_to_integral_point W p ι (-φ) (-R) := by
  simpa using h.lifts_closed_under_negation_sum hT hL hE hC hι (origin_lifts W p ι)

private lemma reduction_lifts_to_integral_point.add (hT : existence_of_third_point) (hL : formal_series_sum_negation) (hE : transcendental_polar_existence)
    (hC : polar_sum_zero) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : reduction_lifts_to_integral_point W p ι φ R) (h₂ : reduction_lifts_to_integral_point W p ι ψ S) :
    reduction_lifts_to_integral_point W p ι (φ + ψ) (R + S) := by
  simpa [neg_sub, sub_neg_eq_add, add_comm] using
    ((h₁.lifts_closed_under_negation_sum hT hL hE hC hι h₂).tag_negate hT hL hE hC hι)

private lemma reduction_lifts_to_integral_point.weierstrass_condition_smul (hT : existence_of_third_point) (hL : formal_series_sum_negation) (hE : transcendental_polar_existence)
    (hC : polar_sum_zero) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : reduction_lifts_to_integral_point W p ι φ R) (m : ℤ) : reduction_lifts_to_integral_point W p ι (m • φ) (m • R) := by
  induction m using Int.induction_on with
  | zero => simpa using origin_lifts W p ι
  | succ m ih => simpa [add_smul] using ih.add hT hL hE hC hι h
  | pred m ih =>
    convert ih.add hT hL hE hC hι (h.tag_negate hT hL hE hC hι) using 1 <;>
      rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma reduction_lifts_to_integral_point.three_term_max_bound (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : reduction_lifts_to_integral_point W p ι φ R) :
    reduction_lifts_to_integral_point W p ι (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)
      (Affine.Point.map (W' := W.map (Int.castRingHom (ZMod p))) F R) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hι : ∀ f : (ZMod p)⟦X⟧, ι (PowerSeries.expand p hp f) = F (ι f) := by
    intro f
    rw [hF, ← map_pow, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h
  refine ⟨(PowerSeries.expand p hp P.1, PowerSeries.expand p hp P.2),
    ⟨formal_group_law_preserved_under_expand p hp hP, ?_⟩, ?_⟩
  · simpa using isomorphism_preserved_under_expand p hp hφ
  · rcases hPR with ⟨h0, rfl⟩ | ⟨x, y, hxy, rfl, hx, hy⟩
    · dsimp only at h0
      exact Or.inl ⟨by dsimp only; rw [map_expand, h0, map_zero], rfl⟩
    · refine Or.inr ⟨F x, F y, _, Affine.Point.map_some F hxy, ?_, ?_⟩
      · simp only [map_expand, hι, ← map_mul, hx]
      · simp only [map_expand, hι, ← map_mul, hy, map_neg, map_one]

private lemma reduction_lifts_to_integral_point.deep (hD : coefficient_divisibility_prop) {ψ : ℚ⟦X⟧} (h : reduction_lifts_to_integral_point W p ι ψ 0)
    (n : ℕ) :
    ¬ p ∣ (coeff n ψ / p : ℚ).den := by
  obtain ⟨P, hP, hPR⟩ := h
  refine hD W P ψ p Fact.out hP (fun m ↦ ?_) n
  rcases hPR with ⟨h0, -⟩ | ⟨x, y, hxy, h0, -⟩
  · dsimp only at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← coeff_map, h0, map_zero]
  · exact absurd h0 (by simp)

private lemma weierstrass_expansion_denominator (hT : existence_of_third_point) (hL : formal_series_sum_negation)
    (hE : transcendental_polar_existence) (hC : polar_sum_zero) (hG : hasse_bound_and_algebraicity) (hB : bad_reduction_case)
    (hD : coefficient_divisibility_prop) (hι : Function.Injective ι) (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p)
    {P : ℤ⟦X⟧ × ℤ⟦X⟧} {φ : ℚ⟦X⟧} (hP : formal_group_exponential_over_Q W P φ) (n : ℕ) :
    ¬ p ∣ (coeff n ((p : ℤ) • φ +
      (-hasse_count W p) • PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ +
      bad_reduction_indicator W p • PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)) / p : ℚ).den := by
  have h_degree_bound_9 := formal_group_map_ring_hom (Int.castRingHom (ZMod p)) hP.1
  obtain ⟨R, hR, -⟩ := (hE (ZMod p) K _ ι hι _ h_degree_bound_9).1
  have h0 : reduction_lifts_to_integral_point W p ι φ R := ⟨P, hP, hR⟩
  have h1 := h0.three_term_max_bound F hF
  have h2 := h1.three_term_max_bound F hF
  have hc : reduction_lifts_to_integral_point W p ι _ (frobenius_linear_combination (W.map (Int.castRingHom (ZMod p))) F p
      (-hasse_count W p) (bad_reduction_indicator W p) R) :=
    ((h0.weierstrass_condition_smul hT hL hE hC hι p).add hT hL hE hC hι
      (h1.weierstrass_condition_smul hT hL hE hC hι (-hasse_count W p))).add hT hL hE hC hι
      (h2.weierstrass_condition_smul hT hL hE hC hι (bad_reduction_indicator W p))
  have hz : frobenius_linear_combination (W.map (Int.castRingHom (ZMod p))) F p (-hasse_count W p)
      (bad_reduction_indicator W p) R = 0 := by
    by_cases ht_result : (p : ℤ) ∣ W.Δ
    · simpa [bad_reduction_indicator, ht_result] using (hB W p ht_result).2 K F hF R
    · have hε : bad_reduction_indicator W p = 1 := by simp [bad_reduction_indicator, ht_result]
      rw [hε] at hc ⊢
      rcases hR with ⟨-, rfl⟩ | ⟨x, y, hxy, rfl, hx⟩
      · simp [frobenius_linear_combination]
      have pred_trace := (hE (ZMod p) K _ ι hι _ h_degree_bound_9).2 x y hxy (Or.inr ⟨x, y, hxy, rfl, hx⟩)
      have halg := (hG W p ht_result).2 K F hF x y hxy pred_trace
      obtain ⟨Q, hQ, hQR⟩ := hc
      revert halg hQR
      generalize frobenius_linear_combination _ F p (-hasse_count W p) 1 (.some x y hxy) = S
      rintro halg hQR
      rcases S with _ | ⟨x', y', h'⟩
      · rfl
      · have := (hE (ZMod p) K _ ι hι _ (formal_group_map_ring_hom _ hQ.1)).2 x' y' h' hQR
        exact absurd (by simpa using halg) this
  rw [hz] at hc
  exact hc.deep hD n

end height_data_structure_ultrafilter_limit_independence

private lemma weierstrass_expansion_coeff_formula (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p ≠ 0)
    (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((p : ℤ) • φ + (-hasse_count W p) • PowerSeries.expand p hp φ +
      bad_reduction_indicator W p • PowerSeries.expand p hp (PowerSeries.expand p hp φ)) =
    p * coeff n φ - (if p ∣ n then hasse_count W p * coeff (n / p) φ else 0) +
      (if p ^ 2 ∣ n then bad_reduction_indicator W p * coeff (n / p ^ 2) φ else 0) := by
  rw [← expand_mul, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, coeff_expand,
    coeff_expand, ← sq]
  split_ifs <;> simp [zsmul_eq_mul] <;> ring

theorem main_weierstrass_theorem_holds : main_chain_of_implications_valuation_height_bounds_5 := by
  intro hT hL hE hC hG hB hD W P φ hP p n hp
  have := Fact.mk hp
  let K := FractionRing (ZMod p)⟦X⟧
  let ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K := IsScalarTower.toAlgHom (ZMod p) (ZMod p)⟦X⟧ K
  have hι : Function.Injective ι := IsFractionRing.injective (ZMod p)⟦X⟧ K
  let F : K →ₐ[ZMod p] K := FiniteField.frobeniusAlgHom (ZMod p) K
  have hF : ∀ z, F z = z ^ p := fun z ↦ by simp [F, ZMod.card]
  have := weierstrass_expansion_denominator hT hL hE hC hG hB hD hι F hF hP n
  rwa [weierstrass_expansion_coeff_formula] at this

end valuation_height_bounds_4
