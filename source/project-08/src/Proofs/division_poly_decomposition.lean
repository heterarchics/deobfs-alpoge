module
public import Proofs.rational_function_derivative

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

private lemma division_polynomial_decomposition {L : Type} [Field L] [CharZero L] (h_single_root_pf : single_root_partial_fraction)
    (A B : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L) :
    division_poly_partial_fractions A B p xs = RatFunc.C (p : L) * RatFunc.X -
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, xs k) +
      division_polynomial_weierstrass A B (∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))) := by
  unfold division_poly_partial_fractions
  rw [Finset.sum_congr rfl (fun k _ => h_single_root_pf L A B (xs k)), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, finset_sum_valuation_height_bounds_5_3, map_sum, map_natCast]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hp]
  push_cast
  ring

private lemma discriminant_scaling_identity {L : Type} [Field L] [CharZero L]
    (h_coeff_vanish : division_poly_linear_coefficients_vanish) (h_bezout_height : polynomial_bezout_identity_valuation_height_bounds_5_3) (h_single_root_pf : single_root_partial_fraction)
    (h_field_cond : division_poly_aeval_derivative) (A B α β α' β' : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L)
    (h_deriv_deriv_eq : division_poly_cubic_identity A B p xs)
    (h_homog : ∃ h : RatFunc L, (RatFunc.C α' * division_poly_partial_fractions A B p xs + RatFunc.C β') /
        (2 * (division_poly_partial_fractions A B p xs ^ 3 + RatFunc.C (division_poly_coeff_a A p xs) * division_poly_partial_fractions A B p xs +
          RatFunc.C (division_poly_coeff_b A B p xs))) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * elliptic_curve_polynomial_valuation_height_bounds_5 A B) + division_polynomial_weierstrass A B h)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (delta_ne_zero_5 : 4 * division_poly_coeff_a A p xs ^ 3 + 27 * division_poly_coeff_b A B p xs ^ 2 ≠ 0)
    (kernel_nonzero : 2 * A * β - 3 * B * α ≠ 0) :
    (p : L) * (2 * division_poly_coeff_a A p xs * β' - 3 * division_poly_coeff_b A B p xs * α') * (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * β - 3 * B * α) * (4 * division_poly_coeff_a A p xs ^ 3 + 27 * division_poly_coeff_b A B p xs ^ 2) := by
  obtain ⟨h, hh⟩ := h_homog
  have h_copy := h_deriv_deriv_eq
  unfold division_poly_cubic_identity at h_copy
  set I := division_poly_partial_fractions A B p xs with eq_i_def
  set A' := division_poly_coeff_a A p xs with hA'
  set B' := division_poly_coeff_b A B p xs with hB'
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with h_zero
  have rational_in_zmultiples_implies_zero := nonzero_valuation_height_bounds_5_4 A B
  obtain ⟨a, b, U, hU, hb⟩ := h_bezout_height L A B α β hΔ
  obtain ⟨a', b', U', hU', hb'⟩ := h_bezout_height L A' B' α' β' delta_ne_zero_5
  have hf : (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * elliptic_curve_polynomial_valuation_height_bounds_5 A B) =
      RatFunc.C a + RatFunc.C b * RatFunc.X +
        division_polynomial_weierstrass A B (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * rat_func_derivative RatFunc.X) := by
    have hI := h_field_cond L A B A B RatFunc.X U (by rw [rat_func_derivative_of_X]; simp [elliptic_curve_polynomial_valuation_height_bounds_5])
      (by rw [rat_func_derivative_of_X]; exact one_ne_zero)
    rw [hI]
    have e := congrArg (Polynomial.aeval (RatFunc.X : RatFunc L)) hU
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      map_ofNat, RatFunc.algebraMap_eq_C] at e
    have hf1 : RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B ≠ (0 : RatFunc L) := rational_in_zmultiples_implies_zero
    have hc : Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) /
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) *
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) =
        Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf1)
    unfold elliptic_curve_polynomial_valuation_height_bounds_5
    rw [div_eq_iff (mul_ne_zero two_ne_zero hf1)]
    linear_combination e + hc
  rcases eq_or_ne G 0 with hG | hG
  ·
    exfalso
    rw [hG, mul_zero, div_zero, hf] at hh
    have key : RatFunc.C a + RatFunc.C b * RatFunc.X = division_polynomial_weierstrass A B
        (-(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * rat_func_derivative RatFunc.X) -
          h) := by
      rw [sub_valuation_height_bounds_5_3, show -(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * rat_func_derivative RatFunc.X) =
          RatFunc.C (-1) * (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * rat_func_derivative RatFunc.X) by
            simp, scalar_mul_valuation_height_bounds_5_6]
      simp only [map_neg, map_one]
      linear_combination -hh
    obtain ⟨_, corollary_Q⟩ := h_coeff_vanish L A B a b _ hΔ key
    apply kernel_nonzero
    rw [corollary_Q] at hb
    linear_combination -hb / 3
  · have left_kernel_of_one_minus_eps : rat_func_derivative I ≠ 0 := by
      intro h0
      apply hG
      rw [← h_copy, h0]
      ring
    have hg : (RatFunc.C α' * I + RatFunc.C β') / (2 * G) = RatFunc.C a' + RatFunc.C b' * I +
        division_polynomial_weierstrass A B (Polynomial.aeval I U' / G * rat_func_derivative I) := by
      rw [h_field_cond L A B A' B' I U' h_copy left_kernel_of_one_minus_eps]
      have e := congrArg (Polynomial.aeval I) hU'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        map_ofNat, RatFunc.algebraMap_eq_C] at e
      rw [← h_zero] at e
      have hc : Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') / (2 * G) * (2 * G) =
          Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hG)
      rw [div_eq_iff (mul_ne_zero two_ne_zero hG)]
      linear_combination e + hc
    rw [hg, hf] at hh
    have hI := division_polynomial_decomposition h_single_root_pf A B p hp xs
    rw [← eq_i_def] at hI
    set S := ∑ k ∈ Finset.Ico 1 p, xs k
    set H := ∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))
    set tree_eval_degree_bound := Polynomial.aeval RatFunc.X U /
      (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * rat_func_derivative RatFunc.X
    set matrix_determinant_diophantine_approximation := Polynomial.aeval I U' / G * rat_func_derivative I
    have key : RatFunc.C (a' - b' * S - a) + RatFunc.C (b' * p - b) * RatFunc.X =
        division_polynomial_weierstrass A B (tree_eval_degree_bound + h - RatFunc.C b' * H - matrix_determinant_diophantine_approximation) := by
      rw [sub_valuation_height_bounds_5_3, sub_valuation_height_bounds_5_3, derivative_additive_valuation_height_bounds_5, scalar_mul_valuation_height_bounds_5_6]
      simp only [map_sub, map_mul]
      linear_combination hh - RatFunc.C b' * hI
    obtain ⟨_, h_place_height_2⟩ := h_coeff_vanish L A B _ _ _ hΔ key
    linear_combination (-((p : L) * (4 * A ^ 3 + 27 * B ^ 2)) / 3) * hb' +
      ((4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hb +
      (2 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) / 3) * h_place_height_2

private lemma comm_ring_hom_commutes_with_valuation_height_bounds_5_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : R) (p : ℕ)
    (x : ℕ → R) : φ (division_poly_coeff_a A p x) = division_poly_coeff_a (φ A) p (fun k => φ (x k)) := by
  simp [division_poly_coeff_a, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma comm_ring_hom_commutes_with_valuation_height_bounds_5_3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) (p : ℕ)
    (x : ℕ → R) : φ (division_poly_coeff_b A B p x) = division_poly_coeff_b (φ A) (φ B) p (fun k => φ (x k)) := by
  simp [division_poly_coeff_b, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma depends_only_on_finite_data_valuation_height_bounds_5_2 {R : Type} [CommRing R] (A : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : division_poly_coeff_a A p x = division_poly_coeff_a A p y := by
  unfold division_poly_coeff_a
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma depends_only_on_finite_data_valuation_height_bounds_5_3 {R : Type} [CommRing R] (A B : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : division_poly_coeff_b A B p x = division_poly_coeff_b A B p y := by
  unfold division_poly_coeff_b
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma depends_only_on_finite_data_valuation_height_bounds_5_4 {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : division_poly_partial_fractions A B p x = division_poly_partial_fractions A B p y := by
  unfold division_poly_partial_fractions
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma respects_finite_agreement {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    division_poly_cubic_identity A B p x ↔ division_poly_cubic_identity A B p y := by
  unfold division_poly_cubic_identity
  rw [depends_only_on_finite_data_valuation_height_bounds_5_4 A B p h, depends_only_on_finite_data_valuation_height_bounds_5_2 A p h, depends_only_on_finite_data_valuation_height_bounds_5_3 A B p h]

private lemma short_weierstrass_c4 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h1, h2, h3]
  ring

private lemma c6_formula_short_weierstrass_valuation_height_bounds_5_3 {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [c₆, b₂, b₄, b₆, h1, h2, h3]
  ring

private lemma short_weierstrass_discriminant {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  ring

private lemma a4_of_scalar_multiple_short_weierstrass {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (weierstrass_curve_modified W p T).a₄ = division_poly_coeff_a W.a₄ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄ =
      2 * (3 * (k • T).xRep 0 ^ 2 + W.a₄) := fun k => by
    simp only [b₂, b₄, h1, h2, h3]
    ring
  simp only [weierstrass_curve_modified, weierstrass_sum_a4_correction, division_poly_coeff_a, e, ← Finset.mul_sum]
  ring

private lemma a6_of_scalar_multiple_short_weierstrass {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (weierstrass_curve_modified W p T).a₆ = division_poly_coeff_b W.a₄ W.a₆ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆ =
      2 * (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := fun k => by
    simp only [b₂, b₄, b₆, h1, h2, h3]
    ring
  have hb : W.b₂ = 0 := by simp only [b₂, h1, h2]; ring
  have hs : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆) =
      2 * ∑ k ∈ Finset.Ico 1 p,
        (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => e k)
  simp only [weierstrass_curve_modified, weierstrass_sum_a6_correction, division_poly_coeff_b]
  rw [hs, hb]
  ring

private lemma constant_coeff_derivative_eq_coeff_one {K : Type} [CommRing K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = PowerSeries.coeff 1 f := by
  have h := PowerSeries.coeff_derivative f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp

private lemma weierstrass_curve_derivative_identity {K : Type} [Field K] [CharZero K]
    (h_discriminant_torsion : discriminant_torsion_formula) (h_disj_property : division_poly_cubic_on_curve) (h_division_height_bound : division_poly_derivative_hahn_valuation_height_bounds_5_3)
    (h_coeff_vanish : division_poly_linear_coefficients_vanish) (h_bezout_height : polynomial_bezout_identity_valuation_height_bounds_5_3) (h_single_root_pf : single_root_partial_fraction)
    (h_field_cond : division_poly_aeval_derivative) (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (p : ℕ)
    (T : W.toAffine.Point) (x : ℕ → K⟦X⟧) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hA : W.a₄ = HahnSeries.ofPowerSeries ℤ K A) (hB : W.a₆ = HahnSeries.ofPowerSeries ℤ K B)
    (hp : p.Prime) (p_ge_five : 5 ≤ p) (hT : addOrderOf T = p)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k))
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (kernel_nonzero : 2 * A * PowerSeries.derivative (R := K) B -
      3 * B * PowerSeries.derivative (R := K) A ≠ 0) :
    (p : K⟦X⟧) * (2 * division_poly_coeff_a A p x * PowerSeries.derivative (R := K) (division_poly_coeff_b A B p x) -
        3 * division_poly_coeff_b A B p x * PowerSeries.derivative (R := K) (division_poly_coeff_a A p x)) *
        (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * PowerSeries.derivative (R := K) B - 3 * B * PowerSeries.derivative (R := K) A) *
        (4 * division_poly_coeff_a A p x ^ 3 + 27 * division_poly_coeff_b A B p x ^ 2) := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  have pow_k_eq_16 : (-16 : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_neg, map_ofNat, map_zero] at h'
    norm_num at h'
  have h_measure_bound : ∀ f : K⟦X⟧, f ≠ 0 → HahnSeries.ofPowerSeries ℤ K f ≠ 0 := fun f hf h0 =>
    hf (hinj (by rw [h0, map_zero]))
  have delta_eq_pow : W.Δ ≠ 0 := by
    rw [short_weierstrass_discriminant W h1 h2 h3, hA, hB]
    have := h_measure_bound _ (mul_ne_zero pow_k_eq_16 hΔ)
    simpa [map_mul, map_add, map_pow, map_neg, map_ofNat] using this
  have hN := h_disj_property _ W p T h1 h2 h3 delta_eq_pow hp p_ge_five hT
  rw [hA, hB, respects_finite_agreement _ _ p hx] at hN
  have h_homog := h_division_height_bound K A B p x hN
  rw [comm_ring_hom_commutes_with_valuation_height_bounds_5_2, comm_ring_hom_commutes_with_valuation_height_bounds_5_3] at h_homog
  have h_aeval_equality : 4 * HahnSeries.ofPowerSeries ℤ K A ^ 3 +
      27 * HahnSeries.ofPowerSeries ℤ K B ^ 2 ≠ 0 := by
    have := h_measure_bound _ hΔ
    simpa [map_mul, map_add, map_pow, map_ofNat] using this
  have delta_ne_zero_5 : 4 * division_poly_coeff_a (HahnSeries.ofPowerSeries ℤ K A) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
      27 * division_poly_coeff_b (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 2 ≠ 0 := by
    have hq := h_discriminant_torsion _ W p T delta_eq_pow hp p_ge_five hT
    have h_chain_mono : (weierstrass_curve_modified W p T).Δ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact pow_ne_zero p delta_eq_pow hq.symm
    have integral_valued_implies_bounded_denominator : (weierstrass_curve_modified W p T).a₁ = 0 := h1
    have norm_inv_two_rat_le_one : (weierstrass_curve_modified W p T).a₂ = 0 := h2
    have hq3 : (weierstrass_curve_modified W p T).a₃ = 0 := h3
    rw [short_weierstrass_discriminant _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3, a4_of_scalar_multiple_short_weierstrass W p T h1 h2 h3,
      a6_of_scalar_multiple_short_weierstrass W p T h1 h2 h3, hA, hB, depends_only_on_finite_data_valuation_height_bounds_5_2 _ p hx,
      depends_only_on_finite_data_valuation_height_bounds_5_3 _ _ p hx] at h_chain_mono
    intro h0
    apply h_chain_mono
    rw [h0, mul_zero]
  have hahn_series_bound : 2 * HahnSeries.ofPowerSeries ℤ K A *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B) -
      3 * HahnSeries.ofPowerSeries ℤ K B *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A) ≠ 0 := by
    have := h_measure_bound _ kernel_nonzero
    simpa [map_mul, map_sub, map_ofNat] using this
  have key := discriminant_scaling_identity h_coeff_vanish h_bezout_height h_single_root_pf h_field_cond (HahnSeries.ofPowerSeries ℤ K A)
    (HahnSeries.ofPowerSeries ℤ K B) _ _ _ _ p (by omega)
    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) hN h_homog h_aeval_equality delta_ne_zero_5 hahn_series_bound
  rw [← comm_ring_hom_commutes_with_valuation_height_bounds_5_2, ← comm_ring_hom_commutes_with_valuation_height_bounds_5_3] at key
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat]
  linear_combination key

theorem main_theorem_chain_implies_main_result : main_theorem_chain_valuation_height_bounds_5 := by
  intro h_intro_58 h_param_10 h_discriminant_torsion h_disj_property h_division_height_bound h_coeff_vanish h_bezout_height h_single_root_pf h_field_cond K _ _ p j₀ a b l θ T x₁ x_power_series hp p_ge_five h_intro_b hT hx₁ h_bound_22
    h_rotation_invariant cubic_diophantine_bound_for_helper_fn
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  choose! x hx using cubic_diophantine_bound_for_helper_fn
  have hx' : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hx k (by omega) hk.2
  obtain ⟨T₀, hT₀, h_main_bound⟩ := h_intro_58 K j₀ p T x₁ hp p_ge_five hT hx₁
  have hc : ∀ k ∈ Finset.Ico 1 p, PowerSeries.constantCoeff (x k) = (k • T₀).xRep 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨y, hy, hy0⟩ := h_main_bound k (by omega) hk'.2
    rw [hinj ((hx' k hk).symm.trans hy), hy0]
  have hp1 : 1 < p := hp.one_lt
  have h_mod_eq : 0 < l % p := by
    rcases Nat.eq_zero_or_pos (l % p) with h0 | h0
    · exfalso
      have hdl : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (p : ℤ) ∣ 1 := by
        rcases h_intro_b.1 with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
        · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    · exact h0
  have hlt : l % p < p := Nat.mod_lt l hp.pos
  have hxl : x_power_series = x (l % p) := by
    apply hinj
    rw [← h_bound_22, ← hx' (l % p) (Finset.mem_Ico.mpr ⟨h_mod_eq, hlt⟩)]
    rw [← hT, mod_addOrderOf_nsmul]
  have hx1 : x₁ = x 1 := by
    apply hinj
    rw [← hx₁, ← hx' 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩), one_nsmul]
  have hl : (l • T₀).xRep 0 = j0_scaled_x j₀ θ (T₀.xRep 0) := by
    have e1 := hc (l % p) (Finset.mem_Ico.mpr ⟨h_mod_eq, hlt⟩)
    have e2 := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩)
    rw [← hxl] at e1
    rw [← hx1, one_nsmul] at e2
    rw [← hT₀, mod_addOrderOf_nsmul] at e1
    rw [← e1, ← e2]
    exact h_rotation_invariant
  obtain ⟨θ', p_j_eq_two_false⟩ := h_param_10 K p j₀ a b l θ T₀ hp p_ge_five h_intro_b hT₀ hl
  rcases h_intro_b.1 with ⟨hj, hθ, hab, _⟩ | ⟨hj, hθ, hab, _⟩
  · subst hj
    have h_theta_sq_eq_neg_one : θ' ^ 2 + 1 = 0 ∧ (weierstrass_curve_modified (weierstrass_curve_j0_t 1728 (0 : K)) p T₀).c₄ =
        ((a : K) + b * θ') ^ 4 * 1296 ∧ (weierstrass_curve_modified (weierstrass_curve_j0_t 1728 (0 : K)) p T₀).c₆ = 0 := by
      rcases p_j_eq_two_false with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    obtain ⟨h_theta_3, h_c_sq_bound, h_c6_eq⟩ := h_theta_sq_eq_neg_one
    have h1 : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).a₁ = 0 := by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have h2 : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).a₂ = 0 := by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have h3 : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).a₃ = 0 := by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have hA : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have hB : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have h_val_nonneg : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) = 0 :=
      PowerSeries.derivative_C
    have d_le_b : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) =
        PowerSeries.C (-54 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have h_deg_le_s : 4 * PowerSeries.C (-27 : K) ^ 3 + 27 * (PowerSeries.C (-54 : K) * PowerSeries.X) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have coeff_eq_3 : 2 * PowerSeries.C (-27 : K) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) -
        3 * (PowerSeries.C (-54 : K) * PowerSeries.X) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) ≠ 0 := by
      rw [h_val_nonneg, d_le_b]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have combined_index_type_admissible_pair_data_bundle := weierstrass_curve_derivative_identity h_discriminant_torsion h_disj_property h_division_height_bound h_coeff_vanish h_bezout_height h_single_root_pf h_field_cond (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 1728)
      _ _ p T x h1 h2 h3 hA hB hp p_ge_five hT hx' h_deg_le_s coeff_eq_3
    rw [h_val_nonneg, d_le_b] at combined_index_type_admissible_pair_data_bundle
    have full_sum_bounds_and_degree_inequality := congrArg (PowerSeries.constantCoeff (R := K)) combined_index_type_admissible_pair_data_bundle
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      constant_coeff_derivative_eq_coeff_one, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at full_sum_bounds_and_degree_inequality
    set a_le_t_minus_invR_times_J_with_Q := PowerSeries.constantCoeff (R := K) (division_poly_coeff_a (PowerSeries.C (-27 : K)) p x) with a_le_t_def
    set poly_struct_invariance := PowerSeries.constantCoeff (R := K)
      (division_poly_coeff_b (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x) with h_def_2
    have q_bracket_bound : (weierstrass_curve_modified (weierstrass_curve_j0_t 1728 (0 : K)) p T₀).a₁ = 0 := by
      simp [weierstrass_curve_modified, weierstrass_curve_j0_t]
    have pm_identity : (weierstrass_curve_modified (weierstrass_curve_j0_t 1728 (0 : K)) p T₀).a₂ = 0 := by
      simp [weierstrass_curve_modified, weierstrass_curve_j0_t]
    have ev_negation_identity : (weierstrass_curve_modified (weierstrass_curve_j0_t 1728 (0 : K)) p T₀).a₃ = 0 := by
      simp [weierstrass_curve_modified, weierstrass_curve_j0_t]
    have a_le_t_coeff_eq : a_le_t_minus_invR_times_J_with_Q = (weierstrass_curve_modified (weierstrass_curve_j0_t 1728 (0 : K)) p T₀).a₄ := by
      rw [a_le_t_def, comm_ring_hom_commutes_with_valuation_height_bounds_5_2 (PowerSeries.constantCoeff (R := K)), depends_only_on_finite_data_valuation_height_bounds_5_2 _ p hc,
        a4_of_scalar_multiple_short_weierstrass _ p T₀ (by simp [weierstrass_curve_j0_t]) (by simp [weierstrass_curve_j0_t])
          (by simp [weierstrass_curve_j0_t])]
      simp [weierstrass_curve_j0_t]
    have a_eq : poly_struct_invariance = (weierstrass_curve_modified (weierstrass_curve_j0_t 1728 (0 : K)) p T₀).a₆ := by
      rw [h_def_2, comm_ring_hom_commutes_with_valuation_height_bounds_5_3 (PowerSeries.constantCoeff (R := K)), depends_only_on_finite_data_valuation_height_bounds_5_3 _ _ p hc,
        a6_of_scalar_multiple_short_weierstrass _ p T₀ (by simp [weierstrass_curve_j0_t]) (by simp [weierstrass_curve_j0_t])
          (by simp [weierstrass_curve_j0_t])]
      simp [weierstrass_curve_j0_t]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_theta_3
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have ha4 : -48 * a_le_t_minus_invR_times_J_with_Q = ((a : K) + b * θ') ^ 4 * 1296 := by
      rw [a_le_t_coeff_eq, ← short_weierstrass_c4 _ q_bracket_bound pm_identity ev_negation_identity]
      exact h_c_sq_bound
    have a_le_t_nonzero : a_le_t_minus_invR_times_J_with_Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha4
      exact pow_ne_zero 4 hκ (by linear_combination -ha4 / 1296)
    have h_last_component_5 : poly_struct_invariance = 0 := by
      have e : -864 * poly_struct_invariance = 0 := by rw [a_eq, ← c6_formula_short_weierstrass_valuation_height_bounds_5_3 _ q_bracket_bound pm_identity ev_negation_identity]; exact h_c6_eq
      linear_combination -e / 864
    rw [h_last_component_5] at full_sum_bounds_and_degree_inequality
    refine ⟨PowerSeries.C (-48 : K) * division_poly_coeff_a (PowerSeries.C (-27 : K)) p x,
      PowerSeries.C (-864 : K) *
        division_poly_coeff_b (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x,
      ?_, ?_, fun _ => ?_, fun h => by norm_num at h⟩
    · rw [short_weierstrass_c4 (weierstrass_curve_modified _ p T) h1 h2 h3, a4_of_scalar_multiple_short_weierstrass _ p T h1 h2 h3, hA,
        depends_only_on_finite_data_valuation_height_bounds_5_2 _ p hx',
        ← comm_ring_hom_commutes_with_valuation_height_bounds_5_2, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [c6_formula_short_weierstrass_valuation_height_bounds_5_3 (weierstrass_curve_modified _ p T) h1 h2 h3, a6_of_scalar_multiple_short_weierstrass _ p T h1 h2 h3, hA, hB,
        depends_only_on_finite_data_valuation_height_bounds_5_3 _ _ p hx', ← comm_ring_hom_commutes_with_valuation_height_bounds_5_3, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← a_le_t_def]
      apply mul_left_cancel₀ a_le_t_nonzero
      linear_combination 9216 * full_sum_bounds_and_degree_inequality
  · subst hj
    have h_theta_sq_eq_neg_one : θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrass_curve_modified (weierstrass_curve_j0_t 0 (0 : K)) p T₀).c₄ = 0 ∧
        (weierstrass_curve_modified (weierstrass_curve_j0_t 0 (0 : K)) p T₀).c₆ = ((a : K) + b * θ') ^ 6 * 46656 := by
      rcases p_j_eq_two_false with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · exact h
    obtain ⟨h_theta_3, h_c_sq_bound, h_c6_eq⟩ := h_theta_sq_eq_neg_one
    have h1 : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).a₁ = 0 := by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have h2 : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).a₂ = 0 := by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have h3 : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).a₃ = 0 := by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have hA : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have hB : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t]
    have h_val_nonneg : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) =
        PowerSeries.C (-27 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have d_le_b : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) = 0 :=
      PowerSeries.derivative_C
    have h_deg_le_s : 4 * (PowerSeries.C (-27 : K) * PowerSeries.X) ^ 3 + 27 * PowerSeries.C (-54 : K) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have coeff_eq_3 : 2 * (PowerSeries.C (-27 : K) * PowerSeries.X) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) -
        3 * PowerSeries.C (-54 : K) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) ≠ 0 := by
      rw [h_val_nonneg, d_le_b]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have combined_index_type_admissible_pair_data_bundle := weierstrass_curve_derivative_identity h_discriminant_torsion h_disj_property h_division_height_bound h_coeff_vanish h_bezout_height h_single_root_pf h_field_cond (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K 0)
      _ _ p T x h1 h2 h3 hA hB hp p_ge_five hT hx' h_deg_le_s coeff_eq_3
    rw [h_val_nonneg, d_le_b] at combined_index_type_admissible_pair_data_bundle
    have full_sum_bounds_and_degree_inequality := congrArg (PowerSeries.constantCoeff (R := K)) combined_index_type_admissible_pair_data_bundle
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      constant_coeff_derivative_eq_coeff_one, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at full_sum_bounds_and_degree_inequality
    set a_le_t_minus_invR_times_J_with_Q := PowerSeries.constantCoeff (R := K)
      (division_poly_coeff_a (PowerSeries.C (-27 : K) * PowerSeries.X) p x) with a_le_t_def
    set poly_struct_invariance := PowerSeries.constantCoeff (R := K)
      (division_poly_coeff_b (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x) with h_def_2
    have q_bracket_bound : (weierstrass_curve_modified (weierstrass_curve_j0_t 0 (0 : K)) p T₀).a₁ = 0 := by
      simp [weierstrass_curve_modified, weierstrass_curve_j0_t]
    have pm_identity : (weierstrass_curve_modified (weierstrass_curve_j0_t 0 (0 : K)) p T₀).a₂ = 0 := by
      simp [weierstrass_curve_modified, weierstrass_curve_j0_t]
    have ev_negation_identity : (weierstrass_curve_modified (weierstrass_curve_j0_t 0 (0 : K)) p T₀).a₃ = 0 := by
      simp [weierstrass_curve_modified, weierstrass_curve_j0_t]
    have a_le_t_coeff_eq : a_le_t_minus_invR_times_J_with_Q = (weierstrass_curve_modified (weierstrass_curve_j0_t 0 (0 : K)) p T₀).a₄ := by
      rw [a_le_t_def, comm_ring_hom_commutes_with_valuation_height_bounds_5_2 (PowerSeries.constantCoeff (R := K)), depends_only_on_finite_data_valuation_height_bounds_5_2 _ p hc,
        a4_of_scalar_multiple_short_weierstrass _ p T₀ (by simp [weierstrass_curve_j0_t]) (by simp [weierstrass_curve_j0_t])
          (by simp [weierstrass_curve_j0_t])]
      simp [weierstrass_curve_j0_t]
    have a_eq : poly_struct_invariance = (weierstrass_curve_modified (weierstrass_curve_j0_t 0 (0 : K)) p T₀).a₆ := by
      rw [h_def_2, comm_ring_hom_commutes_with_valuation_height_bounds_5_3 (PowerSeries.constantCoeff (R := K)), depends_only_on_finite_data_valuation_height_bounds_5_3 _ _ p hc,
        a6_of_scalar_multiple_short_weierstrass _ p T₀ (by simp [weierstrass_curve_j0_t]) (by simp [weierstrass_curve_j0_t])
          (by simp [weierstrass_curve_j0_t])]
      simp [weierstrass_curve_j0_t]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * h_theta_3
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have h_last_component_5 : -864 * poly_struct_invariance = ((a : K) + b * θ') ^ 6 * 46656 := by
      rw [a_eq, ← c6_formula_short_weierstrass_valuation_height_bounds_5_3 _ q_bracket_bound pm_identity ev_negation_identity]
      exact h_c6_eq
    have nonzero_proof : poly_struct_invariance ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_last_component_5
      exact pow_ne_zero 6 hκ (by linear_combination -h_last_component_5 / 46656)
    have ha4 : a_le_t_minus_invR_times_J_with_Q = 0 := by
      have e : -48 * a_le_t_minus_invR_times_J_with_Q = 0 := by rw [a_le_t_coeff_eq, ← short_weierstrass_c4 _ q_bracket_bound pm_identity ev_negation_identity]; exact h_c_sq_bound
      linear_combination -e / 48
    rw [ha4] at full_sum_bounds_and_degree_inequality
    refine ⟨PowerSeries.C (-48 : K) * division_poly_coeff_a (PowerSeries.C (-27 : K) * PowerSeries.X) p x,
      PowerSeries.C (-864 : K) *
        division_poly_coeff_b (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x,
      ?_, ?_, fun h => by norm_num at h, fun _ => ?_⟩
    · rw [short_weierstrass_c4 (weierstrass_curve_modified _ p T) h1 h2 h3, a4_of_scalar_multiple_short_weierstrass _ p T h1 h2 h3, hA,
        depends_only_on_finite_data_valuation_height_bounds_5_2 _ p hx', ← comm_ring_hom_commutes_with_valuation_height_bounds_5_2, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [c6_formula_short_weierstrass_valuation_height_bounds_5_3 (weierstrass_curve_modified _ p T) h1 h2 h3, a6_of_scalar_multiple_short_weierstrass _ p T h1 h2 h3, hA, hB,
        depends_only_on_finite_data_valuation_height_bounds_5_3 _ _ p hx', ← comm_ring_hom_commutes_with_valuation_height_bounds_5_3, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← h_def_2]
      apply mul_left_cancel₀ nonzero_proof
      linear_combination (256 / 27) * full_sum_bounds_and_degree_inequality


end valuation_height_bounds_4
