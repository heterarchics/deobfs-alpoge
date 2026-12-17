module
public import Proofs.division_polynomial_ratfunc
public import Proofs.coprime_eval_conjecture

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial WeierstrassCurve
open scoped Classical

private noncomputable def weierstrass_x_coord_valuation_height_bounds_5_3 {L : Type} [Field L] {V : WeierstrassCurve L} :
    V.toAffine.Point → L
  | .zero => 0
  | .some a _ _ => a

private noncomputable def weierstrass_y_coord_valuation_height_bounds_5_3 {L : Type} [Field L] {V : WeierstrassCurve L} :
    V.toAffine.Point → L
  | .zero => 0
  | .some _ b _ => b

private lemma sum_x_slope_squared_elliptic {L : Type} [Field L] (A B a b e s : L) (hb : b ^ 2 = a ^ 3 + A * a + B)
    (hs : s ^ 2 = e ^ 3 + A * e + B) (hae : a - e ≠ 0) :
    (((b - s) / (a - e)) ^ 2 - a - e) + (((b - -s) / (a - e)) ^ 2 - a - e) =
      2 * e + 2 * ((3 * e ^ 2 + A) / (a - e) + 2 * (e ^ 3 + A * e + B) / (a - e) ^ 2) := by
  have key : (((b - s) / (a - e)) ^ 2 - a - e) + (((b - -s) / (a - e)) ^ 2 - a - e) -
      (2 * e + 2 * ((3 * e ^ 2 + A) / (a - e) + 2 * (e ^ 3 + A * e + B) / (a - e) ^ 2)) =
      (2 * (b ^ 2 - (a ^ 3 + A * a + B)) + 2 * (s ^ 2 - (e ^ 3 + A * e + B))) / (a - e) ^ 2 := by
    field_simp
    ring
  rw [hb, hs, sub_self, sub_self] at key
  simpa [sub_eq_zero] using key

private lemma sum_y_slope_expression_elliptic {L : Type} [Field L] (A B a b e s : L) (hb : b ^ 2 = a ^ 3 + A * a + B)
    (hs : s ^ 2 = e ^ 3 + A * e + B) (hae : a - e ≠ 0) :
    -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) +
        -((b - -s) / (a - e) * ((((b - -s) / (a - e)) ^ 2 - a - e) - a) + b) =
      2 * b * (-(3 * e ^ 2 + A) / (a - e) ^ 2 - 4 * (e ^ 3 + A * e + B) / (a - e) ^ 3) := by
  have key : -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) +
        -((b - -s) / (a - e) * ((((b - -s) / (a - e)) ^ 2 - a - e) - a) + b) -
      2 * b * (-(3 * e ^ 2 + A) / (a - e) ^ 2 - 4 * (e ^ 3 + A * e + B) / (a - e) ^ 3) =
      (-2 * b * (b ^ 2 - (a ^ 3 + A * a + B)) - 6 * b * (s ^ 2 - (e ^ 3 + A * e + B))) /
        (a - e) ^ 3 := by
    field_simp
    ring
  rw [hb, hs, sub_self, sub_self] at key
  simpa [sub_eq_zero] using key

private noncomputable def ring_hom_from_pq {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) : RatFunc F →ₐ[F] L :=
  RatFunc.liftAlgHom (aeval a) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
    ((injective_iff_map_eq_zero (aeval (R := F) a)).mpr fun q hq => by
      by_contra h
      exact ha q h hq))

private lemma rat_func_eval_at_poly {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (q : F[X]) :
    ring_hom_from_pq a ha (algebraMap F[X] (RatFunc F) q) = aeval a q := by
  rw [ring_hom_from_pq]
  have h := RatFunc.liftAlgHom_apply_div (φ := aeval a) (hφ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      ((injective_iff_map_eq_zero (aeval (R := F) a)).mpr fun q hq => by
        by_contra h
        exact ha q h hq)) q 1
  simpa using h

private lemma aeval_sum_var {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) : ring_hom_from_pq a ha RatFunc.X = a := by
  rw [← RatFunc.algebraMap_X, rat_func_eval_at_poly, aeval_X]

private lemma aeval_c_eq {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (c : F) :
    ring_hom_from_pq a ha (RatFunc.C c) = algebraMap F L c := by
  rw [← RatFunc.algebraMap_C, rat_func_eval_at_poly, aeval_C]

private lemma rat_func_eval_as_num_over_denom {F L : Type} [Field F] [Field L] [Algebra F L] (a : L)
    (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) (r : RatFunc F) :
    ring_hom_from_pq a ha r = aeval a r.num / aeval a r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, rat_func_eval_at_poly, rat_func_eval_at_poly]

private lemma evaluation_add_is_sum {L : Type} [Field L] {V : WeierstrassCurve L} (h1 : V.a₁ = 0)
    (h2 : V.a₂ = 0) (h3 : V.a₃ = 0) {a b e s : L} (ha : V.toAffine.Nonsingular a b)
    (he : V.toAffine.Nonsingular e s) (hae : a ≠ e) :
    weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b ha + Affine.Point.some e s he) =
        ((b - s) / (a - e)) ^ 2 - a - e ∧
      weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b ha + Affine.Point.some e s he) =
        -((b - s) / (a - e) * ((((b - s) / (a - e)) ^ 2 - a - e) - a) + b) := by
  rw [Affine.Point.add_of_X_ne hae]
  simp only [weierstrass_x_coord_valuation_height_bounds_5_3, weierstrass_y_coord_valuation_height_bounds_5_3, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY,
    Affine.slope_of_X_ne hae, h1, h2, h3]
  constructor <;> ring

private lemma sum_periodic_shift {G M : Type} [AddCommGroup G] [AddCommGroup M] (g : G → M) (R S : G)
    (p : ℕ) (hp : p • S = 0) (j : ℕ) :
    ∑ k ∈ Finset.range p, g (R + (j + k) • S) = ∑ k ∈ Finset.range p, g (R + k • S) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have hper : g (R + (j + p) • S) = g (R + (j + 0) • S) := by
      rw [add_nsmul, hp, add_zero, add_zero]
    have h1 := Finset.sum_range_succ (fun k => g (R + (j + k) • S)) p
    have h2 := Finset.sum_range_succ' (fun k => g (R + (j + k) • S)) p
    rw [hper] at h1
    have h3 : ∑ k ∈ Finset.range p, g (R + (j + 1 + k) • S) =
        ∑ k ∈ Finset.range p, g (R + (j + (k + 1)) • S) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_assoc, add_comm 1 k]
    rw [h3]
    have h4 := h1.symm.trans h2
    simp only [add_zero] at h4
    exact (add_right_cancel h4).symm

private lemma sum_ico_reindex_reverse {M : Type} [AddCommMonoid M] (g : ℕ → M) (p : ℕ) :
    ∑ k ∈ Finset.Ico 1 p, g (p - k) = ∑ k ∈ Finset.Ico 1 p, g k := by
  refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  · intro k hk
    rfl

private lemma torsion_point_has_affine_coords {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ}
    {T : W.toAffine.Point} (hT : addOrderOf T = p) {k : ℕ} (hk : k ∈ Finset.Ico 1 p) :
    ∃ e s, ∃ h : W.toAffine.Nonsingular e s, k • T = Affine.Point.some e s h := by
  rw [Finset.mem_Ico] at hk
  have kernel_nonzero : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  cases h_length_bound_3 : k • T with
  | zero => exact absurd h_length_bound_3 kernel_nonzero
  | some e s h => exact ⟨e, s, h, rfl⟩

private lemma base_change_preserves_short_form {F : Type} [Field F] {W : WeierstrassCurve F} (L : Type) [Field L]
    [Algebra F L] (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) :
    (W.baseChange L).a₁ = 0 ∧ (W.baseChange L).a₂ = 0 ∧ (W.baseChange L).a₃ = 0 ∧
      (W.baseChange L).a₄ = algebraMap F L W.a₄ ∧ (W.baseChange L).a₆ = algebraMap F L W.a₆ := by
  simp [WeierstrassCurve.baseChange, h₁, h₂, h₃]

private lemma weierstrass_transformed_equation {L : Type} [Field L] {V : WeierstrassCurve L} (h₁ : V.a₁ = 0)
    (h₂ : V.a₂ = 0) (h₃ : V.a₃ = 0) {a b : L} (h : V.toAffine.Nonsingular a b) :
    b ^ 2 = a ^ 3 + V.a₄ * a + V.a₆ := by
  have h' := (Affine.equation_iff a b).mp h.1
  rw [h₁, h₂, h₃] at h'
  linear_combination h'

private lemma paired_point_addition_rational_function {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0)
    (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) +
        weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
          (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
      2 * algebraMap F L ((k • T).xRep 0) + 2 * ring_hom_from_pq a ha
        (RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) / (RatFunc.X - RatFunc.C ((k • T).xRep 0)) +
          2 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2) ∧
    weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) +
        weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
          (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
      2 * b * ring_hom_from_pq a ha
        (-RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2 -
          4 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
            (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 3) := by
  obtain ⟨complexification_tensor_lift, hL2, pade_approx_main, analytic_coord_subalg, block_decomp_2⟩ := base_change_preserves_short_form (W := W) L h₁ h₂ h₃
  obtain ⟨e, s, h, hk'⟩ := torsion_point_has_affine_coords hT hk
  have hxk : (k • T).xRep 0 = e := by rw [hk']; simp [Affine.Point.xRep]
  have smul_map_eq : k • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      Affine.Point.map (W' := W) (Algebra.ofId F L) (Affine.Point.some e s h) := by
    rw [← map_nsmul, hk']
  rw [Affine.Point.map_some] at smul_map_eq
  have hpT : p • Affine.Point.map (W' := W) (Algebra.ofId F L) T = 0 := by
    rw [← map_nsmul, ← hT, addOrderOf_nsmul_eq_zero, map_zero]
  have hkp : k ≤ p := by rw [Finset.mem_Ico] at hk; omega
  have hneg : (p - k) • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      -(k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
    rw [sub_nsmul _ hkp, hpT, zero_add]
  rw [hneg, smul_map_eq, Affine.Point.neg_some]
  have hae : a ≠ Algebra.ofId F L e := by
    intro hae
    apply ha (X - C e) (X_sub_C_ne_zero e)
    simp [hae]
  obtain ⟨spectrum_map_composition_2, zmod_two_2, ext_2, coord_projection_conv, an_le_pdelta⟩ := base_change_preserves_short_form (W := W) F h₁ h₂ h₃
  have hs : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have := weierstrass_transformed_equation spectrum_map_composition_2 zmod_two_2 ext_2 h
    rw [coord_projection_conv, an_le_pdelta] at this
    simpa using this
  have hsL : (Algebra.ofId F L s) ^ 2 =
      (Algebra.ofId F L e) ^ 3 + algebraMap F L W.a₄ * Algebra.ofId F L e +
        algebraMap F L W.a₆ := by
    simp only [Algebra.ofId_apply]
    rw [← map_pow, hs]
    simp
  have hb := weierstrass_transformed_equation complexification_tensor_lift hL2 pade_approx_main hR
  rw [analytic_coord_subalg, block_decomp_2] at hb
  have ae_prod_measure : a - Algebra.ofId F L e ≠ 0 := sub_ne_zero.mpr hae
  rw [(evaluation_add_is_sum complexification_tensor_lift hL2 pade_approx_main hR _ hae).1, (evaluation_add_is_sum complexification_tensor_lift hL2 pade_approx_main hR _ hae).1,
    (evaluation_add_is_sum complexification_tensor_lift hL2 pade_approx_main hR _ hae).2, (evaluation_add_is_sum complexification_tensor_lift hL2 pade_approx_main hR _ hae).2, hxk]
  have neg_y_base_change_eq : (W.baseChange L).toAffine.negY (Algebra.ofId F L e) (Algebra.ofId F L s) =
      -Algebra.ofId F L s := by
    simp [Affine.negY, h₁, h₃]
  rw [neg_y_base_change_eq]
  have one_point_to_k := sum_x_slope_squared_elliptic _ _ a b _ _ hb hsL ae_prod_measure
  have one_point_to_pair_snd := sum_y_slope_expression_elliptic _ _ a b _ _ hb hsL ae_prod_measure
  simp only [map_add, map_sub, map_mul, map_div₀, map_neg, map_pow, map_ofNat, aeval_c_eq,
    aeval_sum_var]
  simp only [Algebra.ofId_apply] at one_point_to_k one_point_to_pair_snd ⊢
  constructor
  · linear_combination one_point_to_k
  · linear_combination one_point_to_pair_snd

private lemma sum_point_addition_rational_function {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (hp : 0 < p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) :
    ring_hom_from_pq a ha (division_poly_partial_fractions W.a₄ W.a₆ p (fun k => (k • T).xRep 0)) =
        ∑ k ∈ Finset.range p,
            weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
          ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0) ∧
      b * ring_hom_from_pq a ha (rat_func_derivative (division_poly_partial_fractions W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) =
        ∑ k ∈ Finset.range p,
          weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
            k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
  have h_pow_le_n : (2 : L) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap F L)).mpr (two_ne_zero : (2 : F) ≠ 0)
    rwa [map_ofNat] at h
  have h_lift_preserves_pair := paired_point_addition_rational_function W p T h₁ h₂ h₃ hT hR ha
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp, Finset.sum_eq_sum_Ico_succ_bot hp]
  simp only [zero_smul, add_zero, zero_add]
  constructor
  · have hsum : ∑ k ∈ Finset.Ico 1 p,
        weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.Ico 1 p, (algebraMap F L ((k • T).xRep 0) + ring_hom_from_pq a ha
          (RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) / (RatFunc.X - RatFunc.C ((k • T).xRep 0)) +
            2 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2)) := by
      have e1 := sum_ico_reindex_reverse (fun k => weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) p
      have e2 := Finset.sum_congr rfl fun k hk => (h_lift_preserves_pair k hk).1
      rw [Finset.sum_add_distrib, e1, ← two_mul] at e2
      apply mul_left_cancel₀ h_pow_le_n
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, Finset.sum_add_distrib, division_poly_partial_fractions, map_add, map_sum, aeval_sum_var]
    simp only [weierstrass_x_coord_valuation_height_bounds_5_3]
    ring
  · have hsum : ∑ k ∈ Finset.Ico 1 p,
        weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR + k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.Ico 1 p, b * ring_hom_from_pq a ha
          (-RatFunc.C (3 * (k • T).xRep 0 ^ 2 + W.a₄) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 2 -
            4 * RatFunc.C ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆) /
              (RatFunc.X - RatFunc.C ((k • T).xRep 0)) ^ 3) := by
      have e1 := sum_ico_reindex_reverse (fun k => weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) p
      have e2 := Finset.sum_congr rfl fun k hk => (h_lift_preserves_pair k hk).2
      rw [Finset.sum_add_distrib, e1, ← two_mul] at e2
      apply mul_left_cancel₀ h_pow_le_n
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum, division_polynomial_partial_fraction, map_add, map_one, map_sum, mul_add, mul_one,
      Finset.mul_sum]
    simp only [weierstrass_y_coord_valuation_height_bounds_5_3]

private lemma sum_y_squared_rational_function_identity {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (hp : 0 < p) {L : Type} [Field L] [Algebra F L] {a b : L}
    (hR : (W.baseChange L).toAffine.Nonsingular a b) (ha : ∀ q : F[X], q ≠ 0 → aeval a q ≠ 0) :
    ring_hom_from_pq a ha (division_polynomial_def W.a₄ W.a₆ p (fun k => (k • T).xRep 0)) =
      (∑ k ∈ Finset.range p,
          weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
            k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) ^ 2 -
        ((∑ k ∈ Finset.range p,
            weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
          ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0)) ^ 3 +
          algebraMap F L (division_poly_coeff_a W.a₄ p (fun k => (k • T).xRep 0)) *
            (∑ k ∈ Finset.range p, weierstrass_x_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
              k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) -
              ∑ k ∈ Finset.Ico 1 p, algebraMap F L ((k • T).xRep 0)) +
          algebraMap F L (division_poly_coeff_b W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) := by
  obtain ⟨hI, hI'⟩ := sum_point_addition_rational_function W p T h₁ h₂ h₃ hT hp hR ha
  obtain ⟨complexification_tensor_lift, hL2, pade_approx_main, analytic_coord_subalg, block_decomp_2⟩ := base_change_preserves_short_form (W := W) L h₁ h₂ h₃
  have hb := weierstrass_transformed_equation complexification_tensor_lift hL2 pade_approx_main hR
  rw [analytic_coord_subalg, block_decomp_2] at hb
  simp only [division_polynomial_def, elliptic_curve_polynomial_valuation_height_bounds_5, map_sub, map_add, map_mul, map_pow, aeval_sum_var, aeval_c_eq]
  rw [hI]
  linear_combination
    (-(ring_hom_from_pq a ha (rat_func_derivative (division_poly_partial_fractions W.a₄ W.a₆ p (fun k => (k • T).xRep 0)))) ^ 2) * hb +
    (b * ring_hom_from_pq a ha (rat_func_derivative (division_poly_partial_fractions W.a₄ W.a₆ p (fun k => (k • T).xRep 0))) +
      ∑ k ∈ Finset.range p, weierstrass_y_coord_valuation_height_bounds_5_3 (Affine.Point.some a b hR +
        k • Affine.Point.map (W' := W) (Algebra.ofId F L) T)) * hI'

private lemma nonsingular_x_eq_implies_same_point {L : Type} [Field L] {V : WeierstrassCurve L} {x₁ x₂ y : L}
    (h : V.toAffine.Nonsingular x₁ y) (hx : x₁ = x₂) :
    ∃ h' : V.toAffine.Nonsingular x₂ y, Affine.Point.some x₁ y h = Affine.Point.some x₂ y h' := by
  subst hx
  exact ⟨h, rfl⟩

private lemma cross_multiply_x_polynomial_identity {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange F).toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (j : ℕ) (hj : j ∈ Finset.Ico 1 p) (e s : F)
    (h : (W.baseChange F).toAffine.Nonsingular e s) (hQ : j • T = .some e s h)
    (L : Type) [Field L] [Algebra F L] (x y : L)
    (hxy : y ^ 2 = x ^ 3 + algebraMap F L W.a₄ * x + algebraMap F L W.a₆)
    (hx : ∀ q : F[X], q ≠ 0 → aeval x q ≠ 0)
    (hz : ∀ q : F[X], q ≠ 0 →
      aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠ 0) :
    aeval x (division_polynomial_def W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num *
        aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e)
          (division_polynomial_def W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom =
      aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e)
          (division_polynomial_def W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num *
        aeval x (division_polynomial_def W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom := by
  have hp : 0 < p := by rw [Finset.mem_Ico] at hj; omega
  have h_nonneg : j ≤ p := by rw [Finset.mem_Ico] at hj; omega
  obtain ⟨complexification_tensor_lift, hL2, pade_approx_main, analytic_coord_subalg, block_decomp_2⟩ := base_change_preserves_short_form (W := W) L h₁ h₂ h₃
  have hP : (W.baseChange L).toAffine.Nonsingular x y := by
    rw [Affine.nonsingular_iff, Affine.equation_iff, complexification_tensor_lift, hL2, pade_approx_main, analytic_coord_subalg, block_decomp_2]
    refine ⟨by linear_combination hxy, Or.inl ?_⟩
    intro h0
    have hq : (3 * X ^ 2 + C W.a₄ : F[X]) ≠ 0 := by
      intro hq
      have h2 := congrArg (fun q : F[X] => q.coeff 2) hq
      simp at h2
    apply hx _ hq
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat]
    linear_combination -h0
  have hpT : p • Affine.Point.map (W' := W) (Algebra.ofId F L) T = 0 := by
    rw [← map_nsmul, ← hT, addOrderOf_nsmul_eq_zero, map_zero]
  have h_point_map_eq : j • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
      Affine.Point.map (W' := W) (Algebra.ofId F L) (Affine.Point.some e s h) := by
    rw [← map_nsmul, hQ]
  rw [Affine.Point.map_some] at h_point_map_eq
  have hae : x ≠ Algebra.ofId F L e := by
    intro hae
    apply hx (X - C e) (X_sub_C_ne_zero e)
    simp [hae]
  have hPQ : ∃ y', ∃ h' : (W.baseChange L).toAffine.Nonsingular
      (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) y',
      Affine.Point.some x y hP + (p - j) • Affine.Point.map (W' := W) (Algebra.ofId F L) T =
        Affine.Point.some _ y' h' := by
    rw [sub_nsmul _ h_nonneg, hpT, zero_add, h_point_map_eq, Affine.Point.neg_some, Affine.Point.add_of_X_ne hae]
    refine ⟨_, nonsingular_x_eq_implies_same_point _ ?_⟩
    rw [Affine.slope_of_X_ne hae]
    simp [Affine.addX, Affine.negY, h₁, h₂, h₃]
  obtain ⟨y', h', hP'⟩ := hPQ
  have apply_single_index := sum_y_squared_rational_function_identity W p T h₁ h₂ h₃ hT hp hP hx
  have E2 := sum_y_squared_rational_function_identity W p T h₁ h₂ h₃ hT hp h' hz
  have hshift : ∀ g : (W.baseChange L).toAffine.Point → L,
      ∑ k ∈ Finset.range p, g (Affine.Point.some _ y' h' +
          k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) =
        ∑ k ∈ Finset.range p, g (Affine.Point.some x y hP +
          k • Affine.Point.map (W' := W) (Algebra.ofId F L) T) := by
    intro g
    rw [← hP']
    simp_rw [add_assoc, ← add_nsmul]
    exact sum_periodic_shift g _ _ p hpT (p - j)
  rw [hshift weierstrass_x_coord_valuation_height_bounds_5_3, hshift weierstrass_y_coord_valuation_height_bounds_5_3, ← apply_single_index, rat_func_eval_as_num_over_denom, rat_func_eval_as_num_over_denom] at E2
  rw [div_eq_div_iff (hz _ (RatFunc.denom_ne_zero _)) (hx _ (RatFunc.denom_ne_zero _))] at E2
  linear_combination -E2

theorem division_polynomial_numerator_denominator_property {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ)
    (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hT : addOrderOf T = p) (j : ℕ) (hj : j ∈ Finset.Ico 1 p)
    (e s : F) (h : W.toAffine.Nonsingular e s) (hQ : j • T = .some e s h) :
    let N := (division_polynomial_def W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).num
    let M := (division_polynomial_def W.a₄ W.a₆ p (fun k => (k • T).xRep 0)).denom
    ∀ (L : Type) [Field L] [Algebra F L] (x y : L),
        y ^ 2 = x ^ 3 + algebraMap F L W.a₄ * x + algebraMap F L W.a₆ →
        (∀ q : F[X], q ≠ 0 → aeval x q ≠ 0) →
        (∀ q : F[X], q ≠ 0 →
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠
            0) →
        aeval x N * aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x -
            algebraMap F L e) M =
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) N *
            aeval x M := by
  intro N M L _ _ x y hxy hx hz
  exact cross_multiply_x_polynomial_identity W p T h₁ h₂ h₃ hT j hj e s h hQ L x y hxy hx hz

end valuation_height_bounds_4
