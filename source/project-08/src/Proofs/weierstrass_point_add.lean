module
public import Proofs.analytic_torsion_convergence
public import Proofs.weierstrass_reduction_map
public import Proofs.taylor_series_algebra

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve Filter Topology
open scoped Classical
open taylor_series_algebra

private theorem short_weierstrass_coefficients_zero {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (weierstrass_curve_j0_t j₀ t).a₁ = 0 ∧ (weierstrass_curve_j0_t j₀ t).a₂ = 0 ∧ (weierstrass_curve_j0_t j₀ t).a₃ = 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem short_weierstrass_discriminant {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem short_weierstrass_c4 {K : Type} [CommRing K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h₁, h₂, h₃]
  ring

private def point_multiplication_numerator {R : Type} [CommRing R] (a b : R) (x : ℕ → R) (e : R) (p : ℕ) : R :=
  (-48 * a + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + 2 * a)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, (4 * (x k ^ 3 + a * x k + b))) ^ 2 * e ^ p

private theorem point_multiplication_numerator_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : R) (x : ℕ → R) (e : R) (p : ℕ) :
    φ (point_multiplication_numerator a b x e p) = point_multiplication_numerator (φ a) (φ b) (fun k ↦ φ (x k)) (φ e) p := by
  simp [point_multiplication_numerator, map_sum, map_prod, map_ofNat]

private theorem point_multiplication_formula {K : Type} [Field K] {W : WeierstrassCurve K} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {p : ℕ} (hp : 1 ≤ p) (T : W.toAffine.Point) :
    modified_c4_invariant W p T = point_multiplication_numerator W.a₄ W.a₆ (fun k ↦ (k • T).xRep 0) W.Δ⁻¹ p := by
  have hb₂ : W.b₂ = 0 := by simp [b₂, h₁, h₂]
  have h_4 : W.b₄ = 2 * W.a₄ := by simp [b₄, h₁, h₃]
  have coefficients_integral : W.b₆ = 4 * W.a₆ := by simp [b₆, h₃]
  have hs : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) =
      ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + 2 * W.a₄) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hb₂, h_4]; ring
  have hq : ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • T).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, (4 * ((k • T).xRep 0 ^ 3 + W.a₄ * (k • T).xRep 0 + W.a₆)) :=
    Finset.prod_congr rfl fun k _ ↦ by simp only [weierstrass_cubic_polynomial, hb₂, h_4, coefficients_integral]; ring
  rw [modified_c4_invariant, division_polynomial_product, hs, hq, short_weierstrass_c4 h₁ h₂ h₃, point_multiplication_numerator, mul_div_assoc, div_div,
    ← pow_succ, Nat.sub_add_cancel hp, div_eq_mul_inv, ← inv_pow, mul_assoc]

private def addition_x_numerator {R : Type} [CommRing R] (a b x₁ x₂ : R) : R :=
  x₂ * (4 * (x₁ ^ 3 + a * x₁ + b)) - (x₁ ^ 4 - 2 * a * x₁ ^ 2 - 8 * b * x₁ + a ^ 2)

private def addition_x_relation {R : Type} [CommRing R] (a b u v w z : R) : R :=
  (w + z) * (u - v) ^ 2 - (2 * (u ^ 3 + v ^ 3 + a * (u + v) + 2 * b) - 2 * (u + v) * (u - v) ^ 2)

private theorem addition_x_numerator_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) : φ (addition_x_numerator a b x₁ x₂) = addition_x_numerator (φ a) (φ b) (φ x₁) (φ x₂) := by
  simp [addition_x_numerator, map_ofNat]

private theorem addition_x_relation_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b u v w z : R) :
    φ (addition_x_relation a b u v w z) = addition_x_relation (φ a) (φ b) (φ u) (φ v) (φ w) (φ z) := by
  simp [addition_x_relation, map_ofNat]

private theorem addition_x_relation_vanishes {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xRep 0 ≠ Q.xRep 0) :
    P + Q ≠ 0 ∧ addition_x_relation W.a₄ W.a₆ (P.xRep 0) (Q.xRep 0) ((P + Q).xRep 0) ((P - Q).xRep 0) = 0 := by
  classical
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  refine ⟨by rw [Affine.Point.add_of_X_ne hx]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_of_X_ne hP' hQ' hx, Affine.Point.xRep_sub_of_X_ne hP' hQ' hx]
  have e₁ := (W.toAffine.equation_iff x₁ y₁).1 hP'.1
  have e₂ := (W.toAffine.equation_iff x₂ y₂).1 hQ'.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hx)
  simp only [Matrix.cons_val_zero, addition_x_relation]
  rw [← add_div, div_mul_cancel₀ _ hd]
  simp only [h₁, h₂, h₃] at e₁ e₂ ⊢
  linear_combination 2 * e₁ + 2 * e₂

private theorem doubling_x_coord_zero_for_short_curve {F : Type} [Field F] {W : WeierstrassCurve F} (h₁ : W.a₁ = 0)
    (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    2 • Affine.Point.some x y h ≠ 0 ∧
      addition_x_numerator W.a₄ W.a₆ x ((2 • Affine.Point.some x y h).xRep 0) = 0 := by
  classical
  have kernel_nonzero : y ≠ W.toAffine.negY x y := by
    simp only [Affine.negY, h₁, h₃, zero_mul, sub_zero]
    intro e
    apply hy
    have h_two_y_is_unit : 2 * y = 0 := by linear_combination e
    exact (mul_eq_zero.1 h_two_y_is_unit).resolve_left h2
  have e := (W.toAffine.equation_iff x y).1 h.1
  simp only [h₁, h₃, h₂] at e
  have hc : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
    simp only [b₂, b₄, b₆, h₁, h₂, h₃]
    ring
  have hc0 : 4 * (x ^ 3 + W.a₄ * x + W.a₆) ≠ 0 := by
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]
      exact mul_ne_zero h2 h2
    refine mul_ne_zero h4 ?_
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [two_nsmul]
  refine ⟨by rw [Affine.Point.add_self_of_Y_ne kernel_nonzero]; exact Affine.Point.some_ne_zero _, ?_⟩
  rw [Affine.Point.xRep_add_self_of_Y_ne h kernel_nonzero]
  simp only [Matrix.cons_val_zero, addition_x_numerator]
  rw [hc, div_mul_cancel₀ _ hc0]
  simp only [b₄, b₆, b₈, h₁, h₂, h₃]
  ring

private theorem x_coordinate_zero_determines_x_rep {F : Type} [Field F] {W : WeierstrassCurve F}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  rcases P with _ | ⟨x₁, y₁, hP'⟩
  · exact (hP rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hQ'⟩
  · exact (hQ rfl).elim
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

private theorem multiple_x_coord_differs_from_base {F : Type} [Field F] {W : WeierstrassCurve F} {P : W.toAffine.Point}
    {p k : ℕ} (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    (k • P).xRep 0 ≠ P.xRep 0 := by
  intro h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have build_W_prime_M_F_from_E : k • P ≠ 0 :=
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  rcases (Affine.Point.xRep_eq_xRep_iff.1 (x_coordinate_zero_determines_x_rep build_W_prime_M_F_from_E hP0 h)) with h' | h'
  · have : (k - 1) • P = 0 := by
      have : k • P = (k - 1) • P + P := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [this] at h'
      simpa using h'
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have : (k + 1) • P = 0 := by rw [succ_nsmul, h', neg_add_cancel]
    have hd := addOrderOf_dvd_of_nsmul_eq_zero this
    rw [hP] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega

private theorem point_order_p_from_x_sequence {W : WeierstrassCurve ℂ} (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) (x : ℕ → ℂ) {y : ℂ}
    (hS : W.toAffine.Nonsingular (x 1) y) (hy : y ≠ 0)
    (hd : addition_x_numerator W.a₄ W.a₆ (x 1) (x 2) = 0)
    (hs : ∀ k ∈ Finset.Icc 2 (p - 2), addition_x_relation W.a₄ W.a₆ (x k) (x 1) (x (k + 1)) (x (k - 1)) = 0)
    (kernel_nonzero : ∀ k ∈ Finset.Icc 2 (p - 2), x k ≠ x 1) (hlast : x (p - 1) = x 1) :
    addOrderOf (Affine.Point.some _ _ hS) = p ∧
      ∀ k, 0 < k → k < p → (k • Affine.Point.some _ _ hS).xRep 0 = x k := by
  have := Fact.mk hp
  set S := Affine.Point.some _ _ hS with h_s_def_3
  have hS0 : S ≠ 0 := Affine.Point.some_ne_zero _
  have filtered_set : S.xRep 0 = x 1 := by simp [h_s_def_3]
  have key : ∀ k, 1 ≤ k → k + 1 ≤ p - 1 → (k • S ≠ 0 ∧ (k • S).xRep 0 = x k) ∧
      ((k + 1) • S ≠ 0 ∧ ((k + 1) • S).xRep 0 = x (k + 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨by simpa using hS0, by simp [filtered_set]⟩, ?_⟩
      obtain ⟨h_iter_le, h_sum_in_span⟩ := doubling_x_coord_zero_for_short_curve h₁ h₂ h₃ two_ne_zero hS hy
      refine ⟨h_iter_le, ?_⟩
      have e := (W.toAffine.equation_iff (x 1) y).1 hS.1
      simp only [h₁, h₂, h₃] at e
      have hc0 : 4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆) ≠ 0 := by
        refine mul_ne_zero (by norm_num) ?_
        intro h0
        apply hy
        have : y ^ 2 = 0 := by linear_combination e + h0
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      simp only [addition_x_numerator] at hd h_sum_in_span
      have : ((2 • S).xRep 0 - x 2) * (4 * (x 1 ^ 3 + W.a₄ * x 1 + W.a₆)) = 0 := by
        linear_combination h_sum_in_span - hd
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right hc0
    | succ k hk ih =>
      intro hk'
      obtain ⟨⟨transition_matrix_existence, hkx⟩, ⟨h_intro_39, h_induction_pair⟩⟩ := ih (by omega)
      refine ⟨⟨h_intro_39, h_induction_pair⟩, ?_⟩
      have hmem : k + 1 ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have coord_ne_zero : ((k + 1) • S).xRep 0 ≠ S.xRep 0 := by rw [h_induction_pair, filtered_set]; exact kernel_nonzero _ hmem
      obtain ⟨sum_abs_nonneg, hsum⟩ := addition_x_relation_vanishes h₁ h₂ h₃ h_intro_39 hS0 coord_ne_zero
      have bound_add_diophantine_approximation_bounds_7 : (k + 1) • S + S = (k + 1 + 1) • S := (succ_nsmul S (k + 1)).symm
      have hsub : (k + 1) • S - S = k • S := by rw [succ_nsmul, add_sub_cancel_right]
      rw [bound_add_diophantine_approximation_bounds_7, hsub, h_induction_pair, filtered_set, hkx] at hsum
      rw [bound_add_diophantine_approximation_bounds_7] at sum_abs_nonneg
      refine ⟨sum_abs_nonneg, ?_⟩
      have h' := hs _ hmem
      simp only [Nat.add_sub_cancel] at h'
      simp only [addition_x_relation] at hsum h'
      have modular_difference_expression_derivative : (x (k + 1) - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 (kernel_nonzero _ hmem))
      have : (((k + 1 + 1) • S).xRep 0 - x (k + 1 + 1)) * (x (k + 1) - x 1) ^ 2 = 0 := by
        linear_combination hsum - h'
      simpa [sub_eq_zero] using (mul_eq_zero.1 this).resolve_right modular_difference_expression_derivative
  have cubic_diophantine_bound_for_helper_fn : ∀ k, 0 < k → k < p → k • S ≠ 0 ∧ (k • S).xRep 0 = x k := by
    intro k hk hkp
    by_cases transfer_prop_a : k + 1 ≤ p - 1
    · exact (key k hk transfer_prop_a).1
    · have h := (key (p - 2) (by omega) (by omega)).2
      have hk' : p - 2 + 1 = k := by omega
      rw [hk'] at h
      exact h
  refine ⟨?_, fun k hk hkp ↦ (cubic_diophantine_bound_for_helper_fn k hk hkp).2⟩
  obtain ⟨h_last_bound, rank_subset_le⟩ := cubic_diophantine_bound_for_helper_fn (p - 1) (by omega) (by omega)
  have hxr : ((p - 1) • S).xRep = S.xRep :=
    x_coordinate_zero_determines_x_rep h_last_bound hS0 (by rw [rank_subset_le, hlast, filtered_set])
  have hsplit : (p - 1) • S = (p - 2) • S + S := by
    rw [← succ_nsmul]
    congr 1
    omega
  have hpS : p • S = 0 := by
    rcases Affine.Point.xRep_eq_xRep_iff.1 hxr with h | h
    · exfalso
      rw [hsplit, add_eq_right] at h
      exact (cubic_diophantine_bound_for_helper_fn (p - 2) (by omega) (by omega)).1 h
    · have : p • S = (p - 1) • S + S := by
        rw [← succ_nsmul]
        congr 1
        omega
      rw [this, h, neg_add_cancel]
  exact addOrderOf_eq_prime hpS hS0

private noncomputable def twist_a4_coefficient (j₀ : ℤ) : analytic_at_zero_subring_taylor_series_algebra :=
  if j₀ = 1728 then -27 else -27 * analytic_id

private noncomputable def twist_a6_coefficient (j₀ : ℤ) : analytic_at_zero_subring_taylor_series_algebra :=
  if j₀ = 1728 then -54 * analytic_id else -54

private theorem eval_analytic_id_at_base_is_identity (t : ℂ) : analytic_eval_ring_hom_taylor_series_algebra t analytic_id = t := rfl

private theorem eval_twist_a4_matches_twisted_curve (j₀ : ℤ) (t : ℂ) :
    analytic_eval_ring_hom_taylor_series_algebra t (twist_a4_coefficient j₀) = (weierstrass_curve_j0_t j₀ t).a₄ := by
  unfold twist_a4_coefficient weierstrass_curve_j0_t
  split_ifs <;> simp [eval_analytic_id_at_base_is_identity, map_ofNat]

private theorem eval_twist_a6_matches_twisted_curve (j₀ : ℤ) (t : ℂ) :
    analytic_eval_ring_hom_taylor_series_algebra t (twist_a6_coefficient j₀) = (weierstrass_curve_j0_t j₀ t).a₆ := by
  unfold twist_a6_coefficient weierstrass_curve_j0_t
  split_ifs <;> simp [eval_analytic_id_at_base_is_identity, map_ofNat]

private theorem hahn_series_of_twist_a4 (j₀ : ℤ) :
    analytic_to_laurent_series_ring_hom (twist_a4_coefficient j₀) = (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).a₄ := by
  unfold twist_a4_coefficient weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 weierstrass_curve_j0_t
  split_ifs <;> simp [hahn_series_single_one_eq, map_ofNat]

private theorem hahn_series_of_twist_a6 (j₀ : ℤ) :
    analytic_to_laurent_series_ring_hom (twist_a6_coefficient j₀) = (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).a₆ := by
  unfold twist_a6_coefficient weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 weierstrass_curve_j0_t
  split_ifs <;> simp [hahn_series_single_one_eq, map_ofNat]

private noncomputable def analytic_function_to_hahn_series (f : ℕ → ℂ → ℂ) (p : ℕ)
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) (k : ℕ) : analytic_at_zero_subring_taylor_series_algebra :=
  ⟨if 0 < k ∧ k < p then f k else 0, by
    show AnalyticAt ℂ _ 0
    split_ifs with h
    exacts [hf k h.1 h.2, analyticAt_const]⟩

private theorem eval_analytic_hahn_series {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) (t : ℂ) :
    analytic_eval_ring_hom_taylor_series_algebra t (analytic_function_to_hahn_series f p hf k) = f k t := by
  show (if 0 < k ∧ k < p then f k else 0) t = f k t
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem hahn_series_from_analytic_is_power_series {f : ℕ → ℂ → ℂ} {p : ℕ}
    (hf : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0) {k : ℕ} (h1 : 0 < k) (h2 : k < p) :
    analytic_to_laurent_series_ring_hom (analytic_function_to_hahn_series f p hf k) = HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series (f k)) := by
  show HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series (if 0 < k ∧ k < p then f k else 0)) = _
  rw [ite_eq_left_iff.2 (fun h ↦ (h ⟨h1, h2⟩).elim)]

private theorem division_polynomial_congruence {R : Type} [CommRing R] (a b e : R) {x x' : ℕ → R} {p : ℕ}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = x' k) :
    point_multiplication_numerator a b x e p = point_multiplication_numerator a b x' e p := by
  unfold point_multiplication_numerator
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k hk], Finset.prod_congr rfl fun k hk ↦ by rw [h k hk]]

private theorem nonsingular_point_with_order_ge3_has_nonzero_y {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) {x y : F} (h : W.toAffine.Nonsingular x y) {p : ℕ}
    (hP : addOrderOf (Affine.Point.some x y h) = p) (hp : 3 ≤ p) : y ≠ 0 := by
  intro hy0
  have hneg : y = W.toAffine.negY x y := by simp [Affine.negY, h₁, h₃, hy0]
  have h2 : 2 • Affine.Point.some x y h = 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_eq hneg]
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hP] at hd
  have := Nat.le_of_dvd two_pos hd
  omega

private theorem x_double_scalar_vanishes_short_weierstrass {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h2 : (2 : F) ≠ 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    addition_x_numerator W.a₄ W.a₆ (P.xRep 0) ((2 • P).xRep 0) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have := (doubling_x_coord_zero_for_short_curve h₁ h₂ h₃ h2 h (nonsingular_point_with_order_ge3_has_nonzero_y h₁ h₃ h hP hp)).2
    simpa only [Affine.Point.xRep_some, Matrix.cons_val_zero] using this

private theorem x_coord_cubed_plus_linear_nonzero {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point}
    {p : ℕ} (hP : addOrderOf P = p) (hp : 3 ≤ p) :
    P.xRep 0 ^ 3 + W.a₄ * P.xRep 0 + W.a₆ ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exfalso
    have h0 : addOrderOf (0 : W.toAffine.Point) = p := hP
    rw [addOrderOf_zero] at h0
    omega
  · have hy := nonsingular_point_with_order_ge3_has_nonzero_y h₁ h₃ h hP hp
    have e := (W.toAffine.equation_iff x y).1 h.1
    simp only [h₁, h₂, h₃] at e
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    intro h0
    apply hy
    have : y ^ 2 = 0 := by linear_combination e + h0
    exact pow_eq_zero_iff two_ne_zero |>.1 this

private theorem x_triple_scalar_vanishes_short_weierstrass {F : Type} [Field F] {W : WeierstrassCurve F}
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) {P : W.toAffine.Point} {p k : ℕ}
    (hP : addOrderOf P = p) (hk : 2 ≤ k) (hkp : k + 2 ≤ p) :
    addition_x_relation W.a₄ W.a₆ ((k • P).xRep 0) (P.xRep 0) (((k + 1) • P).xRep 0)
      (((k - 1) • P).xRep 0) = 0 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, addOrderOf_zero] at hP
    omega
  have build_W_prime_M_F_from_E : k • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h := (addition_x_relation_vanishes h₁ h₂ h₃ build_W_prime_M_F_from_E hP0 (multiple_x_coord_differs_from_base hP hk hkp)).2
  have hs : k • P = (k - 1) • P + P := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
  rw [← succ_nsmul] at h
  rwa [show k • P - P = (k - 1) • P by rw [hs, add_sub_cancel_right]] at h

private theorem x_neg_P_equals_x_P {F : Type} [Field F] {W : WeierstrassCurve F}
    {P : W.toAffine.Point} {p : ℕ} (hP : addOrderOf P = p) (hp : 1 ≤ p) :
    ((p - 1) • P).xRep 0 = P.xRep 0 := by
  have h : (p - 1) • P + P = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, ← hP, addOrderOf_nsmul_eq_zero]
  rw [eq_neg_of_add_eq_zero_left h, Affine.Point.xRep_neg]

theorem analytic_family_convergence_main_result : analytic_family_convergence := by
  intro j₀ p T f sieve_bound hp p_ge_five hT hf
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ k, 0 < k → k < p → AnalyticAt ℂ (f k) 0 := fun k h1 h2 ↦ (hf k h1 h2).1
  set X := analytic_function_to_hahn_series f p bilinear_form_add_left_pointwise_product_bilinear_shift with h_ratio_quantity_eq
  set A := twist_a4_coefficient j₀ with ha_def_2
  set B := twist_a6_coefficient j₀ with b_def
  set D : analytic_at_zero_subring_taylor_series_algebra := -16 * (4 * A ^ 3 + 27 * B ^ 2) with hd_def
  have hsL := short_weierstrass_coefficients_zero j₀ (HahnSeries.single 1 1 : LaurentSeries ℂ)
  have hs := fun t : ℂ ↦ short_weierstrass_coefficients_zero j₀ t
  have h_extra_19 : ∀ t, analytic_eval_ring_hom_taylor_series_algebra t A = (weierstrass_curve_j0_t j₀ t).a₄ := eval_twist_a4_matches_twisted_curve j₀
  have hBt : ∀ t, analytic_eval_ring_hom_taylor_series_algebra t B = (weierstrass_curve_j0_t j₀ t).a₆ := eval_twist_a6_matches_twisted_curve j₀
  have h_diff_det_2 : ∀ t, analytic_eval_ring_hom_taylor_series_algebra t D = (weierstrass_curve_j0_t j₀ t).Δ := by
    intro t
    rw [short_weierstrass_discriminant (hs t).1 (hs t).2.1 (hs t).2.2, ← h_extra_19, ← hBt]
    simp [hd_def, map_ofNat]
  have hD0 : analytic_eval_ring_hom_taylor_series_algebra 0 D ≠ 0 := by
    rw [h_diff_det_2, short_weierstrass_discriminant (hs 0).1 (hs 0).2.1 (hs 0).2.2]
    rcases sieve_bound with h | h <;> simp [h, weierstrass_curve_j0_t]
  set E := analytic_inv_taylor_series_algebra D hD0 with h_e_def_2
  have deriv_integrable : ∀ k, 0 < k → k < p → analytic_to_laurent_series_ring_hom (X k) = (k • T).xRep 0 := fun k h1 h2 ↦ by
    rw [h_ratio_quantity_eq, hahn_series_from_analytic_is_power_series bilinear_form_add_left_pointwise_product_bilinear_shift h1 h2, (hf k h1 h2).2]
  have fderiv_input : ∀ k, 0 < k → k < p → ∀ t, analytic_eval_ring_hom_taylor_series_algebra t (X k) = f k t := fun k h1 h2 t ↦
    eval_analytic_hahn_series bilinear_form_add_left_pointwise_product_bilinear_shift h1 h2 t
  have a_jl_decomposition : analytic_to_laurent_series_ring_hom A = (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).a₄ := hahn_series_of_twist_a4 j₀
  have h_alg_indep_basis : analytic_to_laurent_series_ring_hom B = (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).a₆ := hahn_series_of_twist_a6 j₀
  have hDL : analytic_to_laurent_series_ring_hom D = (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).Δ := by
    rw [short_weierstrass_discriminant hsL.1 hsL.2.1 hsL.2.2]
    simp [hd_def, a_jl_decomposition, h_alg_indep_basis, map_ofNat]
  have h_etale_field : analytic_to_laurent_series_ring_hom E = (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).Δ⁻¹ := by rw [h_e_def_2, analytic_inv_laurent_series, hDL]
  have hp1 : 0 < 1 := one_pos
  have h_diag_neq_p : 1 < p := by omega
  have h_one_in_sup : T.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series (f 1)) := by
    have := (hf 1 hp1 h_diag_neq_p).2
    rwa [one_nsmul] at this
  obtain ⟨T₀, hT₀, main_result_snd⟩ := main_result_reduction_to_zero_j_invariant ℂ j₀ p T (artin_exponential_series (f 1)) hp p_ge_five hT h_one_in_sup
  have hx0 : ∀ k, 0 < k → k < p → (k • T₀).xRep 0 = f k 0 := by
    intro k h1 h2
    obtain ⟨x, hx, hc⟩ := main_result_snd k h1 h2
    rw [(hf k h1 h2).2] at hx
    rw [← hc, ← HahnSeries.ofPowerSeries_injective hx, constant_coeff_equals_f_zero]
  have hL2 : (2 : LaurentSeries ℂ) ≠ 0 := by
    have h := (map_ne_zero_iff (HahnSeries.C (Γ := ℤ) (R := ℂ)) HahnSeries.C_injective).2
      (two_ne_zero : (2 : ℂ) ≠ 0)
    rwa [map_ofNat] at h
  have d_hyp : ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t (addition_x_numerator A B (X 1) (X 2)) = 0 := by
    refine laurent_series_zero_implies_vanish ?_
    rw [addition_x_numerator_ring_hom, a_jl_decomposition, h_alg_indep_basis, deriv_integrable 1 hp1 h_diag_neq_p, deriv_integrable 2 two_pos (by omega), one_nsmul]
    exact x_double_scalar_vanishes_short_weierstrass hsL.1 hsL.2.1 hsL.2.2 hL2 hT (by omega)
  have hsG : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2),
      analytic_eval_ring_hom_taylor_series_algebra t (addition_x_relation A B (X k) (X 1) (X (k + 1)) (X (k - 1))) = 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ laurent_series_zero_implies_vanish ?_
    obtain ⟨from_membership, transfer_prop_a⟩ := Finset.mem_Icc.1 hk
    rw [addition_x_relation_ring_hom, a_jl_decomposition, h_alg_indep_basis, deriv_integrable k (by omega) (by omega), deriv_integrable 1 hp1 h_diag_neq_p,
      deriv_integrable (k + 1) (by omega) (by omega), deriv_integrable (k - 1) (by omega) (by omega), one_nsmul]
    exact x_triple_scalar_vanishes_short_weierstrass hsL.1 hsL.2.1 hsL.2.2 hT from_membership (by omega)
  have rat_smul_apply : ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t (X (p - 1) - X 1) = 0 := by
    refine laurent_series_zero_implies_vanish ?_
    rw [map_sub, deriv_integrable (p - 1) (by omega) (by omega), deriv_integrable 1 hp1 h_diag_neq_p, one_nsmul,
      x_neg_P_equals_x_P hT (by omega), sub_self]
  have box_extension_bound : ∀ g : analytic_at_zero_subring_taylor_series_algebra, analytic_eval_ring_hom_taylor_series_algebra 0 g ≠ 0 → ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t g ≠ 0 :=
    fun g hg ↦ (analytic_at_zero_subring_coe g).continuousAt.eventually_ne hg
  have h_eventually_nonzero : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ∈ Finset.Icc 2 (p - 2), analytic_eval_ring_hom_taylor_series_algebra t (X k - X 1) ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun k hk ↦ box_extension_bound _ ?_
    obtain ⟨from_membership, transfer_prop_a⟩ := Finset.mem_Icc.1 hk
    rw [map_sub, fderiv_input k (by omega) (by omega), fderiv_input 1 hp1 h_diag_neq_p, ← hx0 k (by omega) (by omega),
      ← hx0 1 hp1 h_diag_neq_p, one_nsmul, sub_ne_zero]
    exact multiple_x_coord_differs_from_base hT₀ from_membership (by omega)
  have power_series_homogenized_eval : ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t (X 1 ^ 3 + A * X 1 + B) ≠ 0 := by
    refine box_extension_bound _ ?_
    have hs0 := hs 0
    simp only [map_add, map_mul, map_pow, fderiv_input 1 hp1 h_diag_neq_p, h_extra_19, hBt, ← hx0 1 hp1 h_diag_neq_p, one_nsmul]
    exact x_coord_cubed_plus_linear_nonzero hs0.1 hs0.2.1 hs0.2.2 hT₀ (by omega)
  have h_remaining_8 : ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t D ≠ 0 := box_extension_bound D hD0
  let y : ℂ → ℂ := fun t ↦ Classical.choose
    (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (weierstrass_curve_j0_t j₀ t).a₄ * f 1 t + (weierstrass_curve_j0_t j₀ t).a₆))
  have hy : ∀ t, f 1 t ^ 3 + (weierstrass_curve_j0_t j₀ t).a₄ * f 1 t + (weierstrass_curve_j0_t j₀ t).a₆ = y t * y t :=
    fun t ↦ Classical.choose_spec
      (IsAlgClosed.exists_eq_mul_self (f 1 t ^ 3 + (weierstrass_curve_j0_t j₀ t).a₄ * f 1 t + (weierstrass_curve_j0_t j₀ t).a₆))
  let S : (t : ℂ) → (weierstrass_curve_j0_t j₀ t).toAffine.Point := fun t ↦
    if h : (weierstrass_curve_j0_t j₀ t).toAffine.Nonsingular (f 1 t) (y t) then Affine.Point.some _ _ h else 0
  set J : analytic_at_zero_subring_taylor_series_algebra := (-48 * A) ^ 3 * E with def_j_eq
  have left_kernel_of_one_minus_eps : (fun t : ℂ ↦ j_invariant_variant (weierstrass_curve_j0_t j₀ t)) = (J : ℂ → ℂ) := by
    funext t
    show _ = analytic_eval_ring_hom_taylor_series_algebra t J
    rw [j_invariant_variant, short_weierstrass_c4 (hs t).1 (hs t).2.1 (hs t).2.2, div_eq_mul_inv, def_j_eq, map_mul, map_pow,
      map_mul, h_e_def_2, analytic_inv_eval, h_diff_det_2, h_extra_19]
    simp [map_ofNat]
  refine ⟨(point_multiplication_numerator A B X E p : analytic_at_zero_subring_taylor_series_algebra), S, analytic_at_zero_subring_coe _, ?_, ?_, ?_, ?_,
    ?_⟩
  · show analytic_to_laurent_series_ring_hom _ = _
    rw [point_multiplication_numerator_ring_hom, a_jl_decomposition, h_alg_indep_basis, h_etale_field, point_multiplication_formula hsL.1 hsL.2.1 hsL.2.2 (by omega) T]
    refine division_polynomial_congruence _ _ _ fun k hk ↦ ?_
    obtain ⟨from_membership, transfer_prop_a⟩ := Finset.mem_Ico.1 hk
    exact deriv_integrable k (by omega) transfer_prop_a
  · rw [left_kernel_of_one_minus_eps]
    exact analytic_at_zero_subring_coe J
  · rw [left_kernel_of_one_minus_eps]
    show analytic_to_laurent_series_ring_hom J = _
    rw [def_j_eq, map_mul, map_pow, map_mul, h_etale_field, a_jl_decomposition, j_invariant_variant, short_weierstrass_c4 hsL.1 hsL.2.1 hsL.2.2,
      div_eq_mul_inv]
    simp [map_ofNat]
  · filter_upwards [nhdsWithin_le_nhds h_remaining_8, self_mem_nhdsWithin] with t hΔ ht
    rw [h_diff_det_2] at hΔ
    have height_of_finite_family_nonneg : t ≠ 0 := ht
    intro h
    rw [j_invariant_variant, div_eq_iff hΔ, short_weierstrass_c4 (hs t).1 (hs t).2.1 (hs t).2.2,
      short_weierstrass_discriminant (hs t).1 (hs t).2.1 (hs t).2.2] at h
    rcases sieve_bound with hj | hj <;> simp [hj, weierstrass_curve_j0_t] at h
    · exact height_of_finite_family_nonneg h
    · exact height_of_finite_family_nonneg (pow_eq_zero_iff two_ne_zero |>.1
        (by linear_combination (1 / 2176782336 : ℂ) * h))
  · filter_upwards [d_hyp, hsG, rat_smul_apply, h_eventually_nonzero, power_series_homogenized_eval, h_remaining_8] with t h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
    rw [addition_x_numerator_ring_hom, h_extra_19, hBt, fderiv_input 1 hp1 h_diag_neq_p, fderiv_input 2 two_pos (by omega)] at h1
    have h2' : ∀ k ∈ Finset.Icc 2 (p - 2), addition_x_relation (weierstrass_curve_j0_t j₀ t).a₄ (weierstrass_curve_j0_t j₀ t).a₆
        (f k t) (f 1 t) (f (k + 1) t) (f (k - 1) t) = 0 := fun k hk ↦ by
      obtain ⟨from_membership, transfer_prop_a⟩ := Finset.mem_Icc.1 hk
      have := h2 k hk
      rwa [addition_x_relation_ring_hom, h_extra_19, hBt, fderiv_input k (by omega) (by omega), fderiv_input 1 hp1 h_diag_neq_p,
        fderiv_input (k + 1) (by omega) (by omega), fderiv_input (k - 1) (by omega) (by omega)] at this
    rw [map_sub, fderiv_input (p - 1) (by omega) (by omega), fderiv_input 1 hp1 h_diag_neq_p, sub_eq_zero] at h3
    have h_a4_ne_zero : ∀ k ∈ Finset.Icc 2 (p - 2), f k t ≠ f 1 t := fun k hk ↦ by
      obtain ⟨from_membership, transfer_prop_a⟩ := Finset.mem_Icc.1 hk
      have := h4 k hk
      rwa [map_sub, fderiv_input k (by omega) (by omega), fderiv_input 1 hp1 h_diag_neq_p, sub_ne_zero] at this
    rw [map_add, map_add, map_mul, map_pow, fderiv_input 1 hp1 h_diag_neq_p, h_extra_19, hBt] at h5
    rw [h_diff_det_2] at reduction_coordinate_height_dichotomy
    have specialization_transfer_preservation_polynomial_evaluation_and_n : y t ≠ 0 := by
      intro h0
      apply h5
      rw [hy t, h0, mul_zero]
    have hns : (weierstrass_curve_j0_t j₀ t).toAffine.Nonsingular (f 1 t) (y t) := by
      refine ((weierstrass_curve_j0_t j₀ t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero reduction_coordinate_height_dichotomy).1 ?_
      rw [Affine.equation_iff]
      simp only [(hs t).1, (hs t).2.1, (hs t).2.2]
      linear_combination (-1 : ℂ) * hy t
    have hSt : S t = Affine.Point.some _ _ hns := by simp [S, hns]
    obtain ⟨add_order_eq_n, hmul⟩ := point_order_p_from_x_sequence (hs t).1 (hs t).2.1 (hs t).2.2 hp p_ge_five
      (fun k ↦ f k t) hns specialization_transfer_preservation_polynomial_evaluation_and_n h1 h2' h_a4_ne_zero h3
    rw [hSt]
    refine ⟨add_order_eq_n, ?_, hmul⟩
    show analytic_eval_ring_hom_taylor_series_algebra t (point_multiplication_numerator A B X E p) = _
    rw [point_multiplication_numerator_ring_hom, point_multiplication_formula (hs t).1 (hs t).2.1 (hs t).2.2 (by omega), h_e_def_2,
      analytic_inv_eval, h_diff_det_2, h_extra_19, hBt]
    refine division_polynomial_congruence _ _ _ fun k hk ↦ ?_
    obtain ⟨from_membership, transfer_prop_a⟩ := Finset.mem_Ico.1 hk
    rw [fderiv_input k (by omega) transfer_prop_a, hmul k (by omega) transfer_prop_a]

end valuation_height_bounds_4
