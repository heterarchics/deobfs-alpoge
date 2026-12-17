import Mathlib
import Proofs.isogeny_rational_function_weierstrass
import Proofs.place_height_bounds
import Proofs.height_field_extension

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.V.torsion_absolute_value_bounds

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma poly_f_eval (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma poly_f_derivative_eval (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x + l := by
  simp [f, a_le_t_minus_invR_times_J_t_eq_one, derivative_mul]
  ring

lemma ncard_le_bound (l : F) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (nonzero_points_set l C).ncard ≤ prime_exponent_existence l C := by
  unfold prime_exponent_existence
  calc (nonzero_points_set l C).ncard ≤ (C : Set (augmented_label l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma nonzero_points_finite (l : F) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (nonzero_points_set l C).Finite :=
  (Set.toFinite (C : Set (augmented_label l).toAffine.Point)).sdiff

lemma positive_torsion_absolute_value_bounds (l : F) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] : 0 < prime_exponent_existence l C :=
  Nat.card_pos

lemma scalar_annihilates_point (l : F) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    {T : (augmented_label l).toAffine.Point} (hT : T ∈ C) : prime_exponent_existence l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma absval_finite_sum_bound (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma absval_nonarchimedean_sum_bound (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma absval_nonarchimedean_add (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma absval_nonarchimedean_sub (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact absval_nonarchimedean_add w hna ha (by rwa [AbsoluteValue.map_neg])

lemma absval_mul_bound (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma absval_pow_bound (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma absval_nat_mul_le_of_nat_bounded (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma absval_nat_mul_le (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def torsion_point_valuation_bound_torsion_absolute_value_bounds : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation saturation_set Γ₀) (l : saturation_set), l ≠ 0 → l ≠ 1 →
    ∀ (T : (augmented_label l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (witt_index_inr_inr_inr_inl T) * v (n : saturation_set) ^ 2 ≤ max 1 (v l)

def torsion_point_complex_norm_bound : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (augmented_label l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖witt_index_inr_inr_inr_inl T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section valuation_transfer_main

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def finite_place_to_valuation_nnreal (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma finite_place_valuation_coe_eq (w : FinitePlace F) (x : F) : ((finite_place_to_valuation_nnreal w x : NNReal) : ℝ) = w x := rfl

lemma finite_place_torsion_bound (hC : torsion_point_valuation_bound_torsion_absolute_value_bounds) (w : FinitePlace F) {l : F} (h_last_bound_4 : l ≠ 0) (l_ne_one : l ≠ 1)
    {T : (augmented_label l).toAffine.Point} {n : ℕ} (hn : 0 < n) (norm_eq_self_2 : n • T = 0) (hT : T ≠ 0) :
    w (witt_index_inr_inr_inr_inl T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (finite_place_to_valuation_nnreal w) l h_last_bound_4 l_ne_one T n hn norm_eq_self_2 hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, finite_place_valuation_coe_eq] at h
  exact h

lemma induced_hom {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, witt_index_inr_inr_inr_inl T' = witt_index_inr_inr_inr_inl T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma torsion_x_coord_algebra_map (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (augmented_label l).toAffine.Point) : witt_index_inr_inr_inr_inl (quarter_min l L T) = algebraMap F L (witt_index_inr_inr_inr_inl T) := by
  cases T with
  | zero => simp [witt_index_inr_inr_inr_inl, quarter_min]; rfl
  | some x y h => rfl

lemma torsion_nonzero_preserved_under_algebra_map (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (augmented_label l).toAffine.Point} (hT : T ≠ 0) : quarter_min l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma infinite_place_torsion_bound (hC : torsion_point_complex_norm_bound) (w : InfinitePlace F) {l : F} (h_last_bound_4 : l ≠ 0) (l_ne_one : l ≠ 1)
    {T : (augmented_label l).toAffine.Point} {n : ℕ} (hn : 0 < n) (norm_eq_self_2 : n • T = 0) (hT : T ≠ 0) :
    w (witt_index_inr_inr_inr_inl T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (augmented_label l).baseChange ℂ = augmented_label (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, augmented_label, a_le_t_minus_invR_times_J_t_eq_one,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := induced_hom hE (quarter_min l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr h_last_bound_4
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply l_ne_one
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • quarter_min l ℂ T = 0 := by rw [← map_nsmul, norm_eq_self_2, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (torsion_nonzero_preserved_under_algebra_map l ℂ hT))
  rw [hx', torsion_x_coord_algebra_map, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end valuation_transfer_main

section separating_tuple

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (augmented_label l).toAffine.Point)

lemma theta_projection_eigenvalue (hn : (prime_exponent_existence l C : F) ≠ 0) :
    P l C = (a_le_t_minus_invR_times_J_t_eq_one l - 3 * sum_x_coords l C) * (3 * (prime_exponent_existence l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma q_formula_explicit_invariants (hn : (prime_exponent_existence l C : F) ≠ 0) :
    Q l C = (a_le_t_minus_invR_times_J_t_eq_one l ^ 2 - 3 * (l - 5 * sum_deriv_f_eval l C)) * ((3 * (prime_exponent_existence l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma r_formula_explicit_invariants (hn : (prime_exponent_existence l C : F) ≠ 0) :
    R l C = (2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3 - 9 * (a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C)) -
        27 * (4 * (a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C) + 7 * auxiliary_main l C)) * (6 * (prime_exponent_existence l C : F))⁻¹ *
        ((3 * (prime_exponent_existence l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end separating_tuple

section h_section_53

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma pqr_absolute_value_bounds (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ nonzero_points_set l C, w (witt_index_inr_inr_inr_inl T) ≤ X)
    (h_arith_eq : w ((3 * (prime_exponent_existence l C : F))⁻¹) ≤ ι) (h_sixth_inverse_le : w ((6 * (prime_exponent_existence l C : F))⁻¹) ≤ ι)
    (quadratic_form_real_part_nonnegativity : (prime_exponent_existence l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have w_of_EE_identity : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have main_implication_one_holds_number_theoretic_transfer : w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ X := by
    unfold a_le_t_minus_invR_times_J_t_eq_one
    rw [AbsoluteValue.map_neg]
    exact absval_nonarchimedean_add w hna w_of_EE_identity hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ nonzero_points_set l C, w ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) ≤ X ^ 2 := by
    intro T hT
    have h_prod_ne_zero := hx T hT
    rw [poly_f_derivative_eval]
    refine absval_nonarchimedean_add w hna (absval_nonarchimedean_add w hna ?_ ?_) (hl.trans hX2)
    · exact absval_nat_mul_le_of_nat_bounded w hint 3 (absval_pow_bound w h_prod_ne_zero 2)
    · exact (absval_mul_bound w (absval_nat_mul_le_of_nat_bounded w hint 2 main_implication_one_holds_number_theoretic_transfer) h_prod_ne_zero h_log_height_nonneg_3).trans_eq (by ring)
  have hf : ∀ T ∈ nonzero_points_set l C, w ((f l).eval (witt_index_inr_inr_inr_inl T)) ≤ X ^ 3 := by
    intro T hT
    have h_prod_ne_zero := hx T hT
    rw [poly_f_eval]
    exact (absval_mul_bound w (absval_mul_bound w h_prod_ne_zero (absval_nonarchimedean_sub w hna h_prod_ne_zero w_of_EE_identity) h_log_height_nonneg_3) (absval_nonarchimedean_sub w hna h_prod_ne_zero hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ nonzero_points_set l C,
      w (2 * (f l).eval (witt_index_inr_inr_inr_inl T) + witt_index_inr_inr_inr_inl T * (derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) ≤ X ^ 3 := by
    intro T hT
    refine absval_nonarchimedean_add w hna (absval_nat_mul_le_of_nat_bounded w hint 2 (hf T hT)) ?_
    exact (absval_mul_bound w (hx T hT) (hf' T hT) h_log_height_nonneg_3).trans_eq (by ring)
  have hsx : w (sum_x_coords l C) ≤ X := absval_nonarchimedean_sum_bound w hna (nonzero_points_finite l C) _ X h_log_height_nonneg_3 hx
  have main_hypothesis_bundle_instance : w (sum_deriv_f_eval l C) ≤ X ^ 2 :=
    absval_nonarchimedean_sum_bound w hna (nonzero_points_finite l C) _ _ (by positivity) hf'
  have height_of_pair_u_one : w (auxiliary_main l C) ≤ X ^ 3 :=
    absval_nonarchimedean_sum_bound w hna (nonzero_points_finite l C) _ _ (by positivity) ht
  have h_norm_bound_18 : w (l - 5 * sum_deriv_f_eval l C) ≤ X ^ 2 := absval_nonarchimedean_sub w hna (hl.trans hX2) (absval_nat_mul_le_of_nat_bounded w hint 5 main_hypothesis_bundle_instance)
  refine ⟨?_, ?_, ?_⟩
  · rw [theta_projection_eigenvalue l C quadratic_form_real_part_nonnegativity]
    refine absval_nonarchimedean_add w hna (absval_mul_bound w (absval_nonarchimedean_sub w hna main_implication_one_holds_number_theoretic_transfer (absval_nat_mul_le_of_nat_bounded w hint 3 hsx)) h_arith_eq h_log_height_nonneg_3) ?_
    exact hl.trans (le_mul_of_one_le_right h_log_height_nonneg_3 hι)
  · rw [q_formula_explicit_invariants l C quadratic_form_real_part_nonnegativity]
    exact absval_mul_bound w (absval_nonarchimedean_sub w hna (absval_pow_bound w main_implication_one_holds_number_theoretic_transfer 2) (absval_nat_mul_le_of_nat_bounded w hint 3 h_norm_bound_18))
      (absval_pow_bound w h_arith_eq 2) (by positivity)
  · rw [r_formula_explicit_invariants l C quadratic_form_real_part_nonnegativity]
    have e1 : w (2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3) ≤ X ^ 3 := absval_nat_mul_le_of_nat_bounded w hint 2 (absval_pow_bound w main_implication_one_holds_number_theoretic_transfer 3)
    have e2 : w (9 * (a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C))) ≤ X ^ 3 :=
      absval_nat_mul_le_of_nat_bounded w hint 9 ((absval_mul_bound w main_implication_one_holds_number_theoretic_transfer h_norm_bound_18 h_log_height_nonneg_3).trans_eq (by ring))
    have g_inverse_lipschitz : w (27 * (4 * (a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C) + 7 * auxiliary_main l C)) ≤ X ^ 3 :=
      absval_nat_mul_le_of_nat_bounded w hint 27 (absval_nonarchimedean_add w hna (absval_nat_mul_le_of_nat_bounded w hint 4
        ((absval_mul_bound w main_implication_one_holds_number_theoretic_transfer main_hypothesis_bundle_instance h_log_height_nonneg_3).trans_eq (by ring))) (absval_nat_mul_le_of_nat_bounded w hint 7 height_of_pair_u_one))
    have hA := absval_nonarchimedean_sub w hna (absval_nonarchimedean_sub w hna e1 e2) g_inverse_lipschitz
    exact (absval_mul_bound w (absval_mul_bound w hA h_sixth_inverse_le (by positivity)) (absval_pow_bound w h_arith_eq 2)
      (by positivity)).trans_eq (by ring)

end h_section_53

section section_block_6

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma absval_nat_mul_eq_mul (w : AbsoluteValue F ℝ) (logHeight_nat_bound : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, logHeight_nat_bound]

lemma absval_sub_triangle_ineq (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma absval_P_Q_R_bounds (w : AbsoluteValue F ℝ) (logHeight_nat_bound : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ nonzero_points_set l C, w (witt_index_inr_inr_inr_inl T) ≤ X) (quadratic_form_real_part_nonnegativity : (prime_exponent_existence l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (prime_exponent_existence l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (positive_torsion_absolute_value_bounds l C)
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_x_cubed_le : X ^ 2 ≤ X ^ 3 := by nlinarith
  have h_x2_le_nx2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have h_cubic_bound_9 : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have h_eval_eq_one : w (prime_exponent_existence l C : F) = N := logHeight_nat_bound _
  have hcard : ((nonzero_points_set l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_le_bound l C
  have hsum : ∀ (g : (augmented_label l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ nonzero_points_set l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ nonzero_points_set l C, g T) ≤ N * B := fun g B hB h =>
    (absval_finite_sum_bound w (nonzero_points_finite l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have main_implication_one_holds_number_theoretic_transfer : w (a_le_t_minus_invR_times_J_t_eq_one l) ≤ 2 * X := by
    unfold a_le_t_minus_invR_times_J_t_eq_one
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ nonzero_points_set l C, w ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have h_prod_ne_zero := hx T hT
    rw [poly_f_derivative_eval]
    have e1 := w.add_le (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T) l
    have e2 := w.add_le (3 * witt_index_inr_inr_inr_inl T ^ 2) (2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T)
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 3, map_mul, absval_nat_mul_eq_mul w logHeight_nat_bound 2, map_pow] at e2
    have p1 : w (witt_index_inr_inr_inr_inl T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) h_prod_ne_zero 2
    have p2 : w (a_le_t_minus_invR_times_J_t_eq_one l) * w (witt_index_inr_inr_inr_inl T) ≤ (2 * X) * X := mul_le_mul main_implication_one_holds_number_theoretic_transfer h_prod_ne_zero (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ nonzero_points_set l C, w ((f l).eval (witt_index_inr_inr_inr_inl T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have h_prod_ne_zero := hx T hT
    rw [poly_f_eval]
    have q_bracket_bound : w (witt_index_inr_inr_inr_inl T - 1) ≤ 2 * X := by
      have := absval_sub_triangle_ineq w (witt_index_inr_inr_inr_inl T) 1
      rw [map_one] at this
      linarith
    have pm_identity : w (witt_index_inr_inr_inr_inl T - l) ≤ 2 * X := by
      have := absval_sub_triangle_ineq w (witt_index_inr_inr_inr_inl T) l
      linarith
    exact (absval_mul_bound w (absval_mul_bound w h_prod_ne_zero q_bracket_bound h_log_height_nonneg_3) pm_identity (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ nonzero_points_set l C,
      w (2 * (f l).eval (witt_index_inr_inr_inr_inl T) + witt_index_inr_inr_inr_inl T * (derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (witt_index_inr_inr_inr_inl T)) (witt_index_inr_inr_inr_inl T * (derivative (f l)).eval (witt_index_inr_inr_inr_inl T))
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) h_log_height_nonneg_3
    have := hf T hT
    nlinarith
  have hsx : w (sum_x_coords l C) ≤ N * X := hsum _ X h_log_height_nonneg_3 hx
  have main_hypothesis_bundle_instance : w (sum_deriv_f_eval l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have height_of_pair_u_one : w (auxiliary_main l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (prime_exponent_existence l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, absval_nat_mul_eq_mul w logHeight_nat_bound 3, h_eval_eq_one]
  have reduction_coordinate_height_dichotomy : w ((6 * (prime_exponent_existence l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, absval_nat_mul_eq_mul w logHeight_nat_bound 6, h_eval_eq_one]
  have h_norm_bound_18 : w (l - 5 * sum_deriv_f_eval l C) ≤ X + 40 * N * X ^ 2 := by
    have := absval_sub_triangle_ineq w l (5 * sum_deriv_f_eval l C)
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [theta_projection_eigenvalue l C quadratic_form_real_part_nonnegativity]
    have e1 := w.add_le ((a_le_t_minus_invR_times_J_t_eq_one l - 3 * sum_x_coords l C) * (3 * (prime_exponent_existence l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := absval_sub_triangle_ineq w (a_le_t_minus_invR_times_J_t_eq_one l) (3 * sum_x_coords l C)
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 3] at e2
    have g_inverse_lipschitz : w (a_le_t_minus_invR_times_J_t_eq_one l - 3 * sum_x_coords l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [q_formula_explicit_invariants l C quadratic_form_real_part_nonnegativity, map_mul, map_pow, h3]
    have e1 := absval_sub_triangle_ineq w (a_le_t_minus_invR_times_J_t_eq_one l ^ 2) (3 * (l - 5 * sum_deriv_f_eval l C))
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 3, map_pow] at e1
    have p1 : w (a_le_t_minus_invR_times_J_t_eq_one l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) main_implication_one_holds_number_theoretic_transfer 2
    have e2 : w (a_le_t_minus_invR_times_J_t_eq_one l ^ 2 - 3 * (l - 5 * sum_deriv_f_eval l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have g_inverse_lipschitz : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := g_inverse_lipschitz
  · rw [r_formula_explicit_invariants l C quadratic_form_real_part_nonnegativity, map_mul, map_mul, map_pow, h3, reduction_coordinate_height_dichotomy]
    have e1 := absval_sub_triangle_ineq w (2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3 - 9 * (a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C)))
      (27 * (4 * (a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C) + 7 * auxiliary_main l C))
    have e2 := absval_sub_triangle_ineq w (2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3) (9 * (a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C)))
    have g_inverse_lipschitz := w.add_le (4 * (a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C)) (7 * auxiliary_main l C)
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 27] at e1
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 2, absval_nat_mul_eq_mul w logHeight_nat_bound 9, map_pow, map_mul] at e2
    rw [absval_nat_mul_eq_mul w logHeight_nat_bound 4, absval_nat_mul_eq_mul w logHeight_nat_bound 7, map_mul] at g_inverse_lipschitz
    have p1 : w (a_le_t_minus_invR_times_J_t_eq_one l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) main_implication_one_holds_number_theoretic_transfer 3
    have p2 : w (a_le_t_minus_invR_times_J_t_eq_one l) * w (l - 5 * sum_deriv_f_eval l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul main_implication_one_holds_number_theoretic_transfer h_norm_bound_18 (w.nonneg _) (by positivity)
    have two_pow_le_ack_three : w (a_le_t_minus_invR_times_J_t_eq_one l) * w (sum_deriv_f_eval l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul main_implication_one_holds_number_theoretic_transfer main_hypothesis_bundle_instance (w.nonneg _) (by positivity)
    have eventually_property_c_at_top : w (2 * a_le_t_minus_invR_times_J_t_eq_one l ^ 3 - 9 * (a_le_t_minus_invR_times_J_t_eq_one l * (l - 5 * sum_deriv_f_eval l C)) -
        27 * (4 * (a_le_t_minus_invR_times_J_t_eq_one l * sum_deriv_f_eval l C) + 7 * auxiliary_main l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have bounded_height_and_index_main_implication : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := bounded_height_and_index_main_implication

end section_block_6

section section_start_12

lemma log_six_linear_bound (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (log_approx_bound_2 : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have pow_k_eq_16 : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [pow_k_eq_16]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul log_approx_bound_2 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma log_bound_K_n_pow_e_2 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (log_approx_bound_2 : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have pow_k_eq_16 : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [pow_k_eq_16]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul log_approx_bound_2 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma finite_place_nat_le_one_torsion_absolute_value_bounds (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using elliptic_torsion_conjecture.G.height_and_place_bounds.finite_place_int_le_one_height_and_place_bounds_3 v (k : ℤ)

lemma logHeight1_a_bound (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have h_derived_series_le : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h_derived_series_le]
  linarith

theorem main_theorem_under_hypotheses_torsion_absolute_value_bounds (h_proportionality : torsion_point_valuation_bound_torsion_absolute_value_bounds) (h_divisibility_3 : torsion_point_complex_norm_bound) : height_bound_inequality_elliptic_main_results := by
  intro F _ _ _ l h_last_bound_4 l_ne_one C _
  have hn : 0 < prime_exponent_existence l C := positive_torsion_absolute_value_bounds l C
  have quadratic_form_real_part_nonnegativity : (prime_exponent_existence l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (prime_exponent_existence l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (prime_exponent_existence l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (prime_exponent_existence l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * prime_exponent_existence l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * prime_exponent_existence l C : ℕ) : F) = 6 * (prime_exponent_existence l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (prime_exponent_existence l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (prime_exponent_existence l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) quadratic_form_real_part_nonnegativity)
    have hnpos : 0 < v (prime_exponent_existence l C : F) := FinitePlace.pos_iff.mpr quadratic_form_real_part_nonnegativity
    have h_v_pos : 0 < v (3 * (prime_exponent_existence l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) quadratic_form_real_part_nonnegativity)
    have h_analyticity_param : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := finite_place_nat_le_one_torsion_absolute_value_bounds v (6 * prime_exponent_existence l C)
      push_cast at this
      exact this
    have val_ineq_base_change : v (6 * (prime_exponent_existence l C : F)) ≤ v (3 * (prime_exponent_existence l C : F)) := by
      rw [show (6 : F) * (prime_exponent_existence l C : F) = 2 * (3 * (prime_exponent_existence l C : F)) by ring, map_mul]
      have := finite_place_nat_le_one_torsion_absolute_value_bounds v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (prime_exponent_existence l C : F))]
    have v_ineq : v (6 * (prime_exponent_existence l C : F)) ≤ v (prime_exponent_existence l C : F) := by
      rw [map_mul]
      have := finite_place_nat_le_one_torsion_absolute_value_bounds v 6
      push_cast at this
      nlinarith [v.val.nonneg (prime_exponent_existence l C : F)]
    have h_arith_eq : v ((3 * (prime_exponent_existence l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos val_ineq_base_change
    have h_sixth_inverse_le : v ((6 * (prime_exponent_existence l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have h_inv_n_in_v : (v (prime_exponent_existence l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos v_ineq
    have hx : ∀ T ∈ nonzero_points_set l C, v (witt_index_inr_inr_inr_inl T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := finite_place_torsion_bound h_proportionality v h_last_bound_4 l_ne_one hn (scalar_annihilates_point l C hT.1) hT.2
      have h2 : v (witt_index_inr_inr_inr_inl T) ≤ m * ((v (prime_exponent_existence l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_inv_n_in_v 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_analyticity_param)
    obtain ⟨hP, hQ, hR⟩ := pqr_absolute_value_bounds v.val (fun x y => v.add_le x y) (finite_place_nat_le_one_torsion_absolute_value_bounds v) l C (m * ι ^ 2) ι
      hX h_analyticity_param (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_analyticity_param))) hx h_arith_eq h_sixth_inverse_le quadratic_form_real_part_nonnegativity
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ h_analyticity_param hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (prime_exponent_existence l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with h_deriv_continuous
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_deriv_continuous]; nlinarith
    have hx : ∀ T ∈ nonzero_points_set l C, v (witt_index_inr_inr_inr_inl T) ≤ X := fun T hT =>
      infinite_place_torsion_bound h_divisibility_3 v h_last_bound_4 l_ne_one hn (scalar_annihilates_point l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := absval_P_Q_R_bounds v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [h_deriv_continuous]; nlinarith)) hx quadratic_form_real_part_nonnegativity
    have n_le_iterate : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have m_ge_three : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have preservation : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab h_place_height
      rw [hc]
      have h1 := n_le_iterate a hab
      have h2 := m_ge_three b h_place_height
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (preservation 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (preservation 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [h_deriv_continuous]; ring).trans
        (preservation 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [h_deriv_continuous]; ring).trans
        (preservation 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [h_deriv_continuous]; ring).trans
        (preservation 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := elliptic_torsion_conjecture.G.height_bound_from_place_estimates_height_bounds_and_derivations_2 F (Fin 5) y l 3 9 (6 * prime_exponent_existence l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set extended_weight_root_height_bounds_3 : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with h_j_pow_eq_w_pow
  have e1 : vector_of_six_elements l C = u * extended_weight_root_height_bounds_3 := by
    funext i; fin_cases i <;> simp [vector_of_six_elements, hu, h_j_pow_eq_w_pow]
  have e2 : extended_weight_root_height_bounds_3 = elliptic_torsion_conjecture.G.extend_with_one y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [h_j_pow_eq_w_pow, hy, elliptic_torsion_conjecture.G.extend_with_one, finSuccEquiv] <;> rfl
  have g_inverse_lipschitz : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (vector_of_six_elements l C) ≤ logHeight₁ (a l) + logHeight (elliptic_torsion_conjecture.G.extend_with_one y) := by
    rw [e1]
    refine (logHeight_mul_le u extended_weight_root_height_bounds_3).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [g_inverse_lipschitz, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := logHeight1_a_bound l
  have hb1 := elliptic_torsion_conjecture.G.log_height_one_eq_degree_times F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have moller_character_formula : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (prime_exponent_existence l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact log_six_linear_bound (prime_exponent_existence l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * prime_exponent_existence l C : ℕ) : ℝ)) = 6 * (prime_exponent_existence l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ moller_character_formula]
  have hm := mul_le_mul_of_nonneg_left hL moller_character_formula.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end section_start_12

def expansion_formula_torsion_absolute_value_bounds : Prop :=
  ∀ (saturation_set : Type) [Field saturation_set] [CharZero saturation_set] [DecidableEq saturation_set] (l : saturation_set) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C], origin_point l hl ∉ C →
      indicator_nnreal_module_map_teichmuller l C = (prime_exponent_existence l C : saturation_set) * l +
        ∑ᶠ T ∈ nonzero_points_set l C, (2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl (T + origin_point l hl) + 3 * witt_index_inr_inr_inr_inl (T + origin_point l hl) ^ 2)

section h_section_43

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma self_add_zero (l : F) (hl : l ≠ 0) : origin_point l hl + origin_point l hl = 0 := by
  unfold origin_point
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, augmented_label])

theorem main_theorem_with_expansion (h_proportionality : torsion_point_valuation_bound_torsion_absolute_value_bounds) (h_divisibility_3 : torsion_point_complex_norm_bound) (zeta_derivation : expansion_formula_torsion_absolute_value_bounds) : height_bound_for_nonmember_subgroup := by
  intro F _ _ _ l hl l_ne_one C _ he0
  have hn : 0 < prime_exponent_existence l C := positive_torsion_absolute_value_bounds l C
  have quadratic_form_real_part_nonnegativity : (prime_exponent_existence l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (prime_exponent_existence l C : ℝ) := Nat.one_le_cast.mpr hn
  have h_idempotent := self_add_zero l hl
  have neg_eq_self_x : -origin_point l hl = origin_point l hl := neg_eq_of_add_eq_zero_right h_idempotent
  have hS : ∀ T ∈ nonzero_points_set l C, (2 * prime_exponent_existence l C) • (T + origin_point l hl) = 0 ∧ T + origin_point l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, scalar_annihilates_point l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, h_idempotent, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [neg_eq_self_x] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * prime_exponent_existence l C := by omega
  have h_length_bound_2 := zeta_derivation F l hl l_ne_one C he0
  set y : Fin 1 → F := ![indicator_nnreal_module_map_teichmuller l C] with hy
  set c : ℝ := 28800 * (prime_exponent_existence l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (prime_exponent_existence l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * prime_exponent_existence l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * prime_exponent_existence l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * prime_exponent_existence l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have h_analyticity_param : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact finite_place_nat_le_one_torsion_absolute_value_bounds v _
    have h_log_height_nonneg_3 : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_analyticity_param)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have h_le_bound : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_analyticity_param))
    have hx : ∀ T ∈ nonzero_points_set l C, v (witt_index_inr_inr_inr_inl (T + origin_point l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := finite_place_torsion_bound h_proportionality v hl l_ne_one h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have w_of_EE_identity : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have main_implication_one_holds_number_theoretic_transfer : v.val (a_le_t_minus_invR_times_J_t_eq_one l) ≤ m * ι ^ 2 := by
      unfold a_le_t_minus_invR_times_J_t_eq_one
      rw [AbsoluteValue.map_neg]
      exact absval_nonarchimedean_add v.val hna w_of_EE_identity h_le_bound
    fin_cases i
    show v (indicator_nnreal_module_map_teichmuller l C) ≤ _
    rw [h_length_bound_2]
    refine (absval_nonarchimedean_add v.val hna (absval_nat_mul_le v.val (finite_place_nat_le_one_torsion_absolute_value_bounds v) _ (h_le_bound.trans hX2))
      (absval_nonarchimedean_sum_bound v.val hna (nonzero_points_finite l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact absval_nonarchimedean_add v.val hna ((absval_mul_bound v.val (absval_nat_mul_le_of_nat_bounded v.val (finite_place_nat_le_one_torsion_absolute_value_bounds v) 2 main_implication_one_holds_number_theoretic_transfer) (hx T hT)
      h_log_height_nonneg_3).trans_eq (by ring)) (absval_nat_mul_le_of_nat_bounded v.val (finite_place_nat_le_one_torsion_absolute_value_bounds v) 3 (absval_pow_bound v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (prime_exponent_existence l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with h_deriv_continuous
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_deriv_continuous]; nlinarith
    have h_log_height_nonneg_3 : 0 ≤ X := by linarith
    have h_le_bound : v l ≤ X := hlm.trans (by rw [h_deriv_continuous]; nlinarith)
    have hx : ∀ T ∈ nonzero_points_set l C, v (witt_index_inr_inr_inr_inl (T + origin_point l hl)) ≤ X := by
      intro T hT
      have h := infinite_place_torsion_bound h_divisibility_3 v hl l_ne_one h2n (hS T hT).1 (hS T hT).2
      rw [h_deriv_continuous, hN]
      push_cast at h
      linarith
    have logHeight_nat_bound : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have main_implication_one_holds_number_theoretic_transfer : v.val (a_le_t_minus_invR_times_J_t_eq_one l) ≤ 2 * X := by
      unfold a_le_t_minus_invR_times_J_t_eq_one
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := h_le_bound
      linarith
    have log_height_bound_2 : ∀ T ∈ nonzero_points_set l C,
        v.val (2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl (T + origin_point l hl) + 3 * witt_index_inr_inr_inr_inl (T + origin_point l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl (T + origin_point l hl)) (3 * witt_index_inr_inr_inr_inl (T + origin_point l hl) ^ 2)
      rw [map_mul, absval_nat_mul_eq_mul v.val logHeight_nat_bound 2, absval_nat_mul_eq_mul v.val logHeight_nat_bound 3, map_pow] at e
      have h_prod_ne_zero : v.val (witt_index_inr_inr_inr_inl (T + origin_point l hl)) ≤ X := hx T hT
      have p1 : v.val (witt_index_inr_inr_inr_inl (T + origin_point l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) h_prod_ne_zero 2
      have p2 : v.val (a_le_t_minus_invR_times_J_t_eq_one l) * v.val (witt_index_inr_inr_inr_inl (T + origin_point l hl)) ≤ 2 * X * X :=
        mul_le_mul main_implication_one_holds_number_theoretic_transfer h_prod_ne_zero (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((nonzero_points_set l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast ncard_le_bound l C
    have hsum := (absval_finite_sum_bound v.val (nonzero_points_finite l C) _ _ log_height_bound_2).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (indicator_nnreal_module_map_teichmuller l C) ≤ _
    rw [h_length_bound_2]
    have e := v.val.add_le ((prime_exponent_existence l C : F) * l)
      (∑ᶠ T ∈ nonzero_points_set l C, (2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl (T + origin_point l hl) + 3 * witt_index_inr_inr_inr_inl (T + origin_point l hl) ^ 2))
    rw [map_mul, logHeight_nat_bound] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left h_le_bound (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have two_pow_le_ack_three : 8 * N * X ^ 2 = c * m ^ 2 := by rw [h_deriv_continuous, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := elliptic_torsion_conjecture.G.height_bound_from_place_estimates_height_bounds_and_derivations_2 F (Fin 1) y l 2 4 (2 * prime_exponent_existence l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (indicator_nnreal_module_map_teichmuller l C) ≤ logHeight (elliptic_torsion_conjecture.G.extend_with_one y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![indicator_nnreal_module_map_teichmuller l C, 1] = elliptic_torsion_conjecture.G.extend_with_one y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := elliptic_torsion_conjecture.G.log_height_one_eq_degree_times F (indicator_nnreal_module_map_teichmuller l C)
  have hbl := elliptic_torsion_conjecture.G.log_height_one_eq_degree_times F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have moller_character_formula : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (prime_exponent_existence l C : ℝ)) := by
    rw [hc]
    exact log_bound_K_n_pow_e_2 (prime_exponent_existence l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * prime_exponent_existence l C : ℕ) : ℝ)) = 2 * (prime_exponent_existence l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL moller_character_formula.le
  apply le_of_mul_le_mul_left _ moller_character_formula
  nlinarith [h1, hG, hm]

end h_section_43

end

end elliptic_torsion_conjecture.V.torsion_absolute_value_bounds
