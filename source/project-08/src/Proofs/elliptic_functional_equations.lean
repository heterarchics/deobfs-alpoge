module
public import Proofs.elliptic_division_polynomial

@[expose] public section

namespace valuation_height_bounds_4

open MvPolynomial

theorem elliptic_sequence_from_functional_equation {R : Type*} [CommRing R] (W : ℤ → R)
    (h : ∀ k l : ℤ, W (k + l) * W (k - l) =
      W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2) :
    IsEllipticSequence W := by
  intro p q r
  simp only [IsEllipticNet.rel, add_zero]
  linear_combination W r ^ 2 * h p q - W q ^ 2 * h p r + W p ^ 2 * h q r

section Induction

variable {R : Type*} [CommRing R]

private def elliptic_functional_eq (W : ℤ → R) (k l : ℤ) : Prop :=
  W (k + l) * W (k - l) = W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2

private def elliptic_shifted_eq (W : ℤ → R) (x y : ℤ) : Prop :=
  W 2 * (W (x + y + 1) * W (x - y)) =
    W (x + 2) * W (x - 1) * (W (y + 1) * W y) - W (x + 1) * W x * (W (y + 2) * W (y - 1))

private structure elliptic_sequence_structure (W : ℤ → R) : Prop where
  zero : W 0 = 0
  one : W 1 = 1
  neg : ∀ n, W (-n) = -W n
  even : ∀ m, W (2 * m) * W 2 =
    W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2
  odd : ∀ m, W (2 * m + 1) = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

private lemma elliptic_eq_neg_l_symmetry {W : ℤ → R} (hW : elliptic_sequence_structure W) (k l : ℤ) :
    elliptic_functional_eq W k (-l) ↔ elliptic_functional_eq W k l := by
  unfold elliptic_functional_eq
  rw [show k + -l = k - l by ring, show k - -l = k + l by ring, show -l + 1 = -(l - 1) by ring,
    show -l - 1 = -(l + 1) by ring, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma elliptic_eq_swap_symmetry {W : ℤ → R} (hW : elliptic_sequence_structure W) (k l : ℤ) :
    elliptic_functional_eq W l k ↔ elliptic_functional_eq W k l := by
  unfold elliptic_functional_eq
  rw [show l + k = k + l by ring, show l - k = -(k - l) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma elliptic_shifted_eq_swap_symmetry {W : ℤ → R} (hW : elliptic_sequence_structure W) (x y : ℤ) :
    elliptic_shifted_eq W y x ↔ elliptic_shifted_eq W x y := by
  unfold elliptic_shifted_eq
  rw [show y + x + 1 = x + y + 1 by ring, show y - x = -(x - y) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma elliptic_shifted_eq_neg_symmetry {W : ℤ → R} (hW : elliptic_sequence_structure W) (x y : ℤ) :
    elliptic_shifted_eq W x (-1 - y) ↔ elliptic_shifted_eq W x y := by
  unfold elliptic_shifted_eq
  rw [show x + (-1 - y) + 1 = x - y by ring, show x - (-1 - y) = x + y + 1 by ring,
    show -1 - y + 1 = -y by ring, show -1 - y + 2 = -(y - 1) by ring,
    show -1 - y - 1 = -(y + 2) by ring, show -1 - y = -(y + 1) by ring,
    hW.neg, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma elliptic_eq_inductive_step [IsDomain R] {W : ℤ → R} (hW : elliptic_sequence_structure W) (hb : W 2 ≠ 0)
    (n : ℕ)
    (h_elliptic_eq : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → elliptic_functional_eq W k l)
    (h_shifted_eq : ∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → elliptic_shifted_eq W x y)
    (k l : ℤ) (hl : 0 ≤ l) (hlk : l ≤ k) (hn : k + l ≤ n) : elliptic_functional_eq W k l := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show l = 0 ∨ l = 1 ∨ k = l ∨ k = l + 1 ∨ k = l + 2 ∨
      (2 ≤ l ∧ l + 3 ≤ k) by omega) with
    h | h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold elliptic_functional_eq
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_one]; ring_nf
  · subst h; unfold elliptic_functional_eq
    ring_nf; simp only [hW.zero, hW.one, mul_zero, zero_mul]; ring_nf
  · subst h; unfold elliptic_functional_eq
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold elliptic_functional_eq
    linear_combination (norm := ring_nf) hW.odd l + W (2 * l + 1) * hW.one
  · subst h; unfold elliptic_functional_eq
    linear_combination (norm := ring_nf) hW.even (l + 1)
  · rcases Int.even_or_odd (k + l) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have g1 := h_shifted_eq m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have g2 := h_shifted_eq (m - 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have eta2_over_eta3_cubed := h_shifted_eq m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have analytic_zeta_polynomial_dependence_result := h_shifted_eq (m - 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold elliptic_shifted_eq at g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
      unfold elliptic_functional_eq
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      linear_combination (norm := ring_nf) (W (2 * n') * W 2) * hW.even m +
        (W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2) * hW.even n' -
        (W 2 * (W (m + n' - 1) * W (m - n'))) * g1 -
        (W (m + 2) * W (m - 1) * (W (n' + 1) * W n') -
          W (m + 1) * W m * (W (n' + 2) * W (n' - 1))) * g2 +
        (W 2 * (W (m + n') * W (m - n' - 1))) * eta2_over_eta3_cubed +
        (W (m + 2) * W (m - 1) * (W (n' - 1 + 1) * W (n' - 1)) -
          W (m + 1) * W m * (W (n' - 1 + 2) * W (n' - 1 - 1))) * analytic_zeta_polynomial_dependence_result
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' + 1 ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have e1 := h_elliptic_eq (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_elliptic_eq m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have eval_rename_sum_inr_eq_aeval_map := h_elliptic_eq (m + 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have bounded_rational_projection_from_linear_map := h_elliptic_eq m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold elliptic_functional_eq at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map ⊢
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * eval_rename_sum_inr_eq_aeval_map +
        (W (m + 1 + 1) * W (m + 1 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 1) ^ 2) * bounded_rational_projection_from_linear_map

private lemma elliptic_shifted_eq_inductive_step {W : ℤ → R} (hW : elliptic_sequence_structure W) (n : ℕ)
    (h_elliptic_eq : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → elliptic_functional_eq W k l)
    (x y : ℤ) (hy : 0 ≤ y) (hyx : y ≤ x) (hn : x + y < n) : elliptic_shifted_eq W x y := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show y = 0 ∨ y = 1 ∨ x = y ∨ x = y + 1 ∨ (2 ≤ y ∧ y + 2 ≤ x) by omega) with
    h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold elliptic_shifted_eq
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_zero, mul_one]; ring_nf
  · subst h; unfold elliptic_shifted_eq
    ring_nf; simp only [hW.zero, hW.one, mul_zero, mul_one]; ring_nf
  · subst h; unfold elliptic_shifted_eq
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold elliptic_shifted_eq
    linear_combination (norm := ring_nf) hW.even (y + 1) + W 2 * W (2 * y + 2) * hW.one
  · rcases Int.even_or_odd (x + y) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := h_elliptic_eq (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_elliptic_eq m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have eval_rename_sum_inr_eq_aeval_map := h_elliptic_eq m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have bounded_rational_projection_from_linear_map := h_elliptic_eq (m + 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold elliptic_functional_eq at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
      unfold elliptic_shifted_eq
      linear_combination (norm := ring_nf) (W 2 * W (2 * n')) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.even n' -
        (W (m + n' - 1) * W (m - n' + 1)) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n') * W (m - n' + 2)) * eval_rename_sum_inr_eq_aeval_map +
        (W (m + 1) * W (m - 1) * W (n' + 1) ^ 2 - W (n' + 1 + 1) * W (n' + 1 - 1) * W m ^ 2) * bounded_rational_projection_from_linear_map
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' + 1 ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := h_elliptic_eq (m + 2) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := h_elliptic_eq m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have eval_rename_sum_inr_eq_aeval_map := h_elliptic_eq (m + 2) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have bounded_rational_projection_from_linear_map := h_elliptic_eq m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold elliptic_functional_eq at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
      unfold elliptic_shifted_eq
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.even (m + 1) +
        (W (m + 1 - 1) ^ 2 * W (m + 1) * W (m + 1 + 2) -
          W (m + 1 - 2) * W (m + 1) * W (m + 1 + 1) ^ 2) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 2 + 1) * W (m + 2 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 2) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * eval_rename_sum_inr_eq_aeval_map +
        (W (m + 2 + 1) * W (m + 2 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 2) ^ 2) * bounded_rational_projection_from_linear_map

private lemma elliptic_eq_holds_universally [IsDomain R] {W : ℤ → R} (hW : elliptic_sequence_structure W) (hb : W 2 ≠ 0)
    (k l : ℤ) : elliptic_functional_eq W k l := by
  have key : ∀ n : ℕ, (∀ k l : ℤ, |k| + |l| < (n : ℤ) → elliptic_functional_eq W k l) ∧
      (∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → elliptic_shifted_eq W x y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have := abs_nonneg k; have := abs_nonneg l; push_cast at h; omega
      · have := abs_nonneg (2 * x + 1); have := abs_nonneg (2 * y + 1); push_cast at h; omega
    | succ n ih =>
      obtain ⟨h_elliptic_eq, h_shifted_eq⟩ := ih
      have hE : ∀ k l : ℤ, 0 ≤ l → l ≤ k → k + l ≤ (n : ℤ) → elliptic_functional_eq W k l :=
        fun k l h1 h2 h3 ↦ elliptic_eq_inductive_step hW hb n h_elliptic_eq h_shifted_eq k l h1 h2 h3
      have hO : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y < (n : ℤ) → elliptic_shifted_eq W x y := by
        intro x y hx hy hs
        rcases le_total y x with h' | h'
        · exact elliptic_shifted_eq_inductive_step hW n h_elliptic_eq x y hy h' hs
        · exact (elliptic_shifted_eq_swap_symmetry hW _ _).mpr (elliptic_shifted_eq_inductive_step hW n h_elliptic_eq y x hx h' (by omega))
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have habs : elliptic_functional_eq W |k| |l| := by
          have := abs_nonneg k; have := abs_nonneg l
          rcases le_total |l| |k| with h' | h'
          · exact hE _ _ (abs_nonneg _) h' (by push_cast at h; omega)
          · exact (elliptic_eq_swap_symmetry hW _ _).mpr (hE _ _ (abs_nonneg _) h' (by push_cast at h; omega))
        have hneg : ∀ a b, elliptic_functional_eq W (-a) b ↔ elliptic_functional_eq W a b := fun a b ↦ by
          rw [← elliptic_eq_swap_symmetry hW, elliptic_eq_neg_l_symmetry hW, elliptic_eq_swap_symmetry hW]
        rcases le_or_gt 0 k with hk | hk <;> rcases le_or_gt 0 l with hl | hl
        · rwa [abs_of_nonneg hk, abs_of_nonneg hl] at habs
        · rwa [abs_of_nonneg hk, abs_of_neg hl, elliptic_eq_neg_l_symmetry hW] at habs
        · rwa [abs_of_neg hk, abs_of_nonneg hl, hneg] at habs
        · rwa [abs_of_neg hk, abs_of_neg hl, hneg, elliptic_eq_neg_l_symmetry hW] at habs
      · push_cast at h
        rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at h
          exact hO x y hx hy (by omega)
        · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)] at h
          have := (elliptic_shifted_eq_neg_symmetry hW x (-1 - y)).mpr (hO x (-1 - y) hx (by omega) (by omega))
          rwa [show -1 - (-1 - y) = y by ring] at this
        · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)] at h
          have := (elliptic_shifted_eq_neg_symmetry hW y (-1 - x)).mpr (hO y (-1 - x) hy (by omega) (by omega))
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (elliptic_shifted_eq_swap_symmetry hW _ _).mpr this
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)] at h
          have := (elliptic_shifted_eq_neg_symmetry hW (-1 - x) (-1 - y)).mpr
            (hO (-1 - x) (-1 - y) (by omega) (by omega) (by omega))
          rw [show -1 - (-1 - y) = y by ring] at this
          have := (elliptic_shifted_eq_neg_symmetry hW y (-1 - x)).mpr ((elliptic_shifted_eq_swap_symmetry hW _ _).mpr this)
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (elliptic_shifted_eq_swap_symmetry hW _ _).mpr this
  exact (key ((|k| + |l|).toNat + 1)).1 k l (by
    have := abs_nonneg k; have := abs_nonneg l; push_cast; omega)

end Induction

theorem norm_eds_functional_equation {R : Type*} [CommRing R] (b c d : R) (k l : ℤ) :
    normEDS b c d (k + l) * normEDS b c d (k - l) =
      normEDS b c d (k + 1) * normEDS b c d (k - 1) * normEDS b c d l ^ 2 -
        normEDS b c d (l + 1) * normEDS b c d (l - 1) * normEDS b c d k ^ 2 := by
  have hU := elliptic_eq_holds_universally (W := normEDS (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
    ⟨by simp, by simp, fun n ↦ by simp,
      fun m ↦ by rw [normEDS_two]; exact normEDS_even _ _ _ m,
      fun m ↦ normEDS_odd _ _ _ m⟩ (by rw [normEDS_two]; exact X_ne_zero 0) k l
  unfold elliptic_functional_eq at hU
  have := congrArg (aeval ![b, c, d]) hU
  simpa only [map_mul, map_sub, map_pow, map_normEDS, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using this

theorem norm_eds_duplication_formula {R : Type*} [CommRing R] (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := norm_eds_functional_equation b c d m 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, normEDS_two,
    normEDS_three, normEDS_one] at h
  linear_combination h

theorem opaque_elliptic_sequence_property : elliptic_sequence_property :=
  fun _ _ b c d ↦ elliptic_sequence_from_functional_equation _ (norm_eds_functional_equation b c d)

end valuation_height_bounds_4
