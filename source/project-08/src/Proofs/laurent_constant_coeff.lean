module

public import Proofs.weierstrass_torsion_formula

@[expose] public section

namespace valuation_height_bounds_4.laurent_series_constant_coeff

open PowerSeries WeierstrassCurve

section Reduction

variable {K : Type} [Field K]

def laurent_series_has_constant_coeff (a : LaurentSeries K) (c : K) : Prop :=
  ∃ F : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K F = a ∧ constantCoeff F = c

lemma zero_has_constant_coeff_zero : laurent_series_has_constant_coeff (0 : LaurentSeries K) 0 :=
  ⟨0, map_zero _, map_zero _⟩

lemma nat_cast_has_constant_coeff (n : ℕ) : laurent_series_has_constant_coeff (n : LaurentSeries K) (n : K) :=
  ⟨n, map_natCast _ n, map_natCast _ n⟩

lemma laurent_series_has_constant_coeff.add {a b : LaurentSeries K} {c d : K} (ha : laurent_series_has_constant_coeff a c)
    (hb : laurent_series_has_constant_coeff b d) : laurent_series_has_constant_coeff (a + b) (c + d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F + G, map_add _ _ _, map_add _ _ _⟩

lemma laurent_series_has_constant_coeff.tag_negate {a : LaurentSeries K} {c : K} (ha : laurent_series_has_constant_coeff a c) :
    laurent_series_has_constant_coeff (-a) (-c) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨-F, map_neg _ _, map_neg _ _⟩

lemma laurent_series_has_constant_coeff.sub_2 {a b : LaurentSeries K} {c d : K} (ha : laurent_series_has_constant_coeff a c)
    (hb : laurent_series_has_constant_coeff b d) : laurent_series_has_constant_coeff (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hb.tag_negate

lemma laurent_series_has_constant_coeff.mul {a b : LaurentSeries K} {c d : K} (ha : laurent_series_has_constant_coeff a c)
    (hb : laurent_series_has_constant_coeff b d) : laurent_series_has_constant_coeff (a * b) (c * d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F * G, map_mul _ _ _, map_mul _ _ _⟩

lemma laurent_series_has_constant_coeff.pow {a : LaurentSeries K} {c : K} (ha : laurent_series_has_constant_coeff a c) (n : ℕ) :
    laurent_series_has_constant_coeff (a ^ n) (c ^ n) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨F ^ n, map_pow _ _ _, map_pow _ _ _⟩

lemma laurent_series_has_constant_coeff.log_level_div {a b : LaurentSeries K} {c d : K} (ha : laurent_series_has_constant_coeff a c)
    (hb : laurent_series_has_constant_coeff b d) (hd : d ≠ 0) : laurent_series_has_constant_coeff (a / b) (c / d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  refine ⟨F * G⁻¹, ?_, by rw [map_mul, constantCoeff_inv, div_eq_mul_inv]⟩
  have h1 : HahnSeries.ofPowerSeries ℤ K G * HahnSeries.ofPowerSeries ℤ K G⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel G hd, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma laurent_series_has_constant_coeff.unique_2 {a : LaurentSeries K} {c d : K} (hc : laurent_series_has_constant_coeff a c)
    (hd : laurent_series_has_constant_coeff a d) : c = d := by
  obtain ⟨F, rfl, rfl⟩ := hc
  obtain ⟨G, hG, rfl⟩ := hd
  rw [HahnSeries.ofPowerSeries_injective hG]

lemma laurent_series_has_constant_coeff.ne_zero_of_equiv {a : LaurentSeries K} {c : K} (h : laurent_series_has_constant_coeff a c)
    (hc : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hc (zero_has_constant_coeff_zero.unique_2 h).symm

def order_ge (n : ℤ) (a : LaurentSeries K) : Prop :=
  (n : WithTop ℤ) ≤ a.orderTop

lemma order_ge.add {n : ℤ} {a b : LaurentSeries K} (ha : order_ge n a)
    (hb : order_ge n b) : order_ge n (a + b) :=
  (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

lemma order_ge.tag_negate {n : ℤ} {a : LaurentSeries K} (ha : order_ge n a) :
    order_ge n (-a) := by
  unfold order_ge
  rwa [HahnSeries.orderTop_neg]

lemma order_ge.sub_2 {n : ℤ} {a b : LaurentSeries K} (ha : order_ge n a)
    (hb : order_ge n b) : order_ge n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.tag_negate

lemma order_ge.mul {n m : ℤ} {a b : LaurentSeries K} (ha : order_ge n a)
    (hb : order_ge m b) : order_ge (n + m) (a * b) := by
  unfold order_ge
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add ha hb

lemma order_ge.mono {n m : ℤ} {a : LaurentSeries K} (ha : order_ge n a)
    (h : m ≤ n) : order_ge m a :=
  (WithTop.coe_le_coe.2 h).trans ha

lemma order_ge.coeff_zero_of_order_ge {n m : ℤ} {a : LaurentSeries K}
    (ha : order_ge n a) (h : m < n) : a.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le ha)

lemma not_order_ge_of_coeff_ne_zero {n m : ℤ} {a : LaurentSeries K} (h : a.coeff m ≠ 0)
    (hm : m < n) : ¬ order_ge n a :=
  fun ha => h (ha.coeff_zero_of_order_ge hm)

lemma order_eq_of_coeff_ne_zero {n : ℤ} {a : LaurentSeries K} (ha : order_ge n a)
    (h : a.coeff n ≠ 0) : a.orderTop = n :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h) ha

lemma order_top_is_integer {a : LaurentSeries K} (ha : a ≠ 0) :
    ∃ o : ℤ, a.orderTop = o :=
  ⟨a.order, (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm⟩

lemma inverse_order_top {a : LaurentSeries K} {o : ℤ} (h : a.orderTop = o) :
    a⁻¹.orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨s, hs⟩ := order_top_is_integer (inv_ne_zero ha)
  have hm := HahnSeries.orderTop_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, HahnSeries.orderTop_one, h, hs, ← WithTop.coe_add] at hm
  have hs' : o + s = 0 := by exact_mod_cast hm.symm
  rw [hs, WithTop.coe_inj]
  omega

lemma laurent_series_has_constant_coeff.unit_coeff_zero {a : LaurentSeries K} {c : K} (h : laurent_series_has_constant_coeff a c) :
    order_ge 0 a := by
  obtain ⟨F, rfl, -⟩ := h
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  simp [PowerSeries.coeff_coe, WithTop.coe_lt_coe.1 hj]

lemma order_zero_implies_unit {a : LaurentSeries K} (h : order_ge 0 a) :
    laurent_series_has_constant_coeff a (a.coeff 0) := by
  have boolean_component_weight : Valued.v a ≤ WithZero.exp (-(0 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => h.coeff_zero_of_order_ge hn
  rw [neg_zero, WithZero.exp_zero] at boolean_component_weight
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K a).1 boolean_component_weight
  refine ⟨F, hF, ?_⟩
  rw [← hF, PowerSeries.coeff_coe]
  simp

lemma laurent_series_has_constant_coeff.coeff {a : LaurentSeries K} {c : K} (h : laurent_series_has_constant_coeff a c) :
    a.coeff 0 = c :=
  (order_zero_implies_unit h.unit_coeff_zero).unique_2 h

lemma order_one_implies_unit_zero {a : LaurentSeries K}
    (h : order_ge 1 a) : laurent_series_has_constant_coeff a 0 := by
  have h0 := order_zero_implies_unit (h.mono zero_le_one)
  rwa [h.coeff_zero_of_order_ge zero_lt_one] at h0

lemma laurent_series_has_constant_coeff.unit_zero_coeff_implies_order_one {a : LaurentSeries K} (h : laurent_series_has_constant_coeff a 0) :
    order_ge 1 a := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · exact h.unit_coeff_zero.coeff_zero_of_order_ge hj0
  · exact h.coeff

lemma no_square_root_of_nonsquare {n d s : LaurentSeries K} {c e : K}
    (fin_n_vector : laurent_series_has_constant_coeff n c) (hc : c ≠ 0) (reindex_multiset_element : laurent_series_has_constant_coeff d 0) (hd : d ≠ 0)
    (int_to_zmod_reduction : laurent_series_has_constant_coeff s e) : ¬ order_ge 0 ((n / d) ^ 2 - s) := by
  obtain ⟨o, ho⟩ := order_top_is_integer hd
  have h_eq_image : 1 ≤ o := by
    have := reindex_multiset_element.unit_zero_coeff_implies_order_one
    unfold order_ge at this
    rw [ho] at this
    exact_mod_cast this
  have hn : n.orderTop = ((0 : ℤ) : WithTop ℤ) :=
    order_eq_of_coeff_ne_zero fin_n_vector.unit_coeff_zero (by rw [fin_n_vector.coeff]; exact hc)
  have hq : ((n / d) ^ 2).orderTop = ((-(2 * o) : ℤ) : WithTop ℤ) := by
    rw [sq, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hn,
      inverse_order_top ho, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  have hcoeff : ((n / d) ^ 2 - s).coeff (-(2 * o)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, int_to_zmod_reduction.unit_coeff_zero.coeff_zero_of_order_ge (by omega), sub_zero]
    exact HahnSeries.coeff_orderTop_ne hq
  exact not_order_ge_of_coeff_ne_zero hcoeff (by omega)

end Reduction

section section_start_14

lemma negY_short_weierstrass {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x y : R) : V.toAffine.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Affine.negY, h1, h3]
  ring

lemma addX_short_weierstrass {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ ℓ : R) :
    V.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [Affine.addX, h1, h2]
  ring

lemma addY_short_weierstrass {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ y₁ ℓ : R) :
    V.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, h1, h2, h3]
  ring

lemma slope_doubling_short_weierstrass {F : Type} [Field F] [DecidableEq F] {V : WeierstrassCurve F}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    V.toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + V.a₄) / (2 * y₁) := by
  have hy' : y₁ ≠ V.toAffine.negY x₂ y₂ := by rwa [negY_short_weierstrass h]
  obtain ⟨h1, h2, h3⟩ := h
  rw [Affine.slope_of_Y_ne hx hy']
  simp only [Affine.negY, h1, h2, h3]
  congr 1 <;> ring

end section_start_14

end valuation_height_bounds_4.laurent_series_constant_coeff
