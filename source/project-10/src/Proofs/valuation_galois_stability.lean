module
public import Proofs.galois_height_averaging
public import Proofs.padic_valuation_agreement

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain WithZero

theorem nonzero_element_is_power_of_exp {x : ℤᵐ⁰} (hx : x ≠ 0) : ∃ a : ℤ, x = exp a := ⟨log x, (exp_log hx).symm⟩

theorem less_than_one_implies_le_exp_neg_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  obtain ⟨a, rfl⟩ := nonzero_element_is_power_of_exp hx
  have ha : a < 0 := exp_lt_exp.1 (h : exp a < exp 0)
  exact exp_le_exp.2 (by omega)

theorem exp_neg_one_lt_one_algebraic_height_bounds_5 : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 :=
  (exp_lt_exp.2 (by norm_num : (-1 : ℤ) < 0) : exp (-1 : ℤ) < exp 0)

theorem valuation_sum_dominant_term_algebraic_height_bounds_5 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K} (h : v y < v x) :
    v (x + y) = v x := by
  have h1 : v (x + y) ≤ v x := (v.map_add x y).trans (max_le le_rfl h.le)
  have h2 : v x ≤ max (v (x + y)) (v y) := by simpa using v.map_sub (x + y) y
  rcases le_max_iff.1 h2 with h3 | h3
  · exact le_antisymm h1 h3
  · exact absurd h3 (not_le.2 h)

theorem valuation_quotient_bound_algebraic_height_bounds_5 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x p : K} (hp : v p = exp (-1))
    (hx : v x < 1) : v (x / p) ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [map_div₀, h0, zero_div]; exact zero_le'
  obtain ⟨a, ha⟩ := nonzero_element_is_power_of_exp h0
  have h1 : a < 0 := exp_lt_exp.1 (show exp a < exp 0 by rw [← ha]; exact hx)
  rw [map_div₀, ha, hp, ← exp_sub]
  exact (exp_le_exp.2 (by omega) : exp (a - -1) ≤ exp 0)

section
variable {L : Type} [Field L] [NumberField L] {w : well_typed_assignment L}

private theorem valuation_bounded_under_galois {g : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (g y) ≤ 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact ((w.valuation L).map_add _ _).trans (max_le (hg y hy).le hy)

private theorem valuation_lt_one_preserved_under_equiv {g : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (g y) < 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt (hg y hy.le) hy)

theorem valuation_eq_one_preserved_algebraic_height_bounds_5 {g : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) {y : L}
    (hy : w.valuation L y = 1) : w.valuation L (g y) = 1 := by
  have e : g y = y + (g y - y) := by ring
  rw [e, valuation_sum_dominant_term_algebraic_height_bounds_5 _ (by rw [hy]; exact hg y hy.le), hy]

theorem identity_preserves_valuation : valuation_approximately_fixed w (1 : L ≃ₐ[ℚ] L) := by
  unfold valuation_approximately_fixed
  intro y _
  simp

theorem composition_preserves_valuation {g h : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) (hh : valuation_approximately_fixed w h) : valuation_approximately_fixed w (g * h) := by
  unfold valuation_approximately_fixed
  intro y hy
  have e : (g * h) y - y = (g (h y) - h y) + (h y - y) := by rw [AlgEquiv.mul_apply]; ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _)
    (max_lt (hg (h y) (valuation_bounded_under_galois hh hy)) (hh y hy))

theorem pow_preserves_valuation {g : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) (n : ℕ) : valuation_approximately_fixed w (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact identity_preserves_valuation
  | succ n ih => rw [pow_succ]; exact composition_preserves_valuation ih hg

theorem inv_preserves_valuation {g : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) : valuation_approximately_fixed w g⁻¹ := by
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact pow_preserves_valuation hg _

variable (w) in
def valuation_preserving_subgroup_algebraic_height_bounds_5 : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {g | valuation_approximately_fixed w g}
  one_mem' := identity_preserves_valuation
  mul_mem' ha hb := composition_preserves_valuation ha hb
  inv_mem' ha := inv_preserves_valuation ha

theorem mem_valuation_preserving_subgroup_iff {g : L ≃ₐ[ℚ] L} : g ∈ valuation_preserving_subgroup_algebraic_height_bounds_5 w ↔ valuation_approximately_fixed w g := Iff.rfl

theorem valuation_exp_neg_one_preserved {g : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) {π : L}
    (hπ : w.valuation L π = exp (-1)) : w.valuation L (g π) = exp (-1) := by
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have key : ∀ f : L ≃ₐ[ℚ] L, valuation_approximately_fixed w f → w.valuation L (f π) ≤ exp (-1) := fun f hf =>
    less_than_one_implies_le_exp_neg_one (valuation_lt_one_preserved_under_equiv hf (by rw [hπ]; exact exp_neg_one_lt_one_algebraic_height_bounds_5))
  obtain ⟨a, ha⟩ := nonzero_element_is_power_of_exp ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 pi_ne_zero_2))
  obtain ⟨b, hb⟩ := nonzero_element_is_power_of_exp ((Valuation.ne_zero_iff _).2 ((map_ne_zero g⁻¹).2 pi_ne_zero_2))
  have h1 : a ≤ -1 := exp_le_exp.1 (ha ▸ key g hg)
  have h2 : b ≤ -1 := exp_le_exp.1 (hb ▸ key g⁻¹ (inv_preserves_valuation hg))
  have hs : g (g⁻¹ π / π) = π / g π := by
    rw [map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h3 := valuation_bounded_under_galois hg (y := g⁻¹ π / π) (by
    rw [map_div₀, hb, hπ, ← exp_sub]
    exact (exp_le_exp.2 (by omega) : exp (b - -1) ≤ exp 0))
  rw [hs, map_div₀, hπ, ha, ← exp_sub] at h3
  have h4 : -1 - a ≤ 0 := exp_le_exp.1 (h3 : exp (-1 - a) ≤ exp 0)
  rw [ha, show a = -1 by omega]

theorem valuation_preserved_for_all {g : L ≃ₐ[ℚ] L} (hg : valuation_approximately_fixed w g) (y : L) :
    w.valuation L (g y) = w.valuation L y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have gap_eq := valuation_exp_neg_one_preserved hg hπ
  obtain ⟨j, hj⟩ := nonzero_element_is_power_of_exp ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨c, hc⟩ := nonzero_element_is_power_of_exp ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hy))
  have house_pow_le_pow_house : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j = exp (-j) := by
    have kernel_nonzero : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j ≠ 0 := zpow_ne_zero j exp_ne_zero
    rw [← exp_log kernel_nonzero, log_zpow, log_exp, smul_eq_mul, mul_neg_one]
  have hu : w.valuation L (y * π ^ j) = 1 := by
    rw [map_mul, map_zpow₀, hj, hπ, house_pow_le_pow_house, ← exp_add]
    exact (congrArg exp (by ring : j + -j = 0) : exp (j + -j) = exp 0)
  have hgu := valuation_eq_one_preserved_algebraic_height_bounds_5 hg hu
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hc, gap_eq, house_pow_le_pow_house, ← exp_add] at hgu
  have h5 : c + -j = 0 := exp_injective (hgu : exp (c + -j) = exp 0)
  rw [hc, hj, show c = j by omega]

variable (w) in
def maximal_ideal_def : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L a < 1}
  add_mem' {a b} ha hb := by
    show w.valuation L ((a + b : (w.valuation L).integer) : L) < 1
    rw [AddMemClass.coe_add]
    exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt ha hb)
  zero_mem' := by
    show w.valuation L ((0 : (w.valuation L).integer) : L) < 1
    simp
  smul_mem' c a ha := by
    show w.valuation L ((c • a : (w.valuation L).integer) : L) < 1
    rw [smul_eq_mul, MulMemClass.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((w.valuation L).mem_integer_iff _).1 c.2)) ha

theorem mem_maximal_ideal_iff_algebraic_height_bounds_5 {a : (w.valuation L).integer} : a ∈ maximal_ideal_def w ↔ w.valuation L a < 1 := Iff.rfl

instance maximal_ideal_is_prime : (maximal_ideal_def w).IsPrime where
  ne_top' h := by
    have h1 : (1 : (w.valuation L).integer) ∈ maximal_ideal_def w := by rw [h]; exact Submodule.mem_top
    rw [mem_maximal_ideal_iff_algebraic_height_bounds_5] at h1
    simp at h1
  mem_or_mem' {a b} hab := by
    rw [mem_maximal_ideal_iff_algebraic_height_bounds_5, MulMemClass.coe_mul, map_mul] at hab
    rw [mem_maximal_ideal_iff_algebraic_height_bounds_5, mem_maximal_ideal_iff_algebraic_height_bounds_5]
    have ha := ((w.valuation L).mem_integer_iff _).1 a.2
    have hb := ((w.valuation L).mem_integer_iff _).1 b.2
    by_contra hc
    push_neg at hc
    rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at hab
    exact lt_irrefl _ hab

def valuation_ratio_integer (π : L) (hπ : π ≠ 0) (g : valuation_preserving_subgroup_algebraic_height_bounds_5 w) : (w.valuation L).integer :=
  ⟨(g : L ≃ₐ[ℚ] L) π / π, ((w.valuation L).mem_integer_iff _).2 (le_of_eq (by
    rw [map_div₀, valuation_preserved_for_all (mem_valuation_preserving_subgroup_iff.1 g.2),
      div_self ((Valuation.ne_zero_iff _).2 hπ)]))⟩

theorem valuation_ratio_coe_eq (π : L) (hπ : π ≠ 0) (g : valuation_preserving_subgroup_algebraic_height_bounds_5 w) :
    (valuation_ratio_integer π hπ g : L) = (g : L ≃ₐ[ℚ] L) π / π := rfl

theorem valuation_ratio_has_val_one (π : L) (hπ : π ≠ 0) (g : valuation_preserving_subgroup_algebraic_height_bounds_5 w) :
    w.valuation L ((g : L ≃ₐ[ℚ] L) π / π) = 1 := by
  rw [map_div₀, valuation_preserved_for_all (mem_valuation_preserving_subgroup_iff.1 g.2), div_self ((Valuation.ne_zero_iff _).2 hπ)]

variable (w) in
def ramification_map_to_quotient (π : L) (hπ : π ≠ 0) : valuation_preserving_subgroup_algebraic_height_bounds_5 w →* (w.valuation L).integer ⧸ maximal_ideal_def w where
  toFun g := Ideal.Quotient.mk _ (valuation_ratio_integer π hπ g)
  map_one' := by
    rw [show valuation_ratio_integer π hπ 1 = 1 from Subtype.ext (by simp [valuation_ratio_coe_eq, hπ]), map_one]
  map_mul' g h := by
    rw [← map_mul, Ideal.Quotient.eq, mem_maximal_ideal_iff_algebraic_height_bounds_5, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      valuation_ratio_coe_eq, valuation_ratio_coe_eq, valuation_ratio_coe_eq, Subgroup.coe_mul, AlgEquiv.mul_apply]
    have hg := mem_valuation_preserving_subgroup_iff.1 g.2
    have hh : (h : L ≃ₐ[ℚ] L) π = ((h : L ≃ₐ[ℚ] L) π / π) * π := (div_mul_cancel₀ _ hπ).symm
    have ha := valuation_ratio_has_val_one π hπ h
    generalize (h : L ≃ₐ[ℚ] L) π / π = a at hh ha
    rw [hh, map_mul, show (g : L ≃ₐ[ℚ] L) a * (g : L ≃ₐ[ℚ] L) π / π - (g : L ≃ₐ[ℚ] L) π / π * a =
      ((g : L ≃ₐ[ℚ] L) π / π) * ((g : L ≃ₐ[ℚ] L) a - a) by ring, map_mul, valuation_ratio_has_val_one π hπ g, one_mul]
    exact hg a ha.le

theorem kernel_valuation_bound (π : L) (hπ : π ≠ 0) {g : valuation_preserving_subgroup_algebraic_height_bounds_5 w}
    (hg : ramification_map_to_quotient w π hπ g = 1) : w.valuation L ((g : L ≃ₐ[ℚ] L) π / π - 1) < 1 := by
  change Ideal.Quotient.mk _ (valuation_ratio_integer π hπ g) = 1 at hg
  rw [← map_one (Ideal.Quotient.mk (maximal_ideal_def w)), Ideal.Quotient.eq, mem_maximal_ideal_iff_algebraic_height_bounds_5,
    AddSubgroupClass.coe_sub, valuation_ratio_coe_eq, OneMemClass.coe_one] at hg
  exact hg

def galois_averaging (h : L ≃ₐ[ℚ] L) (m : ℕ) (y : L) : L := (m : L)⁻¹ * ∑ j ∈ Finset.range m, (h ^ j) y

theorem galois_averaging_fixed {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : h ^ m = 1) (y : L) :
    h (galois_averaging h m y) = galois_averaging h m y := by
  unfold galois_averaging
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  have e1 := Finset.sum_range_succ (fun j => (h ^ j) y) m
  have e2 := Finset.sum_range_succ' (fun j => (h ^ j) y) m
  simp only [hm, pow_zero, AlgEquiv.one_apply] at e1 e2
  have eval_rename_sum_inr_eq_aeval_map : ∀ j : ℕ, h ((h ^ j) y) = (h ^ (j + 1)) y := fun j => by rw [pow_succ', AlgEquiv.mul_apply]
  simp only [eval_rename_sum_inr_eq_aeval_map]
  linear_combination e1 - e2

theorem galois_averaging_difference {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : (m : L) ≠ 0) (y : L) :
    y - galois_averaging h m y = (m : L)⁻¹ * ∑ j ∈ Finset.range m, (y - (h ^ j) y) := by
  unfold galois_averaging
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hm, one_mul]

theorem ramification_map_injective {q : ℕ} (hw : Over w q) (hcard : Nat.card (L ≃ₐ[ℚ] L) < q) {π : L}
    (hπ : w.valuation L π = exp (-1)) (pi_ne_zero_2 : π ≠ 0) : Function.Injective (ramification_map_to_quotient w π pi_ne_zero_2) := by
  rw [injective_iff_map_eq_one]
  intro h hχ
  have h_prod_not_in_d : valuation_approximately_fixed w (h : L ≃ₐ[ℚ] L) := mem_valuation_preserving_subgroup_iff.1 h.2
  have hm0 : 0 < orderOf (h : L ≃ₐ[ℚ] L) := orderOf_pos _
  have integrality_iff_real_cast : orderOf (h : L ≃ₐ[ℚ] L) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)) hcard
  have alg_hom_result : w.valuation L ((orderOf (h : L ≃ₐ[ℚ] L) : L)⁻¹) = 1 := by
    rw [map_inv₀, bounded_height_framework.height_bound_implications.Loc.valuation_coprime_eq_one hw
      (Nat.coprime_of_lt_prime hm0.ne' integrality_iff_real_cast hw.1), inv_one]
  have h_support_finite_3 : (orderOf (h : L ≃ₐ[ℚ] L) : L) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have house_pow_le_pow_house : (h : L ≃ₐ[ℚ] L) ^ orderOf (h : L ≃ₐ[ℚ] L) = 1 := pow_orderOf_eq_one _
  have h_approx_bound_5 : ∀ y, w.valuation L y ≤ 1 →
      w.valuation L (y - galois_averaging (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y) < 1 := by
    intro y hy
    rw [galois_averaging_difference h_support_finite_3, map_mul, alg_hom_result, one_mul]
    refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
    rw [Valuation.map_sub_swap]
    exact pow_preserves_valuation h_prod_not_in_d j y hy
  have h_ratio_in_oval : ∀ j : ℕ, w.valuation L (((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) < 1 := by
    intro j
    have := kernel_valuation_bound π pi_ne_zero_2 (g := h ^ j) (by rw [map_pow, hχ, one_pow])
    simpa using this
  set p := galois_averaging (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) π with hp
  have valuation_bound_2 : w.valuation L (π - p) ≤ exp (-1) * exp (-1) := by
    rw [hp, galois_averaging_difference h_support_finite_3, map_mul, alg_hom_result, one_mul]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    have e : π - ((h : L ≃ₐ[ℚ] L) ^ j) π = π * -(((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) := by
      field_simp
      ring
    rw [e, map_mul, Valuation.map_neg, hπ]
    exact mul_le_mul' le_rfl (less_than_one_implies_le_exp_neg_one (h_ratio_in_oval j))
  have hlt : w.valuation L (p - π) < w.valuation L π := by
    rw [Valuation.map_sub_swap, hπ]
    exact lt_of_le_of_lt valuation_bound_2 (show exp (-1) * exp (-1) < exp (-1) from
      (exp_lt_exp.2 (by norm_num) : exp (-1 + -1 : ℤ) < exp (-1)))
  have h_selector_def : w.valuation L p = exp (-1) := by
    have e : p = π + (p - π) := by ring
    rw [e, valuation_sum_dominant_term_algebraic_height_bounds_5 _ hlt, hπ]
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_selector_def
    exact exp_ne_zero h_selector_def.symm
  have galois_fixes_p : (h : L ≃ₐ[ℚ] L) p = p := galois_averaging_fixed house_pow_le_pow_house π
  have reduce_polynomial_identity_to_S : ∀ n : ℕ, ∀ y, w.valuation L y ≤ 1 →
      w.valuation L ((h : L ≃ₐ[ℚ] L) y - y) ≤ exp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro y hy; simpa using (h_prod_not_in_d y hy).le
    | succ n ih =>
      intro y hy
      set a := galois_averaging (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y with ha
      have galois_fixes_element : (h : L ≃ₐ[ℚ] L) a = a := galois_averaging_fixed house_pow_le_pow_house y
      have hy1 := valuation_quotient_bound_algebraic_height_bounds_5 (w.valuation L) h_selector_def (h_approx_bound_5 y hy)
      have e : p * ((y - a) / p) = y - a := by field_simp
      calc w.valuation L ((h : L ≃ₐ[ℚ] L) y - y)
          = w.valuation L (p * ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p)) := by
            congr 1
            conv_lhs => rw [show y = a + p * ((y - a) / p) by rw [e]; ring]
            rw [map_add, map_mul, galois_fixes_element, galois_fixes_p]
            ring
        _ = exp (-1) * w.valuation L ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p) := by
            rw [map_mul, h_selector_def]
        _ ≤ exp (-1) * exp (-(n : ℤ)) := mul_le_mul' le_rfl (ih _ hy1)
        _ = exp (-((n + 1 : ℕ) : ℤ)) := by
            rw [← exp_add]
            congr 1
            push_cast
            ring
  have valuation_fixed : ∀ y, w.valuation L y ≤ 1 → (h : L ≃ₐ[ℚ] L) y = y := by
    intro y hy
    by_contra kernel_nonzero
    obtain ⟨c, hc⟩ := nonzero_element_is_power_of_exp ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 kernel_nonzero))
    have h1 := reduce_polynomial_identity_to_S ((-c).toNat + 1) y hy
    rw [hc] at h1
    have h2 := exp_le_exp.1 h1
    push_cast at h2
    omega
  have hfix : ∀ y, (h : L ≃ₐ[ℚ] L) y = y := by
    intro y
    by_cases hy : w.valuation L y ≤ 1
    · exact valuation_fixed y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    obtain ⟨c, hc⟩ := nonzero_element_is_power_of_exp ((Valuation.ne_zero_iff _).2 hy0)
    have hc0 : 0 < c := by
      rw [hc] at hy
      push_neg at hy
      exact exp_lt_exp.1 (hy : exp 0 < exp c)
    have hinv : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀, hc, inv_exp]
      exact (exp_le_exp.2 (by omega) : exp (-c) ≤ exp 0)
    have h1 := valuation_fixed y⁻¹ hinv
    rw [map_inv₀] at h1
    exact inv_injective h1
  exact Subtype.ext (AlgEquiv.ext fun y => by simpa using hfix y)

end

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 WithZero in
theorem bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.main_result_9_2 : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.galois_automorphism_fixed_point_existence := by
  unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.galois_automorphism_fixed_point_existence
  intro L _ _ _ w q hw hcard
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  haveI : IsCyclic (valuation_preserving_subgroup_algebraic_height_bounds_5 w) :=
    isCyclic_of_injective_ringHom (ramification_map_to_quotient w π pi_ne_zero_2) (ramification_map_injective hw hcard hπ pi_ne_zero_2)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := valuation_preserving_subgroup_algebraic_height_bounds_5 w)
  refine ⟨g, ?_⟩
  unfold maximal_galois_element
  refine ⟨mem_valuation_preserving_subgroup_iff.1 g.2, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨h, mem_valuation_preserving_subgroup_iff.2 hh⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩
