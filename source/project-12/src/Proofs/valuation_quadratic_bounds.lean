import Proofs.valuation_dichotomy_lift

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework
open Classical

namespace valuation_quadratic_form_bounds

theorem second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

section
variable {F : Type} [Field F] {w : Valuation F Γ}

theorem greedy_orthogonal_outside {t : F} (ht : Odd (valuation_int_part (w t))) (a b : F) :
    w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2) := by
  have height_of_finite_family_nonneg : w t ≠ 0 := by
    intro h; rw [h] at ht; simp [valuation_int_part] at ht
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg valuation_int_part h
  rw [pow_two, pow_two, second_component_multiplicative ha' ha', second_component_multiplicative height_of_finite_family_nonneg (mul_ne_zero hb' hb'), second_component_multiplicative hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega

theorem valuation_mul_monotone_valuation_quadratic_form_bounds {x y x' y' : F} (h : w x ≤ w y) (h' : w x' ≤ w y') : w (x * x') ≤ w (y * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem valuation_eq_subst {x y x' y' : F} (h : w x ≤ w y) (hx : x' = x) (hy : y = y') : w x' ≤ w y' := by
  subst hx hy; exact h

theorem valuation_sq_le_implies_le {x y : F} (h : w (x ^ 2) ≤ w (y ^ 2)) : w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem valuation_le_implies_sq_le {x y : F} (h : w x ≤ w y) : w (x ^ 2) ≤ w (y ^ 2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2

theorem c_plus_8_le_C {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) : w (x + y) ≤ w r :=
  Valuation.map_add_le w hx hy

def cost_structure (w : Valuation F Γ) (r T : F) : Prop := w (T ^ 2) ≤ w (2 * r ^ 2)

theorem cost_structure.add {r x y : F} (hx : cost_structure w r x) (hy : cost_structure w r y) : cost_structure w r (x + y) := by
  unfold cost_structure at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx

theorem cost_structure.val_le_neg {r x : F} (hx : cost_structure w r x) : cost_structure w r (-x) := by
  unfold cost_structure at *; rwa [neg_sq]

theorem cost_structure.sub_2 {r x y : F} (hx : cost_structure w r x) (hy : cost_structure w r y) : cost_structure w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.val_le_neg

theorem cost_structure.zero_2 {r : F} : cost_structure w r 0 := by
  unfold cost_structure; simp

theorem cost_structure.congr {r x y : F} (hx : cost_structure w r x) (h : x = y) : cost_structure w r y := h ▸ hx

end
end valuation_quadratic_form_bounds
namespace valuation_quadratic_form_bounds
section
variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

structure derivation_valuation_structure_valuation_quadratic_form_bounds : Prop where
  two : (2 : F) ≠ 0
  small : w 2 < 1
  add : ∀ x y, w (δ (x + y) - δ x - δ y) ≤ w 2 * max (w x) (w y)
  mul : ∀ x y, w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

variable (t : F)

def X (g A B C : F) : F := (δ g - 2 * A * δ A - 2 * t * B * δ B - B ^ 2 * δ t) / 2 - C - δ C

def Q (g A B C : F) : F := A ^ 2 * t * B ^ 2 + X δ t g A B C ^ 2

def representation_with_bound (r g A B C : F) : Prop :=
  g = A ^ 2 + t * B ^ 2 + 2 * C ∧ w (A ^ 2) ≤ w r ∧ w (t * B ^ 2) ≤ w r ∧ w C ≤ w r

variable {w δ t}

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.prime_at_least_two (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) : w 2 ≤ w 1 := by rw [map_one]; exact H.small.le

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.defect_quantity (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {x y : F} (h : w x ≤ w y) : w (2 * x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.prime_at_least_two h).trans (by rw [map_one, one_mul])

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.sup_icIci_family (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {x y : F} (h : w x ≤ w (2 * y)) : w (x / 2) ≤ w y := by
  have h2 : 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.derivation_mul_valuation_bound_valuation_quadratic_form_bounds (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w (2 * (x * y)) := by
  rw [map_mul, map_mul]; exact H.mul x y

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.derivation_sq_valuation_bound (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) (x : F) : w (δ (x ^ 2) - 2 * x * δ x) ≤ w (2 * x ^ 2) := by
  have := H.derivation_mul_valuation_bound_valuation_quadratic_form_bounds x x
  rw [← pow_two] at this
  convert this using 2; ring

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.single_finsupp_probabilistic_independence_bounds (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) :
    w (δ (x + y) - δ x - δ y) ≤ w (2 * r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.delta_two_bound_valuation_quadratic_form_bounds_2 (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) : w (δ 2 - 2) ≤ w (2 * 2) := by
  rw [map_mul]; exact H.prime

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.quadratic_form_bound_valuation_quadratic_form_bounds (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {r g A B C : F} (hd : representation_with_bound w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C : w (2 * C) ≤ w r := H.defect_quantity hC
  have hAB : w (A ^ 2 + t * B ^ 2) ≤ w r := c_plus_8_le_C hA hB
  have e : X δ t (A ^ 2 + t * B ^ 2 + 2 * C) A B C =
      (δ (A ^ 2 + t * B ^ 2 + 2 * C) - δ (A ^ 2 + t * B ^ 2) - δ (2 * C)) / 2 +
      (δ (A ^ 2 + t * B ^ 2) - δ (A ^ 2) - δ (t * B ^ 2)) / 2 +
      (δ (A ^ 2) - 2 * A * δ A) / 2 + (δ (t * B ^ 2) - t * δ (B ^ 2) - B ^ 2 * δ t) / 2 +
      t * (δ (B ^ 2) - 2 * B * δ B) / 2 + (δ (2 * C) - 2 * δ C - C * δ 2) / 2 +
      C * (δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.sup_icIci_family (H.single_finsupp_probabilistic_independence_bounds hAB h2C)
  · exact H.sup_icIci_family (H.single_finsupp_probabilistic_independence_bounds hA hB)
  · exact H.sup_icIci_family ((H.derivation_sq_valuation_bound A).trans (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl hA))
  · exact H.sup_icIci_family ((H.derivation_mul_valuation_bound_valuation_quadratic_form_bounds t (B ^ 2)).trans (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl hB))
  · exact H.sup_icIci_family ((valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w t)) (H.derivation_sq_valuation_bound B)).trans (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl hB) (by ring) rfl))
  · exact H.sup_icIci_family ((H.derivation_mul_valuation_bound_valuation_quadratic_form_bounds 2 C).trans (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl h2C))
  · exact H.sup_icIci_family ((valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w C)) H.delta_two_bound_valuation_quadratic_form_bounds_2).trans (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl h2C) (by ring) rfl))

end
end valuation_quadratic_form_bounds
namespace valuation_quadratic_form_bounds
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.square_valuation_implies_double (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {x r : F} (h : w (x ^ 2) ≤ w (r ^ 2)) : cost_structure w r (2 * x) := by
  have := valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w 2)) (H.defect_quantity h)
  unfold cost_structure; exact valuation_eq_subst this (by ring) rfl

theorem half_square_valuation_implies {x r : F} (h : w (x ^ 2) ≤ w (2 * r ^ 2)) : cost_structure w r x := h

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.product_rule_valuation_quadratic_form_bounds (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (r ^ 2)) :
    cost_structure w r (k * (δ (x * y) - x * δ y - y * δ x)) := by
  have h1 := valuation_le_implies_sq_le (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) (H.derivation_mul_valuation_bound_valuation_quadratic_form_bounds x y))
  have h2 := H.square_valuation_implies_double h
  unfold cost_structure at *; exact h1.trans (valuation_eq_subst h2 (by ring) rfl)

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.product_rule_half (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (2 * r ^ 2)) :
    cost_structure w r (k * (δ (x * y) - x * δ y - y * δ x) / 2) := by
  have h1 := valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) (H.derivation_mul_valuation_bound_valuation_quadratic_form_bounds x y)
  have h2 := valuation_le_implies_sq_le (H.sup_icIci_family (valuation_eq_subst h1 rfl (show k * (2 * (x * y)) = 2 * (k * x * y) by ring)))
  unfold cost_structure; exact h2.trans h

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.square_derivation (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (2 * r ^ 2)) :
    cost_structure w r (k * (δ (x ^ 2) - 2 * x * δ x) / 2) := by
  have h1 := valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) (H.derivation_sq_valuation_bound x)
  have h2 := valuation_le_implies_sq_le (H.sup_icIci_family (valuation_eq_subst h1 rfl (show k * (2 * x ^ 2) = 2 * (k * x ^ 2) by ring)))
  unfold cost_structure; exact h2.trans h

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.constant_derivation (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    cost_structure w r (k * (δ 2 - 2) / 2) := by
  have h1 := valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) H.delta_two_bound_valuation_quadratic_form_bounds_2
  have h2 := valuation_le_implies_sq_le (H.sup_icIci_family (valuation_eq_subst h1 rfl (show k * (2 * 2) = 2 * (2 * k) by ring)))
  have h3 := H.square_valuation_implies_double h
  unfold cost_structure at *; exact h2.trans h3

theorem max_valuation_exists (x y : F) : ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.additivity_scaled (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : cost_structure w r (k * (δ (x + y) - δ x - δ y)) := by
  obtain ⟨s, hxs, unique_derivation_implies_homogeneous_irreducibility, hs⟩ := max_valuation_exists (w := w) x y
  have h1 := valuation_le_implies_sq_le (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) (H.single_finsupp_probabilistic_independence_bounds hxs unique_derivation_implies_homogeneous_irreducibility))
  have homomorphism_lift_via_surjection : w ((k * s) ^ 2) ≤ w (r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.square_valuation_implies_double homomorphism_lift_via_surjection
  unfold cost_structure at *; exact h1.trans (valuation_eq_subst h2 (by ring) rfl)

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.additivity_scaled_half (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (2 * r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (2 * r ^ 2)) : cost_structure w r (k * (δ (x + y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, unique_derivation_implies_homogeneous_irreducibility, hs⟩ := max_valuation_exists (w := w) x y
  have h1 := valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) (H.single_finsupp_probabilistic_independence_bounds hxs unique_derivation_implies_homogeneous_irreducibility)
  have h2 := valuation_le_implies_sq_le (H.sup_icIci_family (valuation_eq_subst h1 rfl (show k * (2 * s) = 2 * (k * s) by ring)))
  have homomorphism_lift_via_surjection : w ((k * s) ^ 2) ≤ w (2 * r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  unfold cost_structure; exact h2.trans homomorphism_lift_via_surjection

theorem cost_structure.le (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {r x : F} (h : cost_structure w r x) : w x ≤ w r :=
  valuation_sq_le_implies_le (h.trans (H.defect_quantity le_rfl))

end
end valuation_quadratic_form_bounds
namespace valuation_quadratic_form_bounds
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.drop (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {x y : F} (h : w x ≤ w (2 * y)) : w x ≤ w y :=
  h.trans (H.defect_quantity le_rfl)

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.padic_elliptic_curve_setoid (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) (ht : Odd (valuation_int_part (w t))) {r A B α β D : F}
    (he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β))
    (hA : w (A ^ 2) ≤ w r) (hB : w (t * B ^ 2) ≤ w r) (hD : w D ≤ w r) :
    w (α ^ 2) ≤ w (2 * r) ∧ w (t * β ^ 2) ≤ w (2 * r) := by
  have ho := greedy_orthogonal_outside ht α β
  have hα : w (α ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ : w (t * β ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS : w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key : ∀ u, w (u ^ 2) ≤ w (r * (α ^ 2 + t * β ^ 2)) →
      w (α ^ 2 + t * β ^ 2) ≤ w (2 * u) → w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) := by
    intro u hu h
    by_cases h0 : w (α ^ 2 + t * β ^ 2) = 0
    · rw [h0]; exact zero_le
    have h1 := (valuation_mul_monotone_valuation_quadratic_form_bounds h h).trans (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w (2 * 2))) hu) (by ring)
      (show (2 : F) * 2 * (r * (α ^ 2 + t * β ^ 2)) = 2 * 2 * r * (α ^ 2 + t * β ^ 2) by ring))
    have h_coeff_eq_9 : w (α ^ 2 + t * β ^ 2) * w (α ^ 2 + t * β ^ 2) ≤
        w (2 * 2 * r) * w (α ^ 2 + t * β ^ 2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right h_coeff_eq_9 (zero_lt_iff.mpr h0)).trans
      (valuation_eq_subst (H.defect_quantity (le_refl (w (2 * r)))) (by ring) rfl)
  have hle : w (α ^ 2 + t * β ^ 2) ≤
      max (max (w (2 * D)) (w (2 * (A * α)))) (w (2 * (t * B * β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl hD)
    · exact key (A * α) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hA hα) (by ring) rfl) h'
  · exact key (t * B * β) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hB hβ) (by ring) rfl) h

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.floor_div_unique [CharZero F] (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) (ht : Odd (valuation_int_part (w t))) {r g A B C A' B' C' : F}
    (h1 : representation_with_bound w t r g A B C) (h2 : representation_with_bound w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2 * r ^ 2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have moller_column_decomposition : representation_with_bound w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A + α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B + β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD : w D ≤ w r := by
    have e : D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.padic_elliptic_curve_setoid ht he hA hB hD
  have h_weight_drop : w ((A * α) ^ 2) ≤ w (r ^ 2) := H.drop (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hA hα) (by ring) (by ring))
  have h_nonneg_2 : w ((t * B * β) ^ 2) ≤ w (r ^ 2) := H.drop (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hB hβ) (by ring) (by ring))
  have hα2 : w ((α ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (valuation_eq_subst (valuation_le_implies_sq_le hα) rfl (by ring))
  have h_norm_sq_2 : w ((t * β ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (valuation_eq_subst (valuation_le_implies_sq_le hβ) rfl (by ring))
  have hU : cost_structure w r (2 * (A * α) + α ^ 2) := (H.square_valuation_implies_double h_weight_drop).add hα2
  have hW : cost_structure w r (t * (2 * (B * β) + β ^ 2)) :=
    ((H.square_valuation_implies_double h_nonneg_2).add h_norm_sq_2).congr (by ring)
  have extension_defect : w (2 * (A * α) + α ^ 2) ≤ w (2 * r) := c_plus_8_le_C (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl (valuation_sq_le_implies_le h_weight_drop)) hα
  have implies_sum_bounds : w (t * (2 * (B * β) + β ^ 2)) ≤ w (2 * r) :=
    valuation_eq_subst (c_plus_8_le_C (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl (valuation_sq_le_implies_le h_nonneg_2)) hβ) (by ring) rfl
  have hδ : δ (2 * D) = δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) :=
    congrArg δ (by linear_combination -he)
  have hX : cost_structure w r (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    have e : X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D) =
        A * α + t * B * β +
        -(A + α) * (δ (A + α) - δ A - δ α) +
        -(t * (B + β)) * (δ (B + β) - δ B - δ β) +
        1 * (δ (C' + D) - δ C' - δ D) +
        -1 * (δ (2 * D) - 2 * δ D - D * δ 2) / 2 +
        -D * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) - δ (2 * (A * α) + α ^ 2) -
          δ (t * (2 * (B * β) + β ^ 2))) / 2 +
        1 * (δ (A * α) - A * δ α - α * δ A) +
        A * α * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α)) - 2 * δ (A * α) - A * α * δ 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2) - δ (2 * (A * α)) - δ (α ^ 2)) / 2 +
        1 * (δ (α ^ 2) - 2 * α * δ α) / 2 +
        1 * (δ (t * (2 * (B * β) + β ^ 2)) - t * δ (2 * (B * β) + β ^ 2) -
          (2 * (B * β) + β ^ 2) * δ t) / 2 +
        t * (δ (B * β) - B * δ β - β * δ B) +
        t * (B * β) * (δ 2 - 2) / 2 +
        t * (δ (2 * (B * β)) - 2 * δ (B * β) - B * β * δ 2) / 2 +
        t * (δ (2 * (B * β) + β ^ 2) - δ (2 * (B * β)) - δ (β ^ 2)) / 2 +
        t * (δ (β ^ 2) - 2 * β * δ β) / 2 := by
      unfold X; linear_combination (1 / 2 : F) * hδ
    rw [e]
    repeat' refine cost_structure.add ?_ ?_
    · exact half_square_valuation_implies (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hA hα) (by ring) (by ring))
    · exact half_square_valuation_implies (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hB hβ) (by ring) (by ring))
    · exact H.additivity_scaled (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hA' hA) (by ring) (by ring))
        (H.drop (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hA' hα) (by ring) (by ring)))
    · exact H.additivity_scaled (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hB' hB) (by ring) (by ring))
        (H.drop (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hB' hβ) (by ring) (by ring)))
    · exact H.additivity_scaled (valuation_eq_subst (valuation_le_implies_sq_le hC') (by ring) rfl) (valuation_eq_subst (valuation_le_implies_sq_le hD) (by ring) rfl)
    · exact H.product_rule_half (valuation_eq_subst (H.square_valuation_implies_double (valuation_le_implies_sq_le hD)) (by ring) rfl)
    · exact H.constant_derivation (valuation_eq_subst (valuation_le_implies_sq_le hD) (by ring) rfl)
    · exact H.additivity_scaled_half (valuation_eq_subst hU (by ring) rfl) (valuation_eq_subst hW (by ring) rfl)
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_eq_subst h_weight_drop (by ring) rfl)
    · exact H.constant_derivation h_weight_drop
    · exact H.product_rule_half (valuation_eq_subst (H.square_valuation_implies_double h_weight_drop) (by ring) rfl)
    · exact H.additivity_scaled_half (valuation_eq_subst (H.square_valuation_implies_double h_weight_drop) (by ring) rfl) (valuation_eq_subst hα2 (by ring) rfl)
    · exact H.square_derivation (valuation_eq_subst hα2 (by ring) rfl)
    · exact H.product_rule_half (valuation_eq_subst hW (by ring) rfl)
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_eq_subst h_nonneg_2 (by ring) rfl)
    · exact H.constant_derivation (valuation_eq_subst h_nonneg_2 (by ring) rfl)
    · exact H.product_rule_half (valuation_eq_subst (H.square_valuation_implies_double h_nonneg_2) (by ring) rfl)
    · exact H.additivity_scaled_half (valuation_eq_subst (H.square_valuation_implies_double h_nonneg_2) (by ring) rfl) (valuation_eq_subst h_norm_sq_2 (by ring) rfl)
    · exact H.square_derivation (valuation_eq_subst h_norm_sq_2 (by ring) rfl)
  have hX1 := H.quadratic_form_bound_valuation_quadratic_form_bounds moller_column_decomposition
  have e : Q δ t g (A + α) (B + β) C' - Q δ t g A B (C' + D) =
      A ^ 2 * (t * (2 * (B * β) + β ^ 2)) + (2 * (A * α) + α ^ 2) * (t * B ^ 2) +
      (2 * (A * α) + α ^ 2) * (t * (2 * (B * β) + β ^ 2)) +
      (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) ^ 2 +
      2 * X δ t g A B (C' + D) * (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C ?_ ?_) ?_) hX) ?_
  · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hA implies_sum_bounds) rfl (by ring)
  · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds extension_defect hB) rfl (by ring)
  · exact H.drop (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds extension_defect implies_sum_bounds) rfl (by ring))
  · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w 2)) hX1) (cost_structure.le H hX)) rfl (by ring)

end
end valuation_quadratic_form_bounds
namespace valuation_quadratic_form_bounds
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem representation_with_bound.mono {s r g A B C : F} (h : representation_with_bound w t s g A B C) (hs : w s ≤ w r) : representation_with_bound w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.delta_difference_bound_valuation_quadratic_form_bounds (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k x y r : F} (hx : w ((k * (x - y)) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : cost_structure w r (k * (δ x - δ (x - y) - δ y)) := by
  have := H.additivity_scaled hx hy; rwa [sub_add_cancel] at this

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.pred_add_closure_valuation_quadratic_form_bounds (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {r g h a b c a' b' c' : F} (hg : representation_with_bound w t r g a b c)
    (hh : representation_with_bound w t r h a' b' c') :
    representation_with_bound w t r (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have h_idempotent_3 : w (a * a') ≤ w r := valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha') (by ring) (by ring))
  have h_place_height_2 : w (t * (b * b')) ≤ w r := valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact valuation_eq_subst (c_plus_8_le_C (c_plus_8_le_C ha ha') (H.defect_quantity h_idempotent_3)) (by ring) rfl
  · exact valuation_eq_subst (c_plus_8_le_C (c_plus_8_le_C hb hb') (H.defect_quantity h_place_height_2)) (by ring) rfl
  · exact Valuation.map_sub_le w (c_plus_8_le_C hc hc') (c_plus_8_le_C h_idempotent_3 h_place_height_2)

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.q_add_error_bound [CharZero F] (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {r g h a b c a' b' c' : F} (hg : representation_with_bound w t r g a b c)
    (hh : representation_with_bound w t r h a' b' c') (hgr : w g ≤ w r) (h_val_times_pow : w h ≤ w r) :
    w (Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w (2 * r ^ 2) := by
  have hs := H.pred_add_closure_valuation_quadratic_form_bounds hg hh
  have indep_transfer_2 := H.quadratic_form_bound_valuation_quadratic_form_bounds hg
  have h_nonvanishing_result := H.quadratic_form_bound_valuation_quadratic_form_bounds hh
  have hE : w ((δ (g + h) - δ g - δ h) / 2) ≤ w r := H.sup_icIci_family (H.single_finsupp_probabilistic_independence_bounds hgr h_val_times_pow)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have h_idempotent_3 : w (a * a') ≤ w r := valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha') (by ring) (by ring))
  have h_place_height_2 : w (t * (b * b')) ≤ w r := valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb') (by ring) (by ring))
  have hP : w (a * a' + t * (b * b')) ≤ w r := c_plus_8_le_C h_idempotent_3 h_place_height_2
  set is_bounded_element_bounded_integer_matrix_constructions := X δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b')))
  set point_action := X δ t g a b c
  set weighted_max_norm := X δ t h a' b' c'
  have morphism_evaluation_at_points : cost_structure w r (is_bounded_element_bounded_integer_matrix_constructions - (point_action + weighted_max_norm + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) := by
    have e : is_bounded_element_bounded_integer_matrix_constructions - (point_action + weighted_max_norm + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) =
        -(a + a') * (δ (a + a') - δ a - δ a') +
        -(t * (b + b')) * (δ (b + b') - δ b - δ b') +
        -1 * (δ (c + c') - δ c - δ c') +
        1 * (δ (c + c') - δ (c + c' - (a * a' + t * (b * b'))) - δ (a * a' + t * (b * b'))) +
        1 * (δ (a * a' + t * (b * b')) - δ (a * a') - δ (t * (b * b'))) +
        1 * (δ (a * a') - a * δ a' - a' * δ a) +
        t * (δ (b * b') - b * δ b' - b' * δ b) +
        1 * (δ (t * (b * b')) - t * δ (b * b') - b * b' * δ t) := by
      simp only [is_bounded_element_bounded_integer_matrix_constructions, point_action, weighted_max_norm, X]; ring
    rw [e]
    repeat' refine cost_structure.add ?_ ?_
    · exact H.additivity_scaled (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hAs ha) (by ring) (by ring)) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hAs ha') (by ring) (by ring))
    · exact H.additivity_scaled (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hBs hb) (by ring) (by ring)) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hBs hb') (by ring) (by ring))
    · exact H.additivity_scaled (valuation_eq_subst (valuation_le_implies_sq_le hc) (by ring) rfl) (valuation_eq_subst (valuation_le_implies_sq_le hc') (by ring) rfl)
    · exact H.delta_difference_bound_valuation_quadratic_form_bounds (valuation_eq_subst (valuation_le_implies_sq_le hCs) (by ring) rfl) (valuation_eq_subst (valuation_le_implies_sq_le hP) (by ring) rfl)
    · exact H.additivity_scaled (valuation_eq_subst (valuation_le_implies_sq_le h_idempotent_3) (by ring) rfl) (valuation_eq_subst (valuation_le_implies_sq_le h_place_height_2) (by ring) rfl)
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_eq_subst (valuation_le_implies_sq_le h_idempotent_3) (by ring) rfl)
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_eq_subst (valuation_le_implies_sq_le h_place_height_2) (by ring) rfl)
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_eq_subst (valuation_le_implies_sq_le h_place_height_2) (by ring) rfl)
  have hY : w (point_action + weighted_max_norm + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) ≤ w r := c_plus_8_le_C
      (c_plus_8_le_C (c_plus_8_le_C indep_transfer_2 h_nonvanishing_result) hE) hP
  have jac_det_field := cost_structure.le H morphism_evaluation_at_points
  have e0 : Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = ((a + a') ^ 2 * t * (b + b') ^ 2 + is_bounded_element_bounded_integer_matrix_constructions ^ 2) - (a ^
          2 * t * b ^ 2 + point_action ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + weighted_max_norm ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 := rfl
  have e : ((a + a') ^ 2 * t * (b + b') ^ 2 + is_bounded_element_bounded_integer_matrix_constructions ^ 2) - (a ^ 2 * t * b ^ 2 + point_action ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + weighted_max_norm ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = (is_bounded_element_bounded_integer_matrix_constructions - (point_action + weighted_max_norm +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) ^ 2 +
      2 * ((point_action + weighted_max_norm + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) * (is_bounded_element_bounded_integer_matrix_constructions - (point_action + weighted_max_norm +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))))) +
      2 * (point_action * weighted_max_norm + point_action * ((δ (g + h) - δ g - δ h) / 2) + point_action * (a * a' + t * (b * b')) + weighted_max_norm * ((δ (g
          + h) - δ g - δ h) / 2) + weighted_max_norm * (a * a' + t * (b * b')) + ((δ (g + h) - δ g - δ h) / 2) * (a
          * a' + t * (b * b'))) +
      2 * (t * a ^ 2 * (b * b') + t * (a * a') * b ^ 2 + 3 * ((a * a') * (t * (b * b'))) +
        t * (a * a') * b' ^ 2 + t * a' ^ 2 * (b * b') - c * (a' ^ 2 + t * b' ^ 2) -
        c' * (a ^ 2 + t * b ^ 2) - 2 * (c * c')) := by
    linear_combination (-h) * hg' + (-(a ^ 2 + t * b ^ 2 + 2 * c)) * hh'
  rw [e0, e]
  have h_r_le_r_prime : ∀ {x y : F}, w x ≤ w r → w y ≤ w r → w (x * y) ≤ w (r ^ 2) :=
    fun hx hy => valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hx hy) rfl (by ring)
  have h_bound_12 : w (a ^ 2 + t * b ^ 2) ≤ w r := c_plus_8_le_C ha hb
  have weight_quadratic_bound : w (a' ^ 2 + t * b' ^ 2) ≤ w r := c_plus_8_le_C ha' hb'
  refine c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C morphism_evaluation_at_points ?_) ?_) ?_
  · exact valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl (h_r_le_r_prime hY jac_det_field)
  · refine valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl ?_
    refine c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C ?_ ?_) ?_) ?_) ?_) ?_ <;> exact h_r_le_r_prime ‹_› ‹_›
  · refine valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl ?_
    have h_w_ineq : w (t * a ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb')) (by ring) (by ring))
    have h_comp_eq : w (t * a' ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha' ha') (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb')) (by ring) (by ring))
    have h_embedding_prop : w (t * (a * a') * b ^ 2) ≤ w (r ^ 2) := valuation_eq_subst (h_r_le_r_prime h_idempotent_3 hb) (by ring) rfl
    have cast_nat_mul : w (t * (a * a') * b' ^ 2) ≤ w (r ^ 2) := valuation_eq_subst (h_r_le_r_prime h_idempotent_3 hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C h_w_ineq h_embedding_prop) ?_) cast_nat_mul) h_comp_eq) (h_r_le_r_prime hc weight_quadratic_bound)) (h_r_le_r_prime hc' h_bound_12)) ?_
    · have h3 : w (3 : F) ≤ w 1 := by
        rw [show (3 : F) = 2 + 1 by norm_num]; exact c_plus_8_le_C H.prime_at_least_two le_rfl
      exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds h3 (h_r_le_r_prime h_idempotent_3 h_place_height_2)) rfl (one_mul _)
    · exact H.defect_quantity (h_r_le_r_prime hc hc')

end
end valuation_quadratic_form_bounds
namespace valuation_quadratic_form_bounds
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem neg_valuation_le {x y : F} (h : w x ≤ w y) : w (-x) ≤ w y := by rwa [Valuation.map_neg]

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.delta_square_bound (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (r ^ 2)) :
    cost_structure w r (k * (δ (x ^ 2) - 2 * x * δ x)) := by
  have h1 := valuation_le_implies_sq_le (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) (H.derivation_sq_valuation_bound x))
  have h2 := H.square_valuation_implies_double h
  unfold cost_structure at *; exact h1.trans (valuation_eq_subst h2 (by ring) rfl)

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.delta_two_bound_valuation_quadratic_form_bounds_3 (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    cost_structure w r (k * (δ 2 - 2)) := by
  have h1 := valuation_le_implies_sq_le (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w k)) H.delta_two_bound_valuation_quadratic_form_bounds_2)
  have h2 := H.square_valuation_implies_double h
  unfold cost_structure at *; exact h1.trans (valuation_eq_subst (H.defect_quantity (H.defect_quantity h2)) (by ring) rfl)


theorem cross_term_valuation_bound_valuation_quadratic_form_bounds {g h a b c a' b' c' : F} (ha : w (a ^ 2) ≤ w g) (hb : w (t * b ^ 2) ≤ w g)
    (hc : w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t * b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^ 2 *
        c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a ^ 2 *
        b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 *
        c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3 * b' + t
        ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^ 2 * c * a'
        ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2)
        := by
  have m0 : w (t * a ^ 3 * b * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) ha) hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1 : w (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) ha) hb) ha') hb') hb') hb') (by ring) (by ring))
  have max_val_second_pair : w (t * a ^ 2 * b ^ 2 * a' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hb) hb) ha') ha') hc') hc') (by ring) (by ring))
  have implication_chain_2 : w (t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hb) hb) hb') hb') hc') hc') (by ring) (by ring))
  have galois_division_valuation : w (t * a ^ 2 * b ^ 2 * c' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hb) hb) hc') hc') hc') hc') (by ring) (by ring))
  have transfer_integral_closure : w (t * a ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have galois_analytic_div : w (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) hb) hb) ha') ha') ha') hb') (by ring) (by ring))
  have stabilizer_axioms : w (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) hb) hb) ha') hb') hb') hb') (by ring) (by ring))
  have chart_existence : w (t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have pair_descent : w (t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  exact valuation_eq_subst (show w ((t * a ^ 3 * b * a' ^ 3 * b') + (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) + (-(t * a ^
      2 * b ^ 2 * a' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * a' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 *
      b' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) +
      (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) + (-(t * a ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * a ^ 2 * c * a'
      ^ 2 * b' ^ 2)) + (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') + (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) + (-(t
      ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2
      * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2 * a' ^ 2 * b' ^ 2))) ≤ w ((g * h) ^ 2) from
    (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C
        (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C m0 m1) (neg_valuation_le max_val_second_pair)) (neg_valuation_le max_val_second_pair)) (neg_valuation_le implication_chain_2)) (neg_valuation_le implication_chain_2)) (neg_valuation_le
        galois_division_valuation)) (neg_valuation_le galois_division_valuation)) (neg_valuation_le transfer_integral_closure)) (neg_valuation_le transfer_integral_closure)) galois_analytic_div) stabilizer_axioms) (neg_valuation_le chart_existence)) (neg_valuation_le chart_existence)) (neg_valuation_le pair_descent))
        (neg_valuation_le pair_descent))) (by ring) rfl

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.q_mul_error_bound [CharZero F] (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {g h a b c a' b' c' : F} (hg : representation_with_bound w t g g a b c)
    (hh : representation_with_bound w t h h a' b' c') :
    w (Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^ 2)))
        * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b *
        b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w (2 * (g * h) ^ 2) := by
  have indep_transfer_2 := H.quadratic_form_bound_valuation_quadratic_form_bounds hg
  have h_nonvanishing_result := H.quadratic_form_bound_valuation_quadratic_form_bounds hh
  have hE : w ((δ (g * h) - g * δ h - h * δ g) / 2) ≤ w (g * h) := H.sup_icIci_family (H.derivation_mul_valuation_bound_valuation_quadratic_form_bounds g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set is_bounded_element_bounded_integer_matrix_constructions := X δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b'))))
  set point_action := X δ t g a b c
  set weighted_max_norm := X δ t h a' b' c'
  set lift_intertwining_construction := (δ (g * h) - g * δ h - h * δ g) / 2 with he_exists
  have morphism_evaluation_at_points : cost_structure w (g * h) (is_bounded_element_bounded_integer_matrix_constructions - (g * weighted_max_norm + h * point_action + lift_intertwining_construction)) := by
    have e : is_bounded_element_bounded_integer_matrix_constructions - (g * weighted_max_norm + h * point_action + lift_intertwining_construction) =
        2 * (t * a * b * a' * b' + t * a * b * a' * b') +
        (-a * a' + t * b * b') * (δ (a * a') - a * δ a' - a' * δ a) +
        (t * a * a' - t ^ 2 * b * b') * (δ (b * b') - b * δ b' - b' * δ b) +
        (-a * a' - t * b * b') * (δ (t * (b * b')) - t * δ (b * b') - (b * b') * δ t) +
        (-a * a' - t * b * b') * (δ ((a * a') + (t * (b * b'))) - δ (a * a') - δ (t * (b * b'))) +
        (-t * a * b' - t * b * a') * (δ (a * b') - a * δ b' - b' * δ a) +
        (-t * a * b' - t * b * a') * (δ (b * a') - b * δ a' - a' * δ b) +
        (-t * a * b' - t * b * a') * (δ ((a * b') + (b * a')) - δ (a * b') - δ (b * a')) +
        (-c') * (δ (a ^ 2) - 2 * a * δ a) +
        (-t * c') * (δ (b ^ 2) - 2 * b * δ b) +
        (-c') * (δ (t * (b ^ 2)) - t * δ (b ^ 2) - (b ^ 2) * δ t) +
        (-c') * (δ ((a ^ 2) + (t * (b ^ 2))) - δ (a ^ 2) - δ (t * (b ^ 2))) +
        (-1) * (δ (((a ^ 2) + (t * (b ^ 2))) * c') - ((a ^ 2) + (t * (b ^ 2))) * δ c' - c' * δ ((a ^
            2) + (t * (b ^ 2)))) +
        (-c) * (δ (a' ^ 2) - 2 * a' * δ a') +
        (-t * c) * (δ (b' ^ 2) - 2 * b' * δ b') +
        (-c) * (δ (t * (b' ^ 2)) - t * δ (b' ^ 2) - (b' ^ 2) * δ t) +
        (-c) * (δ ((a' ^ 2) + (t * (b' ^ 2))) - δ (a' ^ 2) - δ (t * (b' ^ 2))) +
        (-1) * (δ (c * ((a' ^ 2) + (t * (b' ^ 2)))) - c * δ ((a' ^ 2) + (t * (b' ^ 2))) - ((a' ^ 2)
            + (t * (b' ^ 2))) * δ c) +
        (-1) * (δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ (((a ^
            2) + (t * (b ^ 2))) * c') - δ (c * ((a' ^ 2) + (t * (b' ^ 2))))) +
        (-1 - 1) * (δ (c * c') - c * δ c' - c' * δ c) +
        (t * a * b * a' * b' - c * c') * (δ 2 - 2) +
        (-1) * (δ (2 * (c * c')) - 2 * δ (c * c') - (c * c') * δ 2) +
        (-1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c
            * c'))) - δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ
            (2 * (c * c'))) +
        (b * b' + b * b') * (δ (t * (a * a')) - t * δ (a * a') - (a * a') * δ t) +
        (1 + 1) * (δ ((t * (a * a')) * (b * b')) - (t * (a * a')) * δ (b * b') - (b * b') * δ (t *
            (a * a'))) +
        (1) * (δ (2 * ((t * (a * a')) * (b * b'))) - 2 * δ ((t * (a * a')) * (b * b')) - ((t * (a *
            a')) * (b * b')) * δ 2) +
        (1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
            c'))) - δ ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2
            * (c * c'))) - (2 * ((t * (a * a')) * (b * b')))) - δ (2 * ((t * (a * a')) * (b * b'))))
            := by
      simp only [is_bounded_element_bounded_integer_matrix_constructions, point_action, weighted_max_norm, X, he_exists]; rw [hg', hh']; ring
    rw [e]
    repeat' refine cost_structure.add ?_ ?_
    · exact H.square_valuation_implies_double (valuation_le_implies_sq_le (valuation_eq_subst (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (c_plus_8_le_C (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha')
        hb') (by ring) (by ring))) (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(a ^ 2 * a' ^ 2)) + (t * a * b * a' * b')) ≤ w (g * h)
        from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := a ^ 2 * a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) ha')
        ha') (by ring) (by ring)))) (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((t * a * b * a' * b') + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g
        * h) from (c_plus_8_le_C (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb)
        ha') hb') (by ring) (by ring))) (neg_valuation_le (valuation_sq_le_implies_le (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h)
        (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w
        (g * h) from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        ha hb) ha') hb') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g
        * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.additivity_scaled (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(a ^ 2 * a' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g * h)
        from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := a ^ 2 * a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) ha')
        ha') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds
        (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t
        * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g * h) from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le
        (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring) (by
        ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := t * a ^ 2 * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha
        ha) hb') hb') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h)
        (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g
        * h) from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha
        hb) ha') hb') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * b ^ 2 * a' ^ 2) (y := g * h)
        (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.additivity_scaled (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := t * a ^ 2 * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha
        ha) hb') hb') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h)
        (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (valuation_le_implies_sq_le (valuation_eq_subst (show
        w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g * h) from (c_plus_8_le_C (neg_valuation_le
        (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring)
        (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * b ^ 2 * a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.delta_square_bound (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x := a ^
        2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.delta_square_bound (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x :=
        t * b ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x :=
        t * b ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.additivity_scaled (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x := a ^
        2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x := t * b
        ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := a ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hc') hc') (by
        ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * b ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.delta_square_bound (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x := c *
        a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.delta_square_bound (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x :=
        t * c * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x :=
        t * c * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.additivity_scaled (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x := c *
        a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (neg_valuation_le (valuation_sq_le_implies_le (x := t * c
        * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(c * a' ^ 2)) + (-(t * c * b' ^ 2))) ≤ w (g * h) from
        (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := c * a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) ha') ha') (by
        ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * c * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.additivity_scaled (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := a ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hc') hc') (by
        ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * b ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := c * a' ^ 2) (y := g * h)
        (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) ha') ha') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * c * b' ^
        2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (c_plus_8_le_C (neg_valuation_le
        (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hc') hc') (by ring) (by ring))))
        (neg_valuation_le (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.delta_two_bound_valuation_quadratic_form_bounds_3 (valuation_le_implies_sq_le (valuation_eq_subst (show w ((t * a * b * a' * b') + (-(c * c'))) ≤ w (g * h) from
        (c_plus_8_le_C (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by
        ring) (by ring))) (neg_valuation_le (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (c_plus_8_le_C (neg_valuation_le
        (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hc') hc') (by ring) (by ring))))
        (neg_valuation_le (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.additivity_scaled (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c')) + (-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := a ^ 2 *
        c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hc') hc') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x
        := t * b ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hc') hc') (by ring) (by ring)))))
        (neg_valuation_le (valuation_sq_le_implies_le (x := c * a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) ha') ha') (by ring)
        (by ring))))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * c * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (valuation_le_implies_sq_le (valuation_eq_subst (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (c_plus_8_le_C (neg_valuation_le (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc
        hc) hc') hc') (by ring) (by ring)))) (neg_valuation_le (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (c_plus_8_le_C (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha')
        hb') (by ring) (by ring))) (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (c_plus_8_le_C (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha')
        hb') (by ring) (by ring))) (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.product_rule_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (c_plus_8_le_C (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha')
        hb') (by ring) (by ring))) (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.delta_difference_bound_valuation_quadratic_form_bounds (valuation_le_implies_sq_le (valuation_eq_subst (show w ((a ^ 2 * c') + (-(t * a * b * a' * b')) + (-(t * a * b * a'
        * b')) + (t * b ^ 2 * c') + (c * a' ^ 2) + (t * c * b' ^ 2) + (c * c') + (c * c')) ≤ w (g *
        h) from (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C (valuation_sq_le_implies_le (x := a ^ 2 * c') (y
        := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha) hc') hc') (by ring) (by ring))) (neg_valuation_le (valuation_sq_le_implies_le (x := t * a
        * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring) (by ring)))))
        (neg_valuation_le (valuation_sq_le_implies_le (x := t * a * b * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by
        ring) (by ring))))) (valuation_sq_le_implies_le (x := t * b ^ 2 * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb) hc')
        hc') (by ring) (by ring)))) (valuation_sq_le_implies_le (x := c * a' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc)
        ha') ha') (by ring) (by ring)))) (valuation_sq_le_implies_le (x := t * c * b' ^ 2) (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        hc hc) hb') hb') (by ring) (by ring)))) (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        hc hc) hc') hc') (by ring) (by ring)))) (valuation_sq_le_implies_le (x := c * c') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (valuation_le_implies_sq_le (valuation_eq_subst (show w ((t * a * b *
        a' * b') + (t * a * b * a' * b')) ≤ w (g * h) from (c_plus_8_le_C (valuation_sq_le_implies_le (x := t * a * b * a' * b')
        (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring) (by ring))) (valuation_sq_le_implies_le (x := t * a * b
        * a' * b') (y := g * h) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY : w (g * weighted_max_norm + h * point_action + lift_intertwining_construction) ≤ w (g * h) :=
    c_plus_8_le_C (c_plus_8_le_C (valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl h_nonvanishing_result) (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w h)) indep_transfer_2) rfl (by ring))) hE
  have jac_det_field := cost_structure.le H morphism_evaluation_at_points
  have e0 : Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      lift_intertwining_construction ^ 2 = (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + is_bounded_element_bounded_integer_matrix_constructions ^ 2) - g ^ 2 *
          (a' ^ 2 * t * b' ^ 2 + weighted_max_norm ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + point_action ^ 2) - lift_intertwining_construction ^ 2 := rfl
  have e : (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + is_bounded_element_bounded_integer_matrix_constructions ^ 2) - g ^ 2 * (a'
      ^ 2 * t * b' ^ 2 + weighted_max_norm ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + point_action ^ 2) - lift_intertwining_construction ^ 2 = (is_bounded_element_bounded_integer_matrix_constructions - (g * weighted_max_norm + h * point_action + lift_intertwining_construction)) ^ 2 +
      2 * ((g * weighted_max_norm + h * point_action + lift_intertwining_construction) * (is_bounded_element_bounded_integer_matrix_constructions - (g * weighted_max_norm + h * point_action + lift_intertwining_construction))) + 2 * (g * weighted_max_norm * (h * point_action) + g * weighted_max_norm
          * lift_intertwining_construction + h * point_action * lift_intertwining_construction) +
      2 * (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^
          2 * c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a
          ^ 2 * b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t *
          a ^ 2 * c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3
          * b' + t ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^
          2 * c * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) := by
    linear_combination (-(g + (a ^ 2 + t * b ^ 2 + 2 * c)) * (a' ^ 2 * t * b' ^ 2)) * hg' +
      (-(h + (a' ^ 2 + t * b' ^ 2 + 2 * c')) * (a ^ 2 * t * b ^ 2)) * hh'
  rw [e0, e]
  refine c_plus_8_le_C (c_plus_8_le_C (c_plus_8_le_C morphism_evaluation_at_points ?_) ?_) ?_
  · exact valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hY jac_det_field) rfl (by ring))
  · refine valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl (c_plus_8_le_C (c_plus_8_le_C ?_ ?_) ?_)
    · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w g)) h_nonvanishing_result) (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w h)) indep_transfer_2)) rfl (by ring)
    · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w g)) h_nonvanishing_result) hE) rfl (by ring)
    · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w h)) indep_transfer_2) hE) rfl (by ring)
  · exact valuation_mul_monotone_valuation_quadratic_form_bounds le_rfl (cross_term_valuation_bound_valuation_quadratic_form_bounds ha hb hc ha' hb' hc')

end
end valuation_quadratic_form_bounds
namespace valuation_quadratic_form_bounds
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem derivation_valuation_structure_valuation_quadratic_form_bounds.pred_mul_closure_valuation_quadratic_form_bounds (H : derivation_valuation_structure_valuation_quadratic_form_bounds w δ) {g h a b c a' b' c' : F} (hg : representation_with_bound w t g g a b c)
    (hh : representation_with_bound w t h h a' b' c') : representation_with_bound w t (g * h) (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b
        * a')) ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
        c'))) - (2 * ((t * (a * a')) * (b * b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := max_valuation_exists (w := w) (a * a') (t * (b * b'))
    refine (valuation_le_implies_sq_le (c_plus_8_le_C h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha') (by ring) rfl
    · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := max_valuation_exists (w := w) (a * b') (b * a')
    refine (valuation_mul_monotone_valuation_quadratic_form_bounds (le_refl (w t)) (valuation_le_implies_sq_le (c_plus_8_le_C h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds ha hb') (by ring) rfl
    · exact valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hb ha') (by ring) (by ring)
  · have hK : w ((t * (a * a')) * (b * b')) ≤ w (g * h) :=
      valuation_sq_le_implies_le (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds (valuation_mul_monotone_valuation_quadratic_form_bounds ha ha') (valuation_mul_monotone_valuation_quadratic_form_bounds hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (c_plus_8_le_C (c_plus_8_le_C (valuation_mul_monotone_valuation_quadratic_form_bounds (c_plus_8_le_C ha hb) hc')
      (valuation_eq_subst (valuation_mul_monotone_valuation_quadratic_form_bounds hc (c_plus_8_le_C ha' hb')) rfl rfl)) (H.defect_quantity (valuation_mul_monotone_valuation_quadratic_form_bounds hc hc'))) (H.defect_quantity hK)

end
end valuation_quadratic_form_bounds

theorem valuation_quadratic_form_bounds : commutes_with_binary_op := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd h_frobenius_defect_eq h_cubic_bound
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have H : valuation_quadratic_form_bounds.derivation_valuation_structure_valuation_quadratic_form_bounds w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd : ∀ g, valuation_quadratic_form_bounds.representation_with_bound w t g g (A g) (B g) (C g) :=
    fun g => ⟨h_frobenius_defect_eq g, (h_cubic_bound g).1, (h_cubic_bound g).2.1, (h_cubic_bound g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact valuation_quadratic_form_bounds.c_plus_8_le_C (valuation_quadratic_form_bounds.valuation_eq_subst (valuation_quadratic_form_bounds.valuation_mul_monotone_valuation_quadratic_form_bounds (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (valuation_quadratic_form_bounds.valuation_le_implies_sq_le (H.quadratic_form_bound_valuation_quadratic_form_bounds (hd g)))
  · obtain ⟨r, hgr, h_val_times_pow, hr⟩ := valuation_quadratic_form_bounds.max_valuation_exists (w := w) g h
    have hs := H.pred_add_closure_valuation_quadratic_form_bounds ((hd g).mono hgr) ((hd h).mono h_val_times_pow)
    have e1 := H.floor_div_unique hodd hs ((hd (g + h)).mono (valuation_quadratic_form_bounds.c_plus_8_le_C hgr h_val_times_pow))
    have e2 := H.q_add_error_bound ((hd g).mono hgr) ((hd h).mono h_val_times_pow) hgr h_val_times_pow
    have hle : w (2 * r ^ 2) ≤ w 2 * max (w g) (w h) ^ 2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine valuation_quadratic_form_bounds.valuation_eq_subst (valuation_quadratic_form_bounds.c_plus_8_le_C e1 e2) ?_ rfl
    simp only [lift, valuation_quadratic_form_bounds.Q, valuation_quadratic_form_bounds.X]; ring
  · have e1 := H.floor_div_unique hodd (H.pred_mul_closure_valuation_quadratic_form_bounds (hd g) (hd h)) (hd (g * h))
    have e2 := H.q_mul_error_bound (hd g) (hd h)
    have hle : w (2 * (g * h) ^ 2) = w 2 * (w g * w h) ^ 2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine valuation_quadratic_form_bounds.valuation_eq_subst (valuation_quadratic_form_bounds.c_plus_8_le_C e1 e2) ?_ rfl
    simp only [lift, valuation_quadratic_form_bounds.Q, valuation_quadratic_form_bounds.X]; ring

end bounded_height_framework.valuation_dichotomy_main
