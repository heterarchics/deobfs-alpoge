import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace derivation_valuation_error_bounds

theorem sq_le_sq_imp_le_derivation_valuation_error_bounds {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem sq_bound_product_bound {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : x * y ≤ M := by
  refine sq_le_sq_imp_le_derivation_valuation_error_bounds ?_
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem scaled_sq_bound_product_bound {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * x * y ≤ M := by
  refine sq_le_sq_imp_le_derivation_valuation_error_bounds ?_
  calc (c * x * y) ^ 2 = (c * x ^ 2) * (c * y ^ 2) := by simp only [sq]; ac_rfl
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem scaled_le_bound {c x M : Γ} (hc : c ≤ 1) (hx : x ≤ M) : c * x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

theorem derivation_additivity_valuation_bound (hδ : approximation_sequence 2 w δ) (g h : F) :
    w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h

theorem derivation_leibniz_valuation_bound_derivation_valuation_error_bounds (hδ : approximation_sequence 2 w δ) (g h : F) :
    w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h

theorem delta_sq_minus_g_delta_g_bound (hδ : approximation_sequence 2 w δ) (g : F) :
    w (δ (g ^ 2) - g * δ g - g * δ g) ≤ w 2 * w g ^ 2 := by
  simpa only [sq] using derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ g g

theorem delta_two_minus_two_bound (hδ : approximation_sequence 2 w δ) : w (δ 2 - 2) ≤ w 2 * w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime

def frobenius_lift_quotient_rule (δ : F → F) (t g a b r : F) : F :=
  δ g - 2 * a * δ a - 2 * t * b * δ b - b ^ 2 * δ t - 2 * δ r - 2 * r

def val (δ : F → F) (t g a b r : F) : F := a ^ 2 * t * b ^ 2 + (frobenius_lift_quotient_rule δ t g a b r / 2) ^ 2

theorem cross_term_valuation_bound_derivation_valuation_error_bounds (hδ : approximation_sequence 2 w δ) (h2 : w 2 < 1) {t g a b r : F} {M : Γ}
    (ha : w a ^ 2 ≤ M) (hb : w t * w b ^ 2 ≤ M) (hr : w r ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) : w (frobenius_lift_quotient_rule δ t g a b r) ≤ w 2 * M := by
  subst hg
  have h21 : w 2 ≤ 1 := h2.le
  have ha' : w (a ^ 2) ≤ M := by rwa [map_pow]
  have hb' : w (t * b ^ 2) ≤ M := by rwa [map_mul, map_pow]
  have hs : w (a ^ 2 + t * b ^ 2) ≤ M := Valuation.map_add_le w ha' hb'
  have radius_bound_3 : w (2 * r) ≤ M := by rw [map_mul]; exact scaled_le_bound h21 hr
  have e : frobenius_lift_quotient_rule δ t (a ^ 2 + t * b ^ 2 + 2 * r) a b r =
      (δ (a ^ 2 + t * b ^ 2 + 2 * r) - δ (a ^ 2 + t * b ^ 2) - δ (2 * r)) +
      (δ (a ^ 2 + t * b ^ 2) - δ (a ^ 2) - δ (t * b ^ 2)) +
      (δ (a ^ 2) - a * δ a - a * δ a) + (δ (t * b ^ 2) - t * δ (b ^ 2) - b ^ 2 * δ t) +
      t * (δ (b ^ 2) - b * δ b - b * δ b) + (δ (2 * r) - 2 * δ r - r * δ 2) +
      r * (δ 2 - 2) := by
    unfold frobenius_lift_quotient_rule; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (derivation_additivity_valuation_bound hδ _ _).trans (by gcongr; exact max_le hs radius_bound_3)
  · exact (derivation_additivity_valuation_bound hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (delta_sq_minus_g_delta_g_bound hδ a).trans (by gcongr)
  · exact (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ t (b ^ 2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t * w (δ (b ^ 2) - b * δ b - b * δ b) ≤ w t * (w 2 * w b ^ 2) := by
          gcongr; exact delta_sq_minus_g_delta_g_bound hδ b
      _ = w 2 * (w t * w b ^ 2) := mul_left_comm _ _ _
      _ ≤ w 2 * M := by gcongr
  · exact (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ 2 r).trans (by gcongr; exact scaled_le_bound h21 hr)
  · rw [map_mul]
    calc w r * w (δ 2 - 2) ≤ M * (w 2 * w 2) := mul_le_mul' hr (delta_two_minus_two_bound hδ)
      _ = w 2 * (w 2 * M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2 * M := by gcongr; exact scaled_le_bound h21 le_rfl

theorem decomposition_existence_derivation_valuation_error_bounds (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) {t : F} (ht : is_special_element_valuation_dichotomy_main w t) (g : F) :
    ∃ a b r : F, g = a ^ 2 + t * b ^ 2 + 2 * r ∧ w a ^ 2 ≤ w g ∧ w t * w b ^ 2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_pow_le_pow_6
  have hab : w (a ^ 2 + t * b ^ 2) ≤ w g := by
    have : a ^ 2 + t * b ^ 2 = g - (g - a ^ 2 - t * b ^ 2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (scaled_le_bound h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a ^ 2 - t * b ^ 2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h

theorem max_square_bound {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem scaled_max_square_bound {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem dual_coefficient_eval {c E : F} {X M : Γ} (h : w E ≤ w 2 * X) (hc : w c * X ≤ M) :
    w (c * E) ≤ w 2 * M := by
  rw [map_mul]
  calc w c * w E ≤ w c * (w 2 * X) := by gcongr
    _ = w 2 * (w c * X) := mul_left_comm _ _ _
    _ ≤ w 2 * M := by gcongr

theorem auxiliary_decomposition_bound (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) {t : F} (ht : is_special_element_valuation_dichotomy_main w t) {a' b' r x y s : F}
    {M : Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hr' : w (r + s + a' * x + t * b' * y) ≤ M) (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w x ^ 2 ≤ w 2 * M ∧ w t * w y ^ 2 ≤ w 2 * M ∧ w s ≤ M := by
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_pow_le_pow_6
  have hN2 : max (w x ^ 2) (w t * w y ^ 2) = w 2 * w s := by
    rw [← ht.2.1, hxy, map_mul]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : w s ≤ max M (max (w a' * w x) (w t * w b' * w y)) := by
    have : s = (r + s + a' * x + t * b' * y) - r - a' * x - t * b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have norm_inv_two_complex_le_one : max (w a' * w x) (w t * w b' * w y) ^ 2 ≤ M * (w 2 * w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t * w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t * w b' * w y) ^ 2 = (w t * w b' ^ 2) * (w t * w y ^ 2) := by
            simp only [sq]; ac_rfl
        _ ≤ M * _ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x) ^ 2 = w a' ^ 2 * w x ^ 2 := mul_pow _ _ _
        _ ≤ M * _ := mul_le_mul' ha' (le_max_left _ _)
  have hNM : w 2 * w s ≤ w 2 * M := by
    set c := max (w a' * w x) (w t * w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact eval2_homogeneous_scaling_compatible_embedding_lifting.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := eval2_homogeneous_scaling_compatible_embedding_lifting.trans (max_le h le_rfl)
      have key : c * c ≤ c * (w 2 * M) := by
        calc c * c = c ^ 2 := (sq c).symm
          _ ≤ M * (w 2 * w s) := norm_inv_two_complex_le_one
          _ ≤ M * (w 2 * c) := by gcongr
          _ = c * (w 2 * M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2 * w s ≤ w 2 * c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc : c ≤ w 2 * M := le_of_mul_le_mul_left key h0
        calc w 2 * w s ≤ w 2 * c := by gcongr
          _ ≤ w 2 * (w 2 * M) := by gcongr
          _ ≤ w 2 * M := by gcongr; exact scaled_le_bound h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩

theorem cross_term_difference_bound (hδ : approximation_sequence 2 w δ) (h2 : w 2 < 1) {t g a' b' r x y s : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hx : w x ^ 2 ≤ w 2 * M) (hy : w t * w y ^ 2 ≤ w 2 * M) (hs : w s ≤ M)
    (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w (frobenius_lift_quotient_rule δ t g (a' + x) (b' + y) r - frobenius_lift_quotient_rule δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hM : w 2 * M ≤ M := scaled_le_bound h21 le_rfl
  have h_extra_25 : w x ^ 2 ≤ M := hx.trans hM
  have is_step_fn : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := sq_bound_product_bound ha' h_extra_25
  have hby : w t * w b' * w y ≤ M := scaled_sq_bound_product_bound hb' is_step_fn
  have hm : max (w a') (w x) ^ 2 ≤ M := max_square_bound ha' h_extra_25
  have hm' : w t * max (w b') (w y) ^ 2 ≤ M := scaled_max_square_bound hb' is_step_fn
  have h_delta_eq : δ (x ^ 2 + t * y ^ 2) = δ (2 * s) := congrArg δ hxy
  have e : frobenius_lift_quotient_rule δ t g (a' + x) (b' + y) r - frobenius_lift_quotient_rule δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) =
      (δ (x ^ 2) - x * δ x - x * δ x) + t * (δ (y ^ 2) - y * δ y - y * δ y) +
      (δ (t * y ^ 2) - t * δ (y ^ 2) - y ^ 2 * δ t) +
      (δ (x ^ 2 + t * y ^ 2) - δ (x ^ 2) - δ (t * y ^ 2)) + (-s) * (δ 2 - 2) +
      (-1) * (δ (2 * s) - 2 * δ s - s * δ 2) +
      (-(2 * (a' + x))) * (δ (a' + x) - δ a' - δ x) +
      (-(2 * t * (b' + y))) * (δ (b' + y) - δ b' - δ y) +
      2 * (δ (r + s + a' * x + t * b' * y) - δ (r + s + a' * x) - δ (t * b' * y)) +
      2 * (δ (r + s + a' * x) - δ (r + s) - δ (a' * x)) + 2 * (δ (r + s) - δ r - δ s) +
      2 * (δ (a' * x) - a' * δ x - x * δ a') +
      2 * (δ (t * b' * y) - t * b' * δ y - y * δ (t * b')) +
      (2 * y) * (δ (t * b') - t * δ b' - b' * δ t) := by
    unfold frobenius_lift_quotient_rule; linear_combination (-1 : F) * h_delta_eq
  rw [e]
  have hrs : w (r + s) ≤ M := Valuation.map_add_le w hr hs
  have kernel_nonzero_hyp : w (a' * x) ≤ M := by rwa [map_mul]
  have h_val_sum_bound : w (r + s + a' * x) ≤ M := Valuation.map_add_le w hrs kernel_nonzero_hyp
  have eval_ne_zero_2 : w (t * b' * y) ≤ M := by rwa [map_mul, map_mul]
  have exists_lift_with_decomposition : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (delta_sq_minus_g_delta_g_bound hδ x).trans (by gcongr)
  · exact dual_coefficient_eval (delta_sq_minus_g_delta_g_bound hδ y) hy
  · exact (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ t (y ^ 2)).trans (by rw [map_pow]; gcongr)
  · exact (derivation_additivity_valuation_bound hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine dual_coefficient_eval (delta_two_minus_two_bound hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact sq_bound_product_bound ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine scaled_sq_bound_product_bound ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (exists_lift_with_decomposition (max_le h_val_sum_bound eval_ne_zero_2))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (exists_lift_with_decomposition (max_le hrs kernel_nonzero_hyp))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (exists_lift_with_decomposition (max_le hr hs))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (exists_lift_with_decomposition hax)
  · refine dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (exists_lift_with_decomposition ?_)
    rwa [map_mul]
  · refine dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y * (w t * w b') = w t * w b' * w y := mul_comm _ _
      _ ≤ M := hby

section sizes
variable {X Y M c : Γ}

theorem product_le_c_m_sq_both_le_m (hX : X ≤ M) (hY : Y ≤ M) : c * X * Y ≤ c * M ^ 2 := by
  rw [sq, ← mul_assoc]; gcongr

theorem product_le_c_m_sq_one_le_cm (hX : X ≤ M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)

theorem product_le_c_m_sq_one_le_cm_sym (hX : X ≤ c * M) (hY : Y ≤ M) : X * Y ≤ c * M ^ 2 := by
  rw [mul_comm]; exact product_le_c_m_sq_one_le_cm hY hX

theorem scaled_product_le_c_m_sq_c_le_one (hc : c ≤ 1) (hX : X ≤ M) (hY : Y ≤ c * M) : c * X * Y ≤ c * M ^ 2 :=
  product_le_c_m_sq_both_le_m hX (hY.trans (scaled_le_bound hc le_rfl))

theorem product_le_c_m_sq_both_le_cm_c_le_one (hc : c ≤ 1) (hX : X ≤ c * M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  product_le_c_m_sq_one_le_cm (hX.trans (scaled_le_bound hc le_rfl)) hY

end sizes

theorem valuation_half_bound_derivation_valuation_error_bounds (h_pow_le_pow_6 : (2 : F) ≠ 0) {z : F} {M : Γ} (h : w z ≤ w 2 * M) : w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h_pow_le_pow_6), mul_comm]; exact h

theorem floor_div_unique (hδ : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) {t : F} (ht : is_special_element_valuation_dichotomy_main w t)
    {g a b r a' b' r' : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M) (hr' : w r' ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) (hg' : g = a' ^ 2 + t * b' ^ 2 + 2 * r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s + a' * x + t * b' * y := ⟨r' - r - a' * x - t * b' * y, by ring⟩
  have hxy : x ^ 2 + t * y ^ 2 = 2 * s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := auxiliary_decomposition_bound h2 h_pow_le_pow_6 ht ha' hb' hr hr' hxy
  have hε0 := cross_term_difference_bound hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := cross_term_valuation_bound_derivation_valuation_error_bounds hδ h2 ha' hb' hr' hg'
  have hM : w 2 * M ≤ M := scaled_le_bound h21 le_rfl
  have h_extra_25 : w x ^ 2 ≤ M := hx.trans hM
  have is_step_fn : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := sq_bound_product_bound ha' h_extra_25
  have hby : w t * w b' * w y ≤ M := scaled_sq_bound_product_bound hb' is_step_fn
  have hu : w (a' * x + t * b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, circle_integrable⟩ : ∃ ε, frobenius_lift_quotient_rule δ t g (a' + x) (b' + y) r =
      frobenius_lift_quotient_rule δ t g a' b' (r + s + a' * x + t * b' * y) + 2 * (a' * x + t * b' * y) + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 ?_
    have : frobenius_lift_quotient_rule δ t g (a' + x) (b' + y) r - frobenius_lift_quotient_rule δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) = ε := by rw [circle_integrable]; ring
    rwa [this] at hε0
  rw [circle_integrable]
  generalize frobenius_lift_quotient_rule δ t g a' b' (r + s + a' * x + t * b' * y) = D at hD0 ⊢
  have hD : w (D / 2) ≤ M := valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 hD0
  have key : w (2 * (D / 2) * (a' * x + t * b' * y) + 2 * (D / 2) * (ε / 2) + a' ^ 2 * x ^ 2 +
      2 * (a' * x) * (t * b' * y) + (t * b' ^ 2) * (t * y ^ 2) +
      2 * (a' * x + t * b' * y) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a' ^ 2 * (t * b' * y) + 2 * (a' * x) * (t * b' ^ 2) + 2 * (a' * x) * (t * b' * y) +
      a' ^ 2 * (t * y ^ 2) + x ^ 2 * (t * b' ^ 2) + x ^ 2 * (t * y ^ 2) +
      2 * (a' * x) * (t * b' * y) + 2 * (a' * x) * (t * y ^ 2) + 2 * (t * b' * y) * x ^ 2)
      ≤ w 2 * M ^ 2 := by
    have hb2 : w t * w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hD hu
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 hD hε
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_one_le_cm ha' hx
    · simp only [map_mul]; exact product_le_c_m_sq_both_le_m hax hby
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_one_le_cm hb2 hy
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 hu hε
    · rw [map_pow, sq]; exact product_le_c_m_sq_both_le_cm_c_le_one h21 hε hε
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_both_le_m ha' hby
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_both_le_m hax hb2
    · simp only [map_mul]; exact product_le_c_m_sq_both_le_m hax hby
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_one_le_cm ha' hy
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_one_le_cm_sym hx hb2
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_both_le_cm_c_le_one h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact product_le_c_m_sq_both_le_m hax hby
    · simp only [map_mul, map_pow]; exact scaled_product_le_c_m_sq_c_le_one h21 hax hy
    · simp only [map_mul, map_pow]; exact scaled_product_le_c_m_sq_c_le_one h21 hby hx
  convert key using 2
  field_simp
  ring

theorem delta_symmetrization_bound (hδ : approximation_sequence 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have := derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := derivation_additivity_valuation_bound hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring

theorem ad (hδ : approximation_sequence 2 w δ) (h2 : w 2 < 1) {t g h a1 g23_has_valuation_one r1 a2 product_le_exponential r2 : F} {M : Γ}
    (imaginary_part_inequality : w a1 ^ 2 ≤ M) (hb1 : w t * w g23_has_valuation_one ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (main_implication_one_holds_number_theoretic_transfer : w a2 ^ 2 ≤ M) (hb2 : w t * w product_le_exponential ^ 2 ≤ M) (norm_inv_two_real_le_one : w r2 ≤ M) :
    w (frobenius_lift_quotient_rule δ t (g + h) (a1 + a2) (g23_has_valuation_one + product_le_exponential) (r1 + r2 + -(a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) -
      (δ (g + h) - δ g - δ h) - frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 - frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 -
      2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hm : max (w a1) (w a2) ^ 2 ≤ M := max_square_bound imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer
  have hm' : w t * max (w g23_has_valuation_one) (w product_le_exponential) ^ 2 ≤ M := scaled_max_square_bound hb1 hb2
  have h_idempotent_3 : w a1 * w a2 ≤ M := sq_bound_product_bound imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer
  have h_place_height_2 : w t * w g23_has_valuation_one * w product_le_exponential ≤ M := scaled_sq_bound_product_bound hb1 hb2
  have h_le_trans : w (a1 * a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t * g23_has_valuation_one * product_le_exponential) ≤ M := by rwa [map_mul, map_mul]
  have hp : w (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) ≤ M := Valuation.map_add_le w h_le_trans hbb'
  have h_r_le_r_prime : w (r1 + r2) ≤ M := Valuation.map_add_le w hr1 norm_inv_two_real_le_one
  have exists_lift_with_decomposition : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  have e : frobenius_lift_quotient_rule δ t (g + h) (a1 + a2) (g23_has_valuation_one + product_le_exponential) (r1 + r2 + -(a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) -
      (δ (g + h) - δ g - δ h) - frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 - frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 -
      2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) =
      (-(2 * (a1 + a2))) * (δ (a1 + a2) - δ a1 - δ a2) +
      (-(2 * t * (g23_has_valuation_one + product_le_exponential))) * (δ (g23_has_valuation_one + product_le_exponential) - δ g23_has_valuation_one - δ product_le_exponential) +
      (-2) * (δ (r1 + r2) - δ r1 - δ r2) + 2 * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (2 * product_le_exponential) * (δ (t * g23_has_valuation_one) - t * δ g23_has_valuation_one - g23_has_valuation_one * δ t) +
      2 * (δ (t * g23_has_valuation_one * product_le_exponential) - t * g23_has_valuation_one * δ product_le_exponential - product_le_exponential * δ (t * g23_has_valuation_one)) +
      2 * (δ (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) - δ (a1 * a2) - δ (t * g23_has_valuation_one * product_le_exponential)) +
      (-2) * (δ (-(a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) + δ (a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) +
      (-2) * (δ (r1 + r2 + -(a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) - δ (r1 + r2) -
        δ (-(a1 * a2 + t * g23_has_valuation_one * product_le_exponential))) := by
    unfold frobenius_lift_quotient_rule; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact sq_bound_product_bound ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine scaled_sq_bound_product_bound ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) ?_
    rw [Valuation.map_neg]; exact exists_lift_with_decomposition (max_le hr1 norm_inv_two_real_le_one)
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (exists_lift_with_decomposition h_idempotent_3)
  · refine dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w product_le_exponential * (w t * w g23_has_valuation_one) = w t * w g23_has_valuation_one * w product_le_exponential := mul_comm _ _
      _ ≤ M := h_place_height_2
  · refine dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (exists_lift_with_decomposition ?_)
    rwa [map_mul]
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (exists_lift_with_decomposition (max_le h_le_trans hbb'))
  · refine dual_coefficient_eval (delta_symmetrization_bound hδ _) ?_
    rw [Valuation.map_neg]; exact exists_lift_with_decomposition hp
  · refine dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) ?_
    rw [Valuation.map_neg]; exact exists_lift_with_decomposition (max_le h_r_le_r_prime (by rwa [Valuation.map_neg]))

theorem val_addition_error_bound_v2 (hδ : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) {t g h a1 g23_has_valuation_one r1 a2 product_le_exponential r2 : F}
    {M : Γ} (imaginary_part_inequality : w a1 ^ 2 ≤ M) (hb1 : w t * w g23_has_valuation_one ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (main_implication_one_holds_number_theoretic_transfer : w a2 ^ 2 ≤ M) (hb2 : w t * w product_le_exponential ^ 2 ≤ M) (norm_inv_two_real_le_one : w r2 ≤ M)
    (hg : g = a1 ^ 2 + t * g23_has_valuation_one ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * product_le_exponential ^ 2 + 2 * r2) :
    w (val δ t (g + h) (a1 + a2) (g23_has_valuation_one + product_le_exponential) (r1 + r2 + -(a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) -
      val δ t g a1 g23_has_valuation_one r1 - val δ t h a2 product_le_exponential r2 - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
      w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 imaginary_part_inequality hb1 hr1 main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one
  have hD1 := cross_term_valuation_bound_derivation_valuation_error_bounds hδ h2 imaginary_part_inequality hb1 hr1 hg
  have local_cont_diff_congruence_2 := cross_term_valuation_bound_derivation_valuation_error_bounds hδ h2 main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one hh
  have h_frobenius_defect_eq : ∀ {a b r : F}, w a ^ 2 ≤ M → w t * w b ^ 2 ≤ M → w r ≤ M →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact scaled_le_bound h21 hr)
  have morphism_evaluation_at_points : w (δ (g + h) - δ g - δ h) ≤ w 2 * M := (derivation_additivity_valuation_bound hδ g h).trans (by
    gcongr; exact max_le (hg ▸ h_frobenius_defect_eq imaginary_part_inequality hb1 hr1) (hh ▸ h_frobenius_defect_eq main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one))
  have h_idempotent_3 : w a1 * w a2 ≤ M := sq_bound_product_bound imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer
  have h_place_height_2 : w t * w g23_has_valuation_one * w product_le_exponential ≤ M := scaled_sq_bound_product_bound hb1 hb2
  have hp : w (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, circle_integrable⟩ : ∃ ε, frobenius_lift_quotient_rule δ t (g + h) (a1 + a2) (g23_has_valuation_one + product_le_exponential) (r1 + r2 + -(a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) =
      (δ (g + h) - δ g - δ h) + frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 + frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 +
      2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) + ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 ?_
    have : frobenius_lift_quotient_rule δ t (g + h) (a1 + a2) (g23_has_valuation_one + product_le_exponential) (r1 + r2 + -(a1 * a2 + t * g23_has_valuation_one * product_le_exponential)) -
      (δ (g + h) - δ g - δ h) - frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 - frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 -
      2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) = ε := by rw [circle_integrable]; ring
    rwa [this] at hE
  rw [circle_integrable]
  generalize frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 = D1 at hD1 ⊢
  generalize frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 = D2 at local_cont_diff_congruence_2 ⊢
  generalize δ (g + h) - δ g - δ h = Z at morphism_evaluation_at_points ⊢
  subst hg hh
  have hα := valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 morphism_evaluation_at_points
  have he1 := valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 hD1
  have e2_intertwining := valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 local_cont_diff_congruence_2
  have key : w (2 * (Z / 2) * (D1 / 2) + 2 * (Z / 2) * (D2 / 2) +
      2 * (Z / 2) * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) + 2 * (Z / 2) * (ε / 2) + 2 * (D1 / 2) * (D2 / 2) +
      2 * (D1 / 2) * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) + 2 * (D1 / 2) * (ε / 2) +
      2 * (D2 / 2) * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) + 2 * (D2 / 2) * (ε / 2) +
      2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a1 ^ 2 * (t * g23_has_valuation_one * product_le_exponential) + 2 * a2 ^ 2 * (t * g23_has_valuation_one * product_le_exponential) + 2 * (a1 * a2) * (t * g23_has_valuation_one ^ 2) +
      2 * (a1 * a2) * (t * product_le_exponential ^ 2) + 2 * (a1 * a2) * (t * g23_has_valuation_one * product_le_exponential) +
      2 * (a1 * a2) * (t * g23_has_valuation_one * product_le_exponential) + 2 * (a1 * a2) * (t * g23_has_valuation_one * product_le_exponential) +
      2 * (-r2) * a1 ^ 2 + 2 * (-r2) * (t * g23_has_valuation_one ^ 2) + 2 * (-r1) * a2 ^ 2 +
      2 * (-r1) * (t * product_le_exponential ^ 2) + 2 * (-(2 * r1)) * r2) ≤ w 2 * M ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hα he1
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hα e2_intertwining
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hα hp
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 hα hε
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m he1 e2_intertwining
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m he1 hp
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 he1 hε
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m e2_intertwining hp
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 e2_intertwining hε
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 hp hε
    · rw [map_pow, sq]; exact product_le_c_m_sq_both_le_cm_c_le_one h21 hε hε
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_both_le_m imaginary_part_inequality h_place_height_2
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_both_le_m main_implication_one_holds_number_theoretic_transfer h_place_height_2
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_both_le_m h_idempotent_3 hb1
    · simp only [map_mul, map_pow]; exact product_le_c_m_sq_both_le_m h_idempotent_3 hb2
    · simp only [map_mul]; exact product_le_c_m_sq_both_le_m h_idempotent_3 h_place_height_2
    · simp only [map_mul]; exact product_le_c_m_sq_both_le_m h_idempotent_3 h_place_height_2
    · simp only [map_mul]; exact product_le_c_m_sq_both_le_m h_idempotent_3 h_place_height_2
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact product_le_c_m_sq_both_le_m norm_inv_two_real_le_one imaginary_part_inequality
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact product_le_c_m_sq_both_le_m norm_inv_two_real_le_one hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact product_le_c_m_sq_both_le_m hr1 main_implication_one_holds_number_theoretic_transfer
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact product_le_c_m_sq_both_le_m hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact product_le_c_m_sq_both_le_m (scaled_le_bound h21 hr1) norm_inv_two_real_le_one
  convert key using 2
  field_simp
  ring

theorem product_valuation_bounds {t a1 g23_has_valuation_one r1 a2 product_le_exponential r2 : F} {gram_determinant_properties M2 : Γ}
    (imaginary_part_inequality : w a1 ^ 2 ≤ gram_determinant_properties) (hb1 : w t * w g23_has_valuation_one ^ 2 ≤ gram_determinant_properties) (hr1 : w r1 ≤ gram_determinant_properties)
    (main_implication_one_holds_number_theoretic_transfer : w a2 ^ 2 ≤ M2) (hb2 : w t * w product_le_exponential ^ 2 ≤ M2) (norm_inv_two_real_le_one : w r2 ≤ M2) :
    w (a1 * a2) ^ 2 ≤ gram_determinant_properties * M2 ∧ w (t * g23_has_valuation_one * product_le_exponential) ^ 2 ≤ gram_determinant_properties * M2 ∧
    w (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) ^ 2 ≤ gram_determinant_properties * M2 ∧ w t * w (a1 * product_le_exponential) ^ 2 ≤ gram_determinant_properties * M2 ∧
    w t * w (a2 * g23_has_valuation_one) ^ 2 ≤ gram_determinant_properties * M2 ∧ w t * w (a1 * product_le_exponential + a2 * g23_has_valuation_one) ^ 2 ≤ gram_determinant_properties * M2 ∧
    w (a1 ^ 2 + t * g23_has_valuation_one ^ 2) ≤ gram_determinant_properties ∧ w (a2 ^ 2 + t * product_le_exponential ^ 2) ≤ M2 ∧
    w (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) ≤ gram_determinant_properties * M2 ∧
    w (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2) +
      -(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) ≤ gram_determinant_properties * M2 := by
  have hu2 : w (a1 * a2) ^ 2 ≤ gram_determinant_properties * M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer
  have global_presentation_existence_conjecture_trivial : w (t * g23_has_valuation_one * product_le_exponential) ^ 2 ≤ gram_determinant_properties * M2 := by
    rw [map_mul, map_mul]
    calc (w t * w g23_has_valuation_one * w product_le_exponential) ^ 2 = (w t * w g23_has_valuation_one ^ 2) * (w t * w product_le_exponential ^ 2) := by
          simp only [sq]; ac_rfl
      _ ≤ gram_determinant_properties * M2 := mul_le_mul' hb1 hb2
  have exponential_inverse_for_level_two : w t * w (a1 * product_le_exponential) ^ 2 ≤ gram_determinant_properties * M2 := by
    rw [map_mul, mul_pow]
    calc w t * (w a1 ^ 2 * w product_le_exponential ^ 2) = w a1 ^ 2 * (w t * w product_le_exponential ^ 2) := mul_left_comm _ _ _
      _ ≤ gram_determinant_properties * M2 := mul_le_mul' imaginary_part_inequality hb2
  have hn2 : w t * w (a2 * g23_has_valuation_one) ^ 2 ≤ gram_determinant_properties * M2 := by
    rw [map_mul, mul_pow, mul_comm gram_determinant_properties]
    calc w t * (w a2 ^ 2 * w g23_has_valuation_one ^ 2) = w a2 ^ 2 * (w t * w g23_has_valuation_one ^ 2) := mul_left_comm _ _ _
      _ ≤ M2 * gram_determinant_properties := mul_le_mul' main_implication_one_holds_number_theoretic_transfer hb1
  have hS : ∀ {a b : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w (a ^ 2 + t * b ^ 2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY : w (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) ≤ gram_determinant_properties * M2 := by rw [map_mul]; exact sq_bound_product_bound hu2 global_presentation_existence_conjecture_trivial
  have h_r_le_r_prime : w (r1 * r2) ≤ gram_determinant_properties * M2 := by rw [map_mul]; exact mul_le_mul' hr1 norm_inv_two_real_le_one
  refine ⟨hu2, global_presentation_existence_conjecture_trivial, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (max_square_bound hu2 global_presentation_existence_conjecture_trivial), exponential_inverse_for_level_two, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (scaled_max_square_bound exponential_inverse_for_level_two hn2), hS imaginary_part_inequality hb1, hS main_implication_one_holds_number_theoretic_transfer hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w h_r_le_r_prime h_r_le_r_prime)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS main_implication_one_holds_number_theoretic_transfer hb2)
  · rw [map_mul, mul_comm gram_determinant_properties]; exact mul_le_mul' norm_inv_two_real_le_one (hS imaginary_part_inequality hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY

theorem valuation_scaling_transitivity {A B M : Γ} (e : A = w 2 * B) (h : B ≤ M) : A ≤ w 2 * M := by
  rw [e]; gcongr

theorem val_multiplication_error_bound (hδ : approximation_sequence 2 w δ) (h2 : w 2 < 1) {t g h a1 g23_has_valuation_one r1 a2 product_le_exponential r2 : F} {gram_determinant_properties M2 : Γ}
    (imaginary_part_inequality : w a1 ^ 2 ≤ gram_determinant_properties) (hb1 : w t * w g23_has_valuation_one ^ 2 ≤ gram_determinant_properties) (hr1 : w r1 ≤ gram_determinant_properties)
    (main_implication_one_holds_number_theoretic_transfer : w a2 ^ 2 ≤ M2) (hb2 : w t * w product_le_exponential ^ 2 ≤ M2) (norm_inv_two_real_le_one : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * g23_has_valuation_one ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * product_le_exponential ^ 2 + 2 * r2) :
    w (frobenius_lift_quotient_rule δ t (g * h) (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) (a1 * product_le_exponential + a2 * g23_has_valuation_one)
      (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) -
      (δ (g * h) - g * δ h - h * δ g) - g * frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 - h * frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1) ≤
      w 2 * (w 2 * (gram_determinant_properties * M2)) := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, global_presentation_existence_conjecture_trivial, analytic_equiv_property_implication, exponential_inverse_for_level_two, hn2, h_growth_bound_5, hS1, hS2, hY, -⟩ := product_valuation_bounds imaginary_part_inequality hb1 hr1 main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one
  have huv : w (a1 * a2) * w (t * g23_has_valuation_one * product_le_exponential) ≤ gram_determinant_properties * M2 := sq_bound_product_bound hu2 global_presentation_existence_conjecture_trivial
  have h_r_le_r_prime : w (r1 * r2) ≤ gram_determinant_properties * M2 := by rw [map_mul]; exact mul_le_mul' hr1 norm_inv_two_real_le_one
  have hX1 : w (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2)) ≤ gram_determinant_properties * M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2 : w (r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2)) ≤ gram_determinant_properties * M2 := by
    rw [map_mul, mul_comm gram_determinant_properties]; exact mul_le_mul' norm_inv_two_real_le_one hS1
  have h_x_cubed_le : w (r1 * r2 + r1 * r2) ≤ gram_determinant_properties * M2 := Valuation.map_add_le w h_r_le_r_prime h_r_le_r_prime
  have h_le_y_prime : w (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) ≤ gram_determinant_properties * M2 :=
    Valuation.map_add_le w hY hY
  have congruence_symmetric := Valuation.map_add_le w hX1 hX2
  have valuation_map_add_le := Valuation.map_add_le w congruence_symmetric h_x_cubed_le
  have four_a_sq_bound : w (-(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) ≤ gram_determinant_properties * M2 := by
    rwa [Valuation.map_neg]
  have exists_lift_with_decomposition : ∀ {X : Γ}, X ≤ gram_determinant_properties * M2 → w 2 * X ≤ w 2 * (gram_determinant_properties * M2) := fun h => by gcongr
  have h_mul_preserved : w (t * g23_has_valuation_one) * w product_le_exponential = w (t * g23_has_valuation_one * product_le_exponential) := (map_mul w _ _).symm
  have e : frobenius_lift_quotient_rule δ t (g * h) (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) (a1 * product_le_exponential + a2 * g23_has_valuation_one)
      (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) -
      (δ (g * h) - g * δ h - h * δ g) - g * frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 - h * frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 =
      2 * (2 * (r1 * r2)) + 2 * (2 * (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) +
      (-(2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential))) *
        (δ (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) - δ (a1 * a2) - δ (t * g23_has_valuation_one * product_le_exponential)) +
      (-(2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential))) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (-(2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential))) * (δ (t * g23_has_valuation_one * product_le_exponential) - t * g23_has_valuation_one * δ product_le_exponential - product_le_exponential * δ (t * g23_has_valuation_one)) +
      (-(2 * (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) * product_le_exponential)) * (δ (t * g23_has_valuation_one) - t * δ g23_has_valuation_one - g23_has_valuation_one * δ t) +
      (-(2 * t * (a1 * product_le_exponential + a2 * g23_has_valuation_one))) * (δ (a1 * product_le_exponential + a2 * g23_has_valuation_one) - δ (a1 * product_le_exponential) - δ (a2 * g23_has_valuation_one)) +
      (-(2 * t * (a1 * product_le_exponential + a2 * g23_has_valuation_one))) * (δ (a1 * product_le_exponential) - a1 * δ product_le_exponential - product_le_exponential * δ a1) +
      (-(2 * t * (a1 * product_le_exponential + a2 * g23_has_valuation_one))) * (δ (a2 * g23_has_valuation_one) - a2 * δ g23_has_valuation_one - g23_has_valuation_one * δ a2) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) -
        δ (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (-(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2)) - δ (r1 * r2 + r1 * r2)) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2)) -
        δ (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2)) - δ (r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2)) - r1 * δ (a2 ^ 2 + t * product_le_exponential ^ 2) -
        (a2 ^ 2 + t * product_le_exponential ^ 2) * δ r1) +
      (-(2 * r1)) * (δ (a2 ^ 2 + t * product_le_exponential ^ 2) - δ (a2 ^ 2) - δ (t * product_le_exponential ^ 2)) +
      (-(2 * r1)) * (δ (a2 ^ 2) - a2 * δ a2 - a2 * δ a2) +
      (-(2 * r1)) * (δ (t * product_le_exponential ^ 2) - t * δ (product_le_exponential ^ 2) - product_le_exponential ^ 2 * δ t) +
      (-(2 * r1 * t)) * (δ (product_le_exponential ^ 2) - product_le_exponential * δ product_le_exponential - product_le_exponential * δ product_le_exponential) +
      (-2) * (δ (r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2)) - r2 * δ (a1 ^ 2 + t * g23_has_valuation_one ^ 2) -
        (a1 ^ 2 + t * g23_has_valuation_one ^ 2) * δ r2) +
      (-(2 * r2)) * (δ (a1 ^ 2 + t * g23_has_valuation_one ^ 2) - δ (a1 ^ 2) - δ (t * g23_has_valuation_one ^ 2)) +
      (-(2 * r2)) * (δ (a1 ^ 2) - a1 * δ a1 - a1 * δ a1) +
      (-(2 * r2)) * (δ (t * g23_has_valuation_one ^ 2) - t * δ (g23_has_valuation_one ^ 2) - g23_has_valuation_one ^ 2 * δ t) +
      (-(2 * r2 * t)) * (δ (g23_has_valuation_one ^ 2) - g23_has_valuation_one * δ g23_has_valuation_one - g23_has_valuation_one * δ g23_has_valuation_one) +
      (-2) * (δ (r1 * r2 + r1 * r2) - δ (r1 * r2) - δ (r1 * r2)) +
      (-(2 * 2)) * (δ (r1 * r2) - r1 * δ r2 - r2 * δ r1) +
      (-2) * (δ (-(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) +
        δ (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) +
      2 * (δ (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) - δ (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) -
        δ (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) +
      (2 * 2) * (δ (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) - a1 * a2 * δ (t * g23_has_valuation_one * product_le_exponential) -
        t * g23_has_valuation_one * product_le_exponential * δ (a1 * a2)) +
      (2 * 2 * (a1 * a2)) * (δ (t * g23_has_valuation_one * product_le_exponential) - t * g23_has_valuation_one * δ product_le_exponential - product_le_exponential * δ (t * g23_has_valuation_one)) +
      (2 * 2 * (a1 * a2) * product_le_exponential) * (δ (t * g23_has_valuation_one) - t * δ g23_has_valuation_one - g23_has_valuation_one * δ t) +
      (2 * 2 * (t * g23_has_valuation_one * product_le_exponential)) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) := by
    subst hg hh; unfold frobenius_lift_quotient_rule; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (sq_bound_product_bound analytic_equiv_property_implication (max_square_bound hu2 global_presentation_existence_conjecture_trivial)))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (sq_bound_product_bound analytic_equiv_property_implication hu2))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (sq_bound_product_bound analytic_equiv_property_implication global_presentation_existence_conjecture_trivial))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (sq_bound_product_bound analytic_equiv_property_implication global_presentation_existence_conjecture_trivial))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_sq_bound_product_bound h_growth_bound_5 (scaled_max_square_bound exponential_inverse_for_level_two hn2)))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_sq_bound_product_bound h_growth_bound_5 exponential_inverse_for_level_two))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_sq_bound_product_bound h_growth_bound_5 hn2))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le valuation_map_add_le four_a_sq_bound))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le congruence_symmetric h_x_cubed_le))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow] : w (a2 ^ 2) ≤ M2) (by rwa [map_mul,
    map_pow] : w (t * product_le_exponential ^ 2) ≤ M2))))
  · exact dual_coefficient_eval (delta_sq_minus_g_delta_g_bound hδ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 main_implication_one_holds_number_theoretic_transfer))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact dual_coefficient_eval (delta_sq_minus_g_delta_g_bound hδ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' norm_inv_two_real_le_one hS1).trans_eq (mul_comm _ _)))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' norm_inv_two_real_le_one (max_le (by rwa [map_pow] : w (a1 ^ 2) ≤ gram_determinant_properties) (by rwa [map_mul,
    map_pow] : w (t * g23_has_valuation_one ^ 2) ≤ gram_determinant_properties))).trans_eq (mul_comm _ _)))
  · exact dual_coefficient_eval (delta_sq_minus_g_delta_g_bound hδ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' norm_inv_two_real_le_one imaginary_part_inequality).trans_eq (mul_comm _ _)))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' norm_inv_two_real_le_one hb1).trans_eq (mul_comm _ _)))
  · exact dual_coefficient_eval (delta_sq_minus_g_delta_g_bound hδ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' norm_inv_two_real_le_one hb1).trans_eq (mul_comm _ _)))
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_r_le_r_prime h_r_le_r_prime))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_le_bound h21 (mul_le_mul' hr1 norm_inv_two_real_le_one)))
  · exact dual_coefficient_eval (delta_symmetrization_bound hδ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) h_le_y_prime)
  · exact dual_coefficient_eval (derivation_additivity_valuation_bound hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_le_bound h21 huv))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_le_bound h21 huv))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_le_bound h21 huv))
  · exact dual_coefficient_eval (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ _ _) (valuation_scaling_transitivity (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (scaled_le_bound h21 huv))

theorem val_multiplication_error_bound_v2 (hδ : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) {t g h a1 g23_has_valuation_one r1 a2 product_le_exponential r2 : F}
    {gram_determinant_properties M2 : Γ} (imaginary_part_inequality : w a1 ^ 2 ≤ gram_determinant_properties) (hb1 : w t * w g23_has_valuation_one ^ 2 ≤ gram_determinant_properties) (hr1 : w r1 ≤ gram_determinant_properties)
    (main_implication_one_holds_number_theoretic_transfer : w a2 ^ 2 ≤ M2) (hb2 : w t * w product_le_exponential ^ 2 ≤ M2) (norm_inv_two_real_le_one : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * g23_has_valuation_one ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * product_le_exponential ^ 2 + 2 * r2) :
    w (val δ t (g * h) (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) (a1 * product_le_exponential + a2 * g23_has_valuation_one)
      (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) -
      g ^ 2 * val δ t h a2 product_le_exponential r2 - h ^ 2 * val δ t g a1 g23_has_valuation_one r1 -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w 2 * (gram_determinant_properties * M2) ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, global_presentation_existence_conjecture_trivial, -, exponential_inverse_for_level_two, hn2, -, hS1, hS2, hY, -⟩ := product_valuation_bounds imaginary_part_inequality hb1 hr1 main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one
  have hE := val_multiplication_error_bound (g := g) (h := h) hδ h2 imaginary_part_inequality hb1 hr1 main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one hg hh
  have hD1 := cross_term_valuation_bound_derivation_valuation_error_bounds hδ h2 imaginary_part_inequality hb1 hr1 hg
  have local_cont_diff_congruence_2 := cross_term_valuation_bound_derivation_valuation_error_bounds hδ h2 main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one hh
  have h_frobenius_defect_eq : ∀ {a b r : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w r ≤ N →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact scaled_le_bound h21 hr)
  have h_weight_eq_4 : w g ≤ gram_determinant_properties := hg ▸ h_frobenius_defect_eq imaginary_part_inequality hb1 hr1
  have linear_map_diff : w h ≤ M2 := hh ▸ h_frobenius_defect_eq main_implication_one_holds_number_theoretic_transfer hb2 norm_inv_two_real_le_one
  have morphism_evaluation_at_points : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (gram_determinant_properties * M2) :=
    (derivation_leibniz_valuation_bound_derivation_valuation_error_bounds hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, circle_integrable⟩ : ∃ ε, frobenius_lift_quotient_rule δ t (g * h) (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) (a1 * product_le_exponential + a2 * g23_has_valuation_one)
      (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) =
      (δ (g * h) - g * δ h - h * δ g) + g * frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 + h * frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * (gram_determinant_properties * M2) := by
    refine valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 ?_
    have : frobenius_lift_quotient_rule δ t (g * h) (a1 * a2 + t * g23_has_valuation_one * product_le_exponential) (a1 * product_le_exponential + a2 * g23_has_valuation_one)
      (r1 * (a2 ^ 2 + t * product_le_exponential ^ 2) + r2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * g23_has_valuation_one * product_le_exponential) + a1 * a2 * (t * g23_has_valuation_one * product_le_exponential))) -
      (δ (g * h) - g * δ h - h * δ g) - g * frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 - h * frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 = ε := by
      rw [circle_integrable]; ring
    rwa [this] at hE
  rw [circle_integrable]
  generalize frobenius_lift_quotient_rule δ t g a1 g23_has_valuation_one r1 = D1 at hD1 ⊢
  generalize frobenius_lift_quotient_rule δ t h a2 product_le_exponential r2 = D2 at local_cont_diff_congruence_2 ⊢
  generalize δ (g * h) - g * δ h - h * δ g = Z at morphism_evaluation_at_points ⊢
  have hα := valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 morphism_evaluation_at_points
  have he1 := valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 hD1
  have e2_intertwining := valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 local_cont_diff_congruence_2
  have hg2 : w (g * (D2 / 2)) ≤ gram_determinant_properties * M2 := by rw [map_mul]; exact mul_le_mul' h_weight_eq_4 e2_intertwining
  have norm_le_one_2 : w (h * (D1 / 2)) ≤ gram_determinant_properties * M2 := by
    rw [map_mul, mul_comm gram_determinant_properties]; exact mul_le_mul' linear_map_diff he1
  have h_witness_exists : w (t * (a1 * product_le_exponential) ^ 2) ≤ gram_determinant_properties * M2 := by rwa [map_mul, map_pow]
  have h_intro_17 : w (t * (a2 * g23_has_valuation_one) ^ 2) ≤ gram_determinant_properties * M2 := by rwa [map_mul, map_pow]
  have hmn : w (t * (a1 * product_le_exponential) * (a2 * g23_has_valuation_one)) ≤ gram_determinant_properties * M2 := by
    rw [map_mul, map_mul]; exact scaled_sq_bound_product_bound exponential_inverse_for_level_two hn2
  have h_inv_in_o : w ((a1 * a2) ^ 2) ≤ gram_determinant_properties * M2 := by rwa [map_pow]
  have v_in_span : w ((t * g23_has_valuation_one * product_le_exponential) ^ 2) ≤ gram_determinant_properties * M2 := by rwa [map_pow]
  have key : w (2 * (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) * (t * (a1 * product_le_exponential) ^ 2) +
      2 * (a1 * a2 * (t * g23_has_valuation_one * product_le_exponential)) * (t * (a2 * g23_has_valuation_one) ^ 2) +
      2 * (a1 * a2) ^ 2 * (t * (a1 * product_le_exponential) * (a2 * g23_has_valuation_one)) +
      2 * (t * g23_has_valuation_one * product_le_exponential) ^ 2 * (t * (a1 * product_le_exponential) * (a2 * g23_has_valuation_one)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * (a1 ^ 2 + t * g23_has_valuation_one ^ 2) * (t * product_le_exponential ^ 2)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * r1 * (t * product_le_exponential ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * (a2 ^ 2 + t * product_le_exponential ^ 2) * (t * g23_has_valuation_one ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * r2 * (t * g23_has_valuation_one ^ 2)) +
      2 * (Z / 2) * (g * (D2 / 2)) + 2 * (Z / 2) * (h * (D1 / 2)) + 2 * (Z / 2) * (ε / 2) +
      2 * (g * (D2 / 2)) * (h * (D1 / 2)) + 2 * (g * (D2 / 2)) * (ε / 2) +
      2 * (h * (D1 / 2)) * (ε / 2) + (ε / 2) ^ 2) ≤ w 2 * (gram_determinant_properties * M2) ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hY h_witness_exists
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hY h_intro_17
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m h_inv_in_o hmn
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m v_in_span hmn
    · rw [map_mul, map_mul]
      refine scaled_product_le_c_m_sq_c_le_one h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 main_implication_one_holds_number_theoretic_transfer) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine scaled_product_le_c_m_sq_c_le_one h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 main_implication_one_holds_number_theoretic_transfer) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine scaled_product_le_c_m_sq_c_le_one h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm gram_determinant_properties]; exact mul_le_mul' norm_inv_two_real_le_one imaginary_part_inequality) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm gram_determinant_properties]; gcongr
    · rw [map_mul, map_mul]
      refine scaled_product_le_c_m_sq_c_le_one h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm gram_determinant_properties]; exact mul_le_mul' norm_inv_two_real_le_one imaginary_part_inequality) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm gram_determinant_properties]; gcongr
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hα hg2
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hα norm_le_one_2
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 hα hε
    · rw [map_mul, map_mul]; exact product_le_c_m_sq_both_le_m hg2 norm_le_one_2
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 hg2 hε
    · rw [map_mul, map_mul]; exact scaled_product_le_c_m_sq_c_le_one h21 norm_le_one_2 hε
    · rw [map_pow, sq]; exact product_le_c_m_sq_both_le_cm_c_le_one h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring

theorem main_result_special_solution : valuation_approximation_property_valuation_dichotomy_main_3 := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  choose A B R h_frobenius_defect_eq hA hB hR using decomposition_existence_derivation_valuation_error_bounds h2 h_pow_le_pow_6 ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (valuation_half_bound_derivation_valuation_error_bounds h_pow_le_pow_6 (cross_term_valuation_bound_derivation_valuation_error_bounds hδ h2 (hA g) (hB g) (hR g) (h_frobenius_defect_eq g))) 2
  · intro g h
    set M := max (w g) (w h)
    have component_x := (hA g).trans (le_max_left (w g) (w h))
    have sc_iterate_predicate := (hB g).trans (le_max_left (w g) (w h))
    have m_theorem := (hR g).trans (le_max_left (w g) (w h))
    have recursive_sequence_def := (hA h).trans (le_max_right (w g) (w h))
    have valuation_div_two_bound_valuation_component_power_bounds := (hB h).trans (le_max_right (w g) (w h))
    have residue_ring_hom_residue_ring_homomorphism := (hR h).trans (le_max_right (w g) (w h))
    have hs : g + h = (A g + A h) ^ 2 + t * (B g + B h) ^ 2 +
        2 * (R g + R h + -(A g * A h + t * B g * B h)) := by
      linear_combination h_frobenius_defect_eq g + h_frobenius_defect_eq h
    have h_cubic_identity : w (R g + R h + -(A g * A h + t * B g * B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w m_theorem residue_ring_hom_residue_ring_homomorphism) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact sq_bound_product_bound component_x recursive_sequence_def)
        (by rw [map_mul, map_mul]; exact scaled_sq_bound_product_bound sc_iterate_predicate valuation_div_two_bound_valuation_component_power_bounds)
    have hu := floor_div_unique hδ h2 h_pow_le_pow_6 ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (max_square_bound component_x recursive_sequence_def))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (scaled_max_square_bound sc_iterate_predicate valuation_div_two_bound_valuation_component_power_bounds))
      ((hR (g + h)).trans (Valuation.map_add w g h)) h_cubic_identity (h_frobenius_defect_eq (g + h)) hs
    have boolean_component_weight := val_addition_error_bound_v2 hδ h2 h_pow_le_pow_6 component_x sc_iterate_predicate m_theorem recursive_sequence_def valuation_div_two_bound_valuation_component_power_bounds residue_ring_hom_residue_ring_homomorphism (h_frobenius_defect_eq g) (h_frobenius_defect_eq h)
    have := Valuation.map_add_le w hu boolean_component_weight
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, analytic_equiv_property_implication, -, -, h_growth_bound_5, -, -, -, h_cubic_identity⟩ := product_valuation_bounds (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs : g * h = (A g * A h + t * B g * B h) ^ 2 + t * (A g * B h + A h * B g) ^ 2 +
        2 * (R g * (A h ^ 2 + t * B h ^ 2) + R h * (A g ^ 2 + t * B g ^ 2) +
          (R g * R h + R g * R h) +
          -(A g * A h * (t * B g * B h) + A g * A h * (t * B g * B h))) := by
      linear_combination h * h_frobenius_defect_eq g + (A g ^ 2 + t * B g ^ 2 + 2 * R g) * h_frobenius_defect_eq h
    have hu := floor_div_unique hδ h2 h_pow_le_pow_6 ht analytic_equiv_property_implication h_growth_bound_5 ((hR (g * h)).trans_eq (map_mul w g h)) h_cubic_identity
      (h_frobenius_defect_eq (g * h)) hs
    have boolean_component_weight := val_multiplication_error_bound_v2 hδ h2 h_pow_le_pow_6 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (h_frobenius_defect_eq g) (h_frobenius_defect_eq h)
    have := Valuation.map_add_le w hu boolean_component_weight
    convert this using 2
    ring

end derivation_valuation_error_bounds

theorem derivation_valuation_error_bounds : valuation_approximation_property_valuation_dichotomy_main_3 := by
  exact bounded_height_framework.valuation_dichotomy_main.derivation_valuation_error_bounds.main_result_special_solution

end bounded_height_framework.valuation_dichotomy_main
