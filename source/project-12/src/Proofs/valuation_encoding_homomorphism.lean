import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace value_group_encoding_norm

theorem group_element_classification (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl

theorem first_component_of_encoding (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold log_cubed_bound
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem valuation_of_encoding_value_group_encoding_norm (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold valuation_int_part
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem monotone_valuation_preserving_homomorphism : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, valuation_int_part γ = 0 → φ γ = γ) ∧
    ∀ a b : Γ, log_cubed_bound a = log_cubed_bound b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)) : ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0 : ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have main_conjunction_third_group_holds : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases group_element_classification γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [valuation_of_encoding_value_group_encoding_norm] at hγ
      have hn : n = 0 := by omega
      rw [main_conjunction_third_group_holds, hn]
  · rcases group_element_classification a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases group_element_classification b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [first_component_of_encoding, first_component_of_encoding] at hab
        rw [main_conjunction_third_group_holds, main_conjunction_third_group_holds, hab]

theorem order_two_derivation_weight_bound_and_ordering (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 ∧ S.base_valuation 2 < 1 ∧
      ∀ v : Fin 4 → F, cross_pair_norm D S.base_valuation v < pair_sup D S.base_valuation v → cross_pair_norm D (S.w d) v < pair_sup D (S.w d) v := by
  obtain ⟨φ, h_max_ideal_prop, h_phi_witness, approx_implies_eq⟩ := monotone_valuation_preserving_homomorphism
  have hw : ∀ g, φ (S.w d g) = S.base_valuation g := by
    intro g
    rw [approx_implies_eq (S.w d g) (S.base_valuation g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_phi_witness _ (S.valuation_int_zero g)
  have h2 : S.w d 2 = S.base_valuation 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← h_phi_witness _ hc, hw]
  have hs : S.base_valuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v boolean_component_weight => ?_⟩
  have corollary_Q : (⊥ : Γ) = 0 := rfl
  have hbot : φ ⊥ = ⊥ := by rw [corollary_Q, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_max_ideal_prop.map_sup x y
  have hnA : φ (norm_sup (S.w d) v) = norm_sup S.base_valuation v := by
    unfold bounded_height_framework.derivation_valuation_complex.norm_sup
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp : ∀ i j, φ (pp D (S.w d) v i j) = pp D S.base_valuation v i j := by
    intro i j
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (pair_sup D (S.w d) v) = pair_sup D S.base_valuation v := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (cross_pair_norm D (S.w d) v) = cross_pair_norm D S.base_valuation v := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := h_max_ideal_prop (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd boolean_component_weight (not_lt.mpr hle)

theorem difference_of_expressible (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    delta_symbol_half D δ' g h - delta_symbol_half D δ g h =
      ((δ' g - δ g - φ * D g) / g * derivative_ratio_valuation_dichotomy_main D h - (δ' h - δ h - φ * D h) / h * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
  rw [← sub_div]
  congr 1
  field_simp
  ring

theorem valuation_bound_on_difference_value_group_encoding_norm (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g h : F) :
    S.base_valuation (delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h) ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D g)) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg : g = 0
  · simp [hg, delta_symbol_half, symbol]
  by_cases hh : h = 0
  · simp [hh, delta_symbol_half, symbol]
  by_cases h2 : (2 : F) = 0
  · rw [difference_of_expressible K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have exists_lift_with_decomposition : 0 < S.base_valuation 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he : ∀ x : F, x ≠ 0 → S.base_valuation ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.base_valuation 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [difference_of_expressible K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ exists_lift_with_decomposition]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)

theorem existence_monotone_valuation_homomorphism : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → log_cubed_bound x = log_cubed_bound y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → log_cubed_bound x = log_cubed_bound y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ), log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold log_cubed_bound
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem rho_invariant_under_valuation_equivalence {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) (X : F) :
    ρ (pair_sup D w v) = ρ (pair_sup D w' v) ∧
      ρ (w ((∏ i, v i) * X ^ 7) / norm_sup w v ^ 4) = ρ (w' ((∏ i, v i) * X ^ 7) / norm_sup w' v ^ 4) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (norm_sup w v) = ρ (norm_sup w' v) := by
    unfold norm_sup; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold pair_sup; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]

theorem lower_bound_ratio_by {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (X : F)
    (h : w X ≤ max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)))) :
    w ((∏ i, v i) * X ^ 7) / norm_sup w v ^ 4 ≤ pair_sup D w v := by
  have hn : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe : ∀ i j, pp D w v i j ≤ pair_sup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN : norm_sup w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2 : (0 : Γ) < norm_sup w v ^ 2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq : ∀ a b, w (v a) * w (v b) / norm_sup w v ^ 2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4 : norm_sup w v ^ 4 = norm_sup w v ^ 2 * norm_sup w v ^ 2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / norm_sup w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 / norm_sup w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3 * (w (v 0) * w (v 1) / norm_sup w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3 * 1 := mul_le_mul_right (hq 0 1) _
      _ ≤ pair_sup D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / norm_sup w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / norm_sup w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3 * (w (v 0) * w (v 2) / norm_sup w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3 * 1 := mul_le_mul_right (hq 0 2) _
      _ ≤ pair_sup D w v := by rw [mul_one]; exact hpe 1 3

theorem max_invariant (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    log_cubed_bound (max (pair_sup D (S.w d) v) (product_weight D (S.w d) (S.δ d) v)) = log_cubed_bound (max (pair_sup D S.base_valuation v) (product_weight D S.base_valuation S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := existence_monotone_valuation_homomorphism
  apply hlg
  have hw : ∀ g, ρ (S.w d g) = ρ (S.base_valuation g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0 : ∀ g, ρ (S.base_valuation g) = ρ (S.base_valuation g) := fun _ => rfl
  set lam_sq_over_56 := delta_symbol_half D S.δ0 (v 1 / v 3) (v 2 / v 3) with h_log_height_nonneg_3
  set complexity_val := delta_symbol_half D (S.δ d) (v 1 / v 3) (v 2 / v 3) with h_deriv_continuous
  have h_j_def : product_weight D (S.w d) (S.δ d) v = S.w d ((∏ i, v i) * complexity_val ^ 7) / norm_sup (S.w d) v ^ 4 := rfl
  have hj0 : product_weight D S.base_valuation S.δ0 v = S.base_valuation ((∏ i, v i) * lam_sq_over_56 ^ 7) / norm_sup S.base_valuation v ^ 4 := rfl
  obtain ⟨he, j_eq_x⟩ := rho_invariant_under_valuation_equivalence D ρ hm (S.w d) S.base_valuation hw v complexity_val
  rw [hm.map_max, hm.map_max, he, h_j_def, j_eq_x, hj0]
  have hB : S.base_valuation (complexity_val - lam_sq_over_56) ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) :=
    valuation_bound_on_difference_value_group_encoding_norm K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc : max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) < S.base_valuation lam_sq_over_56
  · have hx : S.base_valuation complexity_val = S.base_valuation lam_sq_over_56 := by
      have := Valuation.map_add_eq_of_lt_left S.base_valuation (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd : S.base_valuation complexity_val ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) := by
      have := Valuation.map_add S.base_valuation lam_sq_over_56 (complexity_val - lam_sq_over_56)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (lower_bound_ratio_by D S.base_valuation v complexity_val hd)),
      max_eq_left (hm (lower_bound_ratio_by D S.base_valuation v lam_sq_over_56 hc))]

theorem pow_value_group_encoding_norm (γ : Γ) (n : ℕ) (hn : n ≠ 0) : log_cubed_bound (γ ^ n) = n * log_cubed_bound γ := by
  by_cases h : γ = 0
  · subst h; simp [log_cubed_bound, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [log_cubed_bound, toAdd_pow]

theorem max_value_group_encoding_norm {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (max a b) = max (log_cubed_bound a) (log_cubed_bound b) := by
  have key : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → x ≤ y → log_cubed_bound x ≤ log_cubed_bound y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [log_cubed_bound, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]

theorem fin4_sup (f : Fin 4 → Γ) (hf : ∀ k, f k ≠ 0) :
    log_cubed_bound (Finset.univ.sup f) = max (log_cubed_bound (f 0)) (max (log_cubed_bound (f 1)) (max (log_cubed_bound (f 2)) (log_cubed_bound (f 3)))) := by
  have hs : Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have kernel_nonzero_3 : ∀ a b : Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, max_value_group_encoding_norm (hf 0) (kernel_nonzero_3 _ _ (hf 1)), max_value_group_encoding_norm (hf 1) (kernel_nonzero_3 _ _ (hf 2)),
    max_value_group_encoding_norm (hf 2) (hf 3)]

theorem permutation_invariant_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem permutation_invariant_value_group_encoding_norm_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [permutation_invariant_value_group_encoding_norm]; rfl
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem nonzero_value_group_encoding_norm_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) : pair_sup D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
  have hij : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA : norm_sup w u ≠ 0 := by
    intro h0
    have : w (u 0) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp : pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have : pp D w u i j ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')

theorem max_swap_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (pair_sup D w (u ∘ Equiv.swap 0 k)) (product_weight D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [permutation_invariant_value_group_encoding_norm_2]
  rw [show (fun k : Fin 4 => max (pair_sup D w u) (product_weight D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _ : Fin 4 => pair_sup D w u) ⊔ (fun k : Fin 4 => product_weight D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]

theorem independence_of_choice (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (morphism_evaluation_at_points : ¬ exists_small_pair D (S.w d) u) :
    log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) := by
  have h_z_nonneg : ¬ exists_small_pair D S.base_valuation u := by
    rintro ⟨i, hi⟩
    apply morphism_evaluation_at_points
    refine ⟨i, ?_⟩
    have h1 : cross_pair_norm D S.base_valuation (good_tuple_drop i u) < pair_sup D S.base_valuation (good_tuple_drop i u) := by
      rw [show good_tuple_drop i u = u ∘ Equiv.swap 1 i.succ from rfl, permutation_invariant_value_group_encoding_norm_2]; exact hi
    have h2 := (order_two_derivation_weight_bound_and_ordering K F D S d).2.2 _ h1
    rwa [show good_tuple_drop i u = u ∘ Equiv.swap 1 i.succ from rfl, permutation_invariant_value_group_encoding_norm_2] at h2
  have kernel_nonzero_3 : ∀ (w : Valuation F Γ) (δ : F → F) (k : Fin 4),
      max (pair_sup D w (u ∘ Equiv.swap 0 k)) (product_weight D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [permutation_invariant_value_group_encoding_norm_2] at h
    exact nonzero_value_group_encoding_norm_2 D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold total_rank_sum
  rw [dif_neg morphism_evaluation_at_points, dif_neg h_z_nonneg, pow_value_group_encoding_norm _ _ (by norm_num),
    pow_value_group_encoding_norm _ _ (by norm_num), max_swap_decomposition, max_swap_decomposition,
    fin4_sup _ (kernel_nonzero_3 _ _), fin4_sup _ (kernel_nonzero_3 _ _)]
  simp only [max_invariant K F D S d]

def exp_value_group_encoding_norm (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (log_cubed_bound γ)

theorem lex_projection (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [log_cubed_bound]

theorem valuation_of_lex_snd (x : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [valuation_int_part]

theorem norm_of_lex_fst_exp (x : Multiplicative (ℝ ×ₗ ℤ)) :
    exp_value_group_encoding_norm (x : Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [exp_value_group_encoding_norm, lex_projection]

theorem norm_zero_value_group_encoding_norm : exp_value_group_encoding_norm 0 = 0 := by simp [exp_value_group_encoding_norm]

theorem norm_nonneg_value_group_encoding_norm (γ : Γ) : 0 ≤ exp_value_group_encoding_norm γ := by
  unfold exp_value_group_encoding_norm; split_ifs <;> positivity

theorem norm_pos_of_ne_zero_value_group_encoding_norm {γ : Γ} (h : γ ≠ 0) : 0 < exp_value_group_encoding_norm γ := by
  simp [exp_value_group_encoding_norm, h, Real.exp_pos]

theorem norm_mul_value_group_encoding_norm (a b : Γ) :
    exp_value_group_encoding_norm (a * b) = exp_value_group_encoding_norm a * exp_value_group_encoding_norm b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [exp_value_group_encoding_norm]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [exp_value_group_encoding_norm]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [norm_of_lex_fst_exp, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]

theorem norm_one_value_group_encoding_norm : exp_value_group_encoding_norm 1 = 1 := by
  rw [← WithZero.coe_one, norm_of_lex_fst_exp]
  simp

theorem norm_inv_value_group_encoding_norm (a : Γ) : exp_value_group_encoding_norm a⁻¹ = (exp_value_group_encoding_norm a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [exp_value_group_encoding_norm]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [norm_of_lex_fst_exp, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]

theorem norm_div_2 (a b : Γ) :
    exp_value_group_encoding_norm (a / b) = exp_value_group_encoding_norm a / exp_value_group_encoding_norm b := by
  rw [div_eq_mul_inv, norm_mul_value_group_encoding_norm, norm_inv_value_group_encoding_norm, div_eq_mul_inv]

theorem norm_pow_value_group_encoding_norm (a : Γ) (n : ℕ) : exp_value_group_encoding_norm (a ^ n) = exp_value_group_encoding_norm a ^ n := by
  induction n with
  | zero => simp [norm_one_value_group_encoding_norm]
  | succ n ih => rw [pow_succ, norm_mul_value_group_encoding_norm, ih, pow_succ]

theorem norm_monotone_value_group_encoding_norm : Monotone exp_value_group_encoding_norm := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [norm_zero_value_group_encoding_norm]; exact norm_nonneg_value_group_encoding_norm b
  have hb : b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [norm_of_lex_fst_exp, norm_of_lex_fst_exp]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))

theorem norm_max (a b : Γ) :
    exp_value_group_encoding_norm (max a b) = max (exp_value_group_encoding_norm a) (exp_value_group_encoding_norm b) :=
  norm_monotone_value_group_encoding_norm.map_max

theorem norm_min (a b : Γ) :
    exp_value_group_encoding_norm (min a b) = min (exp_value_group_encoding_norm a) (exp_value_group_encoding_norm b) :=
  norm_monotone_value_group_encoding_norm.map_min

theorem norm_lt_of_lt_of_val_eq {a b : Γ} (h : a < b) (ho : valuation_int_part a = valuation_int_part b) :
    exp_value_group_encoding_norm a < exp_value_group_encoding_norm b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [norm_zero_value_group_encoding_norm]; exact norm_pos_of_ne_zero_value_group_encoding_norm hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [valuation_of_lex_snd, valuation_of_lex_snd, neg_inj] at ho
  rw [norm_of_lex_fst_exp, norm_of_lex_fst_exp]
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)

theorem log_eq_real_log_norm (a : Γ) : log_cubed_bound a = Real.log (exp_value_group_encoding_norm a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [log_cubed_bound, exp_value_group_encoding_norm]
  · simp [exp_value_group_encoding_norm, ha]

theorem norm_sup_eq_of_pointwise_eq {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → Γ)
    (h : ∀ i, exp_value_group_encoding_norm (f i) = exp_value_group_encoding_norm (g i)) :
    exp_value_group_encoding_norm (Finset.univ.sup f) = exp_value_group_encoding_norm (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact norm_monotone_value_group_encoding_norm (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact norm_monotone_value_group_encoding_norm (Finset.le_sup (f := f) (Finset.mem_univ j))

theorem valuation_compatible_with_direction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) :
    exp_value_group_encoding_norm (S.w d g) = exp_value_group_encoding_norm (S.base_valuation g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [exp_value_group_encoding_norm, if_neg h1, if_neg h2, S.size d g]

theorem valuation_order_preserving_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) {g h : F} (hgh : S.base_valuation g < S.base_valuation h) :
    exp_value_group_encoding_norm (S.base_valuation g) < exp_value_group_encoding_norm (S.base_valuation h) :=
  norm_lt_of_lt_of_val_eq hgh ((S.valuation_int_zero g).trans (S.valuation_int_zero h).symm)

theorem max_valuation_of_four_elements_invariant {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, exp_value_group_encoding_norm (w g) = exp_value_group_encoding_norm (w' g))
    (u : Fin 4 → F) : exp_value_group_encoding_norm (norm_sup w u) = exp_value_group_encoding_norm (norm_sup w' u) :=
  norm_sup_eq_of_pointwise_eq _ _ fun i => hw (u i)

theorem pairwise_expression_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, exp_value_group_encoding_norm (w g) = exp_value_group_encoding_norm (w' g))
    (u : Fin 4 → F) (i j : Fin 4) :
    exp_value_group_encoding_norm (pp D w u i j) = exp_value_group_encoding_norm (pp D w' u i j) := by
  unfold pp
  rw [norm_div_2, norm_div_2, norm_pow_value_group_encoding_norm, norm_pow_value_group_encoding_norm, hw,
    max_valuation_of_four_elements_invariant w w' hw]

theorem invariant_under_valuation_equivalence_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, exp_value_group_encoding_norm (w g) = exp_value_group_encoding_norm (w' g))
    (u : Fin 4 → F) : exp_value_group_encoding_norm (pair_sup D w u) = exp_value_group_encoding_norm (pair_sup D w' u) :=
  norm_sup_eq_of_pointwise_eq _ _ fun c => pairwise_expression_invariant D w w' hw u c.1 c.2

theorem invariant_under_valuation_equivalence_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, exp_value_group_encoding_norm (w g) = exp_value_group_encoding_norm (w' g))
    (u : Fin 4 → F) : exp_value_group_encoding_norm (cross_pair_norm D w u) = exp_value_group_encoding_norm (cross_pair_norm D w' u) := by
  unfold cross_pair_norm
  rw [norm_max, norm_max, pairwise_expression_invariant D w w' hw, pairwise_expression_invariant D w w' hw]

theorem invariant_under_valuation_equivalence {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, exp_value_group_encoding_norm (w g) = exp_value_group_encoding_norm (w' g))
    (u : Fin 4 → F) : exp_value_group_encoding_norm (min_pair_ratio w u) = exp_value_group_encoding_norm (min_pair_ratio w' u) := by
  unfold min_pair_ratio
  simp only [norm_div_2, norm_min, norm_max, hw, max_valuation_of_four_elements_invariant w w' hw]

theorem valuation_bound_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h : witt_congruence_pair D w u) :
    exp_value_group_encoding_norm (key_bound D w δ u) =
      max (max ((exp_value_group_encoding_norm (pair_sup D w u) * exp_value_group_encoding_norm (cross_pair_norm D w u)) ^ 7)
        (((exp_value_group_encoding_norm (w (u 0 + u 1)) / exp_value_group_encoding_norm (norm_sup w u)) ^ 7 *
          exp_value_group_encoding_norm (pair_sup D w u) ^ 2 / exp_value_group_encoding_norm (min_pair_ratio w u) ^ 5) ^ 7))
      (max ((exp_value_group_encoding_norm (min_pair_ratio w u) * exp_value_group_encoding_norm (pair_sup D w u)) ^ 6 *
          (exp_value_group_encoding_norm (w (∏ i, u i)) * exp_value_group_encoding_norm (w (sum_ratio_term D δ u)) ^ 7 *
            exp_value_group_encoding_norm (norm_sup w u) ^ 3) ^ 8)
        ((exp_value_group_encoding_norm (w (∏ i, u i)) * exp_value_group_encoding_norm (w (sum_ratio_term D δ u)) ^ 7 *
            exp_value_group_encoding_norm (norm_sup w u) ^ 3) ^ 14)) := by
  simp only [key_bound, case_bound, if_pos h, map_mul, map_pow, norm_max, norm_mul_value_group_encoding_norm,
    norm_pow_value_group_encoding_norm, norm_div_2]

theorem partial_fraction_identity_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) :
    (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) =
      u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring

theorem sum_zero_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) = -(u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
  have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem real_max_inequality_bound (E n s t Y : ℝ) (hn : 0 ≤ n) (n_le_e : n ≤ E) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (height_eq_one_when_in_ring : t ≤ 1) (hY : 0 ≤ Y) (m_sum_le_y : Y ≤ max (t ^ 7 * s * E) n) :
    max ((s * E) ^ 6 * Y ^ 8) (Y ^ 14) ≤ max ((E * n) ^ 7) ((t ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
  have hE : 0 ≤ E := hn.trans n_le_e
  rcases le_max_iff.1 m_sum_le_y with h | h
  · have h_pow_le_pow : t ^ 56 ≤ t ^ 49 := pow_le_pow_of_le_one ht height_eq_one_when_in_ring (by norm_num)
    have h_log_le_sub_one : t ^ 98 ≤ t ^ 49 := pow_le_pow_of_le_one ht height_eq_one_when_in_ring (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (s * E) ^ 6 * (t ^ 7 * s * E) ^ 8 := by gcongr
        _ = t ^ 56 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
    · calc Y ^ 14 ≤ (t ^ 7 * s * E) ^ 14 := by gcongr
        _ = t ^ 98 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (1 * E) ^ 6 * n ^ 8 := by gcongr
        _ = E ^ 6 * n * n ^ 7 := by ring
        _ ≤ E ^ 6 * E * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring
    · calc Y ^ 14 ≤ n ^ 14 := by gcongr
        _ = n ^ 7 * n ^ 7 := by ring
        _ ≤ E ^ 7 * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring

theorem delta_seventh_power_bound (a1 a3 m N B E n w_gamma w_delta_param δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (hmN : a1 * a3 = m * N) (h_w_bound_13 : 0 ≤ w_gamma) (h_delta_nonneg : 0 ≤ δ)
    (hδ : δ ≤ B / (a1 * a3) * max w_gamma w_delta_param) (h13 : m * N * w_gamma ^ 7 ≤ E * N ^ 2)
    (hq : (B * w_delta_param) ^ 7 ≤ max ((B * w_gamma) ^ 7) (m ^ 5 * N ^ 2 * n)) :
    (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 ≤ max ((B / m) ^ 7 * (m / N) * E) n := by
  rw [hmN] at hδ ⊢
  have hX : 0 ≤ max w_gamma w_delta_param := le_max_of_le_left h_w_bound_13
  have k : 0 < m ^ 5 * N ^ 2 := by positivity
  have mixed_sub : (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (B * max w_gamma w_delta_param) ^ 7 / (m ^ 5 * N ^ 2) := by
    calc (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (m * N) ^ 2 * (B / (m * N) * max w_gamma w_delta_param) ^ 7 * N ^ 3 := by
          gcongr
      _ = (B * max w_gamma w_delta_param) ^ 7 / (m ^ 5 * N ^ 2) := by field_simp
  have term_fotevt : (B * w_gamma) ^ 7 ≤ B ^ 7 * (E * N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX : (B * max w_gamma w_delta_param) ^ 7 ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total w_gamma w_delta_param with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max term_fotevt le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left term_fotevt
  calc _ ≤ (B * max w_gamma w_delta_param) ^ 7 / (m ^ 5 * N ^ 2) := mixed_sub
    _ ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) / (m ^ 5 * N ^ 2) := by gcongr
    _ = max (B ^ 7 * (E * N / m) / (m ^ 5 * N ^ 2)) (m ^ 5 * N ^ 2 * n / (m ^ 5 * N ^ 2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m) ^ 7 * (m / N) * E) n := by
        congr 1
        · field_simp
        · field_simp

theorem is_max_of_four_valuations {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    norm_sup w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)

theorem max_swap_under_equality_or_bound (A B C covering_property_fast_growing_bounds_algebraic constant_gamma_eta : ℝ)
    (h : covering_property_fast_growing_bounds_algebraic = constant_gamma_eta ∨ (max (C * covering_property_fast_growing_bounds_algebraic ^ 8) (covering_property_fast_growing_bounds_algebraic ^ 14) ≤ max A B ∧ max (C * constant_gamma_eta ^ 8) (constant_gamma_eta ^ 14) ≤ max A B)) :
    max (max A B) (max (C * constant_gamma_eta ^ 8) (constant_gamma_eta ^ 14)) = max (max A B) (max (C * covering_property_fast_growing_bounds_algebraic ^ 8) (covering_property_fast_growing_bounds_algebraic ^ 14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]

theorem main_combined_bound_value_group_encoding_norm (a0 a1 a2 a3 B E n s N P h_val_param w_gamma h_valuation_param w_delta_param J δ sum_three_permuted_u_equals_one reindex_multiset_element : ℝ)
    (ha0 : a0 = a1) (main_implication_one_holds_number_theoretic_transfer : a2 = a3) (h1 : 0 < a1) (h3 : 0 < a3) (hB : 0 < B)
    (hN : N = max a1 a3) (hs : s = min a1 a3 / max a1 a3) (hP : P = (a1 * a3) ^ 2)
    (h13 : a1 * a3 * w_gamma ^ 7 / N ^ 2 ≤ E) (height_zero_one_bound : a0 * a1 * h_val_param ^ 7 / N ^ 2 ≤ n)
    (h23 : a2 * a3 * h_valuation_param ^ 7 / N ^ 2 ≤ n) (hn : 0 ≤ n) (n_le_e : n ≤ E)
    (hB1 : B ≤ a1) (p_adic_instances : B ≤ a3) (h_w_bound_13 : 0 ≤ w_gamma) (nonneg_bound : 0 ≤ w_delta_param)
    (integral_valued_implies_bounded_denominator : B * w_delta_param ≤ max (a0 * h_val_param) (B * w_gamma)) (norm_inv_two_rat_le_one : B * w_delta_param = a2 * h_valuation_param)
    (left_kernel_of_one_minus_eps : J ≤ max w_gamma w_delta_param) (hδ : δ = B * J / (a1 * a3))
    (hr0 : sum_three_permuted_u_equals_one ≤ δ) (hrd : reindex_multiset_element ≤ δ) (h_r_lt_poly_f : 0 ≤ sum_three_permuted_u_equals_one) (finrank_le_d : 0 ≤ reindex_multiset_element) :
    max ((s * E) ^ 6 * (P * sum_three_permuted_u_equals_one ^ 7 * N ^ 3) ^ 8) ((P * sum_three_permuted_u_equals_one ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) ∧
      max ((s * E) ^ 6 * (P * reindex_multiset_element ^ 7 * N ^ 3) ^ 8) ((P * reindex_multiset_element ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) := by
  rw [ha0] at height_zero_one_bound integral_valued_implies_bounded_denominator
  rw [main_implication_one_holds_number_theoretic_transfer] at h23 norm_inv_two_rat_le_one
  set m := min a1 a3 with m_def
  have hm : 0 < m := lt_min h1 h3
  have h_pos_n : 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN : a1 * a3 = m * N := by
    rw [hN, m_def]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have h_delta_nonneg : 0 ≤ δ := h_r_lt_poly_f.trans hr0
  have h_delta_prime_bound : δ ≤ B / (a1 * a3) * max w_gamma w_delta_param := by
    rw [hδ]
    calc B * J / (a1 * a3) ≤ B * max w_gamma w_delta_param / (a1 * a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hB.le) (by positivity)
      _ = B / (a1 * a3) * max w_gamma w_delta_param := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_iff₀ hN2] at h13 height_zero_one_bound h23
  have term_fotevt : m * N * w_gamma ^ 7 ≤ E * N ^ 2 := by rw [← hmN]; exact h13
  have hq : (B * w_delta_param) ^ 7 ≤ max ((B * w_gamma) ^ 7) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total a1 a3 with h | h
    · have hm1 : m = a1 := min_eq_left h
      rcases le_max_iff.1 integral_valued_implies_bounded_denominator with h' | h'
      · apply le_max_of_le_right
        calc (B * w_delta_param) ^ 7 ≤ (a1 * h_val_param) ^ 7 := by gcongr
          _ = a1 ^ 5 * (a1 * a1 * h_val_param ^ 7) := by ring
          _ ≤ a1 ^ 5 * (n * N ^ 2) := by gcongr
          _ = m ^ 5 * N ^ 2 * n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have m_ge_three : m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [norm_inv_two_rat_le_one]
      calc (a3 * h_valuation_param) ^ 7 = a3 ^ 5 * (a3 * a3 * h_valuation_param ^ 7) := by ring
        _ ≤ a3 ^ 5 * (n * N ^ 2) := by gcongr
        _ = m ^ 5 * N ^ 2 * n := by rw [m_ge_three]; ring
  have delta_seventh_bound := delta_seventh_power_bound a1 a3 m N B E n w_gamma w_delta_param δ hm h_pos_n hB hmN h_w_bound_13 h_delta_nonneg h_delta_prime_bound
    term_fotevt hq
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one h_pos_n, hN]; exact min_le_max
  have height_eq_one_when_in_ring : B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 p_adic_instances
  have hT : (B / N) ^ 7 * E ^ 2 / s ^ 5 = (B / m) ^ 7 * s ^ 2 * E ^ 2 := by
    rw [hs]; field_simp
  rw [hT]
  have key : ∀ r, 0 ≤ r → r ≤ δ →
      max ((s * E) ^ 6 * (P * r ^ 7 * N ^ 3) ^ 8) ((P * r ^ 7 * N ^ 3) ^ 14) ≤
      max ((E * n) ^ 7) (((B / m) ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
    intro r hr h_mul_nonneg_2
    apply real_max_inequality_bound E n s (B / m) _ hn n_le_e hs0 hs1 (by positivity) height_eq_one_when_in_ring (by rw [hP]; positivity)
    calc P * r ^ 7 * N ^ 3 ≤ (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 := by rw [hP]; gcongr
      _ ≤ _ := delta_seventh_bound
      _ = max ((B / m) ^ 7 * s * E) n := by rw [hs]
  exact ⟨key sum_three_permuted_u_equals_one h_r_lt_poly_f hr0, key reindex_multiset_element finrank_le_d hrd⟩

theorem invariance_under_branch (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (norm_nonneg_z : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (h_extra_28 : cross_pair_norm D (S.w d) u < pair_sup D (S.w d) u) (valuation_bound_submodule_2 : witt_congruence_pair D S.base_valuation u) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) u) = log_cubed_bound (key_bound D S.base_valuation S.δ0 u) := by
  classical
  have hw : ∀ g, exp_value_group_encoding_norm (S.w d g) = exp_value_group_encoding_norm (S.base_valuation g) := valuation_compatible_with_direction S d
  have kernel_nonzero_3 := hu.ne
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, h_growth_bound_5⟩ := valuation_bound_submodule_2
  have h_det_nonzero : witt_congruence_pair D (S.w d) u := by
    refine ⟨h_extra_28, ?_, ?_⟩
    · by_contra hc
      have h1 := norm_monotone_value_group_encoding_norm (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (valuation_order_preserving_value_group_encoding_norm S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := norm_monotone_value_group_encoding_norm (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (valuation_order_preserving_value_group_encoding_norm S h_growth_bound_5) (not_lt.2 h1)
  have h_upper_unipotent_apply : S.base_valuation (u 0) = S.base_valuation (u 1) := by
    have h : u 0 = (u 0 + u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h_log_sum_two_three : S.base_valuation (u 2) = S.base_valuation (u 3) := by
    have h : u 2 = -(u 0 + u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [log_eq_real_log_norm, log_eq_real_log_norm]
  congr 1
  rw [valuation_bound_value_group_encoding_norm D _ _ _ h_det_nonzero, valuation_bound_value_group_encoding_norm D _ _ _ ⟨norm_nonneg_z, hb1, h_growth_bound_5⟩,
    invariant_under_valuation_equivalence_2 D _ _ hw, invariant_under_valuation_equivalence_3 D _ _ hw, invariant_under_valuation_equivalence _ _ hw, max_valuation_of_four_elements_invariant _ _ hw]
  simp only [hw]
  apply max_swap_under_equality_or_bound
  set integrated_counting_function := sum_ratio_term D (S.δ d) u with h_j_def
  set ring_int_embedding := sum_ratio_term D S.δ0 u with hj0
  by_cases hlt : S.base_valuation (integrated_counting_function - ring_int_embedding) < S.base_valuation ring_int_embedding
  · left
    have h : S.base_valuation integrated_counting_function = S.base_valuation ring_int_embedding := by
      have e : integrated_counting_function = ring_int_embedding + (integrated_counting_function - ring_int_embedding) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have h_j_le_d_plus_one : S.base_valuation integrated_counting_function ≤ S.base_valuation (integrated_counting_function - ring_int_embedding) := by
    have e : integrated_counting_function = ring_int_embedding + (integrated_counting_function - ring_int_embedding) := by ring
    calc S.base_valuation integrated_counting_function = S.base_valuation (ring_int_embedding + (integrated_counting_function - ring_int_embedding)) := by rw [← e]
      _ ≤ max (S.base_valuation ring_int_embedding) (S.base_valuation (integrated_counting_function - ring_int_embedding)) := Valuation.map_add _ _ _
      _ = S.base_valuation (integrated_counting_function - ring_int_embedding) := max_eq_right hlt
  have hr0 := norm_monotone_value_group_encoding_norm hlt
  have hrd := norm_monotone_value_group_encoding_norm h_j_le_d_plus_one
  have j_eq_j_prime := norm_monotone_value_group_encoding_norm (valuation_bound_on_difference_value_group_encoding_norm K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
  rw [norm_max] at j_eq_j_prime
  have hdiff : integrated_counting_function - ring_int_embedding = (u 0 + u 1) * (delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
      delta_symbol_half D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) / (u 1 * u 3) := by
    rw [h_j_def, hj0]; unfold sum_ratio_term; ring
  have h_exp_eq : exp_value_group_encoding_norm (S.base_valuation (integrated_counting_function - ring_int_embedding)) = exp_value_group_encoding_norm (S.base_valuation (u 0 + u 1)) *
      exp_value_group_encoding_norm (S.base_valuation (delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        delta_symbol_half D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3))) /
      (exp_value_group_encoding_norm (S.base_valuation (u 1)) * exp_value_group_encoding_norm (S.base_valuation (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, norm_div_2, norm_mul_value_group_encoding_norm, norm_mul_value_group_encoding_norm]
  have integral_valued_implies_bounded_denominator := norm_monotone_value_group_encoding_norm (Valuation.map_add S.base_valuation (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
    ((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
  rw [← partial_fraction_identity_value_group_encoding_norm D u (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3) hbe] at integral_valued_implies_bounded_denominator
  simp only [map_mul, norm_max, norm_mul_value_group_encoding_norm] at integral_valued_implies_bounded_denominator
  have norm_inv_two_rat_le_one := congrArg (fun z => exp_value_group_encoding_norm (S.base_valuation z))
    (sum_zero_identity D u (kernel_nonzero_3 2) (kernel_nonzero_3 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, norm_mul_value_group_encoding_norm] at norm_inv_two_rat_le_one
  have hpp : ∀ i j, exp_value_group_encoding_norm (pp D S.base_valuation u i j) = exp_value_group_encoding_norm (S.base_valuation (u i)) *
      exp_value_group_encoding_norm (S.base_valuation (u j)) * exp_value_group_encoding_norm (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j))) ^ 7 /
        exp_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, norm_div_2, norm_mul_value_group_encoding_norm, norm_pow_value_group_encoding_norm]
  have h13 : exp_value_group_encoding_norm (pp D S.base_valuation u 1 3) ≤ exp_value_group_encoding_norm (pair_sup D S.base_valuation u) :=
    norm_monotone_value_group_encoding_norm (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4))))
  have height_zero_one_bound : exp_value_group_encoding_norm (pp D S.base_valuation u 0 1) ≤ exp_value_group_encoding_norm (cross_pair_norm D S.base_valuation u) :=
    norm_monotone_value_group_encoding_norm (le_max_left _ _)
  have h23 : exp_value_group_encoding_norm (pp D S.base_valuation u 2 3) ≤ exp_value_group_encoding_norm (cross_pair_norm D S.base_valuation u) :=
    norm_monotone_value_group_encoding_norm (le_max_right _ _)
  rw [hpp] at h13 height_zero_one_bound h23
  have norm_times_unit : exp_value_group_encoding_norm (norm_sup S.base_valuation u) =
      max (exp_value_group_encoding_norm (S.base_valuation (u 1))) (exp_value_group_encoding_norm (S.base_valuation (u 3))) := by
    rw [is_max_of_four_valuations, norm_max, norm_max, norm_max, h_upper_unipotent_apply, h_log_sum_two_three,
      max_self, max_self]
  have integrality_under_hasse_derivative_property : exp_value_group_encoding_norm (min_pair_ratio S.base_valuation u) = min (exp_value_group_encoding_norm (S.base_valuation (u 1)))
      (exp_value_group_encoding_norm (S.base_valuation (u 3))) /
        max (exp_value_group_encoding_norm (S.base_valuation (u 1))) (exp_value_group_encoding_norm (S.base_valuation (u 3))) := by
    unfold min_pair_ratio
    rw [norm_div_2, norm_min, norm_max, norm_max, h_upper_unipotent_apply, h_log_sum_two_three,
      max_self, max_self, norm_times_unit]
  have h_matrix_identity : exp_value_group_encoding_norm (S.base_valuation (∏ i, u i)) =
      (exp_value_group_encoding_norm (S.base_valuation (u 1)) * exp_value_group_encoding_norm (S.base_valuation (u 3))) ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, norm_mul_value_group_encoding_norm]
    rw [h_upper_unipotent_apply, h_log_sum_two_three]
    ring
  have hpos : ∀ g, g ≠ 0 → 0 < exp_value_group_encoding_norm (S.base_valuation g) :=
    fun g hg => norm_pos_of_ne_zero_value_group_encoding_norm ((Valuation.ne_zero_iff _).2 hg)
  exact main_combined_bound_value_group_encoding_norm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h_upper_unipotent_apply]) (by rw [h_log_sum_two_three])
    (hpos _ (kernel_nonzero_3 1)) (hpos _ (kernel_nonzero_3 3)) (hpos _ hbe) norm_times_unit integrality_under_hasse_derivative_property h_matrix_identity h13 height_zero_one_bound h23
    (norm_nonneg_value_group_encoding_norm _) (norm_monotone_value_group_encoding_norm norm_nonneg_z.le) (norm_monotone_value_group_encoding_norm hb1.le)
    (norm_monotone_value_group_encoding_norm h_growth_bound_5.le) (norm_nonneg_value_group_encoding_norm _) (norm_nonneg_value_group_encoding_norm _) integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one j_eq_j_prime h_exp_eq
    hr0 hrd (norm_nonneg_value_group_encoding_norm _) (norm_nonneg_value_group_encoding_norm _)

theorem gamma_eq_zero_or_multiplicative (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm

theorem val_of_multiplicative_eq_fst (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold log_cubed_bound
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem order_of_multiplicative_eq_neg_snd (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem exists_monotone_retraction_value_group_encoding_norm : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, valuation_int_part γ = 0 → φ γ = γ) ∧
    (∀ a b : Γ, log_cubed_bound a = log_cubed_bound b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, log_cubed_bound (φ γ) = log_cubed_bound γ := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0 : ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1 : (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have main_conjunction_third_group_holds : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases gamma_eq_zero_or_multiplicative γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [order_of_multiplicative_eq_neg_snd] at hγ
      have hn : n = 0 := by omega
      rw [main_conjunction_third_group_holds, hn]
  · rcases gamma_eq_zero_or_multiplicative a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases gamma_eq_zero_or_multiplicative b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [val_of_multiplicative_eq_fst, val_of_multiplicative_eq_fst] at hab
        rw [main_conjunction_third_group_holds, main_conjunction_third_group_holds, hab]
  · rcases gamma_eq_zero_or_multiplicative γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [main_conjunction_third_group_holds, val_of_multiplicative_eq_fst, val_of_multiplicative_eq_fst]

theorem div_le_div_right_value_group_encoding_norm {a b : Γ} (h : a ≤ b) (c : Γ) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem max_bound_simplification (e n b s j : Γ) (hn : n ≤ e) (hs : s ≤ 1) (hs0 : s ≠ 0) (hb : s ≤ b)
    (hj : j ≤ max (s * e) n) :
    max (max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7)) (max ((s * e) ^ 6 * j ^ 8) (j ^ 14)) =
      max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7) := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs0
  have ht : (s * e) ^ 14 ≤ (b ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
    have h2 : (s * e) ^ 2 = s ^ 7 * e ^ 2 / s ^ 5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3 : (s * e) ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
      rw [h2]
      exact div_le_div_right_value_group_encoding_norm (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr : n ^ 14 ≤ (e * n) ^ 7 := by
    calc n ^ 14 = n ^ 7 * n ^ 7 := by rw [← pow_add]
      _ ≤ e ^ 7 * n ^ 7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e * n) ^ 7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s * e) n with orthogonal_bracket_yields_scalar | orthogonal_bracket_yields_scalar
  · rw [max_eq_right orthogonal_bracket_yields_scalar] at hj
    have reduction_coordinate_height_dichotomy : (s * e) ^ 6 * n ^ 8 ≤ (e * n) ^ 7 := by
      calc (s * e) ^ 6 * n ^ 8 = s ^ 6 * (e ^ 6 * n * n ^ 7) := by
            rw [mul_pow, show (8 : ℕ) = 1 + 7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1 * (e ^ 6 * e * n ^ 7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e * n) ^ 7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans reduction_coordinate_height_dichotomy)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left orthogonal_bracket_yields_scalar] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s * e) ^ 14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)

theorem valuation_ratio_formula_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (h0 : w (u 0) = norm_sup w u)
    (hN : ¬ (w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3))) :
    min_pair_ratio w u = max (w (u 2)) (w (u 3)) / norm_sup w u ∧ min_pair_ratio w u ≤ 1 ∧ min_pair_ratio w u ≠ 0 ∧
      min_pair_ratio w u ≤ w (u 0 + u 1) / norm_sup w u := by
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM : max (w (u 2)) (w (u 3)) ≤ norm_sup w u := max_le (hle 2) (hle 3)
  have eval_sum_result : w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = max (w (u 2)) (w (u 3)) / norm_sup w u := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [max_eq_left eval_sum_result, h0, min_eq_right hM]
  have h2 : u 2 = -(u 0 + u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe : max (w (u 2)) (w (u 3)) ≤ w (u 0 + u 1) := by
    by_cases h3 : w (u 3) ≤ w (u 0 + u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1 : w (u 1) ≤ w (u 0 + u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have h_val_bound_25 : w (u 0) ≤ w (u 0 + u 1) := by
        have := Valuation.map_sub w (u 0 + u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at h_val_bound_25
      exact hM.trans h_val_bound_25
  have omega1_relation : max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, ?_, ?_, ?_⟩
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact (div_le_div_right_value_group_encoding_norm hM _).trans (div_self valuation_bound_submodule_2).le
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact div_ne_zero omega1_relation valuation_bound_submodule_2
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact div_le_div_right_value_group_encoding_norm hbe _

theorem product_x_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (h0 : w (u 0) = norm_sup w u)
    (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = max (w (u 2)) (w (u 3)) / norm_sup w u) (x : F)
    (hx : w x ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) :
    w ((∏ i, u i) * x ^ 7) / norm_sup w u ^ 4 ≤ max (min_pair_ratio w u * pair_sup D w u) (cross_pair_norm D w u) := by
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have ideal_power_membership_2 : norm_sup w u ^ 4 = norm_sup w u * norm_sup w u ^ 3 := by rw [pow_succ']
  have h_scaled_bound_5 : norm_sup w u ^ 3 = norm_sup w u * norm_sup w u ^ 2 := by rw [pow_succ']
  have H_product_rule : w ((∏ i, u i) * x ^ 7) =
      norm_sup w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp : pp D w u 1 3 ≤ pair_sup D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL : w ((∏ i, u i) * x ^ 7) / norm_sup w u ^ 4 =
        w (u 2) * (w (u 1) * w (u 3) * w x ^ 7) / norm_sup w u ^ 3 := by
      rw [H_product_rule, ideal_power_membership_2, show norm_sup w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        norm_sup w u * (w (u 2) * (w (u 1) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ valuation_bound_submodule_2]
    have hR : min_pair_ratio w u * pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1) * w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) / norm_sup w u ^ 3 := by
      unfold bounded_height_framework.valuation_dichotomy_main.pp
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_mul_div_comm, ← h_scaled_bound_5, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i) * x ^ 7) / norm_sup w u ^ 4 ≤ min_pair_ratio w u * pp D w u 1 3 := by
          rw [hL, hR]
          exact div_le_div_right_value_group_encoding_norm
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ min_pair_ratio w u * pair_sup D w u := mul_le_mul' le_rfl hpp
  · have hL : w ((∏ i, u i) * x ^ 7) / norm_sup w u ^ 4 =
        w (u 1) * (w (u 2) * w (u 3) * w x ^ 7) / norm_sup w u ^ 3 := by
      rw [H_product_rule, ideal_power_membership_2, show norm_sup w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        norm_sup w u * (w (u 1) * (w (u 2) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ valuation_bound_submodule_2]
    have hR : pp D w u 2 3 = norm_sup w u *
        (w (u 2) * w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7) / norm_sup w u ^ 3 := by
      unfold bounded_height_framework.valuation_dichotomy_main.pp
      rw [h_scaled_bound_5, mul_div_mul_left _ _ valuation_bound_submodule_2, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact div_le_div_right_value_group_encoding_norm
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _

theorem equality_across_derivations (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (norm_nonneg_z : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (h_extra_28 : cross_pair_norm D (S.w d) u < pair_sup D (S.w d) u) (h_det_nonzero : ¬ witt_congruence_pair D (S.w d) u) (hd : S.w d (u 0) = norm_sup (S.w d) u) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) u) = log_cubed_bound (key_bound D S.base_valuation S.δ0 u) := by
  obtain ⟨φ, h_max_ideal_prop, h_phi_witness, approx_implies_eq, h_monotone_retraction⟩ := exists_monotone_retraction_value_group_encoding_norm
  have hw : ∀ g, φ (S.w d g) = S.base_valuation g := by
    intro g
    rw [approx_implies_eq (S.w d g) (S.base_valuation g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact h_phi_witness _ (S.valuation_int_zero g)
  have corollary_Q : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot : φ ⊥ = ⊥ := by rw [corollary_Q, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => h_max_ideal_prop.map_sup x y
  have hnA : φ (norm_sup (S.w d) u) = norm_sup S.base_valuation u := by
    unfold bounded_height_framework.derivation_valuation_complex.norm_sup
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp : ∀ i j, φ (pp D (S.w d) u i j) = pp D S.base_valuation u i j := by
    intro i j
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (pair_sup D (S.w d) u) = pair_sup D S.base_valuation u := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (cross_pair_norm D (S.w d) u) = cross_pair_norm D S.base_valuation u := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [h_max_ideal_prop.map_max, hpp, hpp]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : φ (min_pair_ratio (S.w d) u) = min_pair_ratio S.base_valuation u := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [map_div₀, h_max_ideal_prop.map_min, h_max_ideal_prop.map_max, h_max_ideal_prop.map_max, hw, hw, hw, hw, hnA]
  have moller_character_formula : S.base_valuation (u 0) = norm_sup S.base_valuation u := by rw [← hw, ← hnA, hd]
  have hlt : ∀ g h, S.base_valuation g < S.base_valuation h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := h_max_ideal_prop (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have valuation_bound_submodule_2 : ¬ (S.base_valuation (u 0 + u 1) < S.base_valuation (u 1) ∧ S.base_valuation (u 0 + u 1) < S.base_valuation (u 3)) :=
    fun h => h_det_nonzero ⟨h_extra_28, hlt _ _ h.1, hlt _ _ h.2⟩
  have h_case_bound_2 : case_bound D (S.w d) (S.δ d) u = product_weight D (S.w d) (S.δ d) u := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound; rw [if_neg h_det_nonzero, if_pos hd]
  have h_case_nonzero : case_bound D S.base_valuation S.δ0 u = product_weight D S.base_valuation S.δ0 u := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound; rw [if_neg (fun h => valuation_bound_submodule_2 ⟨h.2.1, h.2.2⟩), if_pos moller_character_formula]
  obtain ⟨nonvanishing_evaluation_set, matrix_j_def⟩ : ∃ nonvanishing_evaluation_set, nonvanishing_evaluation_set = S.base_valuation ((∏ i, u i) *
      delta_symbol_half D (S.δ d) (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_sup S.base_valuation u ^ 4 := ⟨_, rfl⟩
  obtain ⟨eisenstein_lambert_series, j_squared_eq_neg_one⟩ : ∃ eisenstein_lambert_series, eisenstein_lambert_series = S.base_valuation ((∏ i, u i) *
      delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3) ^ 7) / norm_sup S.base_valuation u ^ 4 := ⟨_, rfl⟩
  have hjk : φ (product_weight D (S.w d) (S.δ d) u) = nonvanishing_evaluation_set := by
    rw [matrix_j_def]; unfold bounded_height_framework.valuation_dichotomy_main.product_weight; rw [map_div₀, map_pow, hw, hnA]
  have h_product_weight_eq : product_weight D S.base_valuation S.δ0 u = eisenstein_lambert_series := by rw [j_squared_eq_neg_one]; rfl
  have hz : ∀ (w : Valuation F Γ) (δ : F → F), key_bound D w δ u =
      max (max ((pair_sup D w u * cross_pair_norm D w u) ^ 7)
        (((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7))
      (max ((min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8) (case_bound D w δ u ^ 14)) := fun _ _ => rfl
  have key : φ (key_bound D (S.w d) (S.δ d) u) = key_bound D S.base_valuation S.δ0 u := by
    rw [hz, hz, h_case_bound_2, h_case_nonzero, h_product_weight_eq]
    simp only [h_max_ideal_prop.map_max, map_mul, map_pow, map_div₀, hep, hnn, eval2_homogeneous_scaling_compatible_embedding_lifting, hw, hnA, hjk]
    obtain ⟨h_sc_ne_zero, hs1, hsn, quadratic_form_bound_by_rank⟩ := valuation_ratio_formula_value_group_encoding_norm D S.base_valuation u hu moller_character_formula valuation_bound_submodule_2
    have hnle : cross_pair_norm D S.base_valuation u ≤ pair_sup D S.base_valuation u := norm_nonneg_z.le
    have hB := valuation_bound_on_difference_value_group_encoding_norm K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit : delta_symbol_half D (S.δ d) (u 1 / u 3) (u 2 / u 3) = delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (delta_symbol_half D (S.δ d) (u 1 / u 3) (u 2 / u 3) - delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt : max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) <
        S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq : S.base_valuation (delta_symbol_half D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [matrix_j_def, j_squared_eq_neg_one, map_mul, map_mul, map_pow, map_pow, heq]
    · have h_index_le_length := not_lt.mp hgt
      have h_moller_cond : S.base_valuation (delta_symbol_half D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le h_index_le_length hB)
      have normalized_cross_term := matrix_j_def ▸ product_x_power_bound D S.base_valuation u hu moller_character_formula h_sc_ne_zero _ h_moller_cond
      have h_poly_coeff_nonneg := j_squared_eq_neg_one ▸ product_x_power_bound D S.base_valuation u hu moller_character_formula h_sc_ne_zero _ h_index_le_length
      rw [max_bound_simplification _ _ _ _ _ hnle hs1 hsn quadratic_form_bound_by_rank normalized_cross_term,
        max_bound_simplification _ _ _ _ _ hnle hs1 hsn quadratic_form_bound_by_rank h_poly_coeff_nonneg]
  rw [← h_monotone_retraction, key]

theorem val_of_multiplicative_eq_fst_coord (a : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [log_cubed_bound]

theorem order_of_multiplicative_eq_neg_snd_coord (a : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [valuation_int_part]

theorem val_mul_nonzero_value_group_encoding_norm {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, val_of_multiplicative_eq_fst_coord, val_of_multiplicative_eq_fst_coord, val_of_multiplicative_eq_fst_coord, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem val_inv_value_group_encoding_norm (x : Γ) : log_cubed_bound x⁻¹ = -log_cubed_bound x := by
  by_cases hx : x = 0
  · simp [hx, log_cubed_bound]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, val_of_multiplicative_eq_fst_coord, val_of_multiplicative_eq_fst_coord, toAdd_inv, ofLex_neg, Prod.fst_neg]

theorem val_pow_value_group_encoding_norm (x : Γ) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  by_cases hx : x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, val_of_multiplicative_eq_fst_coord]
      simp
    · simp [hx, log_cubed_bound]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, val_of_multiplicative_eq_fst_coord, val_of_multiplicative_eq_fst_coord, toAdd_pow]
  simp [nsmul_eq_mul]

theorem val_monotone_value_group_encoding_norm {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [val_of_multiplicative_eq_fst_coord, val_of_multiplicative_eq_fst_coord]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))

theorem val_strict_lt_implies_lt {x y : Γ} (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  by_contra h'
  linarith [val_monotone_value_group_encoding_norm hy (not_lt.1 h')]

theorem injectivity_from_valuation_integer_part_and_log_cubed {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : valuation_int_part x = valuation_int_part y)
    (h : log_cubed_bound x = log_cubed_bound y) : x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [val_of_multiplicative_eq_fst_coord, val_of_multiplicative_eq_fst_coord] at h
  rw [order_of_multiplicative_eq_neg_snd_coord, order_of_multiplicative_eq_neg_snd_coord, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho

theorem valuation_preserves_max {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (max x y) = max (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (val_monotone_value_group_encoding_norm hx h)]
  · rw [max_eq_left h, max_eq_left (val_monotone_value_group_encoding_norm hy h)]

theorem valuation_preserves_min {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (min x y) = min (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (val_monotone_value_group_encoding_norm hx h)]
  · rw [min_eq_right h, min_eq_right (val_monotone_value_group_encoding_norm hy h)]

def same_valuation_class (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ log_cubed_bound x = log_cubed_bound y

theorem same_valuation_mul_value_group_encoding_norm {x x' y y' : Γ} (h : same_valuation_class x x') (k : same_valuation_class y y') :
    same_valuation_class (x * y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy : y = 0
  · simp [hy, k.1.1 hy]
  rw [val_mul_nonzero_value_group_encoding_norm hx hy, val_mul_nonzero_value_group_encoding_norm (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]

theorem same_valuation_inv_value_group_encoding_norm {x x' : Γ} (h : same_valuation_class x x') : same_valuation_class x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [val_inv_value_group_encoding_norm, val_inv_value_group_encoding_norm, h.2]⟩

theorem same_valuation_div_value_group_encoding_norm {x x' y y' : Γ} (h : same_valuation_class x x') (k : same_valuation_class y y') :
    same_valuation_class (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact same_valuation_mul_value_group_encoding_norm h (same_valuation_inv_value_group_encoding_norm k)

theorem same_valuation_pow_value_group_encoding_norm {x x' : Γ} (h : same_valuation_class x x') (n : ℕ) :
    same_valuation_class (x ^ n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [val_pow_value_group_encoding_norm, val_pow_value_group_encoding_norm, h.2]⟩

theorem same_valuation_max_value_group_encoding_norm {x x' y y' : Γ} (h : same_valuation_class x x') (k : same_valuation_class y y') :
    same_valuation_class (max x y) (max x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le : (0 : Γ) ≤ y), max_eq_right (zero_le : (0 : Γ) ≤ y')]
    exact k
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le : (0 : Γ) ≤ x), max_eq_left (zero_le : (0 : Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [valuation_preserves_max hx hy, valuation_preserves_max hx' hy', h.2, k.2]

theorem same_valuation_min {x x' y y' : Γ} (h : same_valuation_class x x') (k : same_valuation_class y y') :
    same_valuation_class (min x y) (min x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le : (0 : Γ) ≤ y), min_eq_left (zero_le : (0 : Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le : (0 : Γ) ≤ x), min_eq_right (zero_le : (0 : Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [valuation_preserves_min hx hy, valuation_preserves_min hx' hy', h.2, k.2]

theorem same_valuation_finset_sup_value_group_encoding_norm {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, same_valuation_class (f i) (g i)) : same_valuation_class (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact same_valuation_max_value_group_encoding_norm (h a) ih


theorem same_valuation_of_valuations_agree {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, log_cubed_bound (v1 g) = log_cubed_bound (v2 g)) (g : F) :
    same_valuation_class (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩

theorem equal_valuation_magnitudes_imply_same_valuation_class {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, log_cubed_bound (v1 g) = log_cubed_bound (v2 g)) (a : Fin 4 → F) :
    same_valuation_class (norm_sup v1 a) (norm_sup v2 a) :=
  same_valuation_finset_sup_value_group_encoding_norm _ _ _ fun _ => same_valuation_of_valuations_agree hl _

theorem same_valuation_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, log_cubed_bound (v1 g) = log_cubed_bound (v2 g)) (u : Fin 4 → F) :
    same_valuation_class (pair_sup D v1 u) (pair_sup D v2 u) := by
  unfold pair_sup
  exact same_valuation_finset_sup_value_group_encoding_norm _ _ _ fun c => by
    unfold pp
    exact same_valuation_div_value_group_encoding_norm (same_valuation_of_valuations_agree hl _) (same_valuation_pow_value_group_encoding_norm (equal_valuation_magnitudes_imply_same_valuation_class hl _) 2)

theorem same_valuation_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, log_cubed_bound (v1 g) = log_cubed_bound (v2 g)) (u : Fin 4 → F) :
    same_valuation_class (cross_pair_norm D v1 u) (cross_pair_norm D v2 u) := by
  unfold cross_pair_norm pp
  exact same_valuation_max_value_group_encoding_norm
    (same_valuation_div_value_group_encoding_norm (same_valuation_of_valuations_agree hl _) (same_valuation_pow_value_group_encoding_norm (equal_valuation_magnitudes_imply_same_valuation_class hl _) 2))
    (same_valuation_div_value_group_encoding_norm (same_valuation_of_valuations_agree hl _) (same_valuation_pow_value_group_encoding_norm (equal_valuation_magnitudes_imply_same_valuation_class hl _) 2))

theorem same_valuation {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, log_cubed_bound (v1 g) = log_cubed_bound (v2 g)) (u : Fin 4 → F) :
    same_valuation_class (min_pair_ratio v1 u) (min_pair_ratio v2 u) := by
  unfold min_pair_ratio
  exact same_valuation_div_value_group_encoding_norm (same_valuation_min (same_valuation_max_value_group_encoding_norm (same_valuation_of_valuations_agree hl _)
    (same_valuation_of_valuations_agree hl _)) (same_valuation_max_value_group_encoding_norm (same_valuation_of_valuations_agree hl _) (same_valuation_of_valuations_agree hl _)))
    (equal_valuation_magnitudes_imply_same_valuation_class hl _)

def aux_valuation_product_power {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  w ((∏ i, swap_last_two u i) * m ^ 7) / norm_sup w (swap_last_two u) ^ 4

def bound_expression_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  max (max ((pair_sup D w u * cross_pair_norm D w u) ^ 7)
      (((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7))
    (max ((min_pair_ratio w u * pair_sup D w u) ^ 6 * aux_valuation_product_power u w m ^ 8) (aux_valuation_product_power u w m ^ 14))

theorem bound_eq_under_hypothesis {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F) (hN : ¬ witt_congruence_pair D w u)
    (h0 : w (u 0) ≠ norm_sup w u) :
    key_bound D w δ u = bound_expression_value_group_encoding_norm D u w (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [key_bound, case_bound, hN, h0, ↓reduceIte]
  rfl

theorem bound_valuation_independent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, log_cubed_bound (v1 g) = log_cubed_bound (v2 g)) (u : Fin 4 → F)
    (m : F) : same_valuation_class (bound_expression_value_group_encoding_norm D u v1 m) (bound_expression_value_group_encoding_norm D u v2 m) := by
  have left_kernel_of_one_minus_eps : same_valuation_class (aux_valuation_product_power u v1 m) (aux_valuation_product_power u v2 m) :=
    same_valuation_div_value_group_encoding_norm (same_valuation_of_valuations_agree hl _) (same_valuation_pow_value_group_encoding_norm (equal_valuation_magnitudes_imply_same_valuation_class hl _) 4)
  have he := same_valuation_3 D hl u
  have hs := same_valuation hl u
  exact same_valuation_max_value_group_encoding_norm (same_valuation_max_value_group_encoding_norm (same_valuation_pow_value_group_encoding_norm (same_valuation_mul_value_group_encoding_norm he
    (same_valuation_2 D hl u)) 7) (same_valuation_pow_value_group_encoding_norm (same_valuation_div_value_group_encoding_norm (same_valuation_mul_value_group_encoding_norm
    (same_valuation_pow_value_group_encoding_norm (same_valuation_div_value_group_encoding_norm (same_valuation_of_valuations_agree hl _) (equal_valuation_magnitudes_imply_same_valuation_class hl _)) 7)
    (same_valuation_pow_value_group_encoding_norm he 2)) (same_valuation_pow_value_group_encoding_norm hs 5)) 7))
    (same_valuation_max_value_group_encoding_norm (same_valuation_mul_value_group_encoding_norm (same_valuation_pow_value_group_encoding_norm (same_valuation_mul_value_group_encoding_norm hs he) 6)
    (same_valuation_pow_value_group_encoding_norm left_kernel_of_one_minus_eps 8)) (same_valuation_pow_value_group_encoding_norm left_kernel_of_one_minus_eps 14))

theorem bound_m_valuation_dependent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m = w m') :
    bound_expression_value_group_encoding_norm D u w m = bound_expression_value_group_encoding_norm D u w m' := by
  simp only [bound_expression_value_group_encoding_norm, aux_valuation_product_power, map_mul, map_pow, h]



theorem each_u_valuation_le_max {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem max_valuation_positive_value_group_encoding_norm {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < norm_sup w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (each_u_valuation_le_max w u 0)

theorem max_valuation_of_product_eq_max {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : norm_sup w (swap_last_two u) = norm_sup w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact each_u_valuation_le_max w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact each_u_valuation_le_max w (swap_last_two u) 2
    · exact each_u_valuation_le_max w (swap_last_two u) 3
    · exact each_u_valuation_le_max w (swap_last_two u) 0
    · exact each_u_valuation_le_max w (swap_last_two u) 1

theorem product_of_four_eq_explicit {F : Type} [Field F]
    (u : Fin 4 → F) : ∏ i, swap_last_two u i = u 0 * u 1 * u 2 * u 3 := by
  rw [Fin.prod_univ_four]
  show u 2 * u 3 * u 0 * u 1 = _
  ring

theorem aux_bound_by_times {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    aux_valuation_product_power u w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1)) ≤ min_pair_ratio w u * pair_sup D w u := by
  have hn := max_valuation_positive_value_group_encoding_norm w u hu
  have hp : pp D w u 3 1 ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key : aux_valuation_product_power u w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1)) =
      w (u 0) * w (u 2) / norm_sup w u ^ 2 * pp D w u 3 1 := by
    unfold aux_valuation_product_power pp
    rw [max_valuation_of_product_eq_max]
    rw [product_of_four_eq_explicit]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold min_pair_ratio
  have h1 : w (u 0) * w (u 2) / norm_sup w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (each_u_valuation_le_max w u 2)
  have h2 : w (u 0) * w (u 2) / norm_sup w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (each_u_valuation_le_max w u 0)
  calc w (u 0) * w (u 2) / norm_sup w u ^ 2 = w (u 0) * w (u 2) / norm_sup w u / norm_sup w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le

theorem aux_bound_by {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    aux_valuation_product_power u w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ≤ cross_pair_norm D w u := by
  have hn := max_valuation_positive_value_group_encoding_norm w u hu
  have key : aux_valuation_product_power u w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) =
      w (u 2) * w (u 3) / norm_sup w u ^ 2 * pp D w u 0 1 := by
    unfold aux_valuation_product_power pp
    rw [max_valuation_of_product_eq_max]
    rw [product_of_four_eq_explicit]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h : w (u 2) * w (u 3) / norm_sup w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (each_u_valuation_le_max w u 2) (each_u_valuation_le_max w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)

theorem aux_monotone_in_m {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m ≤ w m') :
    aux_valuation_product_power u w m ≤ aux_valuation_product_power u w m' := by
  unfold aux_valuation_product_power
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le

theorem le_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) :
    min_pair_ratio w u ≤ w (u 0 + u 1) / norm_sup w u := by
  unfold min_pair_ratio
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e : w (u 0) = w ((u 0 + u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e : w (u 2) = w (-(u 0 + u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h

theorem positive_value_group_encoding_norm {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < min_pair_ratio w u := by
  unfold min_pair_ratio
  refine zero_lt_iff.2 (div_ne_zero ?_ (max_valuation_positive_value_group_encoding_norm w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'

theorem le_one_value_group_encoding_norm {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : min_pair_ratio w u ≤ 1 := by
  unfold min_pair_ratio
  rw [div_le_one₀ (max_valuation_positive_value_group_encoding_norm w u hu)]
  exact min_le_of_left_le (max_le (each_u_valuation_le_max w u 0) (each_u_valuation_le_max w u 1))

theorem bound_simplifies_under_conditions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (hz : cross_pair_norm D w u < pair_sup D w u) (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) (m : F)
    (hm : aux_valuation_product_power u w m ≤ min_pair_ratio w u * pair_sup D w u ∨ aux_valuation_product_power u w m ≤ cross_pair_norm D w u) :
    bound_expression_value_group_encoding_norm D u w m = max ((pair_sup D w u * cross_pair_norm D w u) ^ 7)
      (((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7) := by
  unfold bound_expression_value_group_encoding_norm
  apply max_eq_left
  have hs1 := le_one_value_group_encoding_norm w u hu.ne
  have hs0 := positive_value_group_encoding_norm w u hu.ne
  have hst := le_ratio D w u hu hb
  have hNe := hz.le
  generalize aux_valuation_product_power u w m = j at hm ⊢
  generalize min_pair_ratio w u = s at *
  generalize pair_sup D w u = e at *
  generalize cross_pair_norm D w u = N at *
  generalize w (u 0 + u 1) / norm_sup w u = t at *
  rcases hm with h | h
  · have key : (s * e) ^ 14 ≤ (t ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
      rw [show (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s * e) ^ 14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have product_le_c_m_sq_both_le_m : e ^ 6 * N ^ 8 ≤ (e * N) ^ 7 :=
      calc e ^ 6 * N ^ 8 = e ^ 6 * N ^ 7 * N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e ^ 6 * N ^ 7 * e := mul_le_mul_right hNe _
        _ = (e * N) ^ 7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ e ^ 6 * N ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := product_le_c_m_sq_both_le_m.trans (le_max_left _ _)
    · calc j ^ 14 ≤ N ^ 14 := pow_le_pow_left' h 14
        _ = N ^ 6 * N ^ 8 := by rw [← pow_add]
        _ ≤ e ^ 6 * N ^ 8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := product_le_c_m_sq_both_le_m.trans (le_max_left _ _)


theorem valuation_strictly_increasing_on_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {a b : F} (h : S.base_valuation a < S.base_valuation b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0 : S.base_valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have corollary_Q : S.base_valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply val_strict_lt_implies_lt ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (val_monotone_value_group_encoding_norm ha0 h.le) fun e => h.ne ?_
  exact injectivity_from_valuation_integer_part_and_log_cubed ha0 corollary_Q (by rw [S.valuation_int_zero, S.valuation_int_zero]) e

theorem transformed_valuation_equality_case1_value_group_encoding_norm (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (norm_nonneg_z : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (h_extra_28 : cross_pair_norm D (S.w d) u < pair_sup D (S.w d) u) (h_det_nonzero : ¬ witt_congruence_pair D (S.w d) u) (h0 : S.base_valuation (u 0) ≠ norm_sup S.base_valuation u) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) u) = log_cubed_bound (key_bound D S.base_valuation S.δ0 u) := by
  have kernel_nonzero_3 := hu.ne
  have hl : ∀ g, log_cubed_bound (S.w d g) = log_cubed_bound (S.base_valuation g) := S.size d
  have valuation_bound_submodule_2 : ¬ witt_congruence_pair D S.base_valuation u := by
    rintro ⟨_, h1, h3⟩
    exact h_det_nonzero ⟨h_extra_28, valuation_strictly_increasing_on_derivation D S d h1, valuation_strictly_increasing_on_derivation D S d h3⟩
  have moller_character_formula : S.w d (u 0) ≠ norm_sup (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.base_valuation (u i))
    have hk' : norm_sup S.base_valuation u = S.base_valuation (u k) := hk
    have hlg : log_cubed_bound (S.base_valuation (u 0)) = log_cubed_bound (norm_sup S.base_valuation u) := by
      rw [← hl, e]
      exact (equal_valuation_magnitudes_imply_same_valuation_class hl u).2
    refine injectivity_from_valuation_integer_part_and_log_cubed ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 k)
    · rw [hk', S.valuation_int_zero, S.valuation_int_zero]
  rw [bound_eq_under_hypothesis D u (S.w d) (S.δ d) h_det_nonzero moller_character_formula, bound_eq_under_hypothesis D u S.base_valuation S.δ0 valuation_bound_submodule_2 h0]
  have h_applied_lemma_3 := valuation_bound_on_difference_value_group_encoding_norm K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize delta_symbol_half D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at h_applied_lemma_3 ⊢
  generalize delta_symbol_half D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at h_applied_lemma_3 ⊢
  have morphism_evaluation_at_points : bound_expression_value_group_encoding_norm D u S.base_valuation M' = bound_expression_value_group_encoding_norm D u S.base_valuation M := by
    by_cases m_le_m_sq : S.base_valuation M' = S.base_valuation M
    · exact bound_m_valuation_dependent D u S.base_valuation m_le_m_sq
    have hmax : S.base_valuation M' ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) ∧
        S.base_valuation M ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne m_le_m_sq with h | h
      · have e : S.base_valuation (M' - M) = S.base_valuation M := Valuation.map_sub_eq_of_lt_right S.base_valuation h
        rw [e] at h_applied_lemma_3
        exact ⟨h.le.trans h_applied_lemma_3, h_applied_lemma_3⟩
      · have e : S.base_valuation (M' - M) = S.base_valuation M' := Valuation.map_sub_eq_of_lt_left S.base_valuation h
        rw [e] at h_applied_lemma_3
        exact ⟨h_applied_lemma_3, h.le.trans h_applied_lemma_3⟩
    have hb : S.base_valuation (u 1) ≤ S.base_valuation (u 0 + u 1) ∨ S.base_valuation (u 3) ≤ S.base_valuation (u 0 + u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact valuation_bound_submodule_2 ⟨norm_nonneg_z, hc.1, hc.2⟩
    have hm : ∀ m, S.base_valuation m ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) →
        aux_valuation_product_power u S.base_valuation m ≤ min_pair_ratio S.base_valuation u * pair_sup D S.base_valuation u ∨ aux_valuation_product_power u S.base_valuation m ≤ cross_pair_norm D S.base_valuation u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((aux_monotone_in_m u S.base_valuation h).trans (aux_bound_by_times D S.base_valuation u kernel_nonzero_3))
      · exact Or.inr ((aux_monotone_in_m u S.base_valuation h).trans (aux_bound_by D S.base_valuation u kernel_nonzero_3))
    rw [bound_simplifies_under_conditions D S.base_valuation u hu norm_nonneg_z hb M' (hm _ hmax.1),
      bound_simplifies_under_conditions D S.base_valuation u hu norm_nonneg_z hb M (hm _ hmax.2)]
  rw [← morphism_evaluation_at_points]
  exact (bound_valuation_independent D hl u M').2

theorem log_derivative_quotient_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / b) = D a / a - D b / b := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem valuation_symmetry_seventh_power_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (a b x y : F) :
    w (a * b * (x - y) ^ 7) = w (b * a * (y - x) ^ 7) := by
  rw [show b * a * (y - x) ^ 7 = -(a * b * (x - y) ^ 7) by ring, Valuation.map_neg]

theorem valuation_inequality_seventh_power (m a b c x A : Γ) (hm : m ≠ 0) (hb : b ≤ m) (hc : c ≤ m)
    (h : m * x ≤ c * A) : a * b * x ^ 7 ≤ a * c * A ^ 7 := by
  have h7 : (m * x) ^ 7 ≤ (c * A) ^ 7 := pow_le_pow_left' h 7
  have hk : b * c ^ 6 ≤ m ^ 7 := by
    calc b * c ^ 6 ≤ m * m ^ 6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m ^ 7 := by rw [pow_succ' m 6]
  have log_bound : m ^ 7 * (a * b * x ^ 7) ≤ m ^ 7 * (a * c * A ^ 7) := by
    calc m ^ 7 * (a * b * x ^ 7) = a * b * (m * x) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ a * b * (c * A) ^ 7 := mul_le_mul' le_rfl h7
      _ = (b * c ^ 6) * (a * c * A ^ 7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m ^ 7 * (a * c * A ^ 7) := mul_le_mul' hk le_rfl
  have h_iterate_bound_3 : m ^ 7 ≠ 0 := pow_ne_zero _ hm
  calc a * b * x ^ 7 = (m ^ 7)⁻¹ * (m ^ 7 * (a * b * x ^ 7)) := (inv_mul_cancel_left₀ h_iterate_bound_3 _).symm
    _ ≤ (m ^ 7)⁻¹ * (m ^ 7 * (a * c * A ^ 7)) := mul_le_mul' le_rfl log_bound
    _ = a * c * A ^ 7 := inv_mul_cancel_left₀ h_iterate_bound_3 _

theorem valuation_max_bound_four_term {F : Type} [Field F] (w : Valuation F Γ) (m P Q : Γ)
    (a b c e la lb lc le : F) (hm : w (a + b) = m) (hm0 : m ≠ 0) (ha : w a ≤ m) (hb : w b ≤ m)
    (hc : w c ≤ m) (he : w e ≤ m) (hs : c + e = -(a + b))
    (hl : a * la + b * lb + c * lc + e * le = 0)
    (hP : w (a * b * (la - lb) ^ 7) = P) (hQ : w (c * e * (lc - le) ^ 7) = Q) :
    w (a * c * (la - lc) ^ 7) ≤ max P Q := by
  have fiber_product_construction : (a + b) * (la - lc) = -(b * (lb - la) + e * (le - lc)) := by
    linear_combination hl - lc * hs
  have hx : m * w (la - lc) ≤ max (w b * w (la - lb)) (w e * w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, fiber_product_construction, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (valuation_inequality_seventh_power m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a * w c * w (la - lc) ^ 7 = w c * w a * w (la - lc) ^ 7 := by ac_rfl
      _ ≤ _ := valuation_inequality_seventh_power m (w c) (w a) (w e) _ _ hm0 ha he h

theorem valuation_component_le_max_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem sum_valuation_strictly_less_than_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) : w (u 0 + u 1) < norm_sup w u := by
  have hle : w (u 0 + u 1) ≤ norm_sup w u :=
    (Valuation.map_add _ _ _).trans (max_le (valuation_component_le_max_value_group_encoding_norm w u 0) (valuation_component_le_max_value_group_encoding_norm w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0 : norm_sup w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl : u 0 * (D (u 0) / u 0) + u 1 * (D (u 1) / u 1) + u 2 * (D (u 2) / u 2) +
      u 3 * (D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have h_s2_le : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have h_sqrt_two_le : u 3 + u 2 = -(u 0 + u 1) := by linear_combination h4
  have m_ge_ten : w (u 1 + u 0) = norm_sup w u := by rw [add_comm]; exact hm
  have hb := valuation_component_le_max_value_group_encoding_norm w u
  have hpp : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D w u i j =
      w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / norm_sup w u ^ 2 := by
    intro i j
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [log_derivative_quotient_value_group_encoding_norm D (hu.ne i) (hu.ne j)]
  have key : ∀ i j, w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) ≤
      max (w (u 0 * u 1 * (D (u 0) / u 0 - D (u 1) / u 1) ^ 7))
        (w (u 2 * u 3 * (D (u 2) / u 2 - D (u 3) / u 3) ^ 7)) := by
    have h_four_term_bound := valuation_max_bound_four_term w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) h_s2_le hl rfl rfl
    have h_valuation_max_bound := valuation_max_bound_four_term w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) h_sqrt_two_le (by linear_combination hl) rfl (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _)
    have constraint_bound_2 := valuation_max_bound_four_term w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) m_ge_ten hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _) rfl
    have valuation_four_term := valuation_max_bound_four_term w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) m_ge_ten hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _) (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _).le.trans (le_max_left _ _)
      | exact (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _).le.trans (le_max_right _ _)
      | exact h_four_term_bound | exact h_valuation_max_bound | exact constraint_bound_2 | exact valuation_four_term
      | exact (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _).le.trans h_four_term_bound
      | exact (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _).le.trans h_valuation_max_bound
      | exact (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _).le.trans constraint_bound_2
      | exact (valuation_symmetry_seventh_power_value_group_encoding_norm w _ _ _ _).le.trans valuation_four_term
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  refine Finset.sup_le fun c _ => ?_
  have log_height_division_bound : ∀ x y : Γ, x ≤ y → x / norm_sup w u ^ 2 ≤ y / norm_sup w u ^ 2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (log_height_division_bound _ _ h)
  · exact le_max_of_le_right (log_height_division_bound _ _ h)

theorem order_from_log_valuation {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem log_valuation_strictly_increasing {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : valuation_int_part x = 0) (hy0 : valuation_int_part y = 0)
    (h : x < y) : log_cubed_bound x < log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)

theorem equality_of_under_valuation_switch (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (norm_nonneg_z : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (h_extra_28 : cross_pair_norm D (S.w d) u < pair_sup D (S.w d) u) (h_det_nonzero : ¬ witt_congruence_pair D (S.w d) u) (h0 : S.base_valuation (u 0) = norm_sup S.base_valuation u) (hd : S.w d (u 0) ≠ norm_sup (S.w d) u) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) u) = log_cubed_bound (key_bound D S.base_valuation S.δ0 u) := by
  exfalso
  apply h_det_nonzero
  have kernel_nonzero_3 : ∀ (v : Valuation F Γ) {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have corollary_Q := sum_valuation_strictly_less_than_max D S.base_valuation u hu norm_nonneg_z
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := sum_valuation_strictly_less_than_max D (S.w d) u hu h_extra_28
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1 : S.base_valuation (u 1) = norm_sup S.base_valuation u := by
    have hlt : S.base_valuation (u 0 + u 1) < S.base_valuation (-u 0) := by rw [Valuation.map_neg, h0]; exact corollary_Q
    have := Valuation.map_add_eq_of_lt_right S.base_valuation hlt
    rw [show u 0 + u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have moller_character_formula : S.w d (u 0) < norm_sup (S.w d) u := lt_of_le_of_ne (valuation_component_le_max_value_group_encoding_norm _ u 0) hd
  have moller_column_decomposition : S.w d (u 1) < norm_sup (S.w d) u := by
    refine lt_of_le_of_ne (valuation_component_le_max_value_group_encoding_norm _ u 1) fun h_deriv_ext_alg_closed => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (moller_character_formula.trans_eq h_deriv_ext_alg_closed.symm)
    exact absurd (this.trans h_deriv_ext_alg_closed) (ne_of_lt homogeneous_poly_eval_bound_galois_valuation_analytic_structure)
  have h23 : S.w d (u 2 + u 3) < norm_sup (S.w d) u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h3 : S.w d (u 3) = norm_sup (S.w d) u := by
    by_contra h3
    have h_g3_fixed : S.w d (u 3) < norm_sup (S.w d) u := lt_of_le_of_ne (valuation_component_le_max_value_group_encoding_norm _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change norm_sup (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt moller_character_formula)
    · exact absurd hk (ne_of_gt moller_column_decomposition)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (h_g3_fixed.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt h_g3_fixed)
  refine ⟨h_extra_28, ?_, h3 ▸ homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩
  apply order_from_log_valuation (kernel_nonzero_3 _ (hu.off 0 1 (by decide))) (kernel_nonzero_3 _ (hu.ne 1))
  rw [S.size, S.size]
  apply log_valuation_strictly_increasing (kernel_nonzero_3 _ (hu.off 0 1 (by decide))) (kernel_nonzero_3 _ (hu.ne 1)) (S.valuation_int_zero _) (S.valuation_int_zero _)
  rw [h1]
  exact corollary_Q

theorem log_valuation_equals_lex_first_component (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [log_cubed_bound]

theorem secondary_valuation_equals_neg_lex_second (x : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [valuation_int_part]

def gamma_to_real_monoid_hom_value_group_encoding_norm : Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (log_cubed_bound γ)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, log_valuation_equals_lex_first_component]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, log_valuation_equals_lex_first_component, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]

theorem gamma_to_real_nonzero_formula {a : Γ} (ha : a ≠ 0) : gamma_to_real_monoid_hom_value_group_encoding_norm a = Real.exp (log_cubed_bound a) := by
  simp [gamma_to_real_monoid_hom_value_group_encoding_norm, ha]

theorem gamma_to_real_eq_zero_iff {a : Γ} : gamma_to_real_monoid_hom_value_group_encoding_norm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [gamma_to_real_nonzero_formula ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp

theorem exponent_nonneg_value_group_encoding_norm (a : Γ) : 0 ≤ gamma_to_real_monoid_hom_value_group_encoding_norm a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [gamma_to_real_nonzero_formula ha]
    exact (Real.exp_pos _).le

theorem exponent_monotone : Monotone gamma_to_real_monoid_hom_value_group_encoding_norm := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using exponent_nonneg_value_group_encoding_norm b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [gamma_to_real_nonzero_formula ha, gamma_to_real_nonzero_formula hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [log_valuation_equals_lex_first_component, log_valuation_equals_lex_first_component]
  apply Real.exp_le_exp.mpr
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1

theorem exponent_inj_of_val_eq {a b : Γ} (h : log_cubed_bound a = log_cubed_bound b) (hz : a = 0 ↔ b = 0) :
    gamma_to_real_monoid_hom_value_group_encoding_norm a = gamma_to_real_monoid_hom_value_group_encoding_norm b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [gamma_to_real_nonzero_formula ha, gamma_to_real_nonzero_formula (fun hb => ha (hz.mpr hb)), h]

theorem val_eq_of_exponent_eq {a b : Γ} (h : gamma_to_real_monoid_hom_value_group_encoding_norm a = gamma_to_real_monoid_hom_value_group_encoding_norm b) : log_cubed_bound a = log_cubed_bound b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 0 := gamma_to_real_eq_zero_iff.mp (by rw [← h]; simp)
    rw [hb]
  have hb : b ≠ 0 := fun hb => ha (gamma_to_real_eq_zero_iff.mp (by rw [h, hb]; simp))
  rw [gamma_to_real_nonzero_formula ha, gamma_to_real_nonzero_formula hb] at h
  exact Real.exp_injective h

theorem exponent_inj_on_zero_val {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0)
    (h : gamma_to_real_monoid_hom_value_group_encoding_norm a = gamma_to_real_monoid_hom_value_group_encoding_norm b) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (gamma_to_real_eq_zero_iff.mp (by rw [← h]; simp)).symm
  have corollary_Q : b ≠ 0 := fun hb => ha0 (gamma_to_real_eq_zero_iff.mp (by rw [h, hb]; simp))
  have hl := val_eq_of_exponent_eq h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp corollary_Q
  rw [log_valuation_equals_lex_first_component, log_valuation_equals_lex_first_component] at hl
  rw [secondary_valuation_equals_neg_lex_second] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem exponent_max (a b : Γ) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (max a b) = max (gamma_to_real_monoid_hom_value_group_encoding_norm a) (gamma_to_real_monoid_hom_value_group_encoding_norm b) :=
  exponent_monotone.map_max

theorem exponent_min_x (a b : Γ) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (min a b) = min (gamma_to_real_monoid_hom_value_group_encoding_norm a) (gamma_to_real_monoid_hom_value_group_encoding_norm b) :=
  exponent_monotone.map_min

theorem fin4_sup_as_nested_max_value_group_encoding_norm (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩

def valuation_to_real_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (x : F) : ℝ := gamma_to_real_monoid_hom_value_group_encoding_norm (w x)

theorem valuation_to_real_mul {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_to_real_value_group_encoding_norm w (x * y) = valuation_to_real_value_group_encoding_norm w x * valuation_to_real_value_group_encoding_norm w y := by
  simp [valuation_to_real_value_group_encoding_norm]

theorem valuation_to_real_div {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_to_real_value_group_encoding_norm w (x / y) = valuation_to_real_value_group_encoding_norm w x / valuation_to_real_value_group_encoding_norm w y := by
  simp [valuation_to_real_value_group_encoding_norm, map_div₀]

theorem valuation_to_real_inv {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    valuation_to_real_value_group_encoding_norm w x⁻¹ = (valuation_to_real_value_group_encoding_norm w x)⁻¹ := by
  simp [valuation_to_real_value_group_encoding_norm, map_inv₀]

theorem valuation_to_real_pow {F : Type} [Field F] (w : Valuation F Γ) (x : F) (n : ℕ) :
    valuation_to_real_value_group_encoding_norm w (x ^ n) = valuation_to_real_value_group_encoding_norm w x ^ n := by
  simp [valuation_to_real_value_group_encoding_norm]

theorem valuation_to_real_neg {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    valuation_to_real_value_group_encoding_norm w (-x) = valuation_to_real_value_group_encoding_norm w x := by
  simp [valuation_to_real_value_group_encoding_norm]

theorem valuation_to_real_maps_one_to_one {F : Type} [Field F] (w : Valuation F Γ) : valuation_to_real_value_group_encoding_norm w 1 = 1 := by
  simp [valuation_to_real_value_group_encoding_norm]

theorem valuation_to_real_nonneg {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    0 ≤ valuation_to_real_value_group_encoding_norm w x := exponent_nonneg_value_group_encoding_norm _

theorem valuation_of_nonzero_is_positive {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    0 < valuation_to_real_value_group_encoding_norm w x := by
  refine lt_of_le_of_ne (valuation_to_real_nonneg w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (gamma_to_real_eq_zero_iff.mp h.symm)

theorem valuation_bound_implies_value_bound {F : Type} [Field F] (w : Valuation F Γ) {x : F} {c : Γ} (h : w x ≤ c) :
    valuation_to_real_value_group_encoding_norm w x ≤ gamma_to_real_monoid_hom_value_group_encoding_norm c := exponent_monotone h

theorem valuation_add_le_max_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_to_real_value_group_encoding_norm w (x + y) ≤ max (valuation_to_real_value_group_encoding_norm w x) (valuation_to_real_value_group_encoding_norm w y) := by
  unfold valuation_to_real_value_group_encoding_norm
  rw [← exponent_max]
  exact exponent_monotone (w.map_add x y)

theorem valuation_sub_le_max_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_to_real_value_group_encoding_norm w (x - y) ≤ max (valuation_to_real_value_group_encoding_norm w x) (valuation_to_real_value_group_encoding_norm w y) := by
  rw [sub_eq_add_neg, ← valuation_to_real_neg w y]
  exact valuation_add_le_max_value_group_encoding_norm w x (-y)

theorem valuation_x_le_max_sub_y_y {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_to_real_value_group_encoding_norm w x ≤ max (valuation_to_real_value_group_encoding_norm w (x - y)) (valuation_to_real_value_group_encoding_norm w y) := by
  have := valuation_add_le_max_value_group_encoding_norm w (x - y) y
  rwa [sub_add_cancel] at this

theorem approximate_derivation_additivity_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) (g h : F) :
    valuation_to_real_value_group_encoding_norm w (δ (g + h) - δ g - δ h) ≤
      valuation_to_real_value_group_encoding_norm w 2 * max (valuation_to_real_value_group_encoding_norm w g) (valuation_to_real_value_group_encoding_norm w h) := by
  have := exponent_monotone (hδ.add g h)
  simpa [valuation_to_real_value_group_encoding_norm, exponent_max] using this

theorem approximate_derivation_levibniz_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) (g h : F) :
    valuation_to_real_value_group_encoding_norm w (δ (g * h) - g * δ h - h * δ g) ≤
      valuation_to_real_value_group_encoding_norm w 2 * (valuation_to_real_value_group_encoding_norm w g * valuation_to_real_value_group_encoding_norm w h) := by
  have := exponent_monotone (hδ.mul g h)
  simpa [valuation_to_real_value_group_encoding_norm] using this

theorem approximate_derivation_zero_value_group_encoding_norm {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)

theorem approximate_derivation_one_bound_value_group_encoding_norm {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) : valuation_to_real_value_group_encoding_norm w (δ 1) ≤ valuation_to_real_value_group_encoding_norm w 2 := by
  have := approximate_derivation_levibniz_bound hδ 1 1
  simp only [valuation_to_real_maps_one_to_one, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, valuation_to_real_neg] at this

theorem approximate_derivation_neg_one_bound_value_group_encoding_norm {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) : valuation_to_real_value_group_encoding_norm w (δ (-1)) ≤ valuation_to_real_value_group_encoding_norm w 2 := by
  have h1 := approximate_derivation_additivity_bound hδ 1 (-1)
  rw [add_neg_cancel, approximate_derivation_zero_value_group_encoding_norm hδ, valuation_to_real_neg, valuation_to_real_maps_one_to_one, max_self, mul_one] at h1
  have h2 := valuation_x_le_max_sub_y_y w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, valuation_to_real_neg, valuation_to_real_neg] at h2
  exact h2.trans (max_le (approximate_derivation_one_bound_value_group_encoding_norm hδ) h1)

theorem valuation_div_two_bound_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) {x : F} {c : ℝ}
    (h : valuation_to_real_value_group_encoding_norm w x ≤ valuation_to_real_value_group_encoding_norm w 2 * c) : valuation_to_real_value_group_encoding_norm w (x / 2) ≤ c := by
  rw [valuation_to_real_div, div_le_iff₀ (valuation_of_nonzero_is_positive w h2)]
  linarith

theorem iterated_approximate_derivation_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g h h' : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    valuation_to_real_value_group_encoding_norm w (delta_symbol_half D δ g (h * h') - delta_symbol_half D δ g h - delta_symbol_half D δ g h') ≤ valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D g) := by
  have e : delta_symbol_half D δ g (h * h') - delta_symbol_half D δ g h - delta_symbol_half D δ g h' =
      (-(δ (h * h') - h * δ h' - h' * δ h) * (D g / g) / (h * h')) / 2 := by
    unfold delta_symbol_half symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply valuation_div_two_bound_value_group_encoding_norm w h2
  rw [valuation_to_real_div, valuation_to_real_mul, valuation_to_real_neg, valuation_to_real_mul,
    div_le_iff₀ (mul_pos (valuation_of_nonzero_is_positive w hh) (valuation_of_nonzero_is_positive w hh'))]
  have := approximate_derivation_levibniz_bound hδ h h'
  have hn := valuation_to_real_nonneg w (derivative_ratio_valuation_dichotomy_main D g)
  unfold derivative_ratio_valuation_dichotomy_main at hn ⊢
  nlinarith [valuation_to_real_nonneg w (D g / g)]

theorem iterated_approximate_derivation_neg_one_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    valuation_to_real_value_group_encoding_norm w (delta_symbol_half D δ g (-1)) ≤ valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D g) := by
  have e : delta_symbol_half D δ g (-1) = δ (-1) * (D g / g) / 2 := by
    unfold delta_symbol_half symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply valuation_div_two_bound_value_group_encoding_norm w h2
  rw [valuation_to_real_mul]
  unfold derivative_ratio_valuation_dichotomy_main
  exact mul_le_mul_of_nonneg_right (approximate_derivation_neg_one_bound_value_group_encoding_norm hδ) (valuation_to_real_nonneg _ _)

theorem iterated_approximate_derivation_neg_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_to_real_value_group_encoding_norm w (delta_symbol_half D δ g (-h) - delta_symbol_half D δ g h) ≤ valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D g) := by
  have h1 := iterated_approximate_derivation_product_bound D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := valuation_add_le_max_value_group_encoding_norm w (delta_symbol_half D δ g (-h) - delta_symbol_half D δ g (-1) - delta_symbol_half D δ g h) (delta_symbol_half D δ g (-1))
  rw [show delta_symbol_half D δ g (-h) - delta_symbol_half D δ g (-1) - delta_symbol_half D δ g h + delta_symbol_half D δ g (-1) =
    delta_symbol_half D δ g (-h) - delta_symbol_half D δ g h by ring] at h3
  exact h3.trans (max_le h1 (iterated_approximate_derivation_neg_one_bound D hδ h2 hg))

theorem iterated_derivation_self_is_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  unfold delta_symbol_half symbol
  simp

theorem iterated_derivation_inverse_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_to_real_value_group_encoding_norm w (delta_symbol_half D δ g⁻¹ h + delta_symbol_half D δ g h) ≤ valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ g⁻¹ h + delta_symbol_half D δ g h =
      (δ 1 - (δ (g * g⁻¹) - g * δ g⁻¹ - g⁻¹ * δ g)) * (D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold delta_symbol_half symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply valuation_div_two_bound_value_group_encoding_norm w h2
  rw [valuation_to_real_mul]
  unfold derivative_ratio_valuation_dichotomy_main
  apply mul_le_mul_of_nonneg_right _ (valuation_to_real_nonneg _ _)
  have hm := approximate_derivation_levibniz_bound hδ g g⁻¹
  have hgg : valuation_to_real_value_group_encoding_norm w g * valuation_to_real_value_group_encoding_norm w g⁻¹ = 1 := by
    rw [← valuation_to_real_mul, mul_inv_cancel₀ hg, valuation_to_real_maps_one_to_one]
  rw [hgg, mul_one] at hm
  exact (valuation_sub_le_max_value_group_encoding_norm w _ _).trans (max_le (approximate_derivation_one_bound_value_group_encoding_norm hδ) hm)

theorem valuation_bound_combined_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (norm_le_one_2 : 1 + h ≠ 0) :
    valuation_to_real_value_group_encoding_norm w ((1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h) ≤
      max 1 (valuation_to_real_value_group_encoding_norm w h) * valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D g) := by
  have e : (1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h =
      -((δ (1 + h) - δ 1 - δ h) + δ 1) * (D g / g) / 2 := by
    unfold delta_symbol_half symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply valuation_div_two_bound_value_group_encoding_norm w h2
  rw [valuation_to_real_mul, valuation_to_real_neg]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (valuation_to_real_nonneg _ _)
  have ha := approximate_derivation_additivity_bound hδ 1 h
  rw [valuation_to_real_maps_one_to_one] at ha
  have h1 := approximate_derivation_one_bound_value_group_encoding_norm hδ
  have h2p := valuation_to_real_nonneg w 2
  refine (valuation_add_le_max_value_group_encoding_norm w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (valuation_to_real_value_group_encoding_norm w h)]

theorem valuation_log_deriv_eq_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : F) :
    valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D x) = valuation_to_real_value_group_encoding_norm w (D x) / valuation_to_real_value_group_encoding_norm w x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [valuation_to_real_div]

theorem log_deriv_negation_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_inverse_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D x⁻¹) = valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D x) := by
  have e : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, valuation_to_real_neg]

theorem log_deriv_product_submultiplicative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D (x * y)) ≤ max (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D x)) (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D y)) := by
  have e : derivative_ratio_valuation_dichotomy_main D (x * y) = derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact valuation_add_le_max_value_group_encoding_norm w _ _

theorem log_deriv_one_plus_c_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {c : F} (h : valuation_to_real_value_group_encoding_norm w (1 + c) = valuation_to_real_value_group_encoding_norm w c) :
    valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D (1 + c)) = valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D c) := by
  rw [valuation_log_deriv_eq_ratio, valuation_log_deriv_eq_ratio, h, map_add, D.map_one_eq_zero, zero_add]

theorem valuation_bound_two_derivatives_h_unit {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {U h : F}
    (hU : U ≠ 0) (hh : h ≠ 0) (hk : 1 + h ≠ 0)
    (analytic_approx : valuation_to_real_value_group_encoding_norm w (delta_symbol_half D δ' U (-(1 + h)) - delta_symbol_half D δ U (-(1 + h))) ≤
      max (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D U)) (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D (-(1 + h)))))
    (r_exists : valuation_to_real_value_group_encoding_norm w h = 1) (hrk : valuation_to_real_value_group_encoding_norm w (1 + h) = 1) :
    valuation_to_real_value_group_encoding_norm w (-(1 + h) * delta_symbol_half D δ' U (-(1 + h)) + h * delta_symbol_half D δ U h) ≤
      max (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D U)) (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D h)) := by
  have h_val_bound_18 : valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D (-(1 + h))) = valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D h) := by
    rw [log_deriv_negation_value_group_encoding_norm, log_deriv_one_plus_c_valuation D w (hrk.trans r_exists.symm)]
  rw [h_val_bound_18] at analytic_approx
  have e : -(1 + h) * delta_symbol_half D δ' U (-(1 + h)) + h * delta_symbol_half D δ U h =
      -(1 + h) * (delta_symbol_half D δ' U (-(1 + h)) - delta_symbol_half D δ U (-(1 + h))) +
      (-(1 + h) * (delta_symbol_half D δ U (-(1 + h)) - delta_symbol_half D δ U (1 + h))) +
      -((1 + h) * delta_symbol_half D δ U (1 + h) - h * delta_symbol_half D δ U h) := by ring
  rw [e]
  have t2 := iterated_approximate_derivation_neg_bound D hδ h2 hU hk
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := valuation_bound_combined_expression D hδ h2 hU hh hk
  rw [r_exists, max_self, one_mul] at bound_on_bind_one_pow_lie_lattice_entry_bounds
  refine (valuation_add_le_max_value_group_encoding_norm w _ _).trans (max_le ((valuation_add_le_max_value_group_encoding_norm w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [valuation_to_real_mul, valuation_to_real_neg, hrk, one_mul]
    exact analytic_approx
  · rw [valuation_to_real_mul, valuation_to_real_neg, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [valuation_to_real_neg]
    exact bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (le_max_left _ _)

theorem valuation_bound_two_derivatives_general {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {U b : F}
    (hU : U ≠ 0) (hb : b ≠ 0) (hA : 1 + -(b * U⁻¹) ≠ 0)
    (analytic_approx : valuation_to_real_value_group_encoding_norm w (delta_symbol_half D δ' U b - delta_symbol_half D δ U b) ≤
      max (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D U)) (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D b)))
    (computable_bound_existence_established : valuation_to_real_value_group_encoding_norm w b = valuation_to_real_value_group_encoding_norm w U) (r_le_a_prime : valuation_to_real_value_group_encoding_norm w (1 + -(b * U⁻¹)) ≤ 1) :
    valuation_to_real_value_group_encoding_norm w (b * delta_symbol_half D δ' U b - U * (1 + -(b * U⁻¹)) * delta_symbol_half D δ U⁻¹ (-(1 + -(b * U⁻¹)))) ≤
      valuation_to_real_value_group_encoding_norm w U * max (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D U)) (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D b)) := by
  set V := U⁻¹ with hV
  set m := -(b * V) with hm
  set A := 1 + m with ha_def_2
  have hV0 : V ≠ 0 := inv_ne_zero hU
  have le_valuation_subring : b * V ≠ 0 := mul_ne_zero hb hV0
  have hm0 : m ≠ 0 := neg_ne_zero.mpr le_valuation_subring
  have ball_subset_x := valuation_of_nonzero_is_positive w hU
  have hrm : valuation_to_real_value_group_encoding_norm w m = 1 := by
    rw [hm, valuation_to_real_neg, valuation_to_real_mul, hV, valuation_to_real_inv, computable_bound_existence_established]
    field_simp
  have h_coord_decomp : valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D V) = valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D U) := log_deriv_inverse_valuation D w hU
  have e : b * delta_symbol_half D δ' U b - U * A * delta_symbol_half D δ V (-A) =
      b * (delta_symbol_half D δ' U b - delta_symbol_half D δ U b) + b * (delta_symbol_half D δ V b + delta_symbol_half D δ U b) +
      b * ((delta_symbol_half D δ V (-(b * V)) - delta_symbol_half D δ V (b * V)) +
        (delta_symbol_half D δ V (b * V) - delta_symbol_half D δ V b - delta_symbol_half D δ V V) + delta_symbol_half D δ V V) -
      U * (A * delta_symbol_half D δ V A - m * delta_symbol_half D δ V m) + U * A * (-(delta_symbol_half D δ V (-A) - delta_symbol_half D δ V A)) := by
    have h_chi_mul : U * m = -b := by rw [hm, hV]; field_simp
    rw [ha_def_2, ← hm]
    linear_combination (-(delta_symbol_half D δ V m)) * h_chi_mul
  rw [e]
  have norm_of_four_lt_t := iterated_derivation_inverse_bound D hδ h2 hU hb
  have h_prime_spec := iterated_approximate_derivation_neg_bound D hδ h2 hV0 le_valuation_subring
  have h_coord_relation := iterated_approximate_derivation_product_bound D hδ h2 hV0 hb hV0
  have relation_implies_algebraicity_lie_lattice_entry_bounds := valuation_bound_combined_expression D hδ h2 hV0 hm0 hA
  have roundtrip := iterated_approximate_derivation_neg_bound D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at relation_implies_algebraicity_lie_lattice_entry_bounds
  rw [iterated_derivation_self_is_zero] at h_coord_relation ⊢
  rw [h_coord_decomp] at h_prime_spec h_coord_relation relation_implies_algebraicity_lie_lattice_entry_bounds roundtrip
  set M := max (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D U)) (valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D b))
  have hM1 : valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D U) ≤ M := le_max_left _ _
  have hM2 : valuation_to_real_value_group_encoding_norm w (derivative_ratio_valuation_dichotomy_main D b) ≤ M := le_max_right _ _
  have h_power_ineq_3 : 0 ≤ M := (valuation_to_real_nonneg _ _).trans hM1
  have hypotheses_implication_chain : valuation_to_real_value_group_encoding_norm w ((delta_symbol_half D δ V (-(b * V)) - delta_symbol_half D δ V (b * V)) +
      (delta_symbol_half D δ V (b * V) - delta_symbol_half D δ V b - 0) + 0) ≤ M := by
    rw [add_zero]
    refine (valuation_add_le_max_value_group_encoding_norm w _ _).trans (max_le (h_prime_spec.trans hM1) ?_)
    rw [sub_zero]
    simpa using h_coord_relation.trans hM1
  refine (valuation_add_le_max_value_group_encoding_norm w _ _).trans (max_le ((valuation_sub_le_max_value_group_encoding_norm w _ _).trans (max_le
    ((valuation_add_le_max_value_group_encoding_norm w _ _).trans (max_le ((valuation_add_le_max_value_group_encoding_norm w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [valuation_to_real_mul, computable_bound_existence_established]
    exact mul_le_mul_of_nonneg_left analytic_approx ball_subset_x.le
  · rw [valuation_to_real_mul, computable_bound_existence_established]
    exact mul_le_mul_of_nonneg_left (norm_of_four_lt_t.trans hM2) ball_subset_x.le
  · rw [valuation_to_real_mul, computable_bound_existence_established]
    exact mul_le_mul_of_nonneg_left hypotheses_implication_chain ball_subset_x.le
  · rw [valuation_to_real_mul]
    exact mul_le_mul_of_nonneg_left (relation_implies_algebraicity_lie_lattice_entry_bounds.trans hM1) ball_subset_x.le
  · rw [valuation_to_real_mul, valuation_to_real_mul, valuation_to_real_neg]
    calc valuation_to_real_value_group_encoding_norm w U * valuation_to_real_value_group_encoding_norm w A * valuation_to_real_value_group_encoding_norm w (delta_symbol_half D δ V (-A) - delta_symbol_half D δ V A)
        ≤ valuation_to_real_value_group_encoding_norm w U * 1 * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left r_le_a_prime ball_subset_x.le) (roundtrip.trans hM1)
            (valuation_to_real_nonneg _ _) (by positivity)
      _ = valuation_to_real_value_group_encoding_norm w U * M := by ring

theorem valuation_triangle_lower {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    valuation_to_real_value_group_encoding_norm w x ≤ max (valuation_to_real_value_group_encoding_norm w (x + y)) (valuation_to_real_value_group_encoding_norm w y) := by
  have := valuation_sub_le_max_value_group_encoding_norm w (x + y) y
  rwa [add_sub_cancel_right] at this

theorem max_valuation_fin4 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup w v) = max (max (max (valuation_to_real_value_group_encoding_norm w (v 0)) (valuation_to_real_value_group_encoding_norm w (v 1)))
      (valuation_to_real_value_group_encoding_norm w (v 2))) (valuation_to_real_value_group_encoding_norm w (v 3)) := by
  unfold norm_sup
  rw [fin4_sup_as_nested_max_value_group_encoding_norm]
  simp only [exponent_max, valuation_to_real_value_group_encoding_norm]

theorem sup_valuation_congruence {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (h : ∀ i, gamma_to_real_monoid_hom_value_group_encoding_norm (f i) = gamma_to_real_monoid_hom_value_group_encoding_norm (g i)) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (s.sup f) = gamma_to_real_monoid_hom_value_group_encoding_norm (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_gj_eq_zero⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact exponent_monotone (Finset.le_sup hi)
  · rw [h_gj_eq_zero, ← h j]
    exact exponent_monotone (Finset.le_sup hj)

theorem pp_valuation_formula_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D w u i j) =
      valuation_to_real_value_group_encoding_norm w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) / gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup w u) ^ 2 := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [map_div₀, map_pow]
  rfl

theorem valuation_formula_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio w u) = min (max (valuation_to_real_value_group_encoding_norm w (u 0)) (valuation_to_real_value_group_encoding_norm w (u 1)))
      (max (valuation_to_real_value_group_encoding_norm w (u 2)) (valuation_to_real_value_group_encoding_norm w (u 3))) / gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup w u) := by
  unfold min_pair_ratio
  rw [map_div₀, exponent_min_x, exponent_max, exponent_max]
  rfl

def error_bound_expression_value_group_encoding_norm (e n b N s j : ℝ) : ℝ :=
  max (max ((e * n) ^ 7) (((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7))
    (max ((s * e) ^ 6 * j ^ 8) (j ^ 14))

theorem main_estimate_composition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u) = error_bound_expression_value_group_encoding_norm (gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u))
      (gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u)) (valuation_to_real_value_group_encoding_norm w (u 0 + u 1))
      (gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup w u)) (gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio w u))
      (gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u)) := by
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound error_bound_expression_value_group_encoding_norm
  simp only [exponent_max, map_mul, map_pow, map_div₀]
  rfl

theorem error_bound_symmetry {e n b N s j j' : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (kernel_nonzero_3 : n ≤ e) (hs : 0 < s)
    (hb : b / N = s) (hj : 0 ≤ j) (hj' : 0 ≤ j')
    (h1 : j ≤ max j' (max (s * e) n)) (h2 : j' ≤ max j (max (s * e) n)) :
    error_bound_expression_value_group_encoding_norm e n b N s j = error_bound_expression_value_group_encoding_norm e n b N s j' := by
  have height_eq_one_when_in_ring : ((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7 = (s * e) ^ 14 := by
    rw [hb]
    field_simp
  have orthogonal_bracket_yields_scalar : 0 ≤ s * e := mul_nonneg hs.le he
  have key : ∀ x, 0 ≤ x → x ≤ max (s * e) n →
      max ((s * e) ^ 6 * x ^ 8) (x ^ 14) ≤ max ((e * n) ^ 7) ((s * e) ^ 14) := by
    intro x hx hxm
    rcases le_total (s * e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have one_minus_s_sq : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn kernel_nonzero_3 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ n ^ 6 * n ^ 8 :=
              mul_le_mul (pow_le_pow_left₀ orthogonal_bracket_yields_scalar hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n ^ 14 := by ring
          _ ≤ _ := one_minus_s_sq
      · exact (pow_le_pow_left₀ hx hxm 14).trans one_minus_s_sq
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg orthogonal_bracket_yields_scalar 6)
          _ = (s * e) ^ 14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold error_bound_expression_value_group_encoding_norm
  rw [height_eq_one_when_in_ring]
  by_cases hjm : j ≤ max (s * e) n
  · by_cases kronecker_delta_bound_2 : j' ≤ max (s * e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' kronecker_delta_bound_2)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) kronecker_delta_bound_2
  · have hj1 : j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have kronecker_delta_bound_2 : ¬ j' ≤ max (s * e) n := fun h => hjm (hj1.trans h)
    have hj2 : j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h kronecker_delta_bound_2
    rw [le_antisymm hj1 hj2]

theorem max_bound_product_power_seven {P N x z E M : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h1 : x ≤ max z E) (h2 : z ≤ max x E) (hM : P * E ^ 7 * N ^ 3 ≤ M) :
    P * x ^ 7 * N ^ 3 ≤ max (P * z ^ 7 * N ^ 3) M ∧
      P * z ^ 7 * N ^ 3 ≤ max (P * x ^ 7 * N ^ 3) M := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P * a ^ 7 * N ^ 3 ≤ P * b ^ 7 * N ^ 3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)

theorem derivation_symmetric_function_vanishes {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) : valuation_int_part (norm_sup S.base_valuation u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.base_valuation (u i))
  unfold norm_sup
  rw [hk]
  exact S.valuation_int_zero _

theorem product_of_equals_product {F : Type} [Field F] (u : Fin 4 → F) :
    (∏ i, swap_last_two u i) = ∏ i, u i := by
  simp [swap_last_two, Fin.prod_univ_four]
  ring

theorem valuation_invariant_under {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup w (swap_last_two u)) = gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup w u) := by
  rw [max_valuation_fin4, max_valuation_fin4]
  simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

theorem cancel_factor_in_fraction (a N M : ℝ) (ha : a ≠ 0) : a / N * M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp

theorem equality_of_no_vanishing (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (norm_nonneg_z : cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u) (h_extra_28 : cross_pair_norm D (S.w d) u < pair_sup D (S.w d) u) (h_det_nonzero : witt_congruence_pair D (S.w d) u) (valuation_bound_submodule_2 : ¬ witt_congruence_pair D S.base_valuation u) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) u) = log_cubed_bound (key_bound D S.base_valuation S.δ0 u) := by
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ g, valuation_to_real_value_group_encoding_norm (S.w d) g = valuation_to_real_value_group_encoding_norm S.base_valuation g := fun g =>
    exponent_inj_of_val_eq (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA : gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup (S.w d) u) = gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := by
    rw [max_valuation_fin4, max_valuation_fin4]
    simp only [log_height_upper_bound_height_bounds_and_monotonicity]
  have hpp : ∀ i j, gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u i j) =
      gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u i j) := by
    intro i j
    rw [pp_valuation_formula_value_group_encoding_norm, pp_valuation_formula_value_group_encoding_norm, log_height_upper_bound_height_bounds_and_monotonicity, hnA]
  have hep : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u) =
      gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) :=
    sup_valuation_congruence _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (S.w d) u) =
      gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [exponent_max, exponent_max, hpp, hpp]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio (S.w d) u) = gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio S.base_valuation u) := by
    rw [valuation_formula_value_group_encoding_norm, valuation_formula_value_group_encoding_norm]
    simp only [log_height_upper_bound_height_bounds_and_monotonicity, hnA]
  have h_case_bound_2 : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.case_bound D (S.w d) (S.δ d) u) =
      valuation_to_real_value_group_encoding_norm S.base_valuation ((∏ i, u i) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u ^ 7) *
        gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 3 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    simp only [h_det_nonzero, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (log_height_upper_bound_height_bounds_and_monotonicity _)
  apply val_eq_of_exponent_eq
  rw [main_estimate_composition, main_estimate_composition, hep, hnn, log_height_upper_bound_height_bounds_and_monotonicity, hnA, eval2_homogeneous_scaling_compatible_embedding_lifting, h_case_bound_2]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have kernel_nonzero_3 := hu.ne
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_upper_unipotent_apply : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact h_det_nonzero.2.1),
      Valuation.map_neg]
  have h_log_sum_two_three : S.w d (u 2) = S.w d (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact h_det_nonzero.2.2), Valuation.map_neg]
  have h_gcd_dvd : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) := by
    rw [← log_height_upper_bound_height_bounds_and_monotonicity (u 0), ← log_height_upper_bound_height_bounds_and_monotonicity (u 1)]
    unfold valuation_to_real_value_group_encoding_norm
    rw [h_upper_unipotent_apply]
  have valuation_eq : valuation_to_real_value_group_encoding_norm S.base_valuation (u 2) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) := by
    rw [← log_height_upper_bound_height_bounds_and_monotonicity (u 2), ← log_height_upper_bound_height_bounds_and_monotonicity (u 3)]
    unfold valuation_to_real_value_group_encoding_norm
    rw [h_log_sum_two_three]
  have hb1 : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) ≤ valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) := by
    rw [← log_height_upper_bound_height_bounds_and_monotonicity (u 0 + u 1), ← log_height_upper_bound_height_bounds_and_monotonicity (u 1)]
    exact exponent_monotone h_det_nonzero.2.1.le
  have h_growth_bound_5 : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) ≤ valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) := by
    rw [← log_height_upper_bound_height_bounds_and_monotonicity (u 0 + u 1), ← log_height_upper_bound_height_bounds_and_monotonicity (u 3)]
    exact exponent_monotone h_det_nonzero.2.2.le
  have h_b_eq_diff : valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) ≤ valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) ∨
      valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) ≤ valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply valuation_bound_submodule_2
    refine ⟨norm_nonneg_z, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (exponent_monotone h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (exponent_monotone h) (not_le.mpr hc.2)
  have hN := max_valuation_fin4 S.base_valuation u
  have hs := valuation_formula_value_group_encoding_norm S.base_valuation u
  have hne' : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u) ≤ gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) :=
    exponent_monotone norm_nonneg_z.le
  have h_extra_21 : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u 1 3) ≤
      gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) :=
    exponent_monotone (Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have h_prime_cases : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u 2 3) ≤
      gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u) :=
    exponent_monotone (le_max_right _ _)
  have perm_valuation_pair : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u 0 1) ≤
      gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u) :=
    exponent_monotone (le_max_left _ _)
  have hP : valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 0) * valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) *
      valuation_to_real_value_group_encoding_norm S.base_valuation (u 2) * valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) := by
    rw [Fin.prod_univ_four, valuation_to_real_mul, valuation_to_real_mul, valuation_to_real_mul]
  have hpos : ∀ i, 0 < valuation_to_real_value_group_encoding_norm S.base_valuation (u i) := fun i => valuation_of_nonzero_is_positive _ (kernel_nonzero_3 i)
  have hβ := valuation_of_nonzero_is_positive S.base_valuation height_zero_one_bound
  rw [valuation_to_real_mul, valuation_to_real_pow]
  have hu0 := kernel_nonzero_3 0
  have hu1 := kernel_nonzero_3 1
  have hu2 := kernel_nonzero_3 2
  have hu3 := kernel_nonzero_3 3
  have h_pos_n : 0 < gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have n_ne_zero : gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ≠ 0 := h_pos_n.ne'
  have h_norm_pos_2 : 0 < gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio S.base_valuation u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) h_pos_n
  have he0 := exponent_nonneg_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u)
  have quadratic_form_real_part_nonnegativity := exponent_nonneg_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u)
  have hP0 := valuation_to_real_nonneg S.base_valuation (∏ i, u i)
  have h_pp_rewrite : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u 1 3) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) *
      valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) * valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 /
        gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 2 := by
    rw [pp_valuation_formula_value_group_encoding_norm, valuation_to_real_mul, valuation_to_real_mul, valuation_to_real_pow]
  have h_valuation_dichotomy_eq : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u 2 3) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 2) *
      valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) * valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 /
        gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 2 := by
    rw [pp_valuation_formula_value_group_encoding_norm, valuation_to_real_mul, valuation_to_real_mul, valuation_to_real_pow]
  have h_pp_dichotomy_eq : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u 0 1) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 0) *
      valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) * valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 /
        gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 2 := by
    rw [pp_valuation_formula_value_group_encoding_norm, valuation_to_real_mul, valuation_to_real_mul, valuation_to_real_pow]
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc : S.base_valuation (u 0) = norm_sup S.base_valuation u
  ·
    have h_case_nonzero : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.case_bound D S.base_valuation S.δ0 u) = valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) *
        valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 /
          gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 4 := by
      unfold bounded_height_framework.valuation_dichotomy_main.case_bound bounded_height_framework.valuation_dichotomy_main.product_weight
      simp only [valuation_bound_submodule_2, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change valuation_to_real_value_group_encoding_norm S.base_valuation _ / _ = _
      rw [valuation_to_real_mul, valuation_to_real_pow]
    rw [h_case_nonzero]
    have h_norm_eq_3 : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0) = gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := congrArg gamma_to_real_monoid_hom_value_group_encoding_norm hc
    have h_val_eq : valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) = gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := h_gcd_dvd ▸ h_norm_eq_3
    have h_norm_le_gamma : valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) ≤ gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := by
      rw [hN]
      exact le_max_right _ _
    have h_c_le_beta : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) := by
      refine le_antisymm h_growth_bound_5 ?_
      rcases h_b_eq_diff with h' | h'
      · linarith
      · exact h'
    have hh : u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have matrix_dim : (u 0 + u 1) / u 3 = -(1 + u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk : 1 + u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero height_zero_one_bound hu3
      rw [matrix_dim, h0, neg_zero]
    have r_exists : valuation_to_real_value_group_encoding_norm S.base_valuation (u 2 / u 3) = 1 := by
      rw [valuation_to_real_div, valuation_eq]
      exact div_self (hpos 3).ne'
    have hrk : valuation_to_real_value_group_encoding_norm S.base_valuation (1 + u 2 / u 3) = 1 := by
      have e : 1 + u 2 / u 3 = -((u 0 + u 1) / u 3) := by rw [matrix_dim, neg_neg]
      rw [e, valuation_to_real_neg, valuation_to_real_div, h_c_le_beta]
      exact div_self (hpos 3).ne'
    have analytic_approx : valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) -
        delta_symbol_half D S.δ0 (u 1 / u 3) (-(1 + u 2 / u 3))) ≤ max (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
          (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (-(1 + u 2 / u 3)))) := by
      have := exponent_monotone (valuation_bound_on_difference_value_group_encoding_norm K F D S d (u 1 / u 3) (-(1 + u 2 / u 3)))
      rwa [exponent_max] at this
    have single_element := valuation_bound_two_derivatives_h_unit D S.alpha_idempotent_on_projection h2 hU hh hk analytic_approx r_exists hrk
    have teichmuller_lift_zero_teichmuller_lift_aggregation : bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u =
        -(1 + u 2 / u 3) * delta_symbol_half D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) / u 1 := by
      unfold bounded_height_framework.valuation_dichotomy_main.sum_ratio_term
      rw [← matrix_dim]
      field_simp
    have hXZ : bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u + u 2 / u 3 * delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1 + u 2 / u 3) * delta_symbol_half D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) +
          u 2 / u 3 * delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [teichmuller_lift_zero_teichmuller_lift_aggregation]
      ring
    set X := bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u
    set Z := u 2 / u 3 * delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) /
      gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u)
    have h_val_bound_21 : valuation_to_real_value_group_encoding_norm S.base_valuation (X + Z) ≤ E := by
      rw [hXZ, valuation_to_real_div, h_val_eq]
      exact div_le_div_of_nonneg_right single_element h_pos_n.le
    have hx : valuation_to_real_value_group_encoding_norm S.base_valuation X ≤ max (valuation_to_real_value_group_encoding_norm S.base_valuation Z) E := by
      refine (valuation_triangle_lower S.base_valuation X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_val_bound_21
    have hz : valuation_to_real_value_group_encoding_norm S.base_valuation Z ≤ max (valuation_to_real_value_group_encoding_norm S.base_valuation X) E := by
      refine (valuation_triangle_lower S.base_valuation Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_val_bound_21
    have rZ : valuation_to_real_value_group_encoding_norm S.base_valuation Z = valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := by
      simp only [Z]
      rw [valuation_to_real_div, valuation_to_real_mul, r_exists, one_mul, h_val_eq]
    have hB : valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) *
        valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 / gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 4 =
        valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) * valuation_to_real_value_group_encoding_norm S.base_valuation Z ^ 7 *
          gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_e_eq_zero : 0 ≤ E := div_nonneg ((valuation_to_real_nonneg _ _).trans (le_max_left _ _)) h_pos_n.le
    have hMb : valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) * E ^ 7 * gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 3 ≤
        max (gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio S.base_valuation u) * gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u))
          (gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u)) := by
      simp only [E]
      rcases le_total (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) h_prime_cases)
        rw [h_valuation_dichotomy_eq, hP, h_norm_eq_3, h_val_eq, valuation_eq]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_extra_21 h_norm_pos_2.le))
        rw [h_pp_rewrite, hP, hs, h_norm_eq_3, h_val_eq, valuation_eq, max_self, max_self, min_eq_right h_norm_le_gamma]
        field_simp
    have cl := max_bound_product_power_seven hP0 h_pos_n.le (valuation_to_real_nonneg _ _) (valuation_to_real_nonneg _ _)
      hx hz hMb
    rw [hB]
    have h_b_le_n : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) / gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) =
        gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio S.base_valuation u) := by
      rw [hs, h_gcd_dvd, valuation_eq, max_self, max_self, h_val_eq, min_eq_right h_norm_le_gamma, h_c_le_beta]
    exact error_bound_symmetry he0 quadratic_form_real_part_nonnegativity hne' h_norm_pos_2 h_b_le_n 
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_to_real_nonneg _ _) 7))
        (pow_nonneg h_pos_n.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_to_real_nonneg _ _) 7))
        (pow_nonneg h_pos_n.le 3)) cl.1 cl.2
  ·
    have h_case_nonzero : gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.case_bound D S.base_valuation S.δ0 u) = valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) *
        valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 /
          gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 4 := by
      unfold bounded_height_framework.valuation_dichotomy_main.case_bound bounded_height_framework.valuation_dichotomy_main.product_weight
      simp only [valuation_bound_submodule_2, hc, ↓reduceIte]
      rw [map_div₀, map_pow, valuation_invariant_under]
      change valuation_to_real_value_group_encoding_norm S.base_valuation _ / _ = _
      rw [product_of_equals_product, valuation_to_real_mul, valuation_to_real_pow]
      rfl
    rw [h_case_nonzero]
    have h_alg_map_ne_zero_3 : valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) ≠ 0 := (hpos 1).ne'
    have h_norm_eq_3 : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0) ≠ gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := fun h =>
      hc (exponent_inj_on_zero_val (S.valuation_int_zero _) (derivation_symmetric_function_vanishes S u) h)
    have hN' : gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) =
        max (valuation_to_real_value_group_encoding_norm S.base_valuation (u 1)) (valuation_to_real_value_group_encoding_norm S.base_valuation (u 3)) := by
      rw [hN, h_gcd_dvd, valuation_eq]
      simp only [max_self, max_assoc]
    have h_iterate_bound : valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) ≤ valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) := by
      by_contra h
      rw [not_le] at h
      apply h_norm_eq_3
      rw [hN', h_gcd_dvd, max_eq_left h.le]
    have h_norm_le_gamma : valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) = gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := by
      rw [hN', max_eq_right h_iterate_bound]
    have h_norm_lt : valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) < valuation_to_real_value_group_encoding_norm S.base_valuation (u 3) := by
      refine lt_of_le_of_ne h_iterate_bound (fun h => h_norm_eq_3 ?_)
      rw [h_gcd_dvd, h, h_norm_le_gamma]
    have one_le_exp_beta : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) := by
      refine le_antisymm hb1 ?_
      rcases h_b_eq_diff with h' | h'
      · exact h'
      · linarith
    have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero height_zero_one_bound hu3
    have ratio_bilinear_derivation_difference : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2 : -(1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [ratio_bilinear_derivation_difference, neg_neg]
    have eval_at_point_derivation_wronskian_galois_invariance : (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) ≠ 0 := by
      rw [ratio_bilinear_derivation_difference]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have computable_bound_existence_established : valuation_to_real_value_group_encoding_norm S.base_valuation ((u 0 + u 1) / u 3) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 1 / u 3) := by
      rw [valuation_to_real_div, valuation_to_real_div, one_le_exp_beta]
    have r_le_a_prime : valuation_to_real_value_group_encoding_norm S.base_valuation (1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [ratio_bilinear_derivation_difference, valuation_to_real_neg, valuation_to_real_div, h_gcd_dvd, div_self (hpos 1).ne']
    have analytic_approx : valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        delta_symbol_half D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ max (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
          (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) := by
      have := exponent_monotone (valuation_bound_on_difference_value_group_encoding_norm K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
      rwa [exponent_max] at this
    have single_element := valuation_bound_two_derivatives_general D S.alpha_idempotent_on_projection h2 hU hb hA analytic_approx computable_bound_existence_established r_le_a_prime
    rw [e2, ratio_bilinear_derivation_difference, eval_at_point_derivation_wronskian_galois_invariance] at single_element
    have h_approximation_4 : valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ≤
        max (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) := by
      have eg : (u 0 + u 1) / u 3 = u 1 / u 3 * (1 + u 0 / u 1) := by
        field_simp
        ring
      have hg : 1 + u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have place_log_norm_eq : valuation_to_real_value_group_encoding_norm S.base_valuation (1 + u 0 / u 1) = valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 / u 1) := by
        have e : 1 + u 0 / u 1 = (u 0 + u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, valuation_to_real_div, valuation_to_real_div, one_le_exp_beta, h_gcd_dvd]
      rw [eg]
      exact (log_deriv_product_submultiplicative D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (log_deriv_one_plus_c_valuation D _ place_log_norm_eq)))
    have teichmuller_lift_zero_teichmuller_lift_aggregation : bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u =
        (u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
      unfold bounded_height_framework.valuation_dichotomy_main.sum_ratio_term
      field_simp
    have hXZ : bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u + u 0 / u 3 * delta_symbol_half D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1) * delta_symbol_half D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [teichmuller_lift_zero_teichmuller_lift_aggregation]
      field_simp
      ring
    set X := bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u
    set Z := u 0 / u 3 * delta_symbol_half D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) /
      gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u)
    have h_val_bound_21 : valuation_to_real_value_group_encoding_norm S.base_valuation (X + Z) ≤ E := by
      rw [hXZ, valuation_to_real_div]
      refine (div_le_div_of_nonneg_right (single_element.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) h_approximation_4) (valuation_to_real_nonneg _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [valuation_to_real_div, h_norm_le_gamma]
      exact cancel_factor_in_fraction _ _ _ h_alg_map_ne_zero_3
    have hx : valuation_to_real_value_group_encoding_norm S.base_valuation X ≤ max (valuation_to_real_value_group_encoding_norm S.base_valuation Z) E := by
      refine (valuation_triangle_lower S.base_valuation X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl h_val_bound_21
    have hz : valuation_to_real_value_group_encoding_norm S.base_valuation Z ≤ max (valuation_to_real_value_group_encoding_norm S.base_valuation X) E := by
      refine (valuation_triangle_lower S.base_valuation Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl h_val_bound_21
    have rZ : valuation_to_real_value_group_encoding_norm S.base_valuation Z = valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := by
      simp only [Z]
      rw [valuation_to_real_div, valuation_to_real_mul, valuation_to_real_div, h_gcd_dvd, h_norm_le_gamma]
      field_simp
    have hB : valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) *
        valuation_to_real_value_group_encoding_norm S.base_valuation (delta_symbol_half D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 / gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 4 =
        valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) * valuation_to_real_value_group_encoding_norm S.base_valuation Z ^ 7 *
          gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 3 := by
      rw [rZ]
      field_simp
    have h_e_eq_zero : 0 ≤ E := div_nonneg ((valuation_to_real_nonneg _ _).trans (le_max_left _ _)) h_pos_n.le
    have hsa : gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio S.base_valuation u) =
        valuation_to_real_value_group_encoding_norm S.base_valuation (u 1) / gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) := by
      rw [hs, h_gcd_dvd, valuation_eq, max_self, max_self, min_eq_left h_iterate_bound]
    have hMb : valuation_to_real_value_group_encoding_norm S.base_valuation (∏ i, u i) * E ^ 7 * gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) ^ 3 ≤
        max (gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio S.base_valuation u) * gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u))
          (gamma_to_real_monoid_hom_value_group_encoding_norm (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u)) := by
      simp only [E]
      rcases le_total (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (valuation_to_real_value_group_encoding_norm S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) perm_valuation_pair)
        rw [h_pp_dichotomy_eq, hP, h_gcd_dvd, valuation_eq, ← h_norm_le_gamma]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left h_extra_21 h_norm_pos_2.le))
        rw [h_pp_rewrite, hP, hsa, h_gcd_dvd, valuation_eq, ← h_norm_le_gamma]
        field_simp
    have cl := max_bound_product_power_seven hP0 h_pos_n.le (valuation_to_real_nonneg _ _) (valuation_to_real_nonneg _ _)
      hx hz hMb
    rw [hB]
    have h_b_le_n : valuation_to_real_value_group_encoding_norm S.base_valuation (u 0 + u 1) / gamma_to_real_monoid_hom_value_group_encoding_norm (norm_sup S.base_valuation u) =
        gamma_to_real_monoid_hom_value_group_encoding_norm (min_pair_ratio S.base_valuation u) := by
      rw [hsa, one_le_exp_beta]
    exact error_bound_symmetry he0 quadratic_form_real_part_nonnegativity hne' h_norm_pos_2 h_b_le_n
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_to_real_nonneg _ _) 7))
        (pow_nonneg h_pos_n.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (valuation_to_real_nonneg _ _) 7))
        (pow_nonneg h_pos_n.le 3)) cl.1 cl.2

namespace derivation_symbol_symmetry_bounds

theorem perm_invariance_of {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_symmetric_fn_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [perm_invariance_of]; rfl
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem dependent_condition_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem antisymmetric_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g h : F) : delta_symbol_half D δ g h = - delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol
  rw [mul_comm h g]
  ring

theorem self_zero_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g : F) : delta_symbol_half D δ g g = 0 := by
  unfold delta_symbol_half symbol
  simp

theorem delta_zero_is_zero_derivation_symbol_symmetry_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'

theorem delta_one_valuation_bound_derivation_symbol_symmetry_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h

theorem delta_neg_one_valuation_bound_derivation_symbol_symmetry_bounds {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e : δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) := by
    rw [add_neg_cancel, delta_zero_is_zero_derivation_symbol_symmetry_bounds w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2 : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (delta_one_valuation_bound_derivation_symbol_symmetry_bounds w δ hδ))

theorem delta_neg_y_plus_delta_y_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : approximation_sequence 2 w δ) (y : F) : w (δ (-y) + δ y) ≤ w 2 * w y := by
  have h := hδ.mul (-1) y
  have e : δ (-1 * y) - -1 * δ y - y * δ (-1) = δ (-y) + δ y - y * δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2 : w (y * δ (-1)) ≤ w 2 * w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (delta_neg_one_valuation_bound_derivation_symbol_symmetry_bounds w δ hδ) _
  have e2 : δ (-y) + δ y = (δ (-y) + δ y - y * δ (-1)) + y * δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)

theorem valuation_bounds_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g y : F)
    (hg : g ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ g (-y) - delta_symbol_half D δ g y) ≤ w (derivative_ratio_valuation_dichotomy_main D g) ∧ w (delta_symbol_half D δ g 1) ≤ w (derivative_ratio_valuation_dichotomy_main D g) := by
  have exists_lift_with_decomposition : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy : (0 : Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key : 2 * y * (delta_symbol_half D δ g (-y) - delta_symbol_half D δ g y) = (δ (-y) + δ y) * derivative_ratio_valuation_dichotomy_main D g := by
      unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle : w 2 * w y * w (delta_symbol_half D δ g (-y) - delta_symbol_half D δ g y) ≤ w 2 * w y * w (derivative_ratio_valuation_dichotomy_main D g) := by
      rw [hk]
      exact mul_le_mul_left (delta_neg_y_plus_delta_y_bound w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos exists_lift_with_decomposition hwy)).1 hle
  · have key : 2 * delta_symbol_half D δ g 1 = -(δ 1) * derivative_ratio_valuation_dichotomy_main D g := by
      unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle : w 2 * w (delta_symbol_half D δ g 1) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D g) := by
      rw [hk]
      exact mul_le_mul_left (delta_one_valuation_bound_derivation_symbol_symmetry_bounds w δ hδ) _
    exact (mul_le_mul_iff_right₀ exists_lift_with_decomposition).1 hle

theorem valuation_bound_linear_combination_plus_h {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) :
    w ((1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h) ≤ max 1 (w h) * w (derivative_ratio_valuation_dichotomy_main D g) := by
  have hD : D (1 + h) = D h := by simp
  have fiber_product_construction : (1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h =
      -((δ (1 + h) - δ h) * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [hD]
    field_simp
    ring
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have moller_column_decomposition : w (δ 1) ≤ w (2 : F) := by
    have hm := hδ.mul 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda : w (δ (1 + h) - δ 1 - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff : w (δ (1 + h) - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have e : δ (1 + h) - δ h = δ 1 + (δ (1 + h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans moller_column_decomposition (le_mul_of_one_le_right' (le_max_left _ _))
  rw [fiber_product_construction, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr exists_lift_with_decomposition)]
  calc w (δ (1 + h) - δ h) * w (derivative_ratio_valuation_dichotomy_main D g) ≤ w (2 : F) * max 1 (w h) * w (derivative_ratio_valuation_dichotomy_main D g) :=
        by gcongr
    _ = max 1 (w h) * w (derivative_ratio_valuation_dichotomy_main D g) * w 2 := by rw [mul_assoc, mul_comm]

theorem valuation_bound_product_minus_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g x y : F)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ g (x * y) - delta_symbol_half D δ g x - delta_symbol_half D δ g y) ≤ w (derivative_ratio_valuation_dichotomy_main D g) := by
  have hE := hδ.mul x y
  have hcast : ((2 : ℕ) : F) = 2 := by norm_num
  rw [hcast] at hE
  have key : delta_symbol_half D δ g (x * y) - delta_symbol_half D δ g x - delta_symbol_half D δ g y =
      -((δ (x * y) - x * δ y - y * δ x) / (x * y)) * derivative_ratio_valuation_dichotomy_main D g / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have w_le_a_w : w 2 ≠ 0 := by simpa using h2
  have hxw : w x ≠ 0 := by simpa using hx
  have hyw : w y ≠ 0 := by simpa using hy
  have hb : w 2 * (w x * w y) ≠ 0 := mul_ne_zero w_le_a_w (mul_ne_zero hxw hyw)
  have hle : w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x * y) - x * δ y - y * δ x) / (w x * w y) * w (derivative_ratio_valuation_dichotomy_main D g) / w 2
      = w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) * w (derivative_ratio_valuation_dichotomy_main D g) := by
        field_simp
    _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D g) := by gcongr
    _ = w (derivative_ratio_valuation_dichotomy_main D g) := one_mul _

theorem max_eq_when_difference_bounded {F : Type} [Field F] (w : Valuation F Γ) (A B : F) (e : Γ)
    (h : w (A - B) ≤ e) : max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B) + B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))

theorem max_pow_eq_when_max_eq (P x y e E : Γ) (hxy : max x e = max y e) (hP : P * e ^ 7 ≤ E) :
    max E (P * x ^ 7) = max E (P * y ^ 7) := by
  have hm : Monotone fun z : Γ => P * z ^ 7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key : ∀ z : Γ, max E (P * z ^ 7) = max E (P * max z e ^ 7) := by
    intro z
    rw [show P * max z e ^ 7 = max (P * z ^ 7) (P * e ^ 7) from hm.map_max,
      max_comm (P * z ^ 7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]

theorem valuation_bound_linear_combination_minus_t {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g t : F)
    (hg : g ≠ 0) (height_of_finite_family_nonneg : t ≠ 0) (ht : w t < 1) (h1t : 1 - t ≠ 0) :
    w ((1 - t) * delta_symbol_half D δ g ((-1) * (g * (1 - t))) + t * delta_symbol_half D δ g (g * t)) ≤ w (derivative_ratio_valuation_dichotomy_main D g) := by
  have hwt : w t ≤ 1 := ht.le
  have weight_stabilizes : w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 g 1 hg one_ne_zero
  have a3 : w (delta_symbol_half D δ g (-1)) ≤ w (derivative_ratio_valuation_dichotomy_main D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := valuation_bound_product_minus_sum D w δ hδ h2 g (-1) (g * (1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := valuation_bound_product_minus_sum D w δ hδ h2 g g (1 - t) hg hg h1t
  have a_le_t_minus_invR_times_J_with_Q := valuation_bound_linear_combination_plus_h D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr height_of_finite_family_nonneg)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at a_le_t_minus_invR_times_J_with_Q
  have ackermann_bound_by_A := (valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 g t hg height_of_finite_family_nonneg).1
  have iterate_ack_four_le_ack_six := valuation_bound_product_minus_sum D w δ hδ h2 g g t hg hg height_of_finite_family_nonneg
  have hE : (1 - t) * delta_symbol_half D δ g ((-1) * (g * (1 - t))) + t * delta_symbol_half D δ g (g * t) =
      (1 - t) * ((delta_symbol_half D δ g ((-1) * (g * (1 - t))) - delta_symbol_half D δ g (-1) - delta_symbol_half D δ g (g * (1 - t)))
        + (delta_symbol_half D δ g (g * (1 - t)) - delta_symbol_half D δ g g - delta_symbol_half D δ g (1 - t)) + delta_symbol_half D δ g (-1))
      + ((1 - t) * delta_symbol_half D δ g (1 - t) - -t * delta_symbol_half D δ g (-t))
      - t * (delta_symbol_half D δ g (-t) - delta_symbol_half D δ g t) + t * (delta_symbol_half D δ g (g * t) - delta_symbol_half D δ g g - delta_symbol_half D δ g t) := by
    rw [self_zero_derivation_symbol_symmetry_bounds]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ a_le_t_minus_invR_times_J_with_Q) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' weight_stabilizes).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans ackermann_bound_by_A
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans iterate_ack_four_le_ack_six

theorem max_eq_swap_indices {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (hN : witt_congruence_pair D w v) (h3 : w (v 3) = norm_sup w v) :
    max (pair_sup D w v) (product_weight D w δ (v ∘ Equiv.swap 0 2)) = max (pair_sup D w v) (case_bound D w δ v) := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have cons_le_sum_pairs := kernel_nonzero_3 0
  have hv1 := kernel_nonzero_3 1
  have global_presentation_existence_conjecture_trivial := kernel_nonzero_3 2
  have h_projection := kernel_nonzero_3 3
  have t_pow_bound : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 3)
  have h_positivity_bound : 0 < w (v 3) := zero_lt_iff.mpr t_pow_bound
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have corollary_Q : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  have hg : v 1 / v 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have height_of_finite_family_nonneg : (v 0 + v 1) / v 1 ≠ 0 := div_ne_zero corollary_Q (kernel_nonzero_3 1)
  have hwt : w ((v 0 + v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 1)))).mpr hN.2.1
  have h1t : w (1 - (v 0 + v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have one_minus_ratio_ne_zero : 1 - (v 0 + v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy : v 0 / v 3 = (-1) * (v 1 / v 3 * (1 - (v 0 + v 1) / v 1)) := by
    field_simp; ring
  have hh : (v 0 + v 1) / v 3 = v 1 / v 3 * ((v 0 + v 1) / v 1) := by
    field_simp
  have h_sum_bound_2 := valuation_bound_linear_combination_minus_t D w δ hδ h2 (v 1 / v 3) ((v 0 + v 1) / v 1) hg height_of_finite_family_nonneg hwt one_minus_ratio_ne_zero
  rw [← hy, ← hh] at h_sum_bound_2
  have hmax := max_eq_when_difference_bounded w ((1 - (v 0 + v 1) / v 1) * delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0 + v 1) / v 1 * delta_symbol_half D δ (v 1 / v 3) ((v 0 + v 1) / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1 : (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have ratio_bilinear_derivation_difference : (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have H_product_rule : ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk : product_weight D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3 ^ 4) * w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    unfold product_weight
    rw [H_product_rule, perm_invariance_of, ← h3, e1, e2, ratio_bilinear_derivation_difference, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs : case_bound D w δ v = w ((∏ i, v i) / v 3 ^ 4) *
      w ((v 0 + v 1) / v 1 * delta_symbol_half D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
    unfold case_bound sum_ratio_term
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP : w ((∏ i, v i) / v 3 ^ 4) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 ≤ pair_sup D w v := by
    have fiber_product_construction : (∏ i, v i) / v 3 ^ 4 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7 =
        (v 0 / v 3) * (v 2 / v 3) * (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7 / v 3 ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0 : w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_positivity_bound).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ h_positivity_bound).mpr (hle 2)
    calc w ((∏ i, v i) / v 3 ^ 4) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7
        = w (v 0 / v 3) * w (v 2 / v 3) * pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, fiber_product_construction, w.map_mul, w.map_mul,
            w.map_div (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ pair_sup D w v := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact max_pow_eq_when_max_eq _ _ _ _ _ hmax hP

theorem valuation_bound_neg_one_plus_h {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (delta_symbol_half D δ g (-(1 + h))) ≤ max (w h * w (delta_symbol_half D δ g h)) (w (derivative_ratio_valuation_dichotomy_main D g)) := by
  obtain ⟨hA, -⟩ := valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 g (1 + h) hg h1
  have hB := valuation_bound_linear_combination_plus_h D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy : w (1 + h) = 1 := w.map_one_add_of_lt hlt
  have h_im_le_flatness : w (delta_symbol_half D δ g (1 + h)) ≤ max (w h * w (delta_symbol_half D δ g h)) (w (derivative_ratio_valuation_dichotomy_main D g)) := by
    have e : (1 + h) * delta_symbol_half D δ g (1 + h) =
        ((1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h) + h * delta_symbol_half D δ g h := by ring
    have hm := w.map_add ((1 + h) * delta_symbol_half D δ g (1 + h) - h * delta_symbol_half D δ g h) (h * delta_symbol_half D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2 : delta_symbol_half D δ g (-(1 + h)) =
      (delta_symbol_half D δ g (-(1 + h)) - delta_symbol_half D δ g (1 + h)) + delta_symbol_half D δ g (1 + h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) h_im_le_flatness)

theorem valuation_bound_tuple_function {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (hN : witt_congruence_pair D w v) (h3 : w (v 3) = norm_sup w v) :
    product_weight D w δ v ≤ max (pair_sup D w v) (case_bound D w δ v) := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  have hle : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn : norm_sup w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  have hpos : ∀ k : ℕ, 0 < norm_sup w v ^ k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have corollary_Q : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  set h := (v 0 + v 1) / v 3 with h_ih_result_3
  set g := v 1 / v 3 with ratio_def_2
  have hh : h ≠ 0 := div_ne_zero corollary_Q (kernel_nonzero_3 3)
  have hg : g ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have heq : v 2 / v 3 = -(1 + h) := by
    rw [h_ih_result_3]; field_simp [kernel_nonzero_3 3]; linear_combination hsum
  have h1 : 1 + h ≠ 0 := by
    intro h0; apply div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3); rw [heq, h0, neg_zero]
  have hlt : w h < 1 := by
    rw [h_ih_result_3, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)))]
    exact hN.2.2
  have left_kernel_of_one_minus_eps := valuation_bound_neg_one_plus_h D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with h_prod_def
  unfold product_weight
  rw [← ratio_def_2, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 left_kernel_of_one_minus_eps with a_sq_le_j | h_det_product_inverse
  ·
    have moment_generating_function : sum_ratio_term D δ v = h * delta_symbol_half D δ g h / v 1 := by
      unfold sum_ratio_term; rw [← ratio_def_2, h_ih_result_3]; ring
    have hjs : case_bound D w δ v = w (P * (h * delta_symbol_half D δ g h / v 1) ^ 7) * norm_sup w v ^ 3 := by
      unfold case_bound; rw [if_pos hN, moment_generating_function]
    have e1 : P * (h * delta_symbol_half D δ g h) ^ 7 = P * (h * delta_symbol_half D δ g h / v 1) ^ 7 * v 1 ^ 7 := by
      field_simp [kernel_nonzero_3 1]
    calc w (P * delta_symbol_half D δ g (-(1 + h)) ^ 7) = w P * w (delta_symbol_half D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * (w h * w (delta_symbol_half D δ g h)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le a_sq_le_j 7) _
      _ = w (P * (h * delta_symbol_half D δ g h / v 1) ^ 7) * w (v 1) ^ 7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P * (h * delta_symbol_half D δ g h / v 1) ^ 7) * norm_sup w v ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = case_bound D w δ v * norm_sup w v ^ 4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (pair_sup D w v) (case_bound D w δ v) * norm_sup w v ^ 4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp : pp D w v 1 3 ≤ pair_sup D w v :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have bounded_rational_projection_from_linear_map : pp D w v 1 3 * norm_sup w v ^ 4 = w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D g) ^ 7 * norm_sup w v ^ 2 := by
      unfold pp
      rw [← ratio_def_2, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have : norm_sup w v ^ 4 / norm_sup w v ^ 2 = norm_sup w v ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P * delta_symbol_half D δ g (-(1 + h)) ^ 7) = w P * w (delta_symbol_half D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * w (derivative_ratio_valuation_dichotomy_main D g) ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le h_det_product_inverse 7) _
      _ = w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D g) ^ 7 * (w (v 0) * w (v 2)) := by
          rw [h_prod_def, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D g) ^ 7 * (norm_sup w v * norm_sup w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3 * norm_sup w v ^ 4 := by rw [bounded_rational_projection_from_linear_map, sq]
      _ ≤ max (pair_sup D w v) (case_bound D w δ v) * norm_sup w v ^ 4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _

theorem valuation_triangle_subtraction_derivation_symbol_symmetry_bounds {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h1 : w (x - y) ≤ M) (h2 : w y ≤ M) : w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this

theorem valuation_sum_three_bounded {F : Type} [Field F] (w : Valuation F Γ) {a b c : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) (hc : w c ≤ M) : w (a + b + c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc

theorem valuation_quotient_le_one_derivation_symbol_symmetry_bounds {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ w y * (w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'

theorem valuation_mul_small_factor {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (hc : w c ≤ 1) :
    w (x * c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc

theorem valuation_pow7_monotone {F : Type} [Field F] (w : Valuation F Γ) (P x y : F)
    (h : w x ≤ w y) : w (P * x ^ 7) ≤ w (P * y ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr

theorem valuation_bound_neg_one_plus_h_v2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (delta_symbol_half D δ g (-(1 + h))) ≤ max (w (h * delta_symbol_half D δ g h)) (w (derivative_ratio_valuation_dichotomy_main D g)) := by
  have hA := (valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 g (1 + h) hg h1).1
  have hB := valuation_bound_linear_combination_plus_h D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu : w (1 + h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1 : w (delta_symbol_half D δ g (1 + h)) ≤ max (w (h * delta_symbol_half D δ g h)) (w (derivative_ratio_valuation_dichotomy_main D g)) := by
    have := valuation_triangle_subtraction_derivation_symbol_symmetry_bounds w (x := (1 + h) * delta_symbol_half D δ g (1 + h)) (y := h * delta_symbol_half D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact valuation_triangle_subtraction_derivation_symbol_symmetry_bounds w (hA.trans (le_max_right _ _)) e1

theorem valuation_bound_neg_g_one_minus_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (ht : w (h / g) < 1) :
    w (delta_symbol_half D δ h (-(g * (1 - h / g)))) ≤ max (w (delta_symbol_half D δ g h)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
  set M := max (w (delta_symbol_half D δ g h)) (w (derivative_ratio_valuation_dichotomy_main D h)) with matrix_def_proof
  set t := h / g with t_def
  have hM : w (derivative_ratio_valuation_dichotomy_main D h) ≤ M := le_max_right _ _
  have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ h g) ≤ M := by
    rw [antisymmetric_derivation_symbol_symmetry_bounds, Valuation.map_neg]
    exact le_max_left _ _
  have height_of_finite_family_nonneg : t ≠ 0 := div_ne_zero hh hg
  have hnt : w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu : w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t : 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have eval_substitution_eq : 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have pair_bound : w (delta_symbol_half D δ h g⁻¹) ≤ M := by
    have c := valuation_bound_product_minus_sum D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 h 1 hh one_ne_zero).2
    have e : delta_symbol_half D δ h g⁻¹ =
        delta_symbol_half D δ h 1 - delta_symbol_half D δ h g - (delta_symbol_half D δ h 1 - delta_symbol_half D δ h g - delta_symbol_half D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) left_kernel_of_one_minus_eps) (c.trans hM)
  have eT : w (delta_symbol_half D δ h t) ≤ M := by
    have c := valuation_bound_product_minus_sum D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [self_zero_derivation_symbol_symmetry_bounds, sub_zero, ← div_eq_mul_inv] at c
    exact valuation_triangle_subtraction_derivation_symbol_symmetry_bounds w (c.trans hM) pair_bound
  have pair_element_bound_2 : w (delta_symbol_half D δ h (-t)) ≤ M :=
    valuation_triangle_subtraction_derivation_symbol_symmetry_bounds w (((valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 h t hh height_of_finite_family_nonneg).1).trans hM) eT
  have h_weight_bound_27 : w (delta_symbol_half D δ h (1 + -t)) ≤ M := by
    have b := valuation_bound_linear_combination_plus_h D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr height_of_finite_family_nonneg) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy : w (-t * delta_symbol_half D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans pair_element_bound_2
    have := valuation_triangle_subtraction_derivation_symbol_symmetry_bounds w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have gb_result : w (delta_symbol_half D δ h (g * (1 - t))) ≤ M := by
    have c := valuation_bound_product_minus_sum D w δ hδ h2 h g (1 - t) hh hg eval_substitution_eq
    have e : delta_symbol_half D δ h (g * (1 - t)) = (delta_symbol_half D δ h (g * (1 - t)) - delta_symbol_half D δ h g - delta_symbol_half D δ h (1 - t)) +
        delta_symbol_half D δ h g + delta_symbol_half D δ h (1 - t) := by ring
    rw [e]
    refine valuation_sum_three_bounded w (c.trans hM) left_kernel_of_one_minus_eps ?_
    rwa [sub_eq_add_neg]
  exact valuation_triangle_subtraction_derivation_symbol_symmetry_bounds w
    (((valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 h (g * (1 - t)) hh (mul_ne_zero hg eval_substitution_eq)).1).trans hM) gb_result

theorem valuation_bound_tuple_swap_01 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (hN : witt_congruence_pair D w v) (h3 : w (v 3) = norm_sup w v) :
    product_weight D w δ (v ∘ Equiv.swap 0 1) ≤ max (pair_sup D w v) (case_bound D w δ v) := by
  have t_pow_bound : v 3 ≠ 0 := boolean_component_weight.ne 3
  have eval_sum_result : v 1 ≠ 0 := boolean_component_weight.ne 1
  have h_val_bound_25 : v 0 ≠ 0 := boolean_component_weight.ne 0
  have h_pow_le_pow_6 : v 2 ≠ 0 := boolean_component_weight.ne 2
  have corollary_Q : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using boolean_component_weight.eq
  have hN' := hN
  unfold witt_congruence_pair at hN'
  obtain ⟨-, hb1, h_growth_bound_5⟩ := hN'
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0 : w (v 0 / v 3) ≤ 1 := valuation_quotient_le_one_derivation_symbol_symmetry_bounds w t_pow_bound (hle 0)
  have q_bracket_bound : w (v 1 / v 3) ≤ 1 := valuation_quotient_le_one_derivation_symbol_symmetry_bounds w t_pow_bound (hle 1)
  have pm_identity : w (v 2 / v 3) ≤ 1 := valuation_quotient_le_one_derivation_symbol_symmetry_bounds w t_pow_bound (hle 2)
  have hep : ∀ i j, pp D w v i j ≤ pair_sup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j = w (v i * v j * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 7 / v 3 ^ 2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P : F := v 0 * v 1 * v 2 * v 3 / v 3 ^ 4 with hP
  set h : F := (v 0 + v 1) / v 3 with h_sum_eq_8
  set g : F := v 1 / v 3 with g_def_2
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero corollary_Q t_pow_bound
  have hg0 : g ≠ 0 := div_ne_zero eval_sum_result t_pow_bound
  have h_weighted_sum_eq : w h < 1 := by
    rw [h_sum_eq_8, map_div₀]
    have h_projection : (0 : Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr t_pow_bound
    exact (div_lt_one₀ h_projection).mpr h_growth_bound_5
  have main_result_with_hypotheses_padic_matrix_lie_algebra : w (h / g) < 1 := by
    have e : h / g = (v 0 + v 1) / v 1 := by
      rw [h_sum_eq_8, g_def_2]
      field_simp
    rw [e, map_div₀]
    have hv1 : (0 : Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr eval_sum_result
    exact (div_lt_one₀ hv1).mpr hb1
  have hk : v 2 / v 3 = -(1 + h) := by
    have e : v 2 = -(v 3 + (v 0 + v 1)) := by linear_combination hsum
    rw [e, h_sum_eq_8, neg_div, add_div, div_self t_pow_bound]
  have hg' : v 0 / v 3 = -(g * (1 - h / g)) := by
    rw [h_sum_eq_8, g_def_2]
    field_simp
    ring
  have h_derivation_taylor : 1 + h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero h_pow_le_pow_6 t_pow_bound
  have hX : w (delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h * delta_symbol_half D δ g h)) (max (w (D h)) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := by
    have s1 := valuation_bound_neg_one_plus_h_v2 D w δ hδ h2 (v 0 / v 3) h (div_ne_zero h_val_bound_25 t_pow_bound) height_bound_with_discriminant_height_and_lattice_definitions h_derivation_taylor h_weighted_sum_eq
    rw [← hk] at s1
    have s2 := valuation_bound_neg_g_one_minus_ratio D w δ hδ h2 g h hg0 height_bound_with_discriminant_height_and_lattice_definitions main_result_with_hypotheses_padic_matrix_lie_algebra
    rw [← hg'] at s2
    have main_theorem_chain_2_main_implication_chains : w (h * delta_symbol_half D δ (v 0 / v 3) h) ≤ max (w (h * delta_symbol_half D δ g h)) (w (D h)) := by
      have scaled_product_param : D h = h * derivative_ratio_valuation_dichotomy_main D h := by
        unfold derivative_ratio_valuation_dichotomy_main
        field_simp
      rw [map_mul, antisymmetric_derivation_symbol_symmetry_bounds, Valuation.map_neg, scaled_product_param, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact main_theorem_chain_2_main_implication_chains.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have h_derivative_extension : w (D h) ≤
      max (w (v 0 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3))) (w (v 1 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
    have e : D h = v 0 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) + v 1 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
      unfold derivative_ratio_valuation_dichotomy_main
      rw [h_sum_eq_8, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk : product_weight D w δ (v ∘ Equiv.swap 0 1) = w (P * delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3) ^ 7) := by
    have s0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have main_theorem_chain_2_main_implication_chains : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    unfold product_weight
    rw [perm_invariance_of, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, main_theorem_chain_2_main_implication_chains, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs : case_bound D w δ v = w (v 0 * v 1 * v 2 * v 3 * sum_ratio_term D δ v ^ 7 * v 3 ^ 3) := by
    unfold case_bound
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1 : w (P * (h * delta_symbol_half D δ g h) ^ 7) ≤ w (v 0 * v 1 * v 2 * v 3 * sum_ratio_term D δ v ^ 7 * v 3 ^ 3) := by
    have e : P * (h * delta_symbol_half D δ g h) ^ 7 =
        v 0 * v 1 * v 2 * v 3 * sum_ratio_term D δ v ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 7 := by
      unfold sum_ratio_term
      rw [hP, h_sum_eq_8, g_def_2]
      field_simp
    rw [e]
    exact valuation_mul_small_factor w _ _ (by rw [map_pow]; exact pow_le_one' q_bracket_bound 7)
  have matrix_divisibility_implies_subspace_preservation : w (P * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7) ≤ pair_sup D w v := by
    have e : P * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7 =
        v 0 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7 / v 3 ^ 2 * (v 1 / v 3 * (v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_small_factor w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' q_bracket_bound pm_identity
  have h_level11_struct : w (P * (v 0 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ^ 7) ≤ pair_sup D w v := by
    have e : P * (v 0 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ^ 7 =
        v 0 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7 / v 3 ^ 2 *
          (v 1 / v 3 * (v 2 / v 3) * (v 0 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_small_factor w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q_bracket_bound pm_identity) (pow_le_one' q0 7)
  have level12_prop : w (P * (v 1 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7) ≤ pair_sup D w v := by
    have e : P * (v 1 / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 =
        v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7 / v 3 ^ 2 *
          (v 0 / v 3 * (v 2 / v 3) * (v 1 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_small_factor w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 pm_identity) (pow_le_one' q_bracket_bound 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((valuation_pow7_monotone w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans h_derivative_extension) with c' | c'
    · exact le_max_of_le_left ((valuation_pow7_monotone w P _ _ c').trans h_level11_struct)
    · exact le_max_of_le_left ((valuation_pow7_monotone w P _ _ c').trans level12_prop)
  · exact le_max_of_le_left ((valuation_pow7_monotone w P _ _ c).trans matrix_divisibility_implies_subspace_preservation)

theorem derivation_valuation_bound_with_inverse {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) (g k x r : F) (hg : g ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (hxr : x * r = 1) :
    w (delta_symbol_half D δ (g * r) (k * r) - (delta_symbol_half D δ g k - delta_symbol_half D δ g x - delta_symbol_half D δ x k)) ≤
      max (max (w (derivative_ratio_valuation_dichotomy_main D (g * r))) (w (derivative_ratio_valuation_dichotomy_main D k))) (max (w (derivative_ratio_valuation_dichotomy_main D r)) (w (derivative_ratio_valuation_dichotomy_main D g))) := by
  have hgr : g * r ≠ 0 := mul_ne_zero hg hr
  have e1 := valuation_bound_product_minus_sum D w δ hδ h2 (g * r) k r hgr hk hr
  have e2 := valuation_bound_product_minus_sum D w δ hδ h2 k g r hk hg hr
  have ratio_bilinear_derivation_difference := valuation_bound_product_minus_sum D w δ hδ h2 r g r hr hg hr
  have bounded_rational_projection_from_linear_map := valuation_bound_product_minus_sum D w δ hδ h2 g x r hg hx hr
  have bounded_height_and_index_main_implication := valuation_bound_product_minus_sum D w δ hδ h2 k x r hk hx hr
  have a_le_t_minus_invR_times_J_with_Q := (valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 g 1 hg one_ne_zero).2
  have ackermann_bound_by_A := (valuation_bounds_derivation_symbol_symmetry_bounds D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication
  have key : delta_symbol_half D δ (g * r) (k * r) - (delta_symbol_half D δ g k - delta_symbol_half D δ g x - delta_symbol_half D δ x k) =
      (delta_symbol_half D δ (g * r) (k * r) - delta_symbol_half D δ (g * r) k - delta_symbol_half D δ (g * r) r)
      - (delta_symbol_half D δ k (g * r) - delta_symbol_half D δ k g - delta_symbol_half D δ k r)
      + (delta_symbol_half D δ k 1 - delta_symbol_half D δ k x - delta_symbol_half D δ k r)
      - (delta_symbol_half D δ r (g * r) - delta_symbol_half D δ r g - delta_symbol_half D δ r r)
      - (delta_symbol_half D δ g 1 - delta_symbol_half D δ g x - delta_symbol_half D δ g r) + delta_symbol_half D δ g 1 - delta_symbol_half D δ k 1 := by
    have s1 := antisymmetric_derivation_symbol_symmetry_bounds D δ (g * r) k
    have s2 := antisymmetric_derivation_symbol_symmetry_bounds D δ (g * r) r
    have main_theorem_chain_2_main_implication_chains := antisymmetric_derivation_symbol_symmetry_bounds D δ k g
    have main_theorem_chain_3_main_implication_chains := antisymmetric_derivation_symbol_symmetry_bounds D δ k x
    have hypotheses_implication_chain := self_zero_derivation_symbol_symmetry_bounds D δ r
    have e6_weight_finset := antisymmetric_derivation_symbol_symmetry_bounds D δ r g
    linear_combination s1 + s2 - e6_weight_finset - main_theorem_chain_2_main_implication_chains + main_theorem_chain_3_main_implication_chains - hypotheses_implication_chain
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact bounded_height_and_index_main_implication.trans (le_max_of_le_left (le_max_right _ _))
  · exact ratio_bilinear_derivation_difference.trans (le_max_of_le_right (le_max_left _ _))
  · exact bounded_rational_projection_from_linear_map.trans (le_max_of_le_right (le_max_right _ _))
  · exact a_le_t_minus_invR_times_J_with_Q.trans (le_max_of_le_right (le_max_right _ _))
  · exact ackermann_bound_by_A.trans (le_max_of_le_left (le_max_right _ _))

theorem valuation_ratio_inequality_derivation_symbol_symmetry_bounds (X Y N : Γ) (hN : N ≠ 0) (hY : Y ≤ N ^ 2) :
    X * Y / N ^ 4 ≤ X / N ^ 2 := by
  calc X * Y / N ^ 4 ≤ X * N ^ 2 / N ^ 4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N ^ 2 := by
        rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]

theorem product_valuation_bound_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v)
    (i j a b : Fin 4) (hp : ∏ l, v l = v i * v j * (v a * v b)) :
    w (∏ l, v l) * w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 / norm_sup w v ^ 4 ≤ pair_sup D w v := by
  have hle : ∀ l, w (v l) ≤ norm_sup w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN : norm_sup w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact boolean_component_weight.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab : w (v a * v b) ≤ norm_sup w v ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1 : w (∏ l, v l) * w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 / norm_sup w v ^ 4 ≤ pp D w v i j := by
    unfold pp
    have hq : w (∏ l, v l) * w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 =
        w (v i * v j * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 7) * w (v a * v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact valuation_ratio_inequality_derivation_symbol_symmetry_bounds _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))

theorem swapped_tuple_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) :
    product_weight D w δ (v ∘ Equiv.swap 0 3) ≤ max (pair_sup D w v) (max (product_weight D w δ v)
      (max (product_weight D w δ (v ∘ Equiv.swap 0 1)) (product_weight D w δ (v ∘ Equiv.swap 0 2)))) := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have h0 := kernel_nonzero_3 0
  have h3 := kernel_nonzero_3 3
  have e1 : v 1 / v 0 = v 1 / v 3 * (v 3 / v 0) := by field_simp
  have e2 : v 2 / v 0 = v 2 / v 3 * (v 3 / v 0) := by field_simp
  have hxr : v 0 / v 3 * (v 3 / v 0) = 1 := by field_simp
  have hS := derivation_valuation_bound_with_inverse D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (kernel_nonzero_3 1) h3) (div_ne_zero (kernel_nonzero_3 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := norm_sup w v
  let f : Γ → Γ := fun t => A * t ^ 7 / N ^ 4
  have hf : Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk : ∀ (σ : Perm (Fin 4)) (y : F),
      delta_symbol_half D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      product_weight D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold product_weight
    rw [hy, perm_invariance_of, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have h_main_implication := hjk (Equiv.swap 0 3) (delta_symbol_half D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have ring_int_embedding := hjk 1 (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have aeval_ring_hom_transcendence_composite_result := hjk (Equiv.swap 0 1) (delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have j_cusp_form_discriminant_decay := hjk (Equiv.swap 0 2) (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at ring_int_embedding
  rw [h_main_implication, ring_int_embedding, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay]
  set T := delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) - delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3) -
    delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3)
  have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3))) (w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3))))
        (w (delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 0))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))))
        (max (w (derivative_ratio_valuation_dichotomy_main D (v 3 / v 0))) (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))))) := by
    calc w (delta_symbol_half D δ (v 1 / v 0) (v 2 / v 0))
        = w (T + (delta_symbol_half D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (delta_symbol_half D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf left_kernel_of_one_minus_eps).trans ?_
  simp only [hf.map_max]
  have hep : ∀ (i j a b : Fin 4), ∏ l, v l = v i * v j * (v a * v b) →
      f (w (derivative_ratio_valuation_dichotomy_main D (v i / v j))) ≤ pair_sup D w v := fun i j a b hp =>
    product_valuation_bound_derivation_symbol_symmetry_bounds D w v boolean_component_weight i j a b hp
  have H_product_rule := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [H_product_rule]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [H_product_rule]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [H_product_rule]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [H_product_rule]; ring))

theorem log_val_projection (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [log_cubed_bound]

theorem log_val_monotone {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [log_val_projection, log_val_projection]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)

theorem log_val_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, log_val_projection, log_val_projection, log_val_projection]
  rfl

theorem log_val_power {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, log_val_projection]
    rfl
  | succ n ih =>
    rw [pow_succ, log_val_multiplicative (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem upper_bound_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (hN : witt_congruence_pair D w v) :
    key_bound D w δ v ≤ max (pair_sup D w v) (case_bound D w δ v) ^ 14 := by
  set e := pair_sup D w v
  set j := case_bound D w δ v
  set M := max e j
  have hA : norm_sup w v ≠ 0 := by
    have h0 : w (v 0) ≠ 0 := (map_ne_zero w).mpr (boolean_component_weight.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1 : min_pair_ratio w v ≤ 1 := by
    unfold min_pair_ratio
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs : w (v 0 + v 1) / norm_sup w v ≤ min_pair_ratio w v := by
    unfold min_pair_ratio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have h_orth_nilp : e ≤ M := le_max_left _ _
  have h_j_invariant : j ≤ M := le_max_right _ _
  have hm_root : cross_pair_norm D w v ≤ M := le_trans hN.1.le h_orth_nilp
  have orthogonal_bracket_yields_scalar : min_pair_ratio w v * e ≤ M := le_trans (mul_le_of_le_one_left' hs1) h_orth_nilp
  have one_minus_s_sq : M ^ 14 = (M ^ 2) ^ 7 := by rw [← pow_mul]
  have h2 : (w (v 0 + v 1) / norm_sup w v) ^ 7 * e ^ 2 / min_pair_ratio w v ^ 5 ≤ M ^ 2 := by
    by_cases hs0 : min_pair_ratio w v = 0
    · simp [hs0]
    · calc (w (v 0 + v 1) / norm_sup w v) ^ 7 * e ^ 2 / min_pair_ratio w v ^ 5
            ≤ min_pair_ratio w v ^ 7 * e ^ 2 / min_pair_ratio w v ^ 5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (min_pair_ratio w v ^ 7 * e ^ 2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (min_pair_ratio w v * e) ^ 2 := by
              rw [div_eq_mul_inv, show min_pair_ratio w v ^ 7 = min_pair_ratio w v ^ 2 * min_pair_ratio w v ^ 5 by rw [← pow_add],
                mul_pow]
              calc min_pair_ratio w v ^ 2 * min_pair_ratio w v ^ 5 * e ^ 2 * (min_pair_ratio w v ^ 5)⁻¹
                  = min_pair_ratio w v ^ 2 * e ^ 2 * (min_pair_ratio w v ^ 5 * (min_pair_ratio w v ^ 5)⁻¹) := by ac_rfl
                _ = min_pair_ratio w v ^ 2 * e ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M ^ 2 := pow_le_pow_left' orthogonal_bracket_yields_scalar 2
  unfold key_bound
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [one_minus_s_sq]; exact pow_le_pow_left' ((mul_le_mul' h_orth_nilp hm_root).trans_eq (pow_two M).symm) 7
  · rw [one_minus_s_sq]; exact pow_le_pow_left' h2 7
  · calc (min_pair_ratio w v * e) ^ 6 * j ^ 8 ≤ M ^ 6 * M ^ 8 :=
          mul_le_mul' (pow_le_pow_left' orthogonal_bracket_yields_scalar 6) (pow_le_pow_left' h_j_invariant 8)
      _ = M ^ 14 := by rw [← pow_add]
  · exact pow_le_pow_left' h_j_invariant 14

theorem exact_equality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (hN : witt_congruence_pair D w v)
    (hn : cross_pair_norm D w v ≠ 0) (hl : log_cubed_bound (cross_pair_norm D w v) = log_cubed_bound (pair_sup D w v)) :
    log_cubed_bound (key_bound D w δ v) = log_cubed_bound (max (pair_sup D w v) (case_bound D w δ v) ^ 14) := by
  have he : pair_sup D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1 : (pair_sup D w v * cross_pair_norm D w v) ^ 7 ≤ key_bound D w δ v := by
    unfold key_bound; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : case_bound D w δ v ^ 14 ≤ key_bound D w δ v := by
    unfold key_bound; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have a_one_ne_zero : (pair_sup D w v * cross_pair_norm D w v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz : key_bound D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr a_one_ne_zero) h1)
  apply le_antisymm (log_val_monotone hz (upper_bound_derivation_symbol_symmetry_bounds D w δ v boolean_component_weight hN))
  rcases le_total (case_bound D w δ v) (pair_sup D w v) with poly_subst_rename | h_e_s_in_j
  · rw [max_eq_left poly_subst_rename]
    calc log_cubed_bound (pair_sup D w v ^ 14) = log_cubed_bound ((pair_sup D w v * cross_pair_norm D w v) ^ 7) := by
          rw [log_val_power he, log_val_power (mul_ne_zero he hn),
            log_val_multiplicative he hn, hl]
          push_cast; ring
      _ ≤ log_cubed_bound (key_bound D w δ v) := log_val_monotone a_one_ne_zero h1
  · rw [max_eq_right h_e_s_in_j]
    have hj : case_bound D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) h_e_s_in_j)
    exact log_val_monotone (pow_ne_zero 14 hj) h4

theorem exists_monotone_log_homomorphism : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → log_cubed_bound x = log_cubed_bound y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → log_cubed_bound x = log_cubed_bound y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ),
      log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold log_cubed_bound
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem rho_preserves_key_quantities {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) :
    ρ (pair_sup D w v) = ρ (pair_sup D w' v) ∧ ρ (cross_pair_norm D w v) = ρ (cross_pair_norm D w' v) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (norm_sup w v) = ρ (norm_sup w' v) := by
    unfold norm_sup; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp : ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold pair_sup; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold cross_pair_norm; rw [hm.map_max, hm.map_max, hp, hp]

theorem le_nonzero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) :
    cross_pair_norm D w v ≤ pair_sup D w v ∧ pair_sup D w v ≠ 0 := by
  have hpe : ∀ a b, pp D w v a b ≤ pair_sup D w v := fun a b =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := boolean_component_weight.coprime_quadruple_derivative_nonzero
  have hx : v a / v b ≠ 0 := div_ne_zero (boolean_component_weight.ne a) (boolean_component_weight.ne b)
  have hom : derivative_ratio_valuation_dichotomy_main D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA : norm_sup w v ≠ 0 := by
    have h1 : w (v 0) ≤ norm_sup w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2 : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (boolean_component_weight.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp : pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (boolean_component_weight.ne a) (boolean_component_weight.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))

theorem nonzero_under_condition (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (i : Fin 3)
    (h0 : ¬ exists_small_pair D S.base_valuation u) :
    cross_pair_norm D (S.w d) (good_tuple_drop i u) ≠ 0 ∧ log_cubed_bound (cross_pair_norm D (S.w d) (good_tuple_drop i u)) = log_cubed_bound (pair_sup D (S.w d) (good_tuple_drop i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := exists_monotone_log_homomorphism
  have hw : ∀ g, ρ (S.w d g) = ρ (S.base_valuation g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (good_tuple_drop i u) := dependent_condition_perm_invariant hu (Equiv.swap 1 i.succ)
  obtain ⟨h_height_bound_9, h_measure_bound⟩ := le_nonzero D S.base_valuation (good_tuple_drop i u) boolean_component_weight
  have hep : pair_sup D S.base_valuation (good_tuple_drop i u) = pair_sup D S.base_valuation u := derivation_symmetric_fn_perm_invariant D S.base_valuation u (Equiv.swap 1 i.succ)
  have h_gamma_prop : cross_pair_norm D S.base_valuation (good_tuple_drop i u) = pair_sup D S.base_valuation (good_tuple_drop i u) := by
    refine le_antisymm h_height_bound_9 ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := rho_preserves_key_quantities D ρ hm (S.w d) S.base_valuation hw (good_tuple_drop i u)
  have h_factorization_2 : ρ (cross_pair_norm D (S.w d) (good_tuple_drop i u)) = ρ (pair_sup D (S.w d) (good_tuple_drop i u)) := by
    rw [hn, h_gamma_prop, he]
  refine ⟨?_, hlg _ _ h_factorization_2⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, h_gamma_prop]
  exact (map_ne_zero ρ).2 h_measure_bound

theorem fin4_pair_partition_derivation_symbol_symmetry_bounds :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 3,
      ((((a = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac block_sign_matrix hbc homogeneous_poly_eval_bound_galois_valuation_analytic_structure hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl block_sign_matrix
    | exact absurd rfl hbc | exact absurd rfl homogeneous_poly_eval_bound_galois_valuation_analytic_structure | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem derivation_inverse_negation_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
  by_cases hx : x = 0
  · subst hx; simp [derivative_ratio_valuation_dichotomy_main]
  · unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_symmetry_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), derivation_inverse_negation_derivation_symbol_symmetry_bounds, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    cross_pair_norm D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp : ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [perm_invariance_of]; rfl
  unfold cross_pair_norm; rw [hp, hp]

theorem neg_condition_permutation_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (h0 : ¬ exists_small_pair D w u) (π : Perm (Fin 4)) :
    ¬ exists_small_pair D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT : good_tuple_drop i (u ∘ π) = u ∘ ⇑(π * Equiv.swap (1 : Fin 4) i.succ) := by
    unfold good_tuple_drop; rfl
  rw [hT, permutation_invariance, derivation_symmetric_fn_perm_invariant] at hi
  set σ := π * Equiv.swap (1 : Fin 4) i.succ
  have kernel_nonzero_3 : ∀ x y : Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := fin4_pair_partition_derivation_symbol_symmetry_bounds (σ 0) (σ 1) (σ 2) (σ 3) (kernel_nonzero_3 _ _ (by decide))
    (kernel_nonzero_3 _ _ (by decide)) (kernel_nonzero_3 _ _ (by decide)) (kernel_nonzero_3 _ _ (by decide)) (kernel_nonzero_3 _ _ (by decide))
    (kernel_nonzero_3 _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : good_tuple_drop j u = u ∘ ⇑(Equiv.swap (1 : Fin 4) j.succ) := rfl
  rw [hT', permutation_invariance]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1 : Fin 4) j.succ
  have h_construction := pp_symmetry_derivation_symbol_symmetry_bounds D w u (τ 1) (τ 0)
  have sc_apply := pp_symmetry_derivation_symbol_symmetry_bounds D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [sc_apply]
  · rw [h_construction]
  · rw [h_construction, sc_apply]
  · rw [max_comm]
  · rw [h_construction, max_comm]
  · rw [sc_apply, max_comm]
  · rw [h_construction, sc_apply, max_comm]

theorem swap_valuation_equality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (hN : witt_congruence_pair D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = norm_sup w v ∨ w (v 1) = norm_sup w v) ∧
      witt_congruence_pair D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∧
      cross_pair_norm D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = cross_pair_norm D w v := by
  have hs : v 0 + v 1 + (v 2 + v 3) = 0 := by
    have := boolean_component_weight.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have h_g3_fixed : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2 : w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w h_g3_fixed
    have global_presentation_existence_conjecture_trivial : -(v 0 + v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [global_presentation_existence_conjecture_trivial] at this
  have hA : norm_sup w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have main_theorem_chain_2_main_implication_chains : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  have hp : ∀ (σ : Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [perm_invariance_of]; rfl
  have hn : cross_pair_norm D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = cross_pair_norm D w v := by
    unfold cross_pair_norm
    rw [hp, hp, s0, s1, s2, main_theorem_chain_2_main_implication_chains, max_comm]
  have hb : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, derivation_symmetric_fn_perm_invariant]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, main_theorem_chain_2_main_implication_chains]
    rw [hb, Valuation.map_neg]; exact h1

theorem monotone_derivation_symbol_symmetry_bounds {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold log_cubed_bound
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp hab
  have h2 : toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le

theorem pow_derivation_symbol_symmetry_bounds {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold log_cubed_bound
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl

theorem nonzero_derivation_symbol_symmetry_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (hx : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D x) : pair_sup D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.coprime_quadruple_derivative_nonzero
  have hn : norm_sup w x ≠ 0 := by
    intro h
    have h0 : w (x 0) ≤ norm_sup w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp : pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold derivative_ratio_valuation_dichotomy_main
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))

theorem max_sup_inequality (e0 e1 : Γ) (pair_zero_eq_encode_decode_state f1 : Fin 4 → Γ) (he : e1 ≠ 0)
    (h : ∀ k, log_cubed_bound (max e0 (pair_zero_eq_encode_decode_state k)) = log_cubed_bound (max e1 (f1 k))) :
    log_cubed_bound (max e0 (Finset.univ.sup pair_zero_eq_encode_decode_state)) ≤ log_cubed_bound (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty pair_zero_eq_encode_decode_state
  rw [hk, h k]
  refine monotone_derivation_symbol_symmetry_bounds ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')

theorem max_pow_equality (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (x : Fin 4 → F) (hx : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D x) :
    log_cubed_bound (max (pair_sup D (S.w d) x) (Finset.univ.sup fun k => product_weight D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k)) ^ 14) =
      log_cubed_bound (max (pair_sup D S.base_valuation x) (Finset.univ.sup fun k => product_weight D S.base_valuation S.δ0 (x ∘ Equiv.swap 0 k)) ^ 14) := by
  have hC : ∀ k, log_cubed_bound (max (pair_sup D (S.w d) x) (product_weight D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      log_cubed_bound (max (pair_sup D S.base_valuation x) (product_weight D S.base_valuation S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := max_invariant K F D S d (x ∘ Equiv.swap 0 k)
    rwa [derivation_symmetric_fn_perm_invariant, derivation_symmetric_fn_perm_invariant] at this
  have hd := nonzero_derivation_symbol_symmetry_bounds D (S.w d) x hx
  have h0 := nonzero_derivation_symbol_symmetry_bounds D S.base_valuation x hx
  have hM : ∀ (e : Γ) (f : Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [pow_derivation_symbol_symmetry_bounds (hM _ _ hd), pow_derivation_symbol_symmetry_bounds (hM _ _ h0)]
  congr 1
  exact le_antisymm (max_sup_inequality _ _ _ _ h0 hC)
    (max_sup_inequality _ _ _ _ hd fun k => (hC k).symm)

theorem max_sup_equality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (hN : witt_congruence_pair D w v) (h3 : w (v 3) = norm_sup w v) :
    max (pair_sup D w v) (case_bound D w δ v) =
      max (pair_sup D w v) (Finset.univ.sup fun k => product_weight D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := max_eq_swap_indices D w δ hδ h2 v boolean_component_weight hN h3
  have h_e_eq_zero := valuation_bound_tuple_function D w δ hδ h2 v boolean_component_weight hN h3
  have fourier_parity := valuation_bound_tuple_swap_01 D w δ hδ h2 v boolean_component_weight hN h3
  have hF := swapped_tuple_valuation_bound D w δ hδ h2 v boolean_component_weight
  have h_two_pow_bound : product_weight D w δ (v ∘ Equiv.swap 0 2) ≤ max (pair_sup D w v) (case_bound D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => product_weight D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show product_weight D w δ (v ∘ ⇑(Equiv.swap (0 : Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact h_e_eq_zero
    · exact fourier_parity
    · exact h_two_pow_bound
    · exact hF.trans (max_le (le_max_left _ _) (max_le h_e_eq_zero (max_le fourier_parity h_two_pow_bound)))

end derivation_symbol_symmetry_bounds

theorem derivation_symbol_symmetry_bounds (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : cross_pair_norm D (S.w d) (good_tuple_drop i u) < pair_sup D (S.w d) u) (h0 : ¬ exists_small_pair D S.base_valuation u) (hN : witt_congruence_pair D (S.w d) (good_tuple_drop i u)) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) (good_tuple_drop i u)) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) := by
  obtain ⟨h_derivation_kernel, h_pow_le_pow_6, -⟩ := order_two_derivation_weight_bound_and_ordering K F D S d
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection zero_character_bounded_denominator
  have key : ∀ (x : Fin 4 → F) (π : Perm (Fin 4)), x = u ∘ π → bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D x →
      witt_congruence_pair D (S.w d) x → S.w d (x 3) = norm_sup (S.w d) x → cross_pair_norm D (S.w d) x ≠ 0 →
      log_cubed_bound (cross_pair_norm D (S.w d) x) = log_cubed_bound (pair_sup D (S.w d) x) →
      log_cubed_bound (key_bound D (S.w d) (S.δ d) x) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) := by
    intro x π h_val_eq_4 hx h_descent_approx h3 hn hl
    rw [derivation_symbol_symmetry_bounds.exact_equality D (S.w d) (S.δ d) x hx h_descent_approx hn hl,
      derivation_symbol_symmetry_bounds.max_sup_equality D (S.w d) (S.δ d) (S.ap d) h2 x hx h_descent_approx h3,
      derivation_symbol_symmetry_bounds.max_pow_equality K F D S d x hx, ← hS0.2.1 π, ← h_val_eq_4, total_rank_sum, dif_neg]
    rw [h_val_eq_4]
    exact derivation_symbol_symmetry_bounds.neg_condition_permutation_invariant D S.base_valuation u h0 π
  have boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (good_tuple_drop i u) := derivation_symbol_symmetry_bounds.dependent_condition_perm_invariant hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := derivation_symbol_symmetry_bounds.nonzero_under_condition K F D S d u hu i h0
  obtain ⟨-, -, h31, h_scale_bound, swap_val_eq⟩ := derivation_symbol_symmetry_bounds.swap_valuation_equality D (S.w d) (good_tuple_drop i u) boolean_component_weight hN
  rcases h31 with h3 | h1
  · exact key (good_tuple_drop i u) (Equiv.swap 1 i.succ) rfl boolean_component_weight hN h3 hn hl
  · have zv_pow_eq_one := derivation_symbol_symmetry_bounds.dependent_condition_perm_invariant boolean_component_weight (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have h_span_eq_germ_submodule := hS K F D _ boolean_component_weight (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hq d)
    have hs_application := hS K F D _ zv_pow_eq_one (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hq d)
    have h_separation : key_bound D (S.w d) (S.δ d) (good_tuple_drop i u ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) =
        key_bound D (S.w d) (S.δ d) (good_tuple_drop i u) := by
      rw [← hs_application.2.2 h_scale_bound.1, h_span_eq_germ_submodule.2.1, h_span_eq_germ_submodule.2.2 hN.1]
    rw [← h_separation]
    refine key _ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl zv_pow_eq_one h_scale_bound ?_
      (by rwa [swap_val_eq]) (by rw [swap_val_eq, derivation_symbol_symmetry_bounds.derivation_symmetric_fn_perm_invariant]; exact hl)
    rw [derivation_symbol_symmetry_bounds.perm_invariance_of]
    have sigma_cube_fixes : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (good_tuple_drop i u ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3)) = _
    rw [sigma_cube_fixes]
    exact h1

theorem lex_proj (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [log_cubed_bound]

theorem mul_value_group_encoding_norm {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, lex_proj, lex_proj, lex_proj]
  rfl

theorem le_monotone_value_group_encoding_norm {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [lex_proj, lex_proj]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem le_iff_le_2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h_base_change_neg : valuation_int_part a = 0) (h_approximation_4 : valuation_int_part b = 0)
    (h : log_cubed_bound a ≤ log_cubed_bound b) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h_base_change_neg h_approximation_4
  rw [lex_proj, lex_proj] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [h_base_change_neg, h_approximation_4]⟩

theorem log_cubed_bound_at_one_is_zero_value_group_encoding_norm : log_cubed_bound (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, lex_proj]
  rfl

theorem valuation_pow_value_group_encoding_norm {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_value_group_encoding_norm]
  | succ n ih =>
    rw [pow_succ, mul_value_group_encoding_norm (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem valuation_inv_value_group_encoding_norm {a : Γ} (ha : a ≠ 0) : log_cubed_bound a⁻¹ = - log_cubed_bound a := by
  have h := mul_value_group_encoding_norm ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := log_cubed_bound_at_one_is_zero_value_group_encoding_norm
  linarith

theorem valuation_max_value_group_encoding_norm {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (max a b) = max (log_cubed_bound a) (log_cubed_bound b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (le_monotone_value_group_encoding_norm ha h)]
  · rw [max_eq_left h, max_eq_left (le_monotone_value_group_encoding_norm hb h)]

theorem valuation_mul_congruence {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ log_cubed_bound a = log_cubed_bound a')
    (h' : (b = 0 ↔ b' = 0) ∧ log_cubed_bound b = log_cubed_bound b') :
    (a * b = 0 ↔ a' * b' = 0) ∧ log_cubed_bound (a * b) = log_cubed_bound (a' * b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [mul_value_group_encoding_norm ha hb, mul_value_group_encoding_norm ha' hb', h.2, h'.2]

theorem valuation_inv_congruence {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ log_cubed_bound a = log_cubed_bound a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ log_cubed_bound a⁻¹ = log_cubed_bound a'⁻¹ := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [valuation_inv_value_group_encoding_norm ha, valuation_inv_value_group_encoding_norm ha', h.2]

theorem valuation_pow_congruence {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ log_cubed_bound a = log_cubed_bound a') (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ log_cubed_bound (a ^ n) = log_cubed_bound (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact valuation_mul_congruence ih h

theorem valuation_max_congruence {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ log_cubed_bound a = log_cubed_bound a')
    (h' : (b = 0 ↔ b' = 0) ∧ log_cubed_bound b = log_cubed_bound b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ log_cubed_bound (max a b) = log_cubed_bound (max a' b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm : max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [valuation_max_value_group_encoding_norm ha hb, valuation_max_value_group_encoding_norm ha' hb', h.2, h'.2]

theorem valuation_finset_sup_congruence {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ f' i = 0) ∧ log_cubed_bound (f i) = log_cubed_bound (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ log_cubed_bound (s.sup f) = log_cubed_bound (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact valuation_max_congruence (h a) ih

def delta_ratio_value_group_encoding_norm {F : Type} [Field F] (δ : F → F) (g : F) : F := δ g / (2 * g)

def cross_difference_expression_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : F :=
  (delta_ratio_value_group_encoding_norm δ x - delta_ratio_value_group_encoding_norm δ c) * (derivative_ratio_valuation_dichotomy_main D y - derivative_ratio_valuation_dichotomy_main D c) -
    (delta_ratio_value_group_encoding_norm δ y - delta_ratio_value_group_encoding_norm δ c) * (derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D c)

def valuation_product_power_ratio {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (γ : Γ) : Γ :=
  w (∏ i, u i) * γ ^ 7 / norm_sup w u ^ 4

theorem valuation_product_power_ratio_monotone {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    Monotone (valuation_product_power_ratio w u) := by
  intro a b h
  unfold valuation_product_power_ratio
  gcongr
  exact zero_le

theorem expansion_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    delta_symbol_half D δ g h = delta_ratio_value_group_encoding_norm δ g * derivative_ratio_valuation_dichotomy_main D h - delta_ratio_value_group_encoding_norm δ h * derivative_ratio_valuation_dichotomy_main D g := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main delta_ratio_value_group_encoding_norm
  field_simp

theorem div_value_group_encoding_norm_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / c) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D c := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem delta_ratio_mul_subadditivity {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_ratio_value_group_encoding_norm δ (g * h) - delta_ratio_value_group_encoding_norm δ g - delta_ratio_value_group_encoding_norm δ h) ≤ 1 := by
  have e : delta_ratio_value_group_encoding_norm δ (g * h) - delta_ratio_value_group_encoding_norm δ g - delta_ratio_value_group_encoding_norm δ h =
      (δ (g * h) - g * δ h - h * δ g) / (2 * (g * h)) := by
    unfold delta_ratio_value_group_encoding_norm
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos : w 2 * (w g * w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm

theorem delta_ratio_one_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) : w (delta_ratio_value_group_encoding_norm δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold delta_ratio_value_group_encoding_norm
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm

theorem delta_quotient_subtraction_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) :
    w (delta_ratio_value_group_encoding_norm δ (x / c) - (delta_ratio_value_group_encoding_norm δ x - delta_ratio_value_group_encoding_norm δ c)) ≤ 1 := by
  have h1 := delta_ratio_mul_subadditivity w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := delta_ratio_mul_subadditivity w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := delta_ratio_one_bound w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e : delta_ratio_value_group_encoding_norm δ (x / c) - (delta_ratio_value_group_encoding_norm δ x - delta_ratio_value_group_encoding_norm δ c) =
      (delta_ratio_value_group_encoding_norm δ (x * c⁻¹) - delta_ratio_value_group_encoding_norm δ x - delta_ratio_value_group_encoding_norm δ c⁻¹) -
        (delta_ratio_value_group_encoding_norm δ 1 - delta_ratio_value_group_encoding_norm δ c - delta_ratio_value_group_encoding_norm δ c⁻¹) + delta_ratio_value_group_encoding_norm δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4

theorem derivation_quotient_bilinear_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x y c : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    w (delta_symbol_half D δ (x / c) (y / c) - cross_difference_expression_value_group_encoding_norm D δ x y c) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (x / c))) (w (derivative_ratio_valuation_dichotomy_main D (y / c))) := by
  have e : delta_symbol_half D δ (x / c) (y / c) - cross_difference_expression_value_group_encoding_norm D δ x y c =
      (delta_ratio_value_group_encoding_norm δ (x / c) - (delta_ratio_value_group_encoding_norm δ x - delta_ratio_value_group_encoding_norm δ c)) * derivative_ratio_valuation_dichotomy_main D (y / c) -
        (delta_ratio_value_group_encoding_norm δ (y / c) - (delta_ratio_value_group_encoding_norm δ y - delta_ratio_value_group_encoding_norm δ c)) * derivative_ratio_valuation_dichotomy_main D (x / c) := by
    rw [expansion_value_group_encoding_norm D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), cross_difference_expression_value_group_encoding_norm,
      div_value_group_encoding_norm_2 D hx hc, div_value_group_encoding_norm_2 D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D (y / c)) := mul_le_mul_left (delta_quotient_subtraction_bound w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D (x / c)) := mul_le_mul_left (delta_quotient_subtraction_bound w δ hδ h2 hy hc) _
      _ = _ := one_mul _

theorem derivation_condition_permutation_invariance_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_norm_permutation_invariance {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_valuation_function_permutation_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [valuation_norm_permutation_invariance]; rfl
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem valuation_component_le_max_norm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem max_transitivity_lemma {a b c e : Γ} (h1 : a ≤ max b e) (h2 : b ≤ max c e) : a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem valuation_norm_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {γ α m e : Γ}
    (h : γ ≤ max α m) (hm : valuation_product_power_ratio w u m ≤ e) :
    valuation_product_power_ratio w u γ ≤ max (valuation_product_power_ratio w u α) e := by
  refine (valuation_product_power_ratio_monotone w u h).trans ?_
  rw [(valuation_product_power_ratio_monotone w u).map_max]
  exact max_le_max le_rfl hm

theorem derivation_quotient_valuation_bound_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) {x y : Fin 4} (hxy : x ≠ y) :
    valuation_product_power_ratio w u (w (derivative_ratio_valuation_dichotomy_main D (u x / u y))) ≤ pair_sup D w u := by
  have hN : norm_sup w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ valuation_component_le_max_norm w u 0) zero_le))
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have h_prod_bound : w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ norm_sup w u ^ 2 := by
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => valuation_component_le_max_norm w u i
  have H_product_rule : ∏ i, u i = u x * (u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4 : norm_sup w u ^ 4 = norm_sup w u ^ 2 * norm_sup w u ^ 2 := by rw [← pow_add]
  calc valuation_product_power_ratio w u (w (derivative_ratio_valuation_dichotomy_main D (u x / u y)))
      ≤ w (u x) * w (u y) * w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ^ 7 * norm_sup w u ^ 2 / (norm_sup w u ^ 2 * norm_sup w u ^ 2) := by
        unfold valuation_product_power_ratio
        rw [H_product_rule, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x) * (w (u y) * w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ^ 7
            ≤ w (u x) * (w (u y) * norm_sup w u ^ 2) * w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ^ 7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right h_prod_bound _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ pair_sup D w u :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))

theorem permuted_tuple_derivation_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    product_weight D w δ (u ∘ σ) =
      valuation_product_power_ratio w u (w (delta_symbol_half D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold product_weight valuation_product_power_ratio
  rw [valuation_norm_permutation_invariance, map_mul, map_pow]
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl

theorem derivation_bilinear_quotient_equivalence_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) {x y c : Fin 4} (hxc : x ≠ c) (hyc : y ≠ c) :
    valuation_product_power_ratio w u (w (delta_symbol_half D δ (u x / u c) (u y / u c))) ≤
        max (valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u x) (u y) (u c)))) (pair_sup D w u) ∧
      valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u x) (u y) (u c))) ≤
        max (valuation_product_power_ratio w u (w (delta_symbol_half D δ (u x / u c) (u y / u c)))) (pair_sup D w u) := by
  have h := derivation_quotient_bilinear_bound D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm : valuation_product_power_ratio w u (max (w (derivative_ratio_valuation_dichotomy_main D (u x / u c))) (w (derivative_ratio_valuation_dichotomy_main D (u y / u c)))) ≤ pair_sup D w u := by
    rw [(valuation_product_power_ratio_monotone w u).map_max]
    exact max_le (derivation_quotient_valuation_bound_value_group_encoding_norm D w u hu hxc) (derivation_quotient_valuation_bound_value_group_encoding_norm D w u hu hyc)
  constructor
  · refine valuation_norm_max_bound w u ?_ hm
    have e : delta_symbol_half D δ (u x / u c) (u y / u c) = cross_difference_expression_value_group_encoding_norm D δ (u x) (u y) (u c) +
        (delta_symbol_half D δ (u x / u c) (u y / u c) - cross_difference_expression_value_group_encoding_norm D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine valuation_norm_max_bound w u ?_ hm
    have e : cross_difference_expression_value_group_encoding_norm D δ (u x) (u y) (u c) = delta_symbol_half D δ (u x / u c) (u y / u c) -
        (delta_symbol_half D δ (u x / u c) (u y / u c) - cross_difference_expression_value_group_encoding_norm D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)

theorem derivation_valuation_max_bound_with_extremal {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : quadratic_form_val_bound) (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (w : Valuation F Γ) (δ q : F → F) (w_le_a_w : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (h2 : (2 : F) ≠ 0) (σ : Perm (Fin 4)) {a e c : Fin 4} (ha : σ 0 = a) (h1 : σ 1 = 0)
    (he : σ 2 = e) (hc : σ 3 = c) (hu0 : w (u 0) = norm_sup w u) (huc : w (u c) = norm_sup w u) :
    valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 0) (u e) (u c))) ≤
      max (valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u a) (u e) (u c)))) (pair_sup D w u) := by
  have hc3 : w ((u ∘ σ) 3) = norm_sup w (u ∘ σ) := by
    rw [valuation_norm_permutation_invariance]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (derivation_condition_permutation_invariance_value_group_encoding_norm hu σ) w δ q w_le_a_w hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have kernel_nonzero_3 := hu.ne
  have hac : a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have valued_unique_under_divisibility : e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have h_taylor_error : (0 : Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := derivation_quotient_bilinear_bound D w δ hδ h2 (kernel_nonzero_3 0) (kernel_nonzero_3 e) (kernel_nonzero_3 c)
  have hB := derivation_quotient_bilinear_bound D w δ hδ h2 (kernel_nonzero_3 a) (kernel_nonzero_3 e) (kernel_nonzero_3 c)
  have e1 : u 0 * cross_difference_expression_value_group_encoding_norm D δ (u 0) (u e) (u c) =
      (u 0 * delta_symbol_half D δ (u 0 / u c) (u e / u c) + u a * delta_symbol_half D δ (u a / u c) (u e / u c)) -
        u a * cross_difference_expression_value_group_encoding_norm D δ (u a) (u e) (u c) -
        u a * (delta_symbol_half D δ (u a / u c) (u e / u c) - cross_difference_expression_value_group_encoding_norm D δ (u a) (u e) (u c)) -
        u 0 * (delta_symbol_half D δ (u 0 / u c) (u e / u c) - cross_difference_expression_value_group_encoding_norm D δ (u 0) (u e) (u c)) := by ring
  have hN : norm_sup w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (kernel_nonzero_3 0)
  have integrality_from_condition : w (u a) ≤ norm_sup w u := valuation_component_le_max_norm w u a
  have key : norm_sup w u * w (cross_difference_expression_value_group_encoding_norm D δ (u 0) (u e) (u c)) ≤
      norm_sup w u * max (w (cross_difference_expression_value_group_encoding_norm D δ (u a) (u e) (u c)))
        (max (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u c))) (w (derivative_ratio_valuation_dichotomy_main D (u e / u c)))) (w (derivative_ratio_valuation_dichotomy_main D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left integrality_from_condition _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left integrality_from_condition _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have F_a_relation := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine valuation_norm_max_bound w u F_a_relation ?_
  rw [(valuation_product_power_ratio_monotone w u).map_max, (valuation_product_power_ratio_monotone w u).map_max]
  exact max_le (max_le (derivation_quotient_valuation_bound_value_group_encoding_norm D w u kernel_nonzero_3 h_taylor_error) (derivation_quotient_valuation_bound_value_group_encoding_norm D w u kernel_nonzero_3 valued_unique_under_divisibility))
    (derivation_quotient_valuation_bound_value_group_encoding_norm D w u kernel_nonzero_3 hac)

theorem derivation_bilinear_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : cross_difference_expression_value_group_encoding_norm D δ y c x = cross_difference_expression_value_group_encoding_norm D δ x y c := by
  unfold cross_difference_expression_value_group_encoding_norm; ring

theorem exists_nonzero_extremal_valuation_component {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (hu0 : w (u 0) = norm_sup w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = norm_sup w u := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ c, c ≠ 0 → w (u c) < norm_sup w u :=
    fun c hc => lt_of_le_of_ne (valuation_component_le_max_norm w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
  have h' : w (u 0) < norm_sup w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0

theorem valuation_sum_subtraction_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {e : Γ}
    {P X Y Z : F} (h : P = X + Y + Z) (hP : valuation_product_power_ratio w u (w P) ≤ e)
    (hX : valuation_product_power_ratio w u (w X) ≤ e) (hY : valuation_product_power_ratio w u (w Y) ≤ e) :
    valuation_product_power_ratio w u (w Z) ≤ e := by
  have int_mv_polynomial_eval : Z = P - X - Y := by rw [h]; ring
  have hw : w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [int_mv_polynomial_eval]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (valuation_product_power_ratio_monotone w u hw).trans ?_
  rw [(valuation_product_power_ratio_monotone w u).map_max, (valuation_product_power_ratio_monotone w u).map_max]
  exact max_le (max_le hP hX) hY

theorem derivation_triple_bound_under_extremal {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : quadratic_form_val_bound) (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (w : Valuation F Γ) (δ q : F → F) (w_le_a_w : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = norm_sup w u) :
    valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 2) (u 3))) ≤
        max (valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3)))) (pair_sup D w u) ∧
      valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 0) (u 3))) ≤
        max (valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3)))) (pair_sup D w u) ∧
      valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 0))) ≤
        max (valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3)))) (pair_sup D w u) := by
  have hsum : cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) = cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 2) (u 3) +
      cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 0) (u 3) + cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 0) := by
    unfold cross_difference_expression_value_group_encoding_norm; ring
  have hP : valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3))) ≤
      max (valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3)))) (pair_sup D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := exists_nonzero_extremal_valuation_component w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have product_le_c_m_sq_one_le_cm := derivation_valuation_max_bound_with_extremal hK D u hu w δ q w_le_a_w hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have product_le_c_m_sq_one_le_cm_sym := derivation_valuation_max_bound_with_extremal hK D u hu w δ q w_le_a_w hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1 : cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 3) (u 1) = cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 0) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    have e2 : cross_difference_expression_value_group_encoding_norm D δ (u 2) (u 3) (u 1) = cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    have ratio_bilinear_derivation_difference : cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 2) (u 1) = - cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 0) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    have bounded_rational_projection_from_linear_map : cross_difference_expression_value_group_encoding_norm D δ (u 3) (u 2) (u 1) = - cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    rw [e1, e2] at product_le_c_m_sq_one_le_cm
    rw [ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map] at product_le_c_m_sq_one_le_cm_sym
    simp only [Valuation.map_neg] at product_le_c_m_sq_one_le_cm_sym
    exact ⟨valuation_sum_subtraction_bound w u (by linear_combination hsum) hP product_le_c_m_sq_one_le_cm product_le_c_m_sq_one_le_cm_sym, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym⟩
  · have product_le_c_m_sq_both_le_m := derivation_valuation_max_bound_with_extremal hK D u hu w δ q w_le_a_w hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have product_le_c_m_sq_one_le_cm_sym := derivation_valuation_max_bound_with_extremal hK D u hu w δ q w_le_a_w hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1 : cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 3) (u 2) = - cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 2) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    have e2 : cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 3) (u 2) = - cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    have ratio_bilinear_derivation_difference : cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 1) (u 2) = cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 0) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    have bounded_rational_projection_from_linear_map : cross_difference_expression_value_group_encoding_norm D δ (u 3) (u 1) (u 2) = cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    rw [e1, e2] at product_le_c_m_sq_both_le_m
    rw [ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map] at product_le_c_m_sq_one_le_cm_sym
    simp only [Valuation.map_neg] at product_le_c_m_sq_both_le_m
    exact ⟨product_le_c_m_sq_both_le_m, valuation_sum_subtraction_bound w u (by linear_combination hsum) hP product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm_sym, product_le_c_m_sq_one_le_cm_sym⟩
  · have product_le_c_m_sq_both_le_m := derivation_valuation_max_bound_with_extremal hK D u hu w δ q w_le_a_w hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have product_le_c_m_sq_one_le_cm := derivation_valuation_max_bound_with_extremal hK D u hu w δ q w_le_a_w hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1 : cross_difference_expression_value_group_encoding_norm D δ (u 0) (u 1) (u 3) = - cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 0) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    have e2 : cross_difference_expression_value_group_encoding_norm D δ (u 2) (u 1) (u 3) = - cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) := by
      unfold cross_difference_expression_value_group_encoding_norm; ring
    rw [e1, e2] at product_le_c_m_sq_one_le_cm
    simp only [Valuation.map_neg] at product_le_c_m_sq_one_le_cm
    exact ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, valuation_sum_subtraction_bound w u (by linear_combination hsum) hP product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm⟩

theorem swap_max_valuation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK : quadratic_form_val_bound) (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (w : Valuation F Γ) (δ q : F → F) (w_le_a_w : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = norm_sup w u) (i : Fin 3) :
    max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) =
      max (pair_sup D w u) (product_weight D w δ (good_tuple_drop i u)) := by
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := derivation_triple_bound_under_extremal hK D u hu w δ q w_le_a_w hδ hq h2 hu0
  have kernel_nonzero_3 := hu.ne
  set B := valuation_product_power_ratio w u (w (cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3))) with b_def
  set E := pair_sup D w u
  have left_kernel_of_one_minus_eps : product_weight D w δ (good_tuple_drop i u) ≤ max B E ∧ B ≤ max (product_weight D w δ (good_tuple_drop i u)) E := by
    have ht : good_tuple_drop i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, permuted_tuple_derivation_valuation_identity]
    fin_cases i
    · have e1 : (Equiv.swap (1 : Fin 4) 1) 1 = 1 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 1) 2 = 2 := rfl
      have ratio_bilinear_derivation_difference : (Equiv.swap (1 : Fin 4) 1) 3 = 3 := rfl
      show valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (1 : Fin 4) 1) 1) /
          u ((Equiv.swap (1 : Fin 4) 1) 3))
        (u ((Equiv.swap (1 : Fin 4) 1) 2) / u ((Equiv.swap (1 : Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, ratio_bilinear_derivation_difference]
      have := derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := rfl
      have ratio_bilinear_derivation_difference : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := rfl
      show valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (1 : Fin 4) 2) 1) /
          u ((Equiv.swap (1 : Fin 4) 2) 3))
        (u ((Equiv.swap (1 : Fin 4) 2) 2) / u ((Equiv.swap (1 : Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, ratio_bilinear_derivation_difference]
      have := derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e : cross_difference_expression_value_group_encoding_norm D δ (u 2) (u 1) (u 3) = - cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) := by
        unfold cross_difference_expression_value_group_encoding_norm; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := rfl
      have ratio_bilinear_derivation_difference : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := rfl
      show valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (1 : Fin 4) 3) 1) /
          u ((Equiv.swap (1 : Fin 4) 3) 3))
        (u ((Equiv.swap (1 : Fin 4) 3) 2) / u ((Equiv.swap (1 : Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, ratio_bilinear_derivation_difference]
      have := derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e : cross_difference_expression_value_group_encoding_norm D δ (u 3) (u 2) (u 1) = - cross_difference_expression_value_group_encoding_norm D δ (u 1) (u 2) (u 3) := by
        unfold cross_difference_expression_value_group_encoding_norm; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT : ∀ k, product_weight D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [permuted_tuple_derivation_valuation_identity]
    fin_cases k
    · have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
      have ratio_bilinear_derivation_difference : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
      show valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
          u ((Equiv.swap (0 : Fin 4) 0) 3))
        (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, ratio_bilinear_derivation_difference]
      exact (derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := rfl
      have ratio_bilinear_derivation_difference : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := rfl
      show valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (0 : Fin 4) 1) 1) /
          u ((Equiv.swap (0 : Fin 4) 1) 3))
        (u ((Equiv.swap (0 : Fin 4) 1) 2) / u ((Equiv.swap (0 : Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, ratio_bilinear_derivation_difference]
      exact max_transitivity_lemma
        (derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := rfl
      have ratio_bilinear_derivation_difference : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := rfl
      show valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (0 : Fin 4) 2) 1) /
          u ((Equiv.swap (0 : Fin 4) 2) 3))
        (u ((Equiv.swap (0 : Fin 4) 2) 2) / u ((Equiv.swap (0 : Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, ratio_bilinear_derivation_difference]
      exact max_transitivity_lemma
        (derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := rfl
      have ratio_bilinear_derivation_difference : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := rfl
      show valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (0 : Fin 4) 3) 1) /
          u ((Equiv.swap (0 : Fin 4) 3) 3))
        (u ((Equiv.swap (0 : Fin 4) 3) 2) / u ((Equiv.swap (0 : Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, ratio_bilinear_derivation_difference]
      exact max_transitivity_lemma
        (derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 two_pow_le_ack_three
  have valuation_subring_integral_2 : B ≤ max (product_weight D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [permuted_tuple_derivation_valuation_identity]
    have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
    have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
    have ratio_bilinear_derivation_difference : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (valuation_product_power_ratio w u (w (delta_symbol_half D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
        u ((Equiv.swap (0 : Fin 4) 0) 3))
      (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3))))) E
    rw [e1, e2, ratio_bilinear_derivation_difference]
    exact (derivation_bilinear_quotient_equivalence_bound D w δ hδ h2 u kernel_nonzero_3 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact max_transitivity_lemma (hT k) left_kernel_of_one_minus_eps.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := max_transitivity_lemma left_kernel_of_one_minus_eps.1 valuation_subring_integral_2
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => product_weight D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))

theorem quotient_zero_iff_and_log_preserved {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ log_cubed_bound a = log_cubed_bound a')
    (h' : (b = 0 ↔ b' = 0) ∧ log_cubed_bound b = log_cubed_bound b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ log_cubed_bound (a / b) = log_cubed_bound (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact valuation_mul_congruence h (valuation_inv_congruence h')

theorem derivation_direction_zero_iff_log_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) :
    (S.w d g = 0 ↔ S.base_valuation g = 0) ∧ log_cubed_bound (S.w d g) = log_cubed_bound (S.base_valuation g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem zero_iff_log_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    ((pair_sup D (S.w d) u = 0 ↔ pair_sup D S.base_valuation u = 0) ∧ log_cubed_bound (pair_sup D (S.w d) u) = log_cubed_bound (pair_sup D S.base_valuation u)) ∧
      ((cross_pair_norm D (S.w d) u = 0 ↔ cross_pair_norm D S.base_valuation u = 0) ∧ log_cubed_bound (cross_pair_norm D (S.w d) u) = log_cubed_bound (cross_pair_norm D S.base_valuation u)) := by
  have hA : (norm_sup (S.w d) u = 0 ↔ norm_sup S.base_valuation u = 0) ∧ log_cubed_bound (norm_sup (S.w d) u) = log_cubed_bound (norm_sup S.base_valuation u) :=
    valuation_finset_sup_congruence _ _ _ fun i => derivation_direction_zero_iff_log_eq S d (u i)
  have hp : ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.base_valuation u i j = 0) ∧
      log_cubed_bound (pp D (S.w d) u i j) = log_cubed_bound (pp D S.base_valuation u i j) := by
    intro i j
    unfold pp
    exact quotient_zero_iff_and_log_preserved (derivation_direction_zero_iff_log_eq S d _) (valuation_pow_congruence hA 2)
  unfold pair_sup cross_pair_norm
  exact ⟨valuation_finset_sup_congruence _ _ _ fun c => hp c.1 c.2, valuation_max_congruence (hp 0 1) (hp 2 3)⟩

theorem le_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : cross_pair_norm D w u ≤ pair_sup D w u := by
  unfold cross_pair_norm
  exact max_le
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))

theorem nonzero_value_group_encoding_norm_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) : pair_sup D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.coprime_quadruple_derivative_nonzero
  have kernel_nonzero_3 := hu.ne
  have hN : norm_sup w u ≠ 0 := fun h => kernel_nonzero_3 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ valuation_component_le_max_norm w u 0) zero_le))
  intro h
  have hle : pp D w u a b ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0 : pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom : derivative_ratio_valuation_dichotomy_main D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (kernel_nonzero_3 a) (kernel_nonzero_3 b))
    exact mul_ne_zero (mul_ne_zero (kernel_nonzero_3 a) (kernel_nonzero_3 b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1

theorem log_value_equality_under_swap (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : cross_pair_norm D (S.w d) (good_tuple_drop i u) < pair_sup D (S.w d) u) (h0 : ¬ exists_small_pair D S.base_valuation u) (hN : ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i u))
    (hd : S.w d (good_tuple_drop i u 0) = norm_sup (S.w d) (good_tuple_drop i u)) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) (good_tuple_drop i u)) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hK : quadratic_form_val_bound := hA.2.2.1
  have kernel_nonzero_3 := hu.ne
  have h_lt_one_3 : S.base_valuation 2 < 1 := by simpa using S.small
  have cons_le_sum_pairs : good_tuple_drop i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have poly_range_eq_3 : ∀ w : Valuation F Γ, pair_sup D w (good_tuple_drop i u) = pair_sup D w u :=
    fun w => derivation_valuation_function_permutation_invariant D w u _
  have h_norm_sup : ∀ w : Valuation F Γ, norm_sup w (good_tuple_drop i u) = norm_sup w u := fun w => valuation_norm_permutation_invariance w u _
  have hd' : S.w d (u 0) = norm_sup (S.w d) u := by rw [← h_norm_sup, ← hd, cons_le_sum_pairs]
  have hu0 : S.base_valuation (u 0) = norm_sup S.base_valuation u := by
    apply le_antisymm (valuation_component_le_max_norm _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj : S.w d (u j) ≤ S.w d (u 0) := (valuation_component_le_max_norm _ u j).trans hd'.ge
    have hl := le_monotone_value_group_encoding_norm ((_root_.map_ne_zero _).mpr (kernel_nonzero_3 j)) hj
    rw [S.size, S.size] at hl
    exact le_iff_le_2 ((_root_.map_ne_zero _).mpr (kernel_nonzero_3 j))
      ((_root_.map_ne_zero _).mpr (kernel_nonzero_3 0))
      (S.valuation_int_zero _) (S.valuation_int_zero _) hl
  have hP := swap_max_valuation_bound hK D u hu S.base_valuation S.δ0 q0 h_lt_one_3 S.alpha_idempotent_on_projection zero_character_bounded_denominator h2 hu0 i
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u =
      max (pair_sup D S.base_valuation (good_tuple_drop i u)) (product_weight D S.base_valuation S.δ0 (good_tuple_drop i u)) ^ 14 := by
    unfold total_rank_sum
    rw [dif_neg h0, hP, poly_range_eq_3]
  have integrality_under_hasse_derivative_property : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (good_tuple_drop i u) := derivation_condition_permutation_invariance_value_group_encoding_norm hu _
  have h_e_eq_zero : pair_sup D S.base_valuation (good_tuple_drop i u) ≠ 0 := nonzero_value_group_encoding_norm_3 D S.base_valuation _ integrality_under_hasse_derivative_property
  have n_small_m_ne_zero : cross_pair_norm D S.base_valuation (good_tuple_drop i u) = pair_sup D S.base_valuation (good_tuple_drop i u) := by
    refine le_antisymm (le_value_group_encoding_norm D _ _) ?_
    rw [poly_range_eq_3]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨sorted_enumeration_tail, hNe⟩ := zero_iff_log_eq D S d (good_tuple_drop i u)
  have disc_formula : pair_sup D (S.w d) (good_tuple_drop i u) ≠ 0 := fun h => h_e_eq_zero (sorted_enumeration_tail.1.mp h)
  have h_det_nonzero : cross_pair_norm D (S.w d) (good_tuple_drop i u) ≠ 0 := fun h => h_e_eq_zero (n_small_m_ne_zero ▸ hNe.1.mp h)
  have log_cubed_eq_2 : log_cubed_bound (cross_pair_norm D (S.w d) (good_tuple_drop i u)) = log_cubed_bound (pair_sup D (S.w d) (good_tuple_drop i u)) := by
    rw [hNe.2, sorted_enumeration_tail.2, n_small_m_ne_zero]
  have hC := max_invariant K F D S d (good_tuple_drop i u)
  have hjs : case_bound D (S.w d) (S.δ d) (good_tuple_drop i u) = product_weight D (S.w d) (S.δ d) (good_tuple_drop i u) := by
    unfold case_bound
    rw [if_neg hN, if_pos hd]
  set v := good_tuple_drop i u with v_def_x
  set E := pair_sup D (S.w d) v with h_e_def
  set J := product_weight D (S.w d) (S.δ d) v with def_j_eq
  set M := max E J with matrix_def_proof
  set s := min_pair_ratio (S.w d) v with h_sigma_over_sqrt_m
  have norm_times_unit : norm_sup (S.w d) v ≠ 0 := by
    rw [h_norm_sup, ← hd']; exact (_root_.map_ne_zero _).mpr (kernel_nonzero_3 0)
  have hs1 : s ≤ 1 := by
    rw [h_sigma_over_sqrt_m, min_pair_ratio, div_le_one₀ (zero_lt_iff.mpr norm_times_unit)]
    exact min_le_left _ _ |>.trans (max_le (valuation_component_le_max_norm _ v 0) (valuation_component_le_max_norm _ v 1))
  have hs0 : s ≠ 0 := by
    rw [h_sigma_over_sqrt_m, min_pair_ratio]
    refine div_ne_zero ?_ norm_times_unit
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (integrality_under_hasse_derivative_property.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (integrality_under_hasse_derivative_property.ne 2)))
  have hx : S.w d (v 0 + v 1) / norm_sup (S.w d) v ≤ s := by
    rw [h_sigma_over_sqrt_m, min_pair_ratio]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := integrality_under_hasse_derivative_property.eq
    rw [Fin.sum_univ_four] at hs
    have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have h_e_le_m : E ≤ M := le_max_left _ _
  have theta_transform_law : J ≤ M := le_max_right _ _
  have bound_monotone_exponent : key_bound D (S.w d) (S.δ d) v ≤ M ^ 14 := by
    unfold key_bound
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (pair_sup D (S.w d) v * cross_pair_norm D (S.w d) v) ^ 7 ≤ (M * M) ^ 7 :=
            pow_le_pow_left' (mul_le_mul' h_e_le_m ((le_value_group_encoding_norm D _ v).trans h_e_le_m)) 7
        _ = M ^ 14 := by rw [← pow_two, ← pow_mul]
    · have h1 : (S.w d (v 0 + v 1) / norm_sup (S.w d) v) ^ 7 ≤ s ^ 5 := by
        calc (S.w d (v 0 + v 1) / norm_sup (S.w d) v) ^ 7 ≤ s ^ 7 := pow_le_pow_left' hx 7
          _ = s ^ 5 * s ^ 2 := by rw [← pow_add]
          _ ≤ s ^ 5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0 + v 1) / norm_sup (S.w d) v) ^ 7 * E ^ 2 / s ^ 5 ≤ M ^ 2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M ^ 2)]
        exact mul_le_mul' h1 (pow_le_pow_left' h_e_le_m 2)
      calc ((S.w d (v 0 + v 1) / norm_sup (S.w d) v) ^ 7 * pair_sup D (S.w d) v ^ 2 / s ^ 5) ^ 7
          ≤ (M ^ 2) ^ 7 := pow_le_pow_left' h2' 7
        _ = M ^ 14 := by rw [← pow_mul]
    · calc (s * pair_sup D (S.w d) v) ^ 6 * J ^ 8 ≤ M ^ 6 * M ^ 8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans h_e_le_m) 6)
              (pow_le_pow_left' theta_transform_law 8)
        _ = M ^ 14 := by rw [← pow_add]
    · exact pow_le_pow_left' theta_transform_law 14
  have h_ideal_restriction_norm : (E * cross_pair_norm D (S.w d) v) ^ 7 ≤ key_bound D (S.w d) (S.δ d) v := by
    unfold key_bound
    exact le_max_of_le_left (le_max_left _ _)
  have coeff_neg_eq_zero : J ^ 14 ≤ key_bound D (S.w d) (S.δ d) v := by
    unfold key_bound
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have h_nonneg_7 : E * cross_pair_norm D (S.w d) v ≠ 0 := mul_ne_zero disc_formula h_det_nonzero
  have norm_nonneg_z : key_bound D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 h_nonneg_7 (le_antisymm (h ▸ h_ideal_restriction_norm) zero_le)
  have omega1_relation : M ≠ 0 := fun h => disc_formula (le_antisymm (h ▸ h_e_le_m) zero_le)
  have h_valuation_le_x_sq : log_cubed_bound (key_bound D (S.w d) (S.δ d) v) = 14 * log_cubed_bound M := by
    have hu1 := le_monotone_value_group_encoding_norm norm_nonneg_z bound_monotone_exponent
    have l_ne_one := le_monotone_value_group_encoding_norm (pow_ne_zero 7 h_nonneg_7) h_ideal_restriction_norm
    rw [valuation_pow_value_group_encoding_norm omega1_relation] at hu1
    rw [valuation_pow_value_group_encoding_norm h_nonneg_7, mul_value_group_encoding_norm disc_formula h_det_nonzero, log_cubed_eq_2] at l_ne_one
    push_cast at hu1 l_ne_one
    by_cases left_kernel_of_one_minus_eps : J = 0
    · have h_one_le_max : M = E := by rw [matrix_def_proof, left_kernel_of_one_minus_eps]; exact max_eq_left zero_le
      rw [h_one_le_max] at hu1 ⊢
      linarith
    · have linear_le_tower := le_monotone_value_group_encoding_norm (pow_ne_zero 14 left_kernel_of_one_minus_eps) coeff_neg_eq_zero
      rw [valuation_pow_value_group_encoding_norm left_kernel_of_one_minus_eps] at linear_le_tower
      push_cast at linear_le_tower
      rw [matrix_def_proof, valuation_max_value_group_encoding_norm disc_formula left_kernel_of_one_minus_eps] at hu1 ⊢
      rcases le_total (log_cubed_bound E) (log_cubed_bound J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have h_max_pos : max (pair_sup D S.base_valuation v) (product_weight D S.base_valuation S.δ0 v) ≠ 0 := fun h =>
    h_e_eq_zero (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [h_valuation_le_x_sq, h_matrix_eq, valuation_pow_value_group_encoding_norm h_max_pos, ← hC]
  push_cast
  ring


def embed_real_to_gamma (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def gamma_log_roundtrip (γ : Γ) : Γ := if γ = 0 then 0 else embed_real_to_gamma (log_cubed_bound γ)

theorem log_of_multiplicative_lex (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [log_cubed_bound]

theorem second_component_of_multiplicative_lex (x : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [valuation_int_part]

theorem log_of_embed_real (r : ℝ) : log_cubed_bound (embed_real_to_gamma r) = r := by
  simp [embed_real_to_gamma, log_of_multiplicative_lex]

theorem embed_real_ne_zero_value_group_encoding_norm (r : ℝ) : embed_real_to_gamma r ≠ 0 := by
  simp [embed_real_to_gamma]

theorem embed_real_additive (r s : ℝ) :
    embed_real_to_gamma (r + s) = embed_real_to_gamma r * embed_real_to_gamma s := by
  simp only [embed_real_to_gamma, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem embed_real_monotone {r s : ℝ} (h : r ≤ s) : embed_real_to_gamma r ≤ embed_real_to_gamma s := by
  simp only [embed_real_to_gamma, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl

theorem log_mul_eq_add_value_group_encoding_norm {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [log_of_multiplicative_lex, toAdd_mul]
  rfl

theorem log_monotone_value_group_encoding_norm {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : log_cubed_bound a ≤ log_cubed_bound b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_of_multiplicative_lex]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem exp_log_eq_self {a : Γ} (ha : a ≠ 0) (h0 : valuation_int_part a = 0) : a = embed_real_to_gamma (log_cubed_bound a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [second_component_of_multiplicative_lex] at h0
  simp only [embed_real_to_gamma, log_of_multiplicative_lex, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega

theorem log_zero_eq_zero : gamma_log_roundtrip 0 = 0 := by simp [gamma_log_roundtrip]

theorem log_eq_exp_log {a : Γ} (ha : a ≠ 0) : gamma_log_roundtrip a = embed_real_to_gamma (log_cubed_bound a) := by
  simp [gamma_log_roundtrip, ha]

theorem log_of_log_eq_log (a : Γ) : log_cubed_bound (gamma_log_roundtrip a) = log_cubed_bound a := by
  by_cases ha : a = 0
  · simp [ha, log_zero_eq_zero]
  · rw [log_eq_exp_log ha, log_of_embed_real]

theorem log_eq_self_of_in_range {a : Γ} (h0 : valuation_int_part a = 0) : gamma_log_roundtrip a = a := by
  by_cases ha : a = 0
  · simp [ha, log_zero_eq_zero]
  · rw [log_eq_exp_log ha, ← exp_log_eq_self ha h0]

def log_mul_hom : Γ →*₀ Γ where
  toFun := gamma_log_roundtrip
  map_zero' := log_zero_eq_zero
  map_one' := by
    rw [log_eq_exp_log one_ne_zero]
    have : log_cubed_bound (1 : Γ) = 0 := by
      have h := log_mul_eq_add_value_group_encoding_norm (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, log_zero_eq_zero]
    by_cases hb : b = 0
    · simp [hb, log_zero_eq_zero]
    rw [log_eq_exp_log ha, log_eq_exp_log hb, log_eq_exp_log (mul_ne_zero ha hb),
      log_mul_eq_add_value_group_encoding_norm ha hb, embed_real_additive]

theorem log_mul_hom_coe (a : Γ) : log_mul_hom a = gamma_log_roundtrip a := rfl

theorem gamma_log_roundtrip_monotone : Monotone gamma_log_roundtrip := by
  intro a b h
  by_cases ha : a = 0
  · simp [ha, log_zero_eq_zero]
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [log_eq_exp_log ha, log_eq_exp_log hb]
  exact embed_real_monotone (log_monotone_value_group_encoding_norm ha h)

theorem log_max (a b : Γ) :
    gamma_log_roundtrip (max a b) = max (gamma_log_roundtrip a) (gamma_log_roundtrip b) :=
  gamma_log_roundtrip_monotone.map_max

theorem log_min (a b : Γ) :
    gamma_log_roundtrip (min a b) = min (gamma_log_roundtrip a) (gamma_log_roundtrip b) :=
  gamma_log_roundtrip_monotone.map_min

theorem log_div_2 (a b : Γ) :
    gamma_log_roundtrip (a / b) = gamma_log_roundtrip a / gamma_log_roundtrip b :=
  map_div₀ log_mul_hom a b

theorem log_mul_2 (a b : Γ) :
    gamma_log_roundtrip (a * b) = gamma_log_roundtrip a * gamma_log_roundtrip b :=
  map_mul log_mul_hom a b

theorem log_pow_2 (a : Γ) (n : ℕ) : gamma_log_roundtrip (a ^ n) = gamma_log_roundtrip a ^ n :=
  map_pow log_mul_hom a n

theorem log_finset_sup {ι : Type} (s : Finset ι) (f : ι → Γ) :
    gamma_log_roundtrip (s.sup f) = s.sup fun i => gamma_log_roundtrip (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ gamma_log_roundtrip_monotone (by
    show gamma_log_roundtrip ⊥ = ⊥
    exact log_zero_eq_zero)

theorem log_inj_on_same_log {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a = log_cubed_bound b) :
    gamma_log_roundtrip a = gamma_log_roundtrip b := by
  rw [log_eq_exp_log ha, log_eq_exp_log hb, h]

theorem w_of_dir_eq_w_of {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) : gamma_log_roundtrip (S.w d g) = S.base_valuation g := by
  by_cases hg : g = 0
  · simp [hg, log_zero_eq_zero]
  have h1 : S.w d g ≠ 0 := by simpa using hg
  have h2 : S.base_valuation g ≠ 0 := by simpa using hg
  rw [log_eq_exp_log h1, S.size d g, ← exp_log_eq_self h2 (S.valuation_int_zero g)]

theorem w_of_idempotent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) : gamma_log_roundtrip (S.base_valuation g) = S.base_valuation g :=
  log_eq_self_of_in_range (S.valuation_int_zero g)

theorem eq_4_x {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, gamma_log_roundtrip (w' g) = w g) (v : Fin 4 → F) : gamma_log_roundtrip (norm_sup w' v) = norm_sup w v := by
  unfold norm_sup; rw [log_finset_sup]; simp only [hw]

theorem pp_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, gamma_log_roundtrip (w' g) = w g) (v : Fin 4 → F) (i j : Fin 4) :
    gamma_log_roundtrip (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [log_div_2, log_pow_2, hw, eq_4_x hw]

theorem eq_3_x {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, gamma_log_roundtrip (w' g) = w g) (v : Fin 4 → F) :
    gamma_log_roundtrip (pair_sup D w' v) = pair_sup D w v := by
  unfold pair_sup; rw [log_finset_sup]; simp only [pp_eq D hw]

theorem eq_5_x {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, gamma_log_roundtrip (w' g) = w g) (v : Fin 4 → F) :
    gamma_log_roundtrip (cross_pair_norm D w' v) = cross_pair_norm D w v := by
  unfold cross_pair_norm; rw [log_max, pp_eq D hw, pp_eq D hw]

theorem eq_value_group_encoding_norm_2 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, gamma_log_roundtrip (w' g) = w g) (v : Fin 4 → F) : gamma_log_roundtrip (min_pair_ratio w' v) = min_pair_ratio w v := by
  unfold min_pair_ratio
  rw [log_div_2, log_min, log_max, log_max,
    eq_4_x hw]
  simp only [hw]

theorem eq_value_group_encoding_norm_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, gamma_log_roundtrip (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    gamma_log_roundtrip (product_weight D w' δ v) = product_weight D w δ v := by
  unfold product_weight; rw [log_div_2, log_pow_2, hw, eq_4_x hw]

theorem bound_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, gamma_log_roundtrip (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    gamma_log_roundtrip (key_bound D w' δ v) = max (max ((pair_sup D w v * cross_pair_norm D w v) ^ 7)
      (((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7))
      (max ((min_pair_ratio w v * pair_sup D w v) ^ 6 * gamma_log_roundtrip (case_bound D w' δ v) ^ 8)
        (gamma_log_roundtrip (case_bound D w' δ v) ^ 14)) := by
  unfold key_bound
  simp only [log_max, log_pow_2, log_mul_2, log_div_2,
    eq_3_x D hw, eq_5_x D hw, eq_value_group_encoding_norm_2 hw, eq_4_x hw, hw]

theorem mul_le_mul_of_le_right_x {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := by gcongr

theorem mul_le_mul_of_le_left {a b c : Γ} (h : b ≤ c) : b * a ≤ c * a := by gcongr

theorem div_value_group_encoding_norm_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def def_value_group_encoding_norm_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y : F) : F := δ x / x * (D y / y) - δ y / y * (D x / x)

def def_value_group_encoding_norm_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y z : F) : F :=
  (def_value_group_encoding_norm_2 D δ x y + def_value_group_encoding_norm_2 D δ y z + def_value_group_encoding_norm_2 D δ z x) / 2

theorem delta_remainder_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : approximation_sequence 2 w δ) {x z : F} (hz : z ≠ 0) :
    w (δ x - x / z * δ z - z * δ (x / z)) ≤ w 2 * w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h

theorem minus_bound_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (delta_symbol_half D δ (x / z) (y / z) - def_value_group_encoding_norm_3 D δ x y z) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (x / z))) (w (derivative_ratio_valuation_dichotomy_main D (y / z))) := by
  set ex := δ x - x / z * δ z - z * δ (x / z) with hex
  set eval_mv_poly_map := δ y - y / z * δ z - z * δ (y / z) with h_vanishing_4
  have key : delta_symbol_half D δ (x / z) (y / z) - def_value_group_encoding_norm_3 D δ x y z =
      (eval_mv_poly_map / y * derivative_ratio_valuation_dichotomy_main D (x / z) - ex / x * derivative_ratio_valuation_dichotomy_main D (y / z)) / 2 := by
    rw [div_value_group_encoding_norm_3 D hx hz, div_value_group_encoding_norm_3 D hy hz, hex, h_vanishing_4]
    unfold delta_symbol_half symbol def_value_group_encoding_norm_3 def_value_group_encoding_norm_2 derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have exists_lift_with_decomposition : w 2 ≠ 0 := by simpa using h2
  have bounded_function_finset : w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact delta_remainder_bound ha hz
  have h_b_le_y : w (eval_mv_poly_map / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact delta_remainder_bound ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (eval_mv_poly_map / y) * w (derivative_ratio_valuation_dichotomy_main D (x / z)) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D (x / z)) := mul_le_mul_of_le_left h_b_le_y
      _ ≤ max (w (derivative_ratio_valuation_dichotomy_main D (x / z))) (w (derivative_ratio_valuation_dichotomy_main D (y / z))) * w 2 := by
        rw [mul_comm]; exact mul_le_mul_of_le_left (le_max_left _ _)
  · calc w (ex / x) * w (derivative_ratio_valuation_dichotomy_main D (y / z)) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D (y / z)) := mul_le_mul_of_le_left bounded_function_finset
      _ ≤ max (w (derivative_ratio_valuation_dichotomy_main D (x / z))) (w (derivative_ratio_valuation_dichotomy_main D (y / z))) * w 2 := by
        rw [mul_comm]; exact mul_le_mul_of_le_left (le_max_right _ _)

theorem additive_map_preserves_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h

theorem additive_map_sum_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : approximation_sequence 2 w δ) (a0 a1 a2 a3 : F) (hs : a0 + a1 + a2 + a3 = 0) (N : Γ)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2 : w a2 ≤ N) (h3 : w a3 ≤ N) :
    w (δ a0 + δ a1 + δ a2 + δ a3) ≤ w 2 * N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0 + a1) a2
  have ratio_bilinear_derivation_difference := ha.add (a0 + a1 + a2) a3
  rw [hs, additive_map_preserves_zero ha] at ratio_bilinear_derivation_difference
  have s1 : w (a0 + a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2 : w (a0 + a1 + a2) ≤ N := Valuation.map_add_le _ s1 h2
  have g23_has_valuation_one : w (δ (a0 + a1) - δ a0 - δ a1) ≤ w 2 * N := e1.trans (mul_le_mul_of_le_right_x (max_le h0 h1))
  have product_le_exponential : w (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) ≤ w 2 * N :=
    e2.trans (mul_le_mul_of_le_right_x (max_le s1 h2))
  have card_le_two_pow_threshold : w (0 - δ (a0 + a1 + a2) - δ a3) ≤ w 2 * N := ratio_bilinear_derivation_difference.trans (mul_le_mul_of_le_right_x (max_le s2 h3))
  have : δ a0 + δ a1 + δ a2 + δ a3 = -((0 - δ (a0 + a1 + a2) - δ a3) +
      (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) + (δ (a0 + a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ card_le_two_pow_threshold product_le_exponential) g23_has_valuation_one

def cyclic_cross_ratio {F : Type} [Field F] (e o : Fin 4 → F) (p q r : Fin 4) : F :=
  ((e p * o q - e q * o p) + (e q * o r - e r * o q) + (e r * o p - e p * o r)) / 2

theorem derivation_cross_ratio_identity_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (p q r : Fin 4) :
    def_value_group_encoding_norm_3 D δ (a p) (a q) (a r) =
      cyclic_cross_ratio (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl

theorem vanishing_sum_orthogonality {F : Type} [Field F] (a e o : Fin 4 → F)
    (hS : a 0 + a 1 + a 2 + a 3 = 0) (hO : a 0 * o 0 + a 1 * o 1 + a 2 * o 2 + a 3 * o 3 = 0) :
    let s := a 0 * e 0 + a 1 * e 1 + a 2 * e 2 + a 3 * e 3
    let T := cyclic_cross_ratio e o
    a 0 * T 0 2 3 + a 1 * T 1 2 3 = s * (o 2 - o 3) / 2 ∧
    a 0 * T 1 0 3 + a 2 * T 1 2 3 = s * (o 3 - o 1) / 2 ∧
    a 2 * T 0 2 3 - a 1 * T 1 0 3 = s * (o 3 - o 0) / 2 ∧
    a 3 * T 0 2 3 - a 1 * T 1 2 0 = s * (o 0 - o 2) / 2 ∧
    a 3 * T 1 0 3 - a 2 * T 1 2 0 = s * (o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, cyclic_cross_ratio]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2 * o 3 - e 3 * o 2) / 2 * hS - (e 2 - e 3) / 2 * hO
  · linear_combination (e 3 * o 1 - e 1 * o 3) / 2 * hS - (e 3 - e 1) / 2 * hO
  · linear_combination (e 3 * o 0 - e 0 * o 3) / 2 * hS - (e 3 - e 0) / 2 * hO
  · linear_combination (e 0 * o 2 - e 2 * o 0) / 2 * hS - (e 0 - e 2) / 2 * hO
  · linear_combination (e 1 * o 0 - e 0 * o 1) / 2 * hS - (e 1 - e 0) / 2 * hO

theorem valuation_ratio_bound_value_group_encoding_norm {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0)
    {am b translated_element_height bounded_degree_condition_witness_weighted_valuation s c : F} {N Ω : Γ} (hN : N ≠ 0) (hm : w am = N) (hb : w b ≤ N)
    (hs : w s ≤ w 2 * N) (hc : w c ≤ Ω) (h : am * translated_element_height = b * bounded_degree_condition_witness_weighted_valuation + s * c / 2) :
    w translated_element_height ≤ max (w bounded_degree_condition_witness_weighted_valuation) Ω := by
  have exists_lift_with_decomposition : w 2 ≠ 0 := by simpa using h2
  have e1 : w (s * c / 2) ≤ N * Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
    calc w s * w c ≤ (w 2 * N) * Ω := by gcongr
      _ = N * Ω * w 2 := by rw [mul_assoc, mul_comm]
  have e2 : N * w translated_element_height ≤ N * max (w bounded_degree_condition_witness_weighted_valuation) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul_of_le_left hb).trans (mul_le_mul_of_le_right_x (le_max_left _ _))
    · exact e1.trans (mul_le_mul_of_le_right_x (le_max_right _ _))
  calc w translated_element_height = N⁻¹ * (N * w translated_element_height) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹ * (N * max (w bounded_degree_condition_witness_weighted_valuation) Ω) := mul_le_mul_of_le_right_x e2
    _ = max (w bounded_degree_condition_witness_weighted_valuation) Ω := by rw [inv_mul_cancel_left₀ hN]

theorem power_seventh_bound {P N E Ω x y : Γ} (sym_implies : P * Ω ^ 7 / N ≤ E) (h : x ≤ max y Ω) :
    P * x ^ 7 / N ≤ max (P * y ^ 7 / N) E := by
  have hm : Monotone fun t : Γ => P * t ^ 7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P * x ^ 7 / N ≤ P * (max y Ω) ^ 7 / N := hm h
    _ = max (P * y ^ 7 / N) (P * Ω ^ 7 / N) := hm.map_max
    _ ≤ max (P * y ^ 7 / N) E := max_le_max le_rfl sym_implies

theorem max_sup_equivalence {P N E Ω delta_ratio_over_lam : Γ} (j : Fin 4 → Γ) (sym_implies : P * Ω ^ 7 / N ≤ E)
    (h1 : ∀ k, j k ≤ max delta_ratio_over_lam Ω) (h2 : ∃ m, delta_ratio_over_lam ≤ max (j m) Ω) :
    max E (P * delta_ratio_over_lam ^ 7 / N) = max E (Finset.univ.sup fun k => P * j k ^ 7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (power_seventh_bound sym_implies hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P * j k ^ 7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (power_seventh_bound sym_implies (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem max_transitivity {a b c Ω : Γ} (h1 : a ≤ max b Ω) (h2 : b ≤ max c Ω) : a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem norm_permutation_invariance {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_permuted_index_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    product_weight D w δ (u ∘ σ) = w (∏ i, u i) * w (delta_symbol_half D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 7 /
      norm_sup w u ^ 4 := by
  unfold product_weight
  rw [norm_permutation_invariance, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]

theorem norm_nonvanishing {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) : norm_sup w u ≠ 0 := by
  have h : w (u 0) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using kernel_nonzero_3 0 : w (u 0) ≠ 0) (le_antisymm h (by simp))

theorem valuation_le_norm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem derivation_sup_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    w (∏ i, u i) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2))) ^ 7 /
      norm_sup w u ^ 4 ≤ pair_sup D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy : x = y
  · subst hxy
    simp [derivative_ratio_valuation_dichotomy_main, div_self (kernel_nonzero_3 x)]
  have hN := norm_nonvanishing w u kernel_nonzero_3
  have hpp : pp D w u x y ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have H_product_rule : w (∏ i, u i) ≤ w (u x) * w (u y) * norm_sup w u ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine mul_le_mul_of_le_right_x ?_
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => valuation_le_norm w u i
  have hN2 : norm_sup w u ^ 2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i) * w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ^ 7 * norm_sup w u ^ 2
      ≤ w (u x) * w (u y) * norm_sup w u ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ^ 7 * norm_sup w u ^ 2 := by
        gcongr
    _ = w (u x) * w (u y) * w (derivative_ratio_valuation_dichotomy_main D (u x / u y)) ^ 7 * norm_sup w u ^ 4 := by
        rw [show norm_sup w u ^ 4 = norm_sup w u ^ 2 * norm_sup w u ^ 2 by rw [← pow_add]]
        ac_rfl

theorem swap_sup_max_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (i : Fin 3) (hm : w (good_tuple_drop i u 2) = norm_sup w u) :
    max (pair_sup D w u) (product_weight D w δ (swap_last_two (good_tuple_drop i u))) =
      max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) := by
  have kernel_nonzero_3 := hu.ne
  have hN := norm_nonvanishing w u kernel_nonzero_3
  set Ω := Finset.univ.sup fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) with sym_implies
  have aeval_homogeneous_scaling_span_integrality_transcendence := derivation_sup_bound D w u kernel_nonzero_3
  rw [← sym_implies] at aeval_homogeneous_scaling_span_integrality_transcendence
  have hS : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e : Fin 4 → F := fun i => δ (u i) / u i with he
  set o : Fin 4 → F := fun i => D (u i) / u i with ho
  have hO : u 0 * o 0 + u 1 * o 1 + u 2 * o 2 + u 3 * o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (kernel_nonzero_3 _)]; exact hDs
  have hs : w (u 0 * e 0 + u 1 * e 1 + u 2 * e 2 + u 3 * e 3) ≤ w 2 * norm_sup w u := by
    simp only [he, mul_div_cancel₀ _ (kernel_nonzero_3 _)]
    exact additive_map_sum_bound ha _ _ _ _ hS _ (valuation_le_norm w u 0) (valuation_le_norm w u 1)
      (valuation_le_norm w u 2) (valuation_le_norm w u 3)
  have hc := vanishing_sum_orthogonality u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩ := hc
  have h_diff_bound_2 : ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [div_value_group_encoding_norm_3 D (kernel_nonzero_3 p) (kernel_nonzero_3 q)] at this
    exact this
  have key : ∀ p q r, w (delta_symbol_half D δ (u p / u r) (u q / u r)) ≤ max (w (cyclic_cross_ratio e o p q r)) Ω ∧
      w (cyclic_cross_ratio e o p q r) ≤ max (w (delta_symbol_half D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb : w (delta_symbol_half D δ (u p / u r) (u q / u r) - cyclic_cross_ratio e o p q r) ≤ Ω :=
      (minus_bound_value_group_encoding_norm D ha h2 (kernel_nonzero_3 p) (kernel_nonzero_3 q) (kernel_nonzero_3 r)).trans (max_le
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (delta_symbol_half D δ (u p / u r) (u q / u r))
          = w (cyclic_cross_ratio e o p q r +
              (delta_symbol_half D δ (u p / u r) (u q / u r) - cyclic_cross_ratio e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (cyclic_cross_ratio e o p q r)
          = w (delta_symbol_half D δ (u p / u r) (u q / u r) -
              (delta_symbol_half D δ (u p / u r) (u q / u r) - cyclic_cross_ratio e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl : ∀ k, w (u k) ≤ norm_sup w u := valuation_le_norm w u
  have hln : ∀ k, w (-u k) ≤ norm_sup w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j : Fin 4 → Γ := fun k => w (delta_symbol_half D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup : (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i) * j k ^ 7 / norm_sup w u ^ 4 := by
    congr 1; funext k; rw [derivation_permuted_index_formula]
  rw [hsup]
  have ring_int_embedding : j 0 = w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have aeval_ring_hom_transcendence_composite_result : j 1 = w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have j_cusp_form_discriminant_decay : j 2 = w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have h_main_implication : j 3 = w (delta_symbol_half D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have norm_le_max_norm_sub : cyclic_cross_ratio e o 3 0 1 = -cyclic_cross_ratio e o 1 0 3 := by
    unfold cyclic_cross_ratio; ring
  have f_j_in_trivial_submodule : cyclic_cross_ratio e o 3 0 2 = cyclic_cross_ratio e o 0 2 3 := by
    unfold cyclic_cross_ratio; ring
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = norm_sup w u := by simpa [good_tuple_drop] using hm
    have hA : swap_last_two (good_tuple_drop 0 u) =
        u ∘ ⇑((Equiv.swap (0 : Fin 4) 2     * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [swap_last_two, good_tuple_drop, Equiv.swap_apply_of_ne_of_ne]
    have comap_eq_p : product_weight D w δ (swap_last_two (good_tuple_drop 0 u)) =
        w (∏ i, u i) * w (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / norm_sup w u ^ 4 := by
      rw [hA, derivation_permuted_index_formula]; rfl
    rw [comap_eq_p]
    have t0 := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio  e o 1 2 3) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_diff_bound_2 3 1) (by linear_combination c2)
    have t1 := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio  e o 0 2 3) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_diff_bound_2 3 0) (by linear_combination matrix_divisibility_implies_subspace_preservation)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio e o 1 2 0) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_diff_bound_2 0 1) (by linear_combination -shifted_cl_index)
    have threshold_k := key 3 0 1
    rw [norm_le_max_norm_sub, Valuation.map_neg] at threshold_k
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [ring_int_embedding]; exact max_transitivity (max_transitivity (key 1 2 3).1 t0) threshold_k.2
      · rw [aeval_ring_hom_transcendence_composite_result]; exact max_transitivity (max_transitivity (key 0 2 3).1 t1) threshold_k.2
      · rw [j_cusp_form_discriminant_decay]; exact max_transitivity (key 1 0 3).1 threshold_k.2
      · rw [h_main_implication]; exact max_transitivity (max_transitivity (key 1 2 0).1 bound_on_bind_one_pow_lie_lattice_entry_bounds) threshold_k.2
    refine max_sup_equivalence j aeval_homogeneous_scaling_span_integrality_transcendence (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [j_cusp_form_discriminant_decay]; exact max_transitivity threshold_k.1 (key 1 0 3).2
  · have hm' : w (u 1) = norm_sup w u := by simpa [good_tuple_drop] using hm
    have hA : swap_last_two (good_tuple_drop 1 u) = u ∘ ⇑((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 *
        Equiv.swap (3 : Fin 4) 2 : Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [swap_last_two, good_tuple_drop, Equiv.swap_apply_of_ne_of_ne]
    have comap_eq_p : product_weight D w δ (swap_last_two (good_tuple_drop 1 u)) =
        w (∏ i, u i) * w (delta_symbol_half D δ (u 3 / u 2) (u 0 / u 2)) ^ 7 / norm_sup w u ^ 4 := by
      rw [hA, derivation_permuted_index_formula]; rfl
    rw [comap_eq_p]
    have t0 := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio  e o 1 2 3) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 0 2 3)
      h2 hN hm' (hln 0) hs (h_diff_bound_2 2 3) (by linear_combination c1)
    have t2 := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio  e o 1 0 3) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 0 2 3)
      h2 hN hm' (hl 2) hs (h_diff_bound_2 0 3) (by linear_combination -matrix_divisibility_implies_subspace_preservation)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio e o 1 2 0) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 0 2 3)
      h2 hN hm' (hl 3) hs (h_diff_bound_2 2 0) (by linear_combination -four_element_fin_vector)
    have threshold_k := key 3 0 2
    rw [f_j_in_trivial_submodule] at threshold_k
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (delta_symbol_half D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [ring_int_embedding]; exact max_transitivity (max_transitivity (key 1 2 3).1 t0) threshold_k.2
      · rw [aeval_ring_hom_transcendence_composite_result]; exact max_transitivity (key 0 2 3).1 threshold_k.2
      · rw [j_cusp_form_discriminant_decay]; exact max_transitivity (max_transitivity (key 1 0 3).1 t2) threshold_k.2
      · rw [h_main_implication]; exact max_transitivity (max_transitivity (key 1 2 0).1 bound_on_bind_one_pow_lie_lattice_entry_bounds) threshold_k.2
    refine max_sup_equivalence j aeval_homogeneous_scaling_span_integrality_transcendence (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [aeval_ring_hom_transcendence_composite_result]; exact max_transitivity threshold_k.1 (key 0 2 3).2
  · have hm' : w (u 2) = norm_sup w u := by simpa [good_tuple_drop, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA : swap_last_two (good_tuple_drop 2 u) = u ∘ ⇑(Equiv.swap (0 : Fin 4) 2) := by
      funext x; fin_cases x <;> simp [swap_last_two, good_tuple_drop, Equiv.swap_apply_of_ne_of_ne]
    have comap_eq_p : product_weight D w δ (swap_last_two (good_tuple_drop 2 u)) =
        w (∏ i, u i) * w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / norm_sup w u ^ 4 := by
      rw [hA, derivation_permuted_index_formula]; rfl
    rw [comap_eq_p]
    have t0 := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio  e o 1 2 3) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 1 0 3)
      h2 hN hm' (hln 0) hs (h_diff_bound_2 3 1) (by linear_combination c2)
    have t1 := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio  e o 0 2 3) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 1 0 3)
      h2 hN hm' (hl 1) hs (h_diff_bound_2 3 0) (by linear_combination matrix_divisibility_implies_subspace_preservation)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := valuation_ratio_bound_value_group_encoding_norm (translated_element_height := cyclic_cross_ratio e o 1 2 0) (bounded_degree_condition_witness_weighted_valuation := cyclic_cross_ratio e o 1 0 3)
      h2 hN hm' (hl 3) hs (h_diff_bound_2 0 1) (by linear_combination -shifted_cl_index)
    have threshold_k := key 1 0 3
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [ring_int_embedding]; exact max_transitivity (max_transitivity (key 1 2 3).1 t0) threshold_k.2
      · rw [aeval_ring_hom_transcendence_composite_result]; exact max_transitivity (max_transitivity (key 0 2 3).1 t1) threshold_k.2
      · rw [j_cusp_form_discriminant_decay]; exact le_max_left _ _
      · rw [h_main_implication]; exact max_transitivity (max_transitivity (key 1 2 0).1 bound_on_bind_one_pow_lie_lattice_entry_bounds) threshold_k.2
    refine max_sup_equivalence j aeval_homogeneous_scaling_span_integrality_transcendence (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [j_cusp_form_discriminant_decay]; exact le_max_left _ _

theorem ratio_seventh_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (y * x * derivative_ratio_valuation_dichotomy_main D (y / x) ^ 7) = w (x * y * derivative_ratio_valuation_dichotomy_main D (x / y) ^ 7) := by
  rw [div_value_group_encoding_norm_3 D hy hx, div_value_group_encoding_norm_3 D hx hy,
    show derivative_ratio_valuation_dichotomy_main D y - derivative_ratio_valuation_dichotomy_main D x = -(derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y) by ring, mul_comm y x, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]

theorem valuation_bound_four_term_split {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x0 x1 C0prime_lower_bound n0_cubed_le_n : F) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : C0prime_lower_bound ≠ 0) (h3 : n0_cubed_le_n ≠ 0)
    (hs : x0 + x1 + C0prime_lower_bound + n0_cubed_le_n = 0) (hD : D x0 + D x1 + D C0prime_lower_bound + D n0_cubed_le_n = 0) (N : Γ) (hN : N ≠ 0)
    (hb : w (x0 + x1) = N) (l1 : w x1 ≤ N) (height_2_decomposition : w C0prime_lower_bound ≤ N) (height_2_forces_zero : w n0_cubed_le_n ≤ N) :
    w (x0 * C0prime_lower_bound * derivative_ratio_valuation_dichotomy_main D (x0 / C0prime_lower_bound) ^ 7) ≤
      max (w (x0 * x1 * derivative_ratio_valuation_dichotomy_main D (x0 / x1) ^ 7)) (w (C0prime_lower_bound * n0_cubed_le_n * derivative_ratio_valuation_dichotomy_main D (C0prime_lower_bound / n0_cubed_le_n) ^ 7)) := by
  rw [div_value_group_encoding_norm_3 D h0 h2, div_value_group_encoding_norm_3 D h0 h1, div_value_group_encoding_norm_3 D h2 h3]
  have key : (x0 + x1) * (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound) =
      x1 * (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D x1) + n0_cubed_le_n * (derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound - derivative_ratio_valuation_dichotomy_main D n0_cubed_le_n) := by
    unfold derivative_ratio_valuation_dichotomy_main
    have ratio_bilinear_derivation_difference : n0_cubed_le_n = -(x0 + x1 + C0prime_lower_bound) := by linear_combination hs
    have scaled_product_param : D n0_cubed_le_n = -(D x0 + D x1 + D C0prime_lower_bound) := by linear_combination hD
    rw [scaled_product_param]
    field_simp
    rw [ratio_bilinear_derivation_difference]
    ring
  set A := w x1 * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D x1)
  set B := w n0_cubed_le_n * w (derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound - derivative_ratio_valuation_dichotomy_main D n0_cubed_le_n)
  have hk : N * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have h_ratio_bound_2 : N ^ 7 * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound) ^ 7 ≤ max (A ^ 7) (B ^ 7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA : w x0 * w C0prime_lower_bound * A ^ 7 ≤ N ^ 7 * (w x0 * w x1 * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D x1) ^ 7) := by
    have : w C0prime_lower_bound * w x1 ^ 6 ≤ N ^ 7 := by
      calc w C0prime_lower_bound * w x1 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w C0prime_lower_bound * A ^ 7 = (w C0prime_lower_bound * w x1 ^ 6) * (w x0 * w x1 * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D x1) ^ 7) := by
          simp only [A, mul_pow]; rw [show w x1 ^ 7 = w x1 ^ 6 * w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB : w x0 * w C0prime_lower_bound * B ^ 7 ≤ N ^ 7 * (w C0prime_lower_bound * w n0_cubed_le_n * w (derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound - derivative_ratio_valuation_dichotomy_main D n0_cubed_le_n) ^ 7) := by
    have : w x0 * w n0_cubed_le_n ^ 6 ≤ N ^ 7 := by
      have relative_measure_of_cell_submodule : w x0 ≤ N := by
        have : x0 = (x0 + x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0 * w n0_cubed_le_n ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w C0prime_lower_bound * B ^ 7 = (w x0 * w n0_cubed_le_n ^ 6) * (w C0prime_lower_bound * w n0_cubed_le_n * w (derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound - derivative_ratio_valuation_dichotomy_main D n0_cubed_le_n) ^ 7) := by
          simp only [B, mul_pow]; rw [show w n0_cubed_le_n ^ 7 = w n0_cubed_le_n ^ 6 * w n0_cubed_le_n from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have field_extension_transfer : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main : N ^ 7 * (w x0 * w C0prime_lower_bound * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound) ^ 7) ≤
      N ^ 7 * max (w x0 * w x1 * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D x1) ^ 7)
        (w C0prime_lower_bound * w n0_cubed_le_n * w (derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound - derivative_ratio_valuation_dichotomy_main D n0_cubed_le_n) ^ 7) := by
    calc N ^ 7 * (w x0 * w C0prime_lower_bound * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound) ^ 7)
        = w x0 * w C0prime_lower_bound * (N ^ 7 * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound) ^ 7) := by ac_rfl
      _ ≤ w x0 * w C0prime_lower_bound * max (A ^ 7) (B ^ 7) := mul_le_mul_of_le_right_x h_ratio_bound_2
      _ = max (w x0 * w C0prime_lower_bound * A ^ 7) (w x0 * w C0prime_lower_bound * B ^ 7) :=
          (show Monotone fun t : Γ => w x0 * w C0prime_lower_bound * t from fun a b h => mul_le_mul_of_le_right_x h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t : Γ => N ^ 7 * t from fun a b h => mul_le_mul_of_le_right_x h).map_max]
        exact max_le_max hA hB
  calc _ = (N ^ 7)⁻¹ * (N ^ 7 * (w x0 * w C0prime_lower_bound * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound) ^ 7)) := by
        rw [inv_mul_cancel_left₀ field_extension_transfer]
    _ ≤ (N ^ 7)⁻¹ * (N ^ 7 * max (w x0 * w x1 * w (derivative_ratio_valuation_dichotomy_main D x0 - derivative_ratio_valuation_dichotomy_main D x1) ^ 7)
          (w C0prime_lower_bound * w n0_cubed_le_n * w (derivative_ratio_valuation_dichotomy_main D C0prime_lower_bound - derivative_ratio_valuation_dichotomy_main D n0_cubed_le_n) ^ 7)) := mul_le_mul_of_le_right_x main
    _ = _ := by rw [inv_mul_cancel_left₀ field_extension_transfer]

theorem pair_sum_valuation_strict_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (h : cross_pair_norm D w v < pair_sup D w v) :
    w (v 0 + v 1) < norm_sup w v := by
  by_contra hc
  rw [not_lt] at hc
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hN := norm_nonvanishing w v kernel_nonzero_3
  have hb : w (v 0 + v 1) = norm_sup w v :=
    le_antisymm (Valuation.map_add_le _ (valuation_le_norm w v 0) (valuation_le_norm w v 1)) hc
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := valuation_le_norm w v
  set W : Fin 4 → Fin 4 → Γ := fun i j => w (v i * v j * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have cross_term_matrix : ∀ i j, W j i = W i j := fun i j => ratio_seventh_symmetry D w (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  have hd : ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (kernel_nonzero_3 i), derivative_ratio_valuation_dichotomy_main]
  have h_upper_unipotent_apply : W 0 1 ≤ M := le_max_left _ _
  have h_log_sum_two_three : W 2 3 ≤ M := le_max_right _ _
  have h_in_lattice : W 0 2 ≤ M :=
    valuation_bound_four_term_split D w _ _ _ _ (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have h_product_set_component : W 0 3 ≤ M := by
    have := valuation_bound_four_term_split D w _ _ _ _ (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 3) (kernel_nonzero_3 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 3 / v 2) ^ 7) = W 2 3 from cross_term_matrix 2 3] at this
  have hb' : w (v 1 + v 0) = norm_sup w v := by rw [add_comm]; exact hb
  have h_pow_le_7 : W 1 2 ≤ M := by
    have := valuation_bound_four_term_split D w _ _ _ _ (kernel_nonzero_3 1) (kernel_nonzero_3 0) (kernel_nonzero_3 2) (kernel_nonzero_3 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1 * v 0 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 0) ^ 7) = W 0 1 from cross_term_matrix 0 1] at this
  have h_lattice_component : W 1 3 ≤ M := by
    have := valuation_bound_four_term_split D w _ _ _ _ (kernel_nonzero_3 1) (kernel_nonzero_3 0) (kernel_nonzero_3 3) (kernel_nonzero_3 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1 * v 0 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 0) ^ 7) = W 0 1 from cross_term_matrix 0 1,
      show w (v 3 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 3 / v 2) ^ 7) = W 2 3 from cross_term_matrix 2 3] at this
  have all : ∀ i j, W i j ≤ M := by
    intro i j
    have fin_four_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := fin_four_cases i
    all_goals obtain rfl | rfl | rfl | rfl := fin_four_cases j
    exacts [hd 0, h_upper_unipotent_apply, h_in_lattice, h_product_set_component, (cross_term_matrix 0 1).symm ▸ h_upper_unipotent_apply, hd 1, h_pow_le_7, h_lattice_component, (cross_term_matrix 0 2) ▸ h_in_lattice,
      (cross_term_matrix 1 2) ▸ h_pow_le_7, hd 2, h_log_sum_two_three, (cross_term_matrix 0 3) ▸ h_product_set_component, (cross_term_matrix 1 3) ▸ h_lattice_component, (cross_term_matrix 2 3).symm ▸ h_log_sum_two_three, hd 3]
  have hep : pair_sup D w v ≤ cross_pair_norm D w v := by
    unfold pair_sup
    refine Finset.sup_le fun c _ => ?_
    unfold cross_pair_norm pp
    have hmono : Monotone fun t : Γ => t / norm_sup w v ^ 2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)

theorem ordered_gamma_power_inequality {N m x a c : Γ} (hN : N ≠ 0) (hmN : m ≤ N) (hx : x ≤ m)
    (hc : N * c ≤ x * a) : N * (N * N * c ^ 7) ≤ m * (x * N * a ^ 7) := by
  have e1 : N * (N * N * c ^ 7) = N ^ 3 * c ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (N * c) ^ 7 = N ^ 4 * (N ^ 3 * c ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have ratio_bilinear_derivation_difference : (x * a) ^ 7 = x ^ 6 * (x * a ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have bounded_rational_projection_from_linear_map : N ^ 5 * m * (x * a ^ 7) = N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [show N ^ 5 = N ^ 4 * N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have reduction_coordinate_height_dichotomy : x ^ 6 ≤ N ^ 5 * m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact mul_le_mul_of_le_left (pow_le_pow_left' hmN 5)
  have key : N ^ 4 * (N ^ 3 * c ^ 7) ≤ N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [← e2, ← bounded_rational_projection_from_linear_map]
    exact (pow_le_pow_left' hc 7).trans (ratio_bilinear_derivation_difference.le.trans (mul_le_mul_of_le_left reduction_coordinate_height_dichotomy))
  have ideal_power_membership_2 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N ^ 3 * c ^ 7 = (N ^ 4)⁻¹ * (N ^ 4 * (N ^ 3 * c ^ 7)) := by rw [inv_mul_cancel_left₀ ideal_power_membership_2]
    _ ≤ (N ^ 4)⁻¹ * (N ^ 4 * (m * (x * N * a ^ 7))) := mul_le_mul_of_le_right_x      key
    _ = m * (x * N * a ^ 7) := by rw [inv_mul_cancel_left₀ ideal_power_membership_2]

theorem valuation_index_equals_one_under_conditions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (h2 : w (v 2) = norm_sup w v)
    (h3 : w (v 3) = norm_sup w v) (hep : pair_sup D w v ≠ 0) (hz : ¬ cross_pair_norm D w v < pair_sup D w v) : min_pair_ratio w v = 1 := by
  have kernel_nonzero_3 := boolean_component_weight.ne
  have hN := norm_nonvanishing w v kernel_nonzero_3
  set N := norm_sup w v with card_def_x
  have hl := valuation_le_norm w v
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := boolean_component_weight.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have height_zero_one_bound : max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with h_m_def
    have h_m_lt_card : m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0 : w (v 0) ≤ m := le_max_left _ _
    have m1 : w (v 1) ≤ m := le_max_right _ _
    set a := w (derivative_ratio_valuation_dichotomy_main D (v 0) - derivative_ratio_valuation_dichotomy_main D (v 3))
    set b := w (derivative_ratio_valuation_dichotomy_main D (v 1) - derivative_ratio_valuation_dichotomy_main D (v 3))
    set c := w (derivative_ratio_valuation_dichotomy_main D (v 2) - derivative_ratio_valuation_dichotomy_main D (v 3))
    have h_not_all_large : w (v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ^ 7) ≤ w (v 0) * w (v 1) * max a b ^ 7 := by
      rw [div_value_group_encoding_norm_3 D (kernel_nonzero_3 0) (kernel_nonzero_3 1), map_mul, map_mul, map_pow,
        show derivative_ratio_valuation_dichotomy_main D (v 0) - derivative_ratio_valuation_dichotomy_main D (v 1) = (derivative_ratio_valuation_dichotomy_main D (v 0) - derivative_ratio_valuation_dichotomy_main D (v 3)) - (derivative_ratio_valuation_dichotomy_main D (v 1) - derivative_ratio_valuation_dichotomy_main D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have h_weight_eq_10 : w (v 0 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7) = w (v 0) * N * a ^ 7 := by
      rw [div_value_group_encoding_norm_3 D (kernel_nonzero_3 0) (kernel_nonzero_3 3), map_mul, map_mul, map_pow, h3]
    have weight_eq_prod : w (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7) = w (v 1) * N * b ^ 7 := by
      rw [div_value_group_encoding_norm_3 D (kernel_nonzero_3 1) (kernel_nonzero_3 3), map_mul, map_mul, map_pow, h3]
    have coord_log_growth_eq : w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7) = N * N * c ^ 7 := by
      rw [div_value_group_encoding_norm_3 D (kernel_nonzero_3 2) (kernel_nonzero_3 3), map_mul, map_mul, map_pow, h2, h3]
    have id_comp_algebraMap_eq_algebraMap : v 2 * (derivative_ratio_valuation_dichotomy_main D (v 2) - derivative_ratio_valuation_dichotomy_main D (v 3)) =
        -(v 0 * (derivative_ratio_valuation_dichotomy_main D (v 0) - derivative_ratio_valuation_dichotomy_main D (v 3))) - v 1 * (derivative_ratio_valuation_dichotomy_main D (v 1) - derivative_ratio_valuation_dichotomy_main D (v 3)) := by
      unfold derivative_ratio_valuation_dichotomy_main
      have h_inter_prop : v 3 * (D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (kernel_nonzero_3 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (kernel_nonzero_3 2), mul_div_cancel₀ _ (kernel_nonzero_3 0),
        mul_div_cancel₀ _ (kernel_nonzero_3 1)]
      linear_combination hDs - (D (v 3) / v 3) * hS + h_inter_prop
    have hc : N * c ≤ max (w (v 0) * a) (w (v 1) * b) := by
      rw [← h2, ← map_mul, id_comp_algebraMap_eq_algebraMap]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) ^ 7)) (w (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7))
    have A : N * w (v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ^ 7) ≤ m * X := by
      refine (mul_le_mul_of_le_right_x h_not_all_large).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t : Γ => w (v 0) * w (v 1) * t from
        fun x y h => mul_le_mul_of_le_right_x h).map_max,
        (show Monotone fun t : Γ => N * t from fun x y h => mul_le_mul_of_le_right_x h).map_max,
        (show Monotone fun t : Γ => m * t from fun x y h => mul_le_mul_of_le_right_x h).map_max, h_weight_eq_10, weight_eq_prod]
      refine max_le_max ?_ ?_
      · calc N * (w (v 0) * w (v 1) * a ^ 7) = w (v 1) * (w (v 0) * N * a ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 0) * N * a ^ 7) := mul_le_mul_of_le_left m1
      · calc N * (w (v 0) * w (v 1) * b ^ 7) = w (v 0) * (w (v 1) * N * b ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 1) * N * b ^ 7) := mul_le_mul_of_le_left m0
    have B : N * w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7) ≤ m * X := by
      rw [coord_log_growth_eq]
      rcases le_max_iff.1 hc with h | h
      · refine (ordered_gamma_power_inequality hN h_m_lt_card.le m0 h).trans (mul_le_mul_of_le_right_x ?_)
        rw [← h_weight_eq_10]; exact le_max_left _ _
      · refine (ordered_gamma_power_inequality hN h_m_lt_card.le m1 h).trans (mul_le_mul_of_le_right_x ?_)
        rw [← weight_eq_prod]; exact le_max_right _ _
    have hX : X ≤ pair_sup D w v * N ^ 2 := by
      have h_linear_rel : pp D w v 0 3 ≤ pair_sup D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have dot_product_expand : pp D w v 1 3 ≤ pair_sup D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at h_linear_rel dot_product_expand
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at h_linear_rel dot_product_expand
      exact max_le h_linear_rel dot_product_expand
    have hnn : N * (cross_pair_norm D w v * N ^ 2) ≤ m * (pair_sup D w v * N ^ 2) := by
      unfold cross_pair_norm pp
      rw [show max (w (v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ^ 7) / norm_sup w v ^ 2)
          (w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7) / norm_sup w v ^ 2) * N ^ 2 =
          max (w (v 0 * v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) ^ 7)) (w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7)) by
        rw [(show Monotone fun t : Γ => t * N ^ 2 from fun x y h => mul_le_mul_of_le_left h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t : Γ => N * t from fun x y h => mul_le_mul_of_le_right_x h).map_max]
      exact (max_le A B).trans (mul_le_mul_of_le_right_x hX)
    have hle : pair_sup D w v ≤ cross_pair_norm D w v := not_lt.1 hz
    have implies_euclidean_plane : pair_sup D w v * N ^ 2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have : N * (pair_sup D w v * N ^ 2) ≤ m * (pair_sup D w v * N ^ 2) :=
      (mul_le_mul_of_le_right_x (mul_le_mul_of_le_left hle)).trans hnn
    have mem_adjoin_inverse_eval : N ≤ m := by
      calc N = N * (pair_sup D w v * N ^ 2) * (pair_sup D w v * N ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ implies_euclidean_plane]
        _ ≤ m * (pair_sup D w v * N ^ 2) * (pair_sup D w v * N ^ 2)⁻¹ := mul_le_mul_of_le_left this
        _ = m := by rw [mul_inv_cancel_right₀ implies_euclidean_plane]
    exact absurd h_m_lt_card (not_lt.2 mem_adjoin_inverse_eval)
  unfold min_pair_ratio
  rw [height_zero_one_bound, h2, h3, max_self, min_self, div_self hN]

theorem predicate_invariant_under_permutation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem permutation_invariance_value_group_encoding_norm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [norm_permutation_invariance]; rfl
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem is_swap_composition_value_group_encoding_norm {F : Type} (x : Fin 4 → F) :
    swap_last_two x = x ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [swap_last_two, Equiv.swap_apply_of_ne_of_ne]

theorem nonzero_value_group_encoding_norm_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) : pair_sup D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
  have kernel_nonzero_3 := hu.ne
  have hp : pp D w u i j ≠ 0 := by
    unfold pp
    have hom : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := by
      unfold derivative_ratio_valuation_dichotomy_main; exact div_ne_zero h (div_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j))
    have : w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (norm_nonvanishing w u kernel_nonzero_3))
  have hle : pp D w u i j ≤ pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))

theorem max_valuation_attained_value_group_encoding_norm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ k, w (v k) = norm_sup w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩

theorem valuation_sum_strict_implies_equal {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x = N) (hy : w y ≤ N) (hs : w (x + y) < N) : w y = N := by
  by_contra h
  have hlt : w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs

theorem idempotent_value_group_encoding_norm (a : Γ) : gamma_log_roundtrip (gamma_log_roundtrip a) = gamma_log_roundtrip a := by
  by_cases ha : a = 0
  · simp [ha, log_zero_eq_zero]
  rw [log_eq_exp_log ha, log_eq_exp_log (embed_real_ne_zero_value_group_encoding_norm _), log_of_embed_real]

theorem max_power_simplification (E X B A : Γ) (hBA : B / A ≤ 1) :
    max (max ((E * E) ^ 7) (((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7))
      (max ((1 * E) ^ 6 * X ^ 8) (X ^ 14)) =
      max E X ^ 14 := by
  have hm : max E X ^ 14 = max (E ^ 14) (X ^ 14) := (pow_left_mono 14).map_max
  have e1 : (E * E) ^ 7 = E ^ 14 := by rw [← pow_two, ← pow_mul]
  have t1 : ((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7 ≤ E ^ 14 := by
    rw [one_pow, div_one, show E ^ 14 = (E ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A) ^ 7 * E ^ 2 ≤ 1 * E ^ 2 := mul_le_mul_of_le_left (pow_le_one' hBA 7)
      _ = E ^ 2 := one_mul _
  have t2 : (1 * E) ^ 6 * X ^ 8 ≤ max E X ^ 14 := by
    rw [one_mul, show max E X ^ 14 = max E X ^ 6 * max E X ^ 8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem log_cubed_bound_equality_under_complex_conditions (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, alg_indep_data_algebraic_independence_bounding S t) (zero_character_bounded_denominator : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hq : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : cross_pair_norm D (S.w d) (good_tuple_drop i u) < pair_sup D (S.w d) u) (h0 : ¬ exists_small_pair D S.base_valuation u) (hN : ¬ witt_congruence_pair D (S.w d) (good_tuple_drop i u))
    (hd : S.w d (good_tuple_drop i u 0) ≠ norm_sup (S.w d) (good_tuple_drop i u)) :
    log_cubed_bound (key_bound D (S.w d) (S.δ d) (good_tuple_drop i u)) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u) := by
  set v := good_tuple_drop i u with v_def_x
  have hσ : v = u ∘ ⇑(Equiv.swap (1 : Fin 4) i.succ) := rfl
  have integrality_under_hasse_derivative_property : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v := predicate_invariant_under_permutation hu _
  have h_9 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h_wd_eq := w_of_dir_eq_w_of S d
  have hw0 := w_of_idempotent S
  have poly_range_val : ∀ w : Valuation F Γ, pair_sup D w v = pair_sup D w u := fun w => by
    rw [hσ, permutation_invariance_value_group_encoding_norm]
  have h_norm_sup_eq : ∀ w : Valuation F Γ, norm_sup w v = norm_sup w u := fun w => by
    rw [hσ, norm_permutation_invariance]
  have hE : pair_sup D S.base_valuation u ≠ 0 := nonzero_value_group_encoding_norm_4 D S.base_valuation u hu
  have hjs : case_bound D (S.w d) (S.δ d) v = product_weight D (S.w d) (S.δ d) (swap_last_two v) := by
    unfold case_bound; simp only [hN, hd, ite_false]
  have norm_nonneg_z : ¬ cross_pair_norm D S.base_valuation v < pair_sup D S.base_valuation v := by
    rw [poly_range_val]; exact fun h => h0 ⟨i, h⟩
  have h_extra_28 : cross_pair_norm D (S.w d) v < pair_sup D (S.w d) v := by rw [poly_range_val]; exact hi
  have h_nonneg_le_poly : cross_pair_norm D S.base_valuation v ≤ pair_sup D S.base_valuation v := by
    rw [← eq_5_x D h_wd_eq, ← eq_3_x D h_wd_eq]
    exact gamma_log_roundtrip_monotone h_extra_28.le
  have cone_hypothesis : cross_pair_norm D S.base_valuation v = pair_sup D S.base_valuation v := le_antisymm h_nonneg_le_poly (not_lt.1 norm_nonneg_z)
  have hb := pair_sum_valuation_strict_upper_bound D (S.w d) v integrality_under_hasse_derivative_property h_extra_28
  have hl := valuation_le_norm (S.w d) v
  have cons_le_sum_pairs : S.w d (v 0) < norm_sup (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1 : S.w d (v 1) < norm_sup (S.w d) v := by
    rw [show v 1 = (v 0 + v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb cons_le_sum_pairs)
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := integrality_under_hasse_derivative_property.eq; rwa [Fin.sum_univ_four] at this
  have h23 : S.w d (v 2 + v 3) < norm_sup (S.w d) v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have component_weight : S.w d (v 2) = norm_sup (S.w d) v ∧ S.w d (v 3) = norm_sup (S.w d) v := by
    obtain ⟨k, hk⟩ := max_valuation_attained_value_group_encoding_norm (S.w d) v
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt cons_le_sum_pairs)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, valuation_sum_strict_implies_equal _ hk (hl 3) h23⟩
    · exact ⟨valuation_sum_strict_implies_equal _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have global_presentation_existence_conjecture_trivial : S.base_valuation (v 2) = norm_sup S.base_valuation v := by rw [← h_wd_eq, component_weight.1, eq_4_x h_wd_eq]
  have h_projection : S.base_valuation (v 3) = norm_sup S.base_valuation v := by rw [← h_wd_eq, component_weight.2, eq_4_x h_wd_eq]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation v = 1 :=
    valuation_index_equals_one_under_conditions D S.base_valuation v integrality_under_hasse_derivative_property global_presentation_existence_conjecture_trivial h_projection (by rw [poly_range_val]; exact hE) norm_nonneg_z
  have hBA : S.base_valuation (v 0 + v 1) / norm_sup S.base_valuation v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (norm_nonvanishing _ v integrality_under_hasse_derivative_property.ne)), one_mul]
    exact Valuation.map_add_le _ (valuation_le_norm _ v 0) (valuation_le_norm _ v 1)
  have morphism_evaluation_at_points : gamma_log_roundtrip (key_bound D (S.w d) (S.δ d) v) =
      max (pair_sup D S.base_valuation u) (gamma_log_roundtrip (product_weight D (S.w d) (S.δ d) (swap_last_two v))) ^ 14 := by
    rw [bound_value_group_encoding_norm D h_wd_eq, hjs, eval2_homogeneous_scaling_compatible_embedding_lifting, cone_hypothesis, poly_range_val S.base_valuation]
    exact max_power_simplification _ _ _ _ hBA
  have norm_sup_smooth_eq : ∀ w : Valuation F Γ, pair_sup D w (swap_last_two v) = pair_sup D w u := fun w => by
    rw [is_swap_composition_value_group_encoding_norm, permutation_invariance_value_group_encoding_norm, poly_range_val]
  have hC := max_invariant K F D S d (swap_last_two v)
  rw [norm_sup_smooth_eq, norm_sup_smooth_eq] at hC
  have max_kronecker_bound : max (pair_sup D S.base_valuation u) (gamma_log_roundtrip (product_weight D (S.w d) (S.δ d) (swap_last_two v))) =
      max (pair_sup D S.base_valuation u) (product_weight D S.base_valuation S.δ0 (swap_last_two v)) := by
    have l : gamma_log_roundtrip (max (pair_sup D (S.w d) u) (product_weight D (S.w d) (S.δ d) (swap_last_two v))) =
        max (pair_sup D S.base_valuation u) (gamma_log_roundtrip (product_weight D (S.w d) (S.δ d) (swap_last_two v))) := by
      rw [log_max, eq_3_x D h_wd_eq]
    have r : gamma_log_roundtrip (max (pair_sup D S.base_valuation u) (product_weight D S.base_valuation S.δ0 (swap_last_two v))) =
        max (pair_sup D S.base_valuation u) (product_weight D S.base_valuation S.δ0 (swap_last_two v)) := by
      rw [log_max, eq_3_x D hw0, eq_value_group_encoding_norm_3 D hw0]
    rw [← l, ← r]
    refine log_inj_on_same_log ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (nonzero_value_group_encoding_norm_4 D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have exponential_inverse_for_level_two : S.base_valuation (good_tuple_drop i u 2) = norm_sup S.base_valuation u := by rw [← h_norm_sup_eq]; exact global_presentation_existence_conjecture_trivial
  have left_kernel_of_one_minus_eps := swap_sup_max_identity D S.alpha_idempotent_on_projection h_9 u hu i exponential_inverse_for_level_two
  have h_matrix_eq : total_rank_sum D S.base_valuation S.δ0 u =
      max (pair_sup D S.base_valuation u) (Finset.univ.sup fun k => product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k)) ^ 14 := by
    unfold total_rank_sum; simp only [h0, dif_neg, not_false_eq_true]
  rw [← log_of_log_eq_log (key_bound D (S.w d) (S.δ d) v), morphism_evaluation_at_points, max_kronecker_bound, v_def_x, left_kernel_of_one_minus_eps, h_matrix_eq]

theorem perm_preserves_eighth_power_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem max_valuation_permutation_invariance {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem permutation_invariance_repeat {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [max_valuation_permutation_invariance]; rfl
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

end value_group_encoding_norm

theorem valuation_monotone_map_and_property_z : implies_valuation_invariance_under_perm := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB zero_character_bounded_denominator hq d
  obtain ⟨h_derivation_kernel, h_pow_le_pow_6, hnn⟩ := value_group_encoding_norm.order_two_derivation_weight_bound_and_ordering K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection zero_character_bounded_denominator
  by_cases h_z_nonneg : exists_small_pair D S.base_valuation u
  · obtain ⟨i, hi⟩ := h_z_nonneg
    have integrality_under_hasse_derivative_property := value_group_encoding_norm.perm_preserves_eighth_power_condition hu (Equiv.swap 1 i.succ)
    have norm_nonneg_z : cross_pair_norm D S.base_valuation (good_tuple_drop i u) < pair_sup D S.base_valuation (good_tuple_drop i u) := by
      rw [show good_tuple_drop i u = u ∘ Equiv.swap 1 i.succ from rfl, value_group_encoding_norm.permutation_invariance_repeat]; exact hi
    have h_extra_28 := hnn _ norm_nonneg_z
    have h_has_fderiv_2 : total_rank_sum D (S.w d) (S.δ d) u = key_bound D (S.w d) (S.δ d) (good_tuple_drop i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ integrality_under_hasse_derivative_property (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hq d)).2.2 h_extra_28
    have r_nonneg : total_rank_sum D S.base_valuation S.δ0 u = key_bound D S.base_valuation S.δ0 (good_tuple_drop i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ integrality_under_hasse_derivative_property S.base_valuation S.δ0 q0 h_pow_le_pow_6 S.alpha_idempotent_on_projection zero_character_bounded_denominator).2.2 norm_nonneg_z
    rw [h_has_fderiv_2, r_nonneg]
    by_cases valuation_bound_submodule_2 : witt_congruence_pair D S.base_valuation (good_tuple_drop i u)
    · exact value_group_encoding_norm.invariance_under_branch hA hS K F D _ integrality_under_hasse_derivative_property S q0 q hB zero_character_bounded_denominator hq d norm_nonneg_z h_extra_28 valuation_bound_submodule_2
    by_cases h_det_nonzero : witt_congruence_pair D (S.w d) (good_tuple_drop i u)
    · exact value_group_encoding_norm.equality_of_no_vanishing hA hS K F D _ integrality_under_hasse_derivative_property S q0 q hB zero_character_bounded_denominator hq d norm_nonneg_z h_extra_28 h_det_nonzero valuation_bound_submodule_2
    by_cases hd : S.w d (good_tuple_drop i u 0) = norm_sup (S.w d) (good_tuple_drop i u)
    · exact value_group_encoding_norm.equality_across_derivations hA hS K F D _ integrality_under_hasse_derivative_property S q0 q hB zero_character_bounded_denominator hq d norm_nonneg_z h_extra_28 h_det_nonzero hd
    by_cases h0 : S.base_valuation (good_tuple_drop i u 0) = norm_sup S.base_valuation (good_tuple_drop i u)
    · exact value_group_encoding_norm.equality_of_under_valuation_switch hA hS K F D _ integrality_under_hasse_derivative_property S q0 q hB zero_character_bounded_denominator hq d norm_nonneg_z h_extra_28 h_det_nonzero h0 hd
    · exact value_group_encoding_norm.transformed_valuation_equality_case1_value_group_encoding_norm hA hS K F D _ integrality_under_hasse_derivative_property S q0 q hB zero_character_bounded_denominator hq d norm_nonneg_z h_extra_28 h_det_nonzero h0
  · by_cases h_diff_on_ball : exists_small_pair D (S.w d) u
    · obtain ⟨i, hi⟩ := h_diff_on_ball
      have integrality_under_hasse_derivative_property := value_group_encoding_norm.perm_preserves_eighth_power_condition hu (Equiv.swap 1 i.succ)
      have h_extra_28 : cross_pair_norm D (S.w d) (good_tuple_drop i u) < pair_sup D (S.w d) (good_tuple_drop i u) := by
        rw [show good_tuple_drop i u = u ∘ Equiv.swap 1 i.succ from rfl, value_group_encoding_norm.permutation_invariance_repeat]; exact hi
      have h_has_fderiv_2 : total_rank_sum D (S.w d) (S.δ d) u = key_bound D (S.w d) (S.δ d) (good_tuple_drop i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ integrality_under_hasse_derivative_property (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hq d)).2.2 h_extra_28
      rw [h_has_fderiv_2]
      by_cases hN : witt_congruence_pair D (S.w d) (good_tuple_drop i u)
      · exact value_group_encoding_norm.derivation_symbol_symmetry_bounds hA hS K F D u hu S q0 q hB zero_character_bounded_denominator hq d i hi h_z_nonneg hN
      by_cases hd : S.w d (good_tuple_drop i u 0) = norm_sup (S.w d) (good_tuple_drop i u)
      · exact value_group_encoding_norm.log_value_equality_under_swap hA hS K F D u hu S q0 q hB zero_character_bounded_denominator hq d i hi h_z_nonneg hN hd
      · exact value_group_encoding_norm.log_cubed_bound_equality_under_complex_conditions hA hS K F D u hu S q0 q hB zero_character_bounded_denominator hq d i hi h_z_nonneg hN hd
    · exact value_group_encoding_norm.independence_of_choice hA hS K F D u hu S q0 q hB zero_character_bounded_denominator hq d h_diff_on_ball

end bounded_height_framework.valuation_dichotomy_main
