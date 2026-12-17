import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace valuation_permutation_bound_derivation

theorem max_valuation_upper_bound {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ norm_sup w u := by
  unfold norm_sup
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem max_valuation_attained_valuation_permutation_bound_derivation {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = norm_sup w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold norm_sup; exact h.symm⟩

theorem max_valuation_permutation_invariance {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    norm_sup w (u ∘ σ) = norm_sup w u := by
  apply le_antisymm
  · unfold norm_sup
    exact Finset.sup_le fun i _ => max_valuation_upper_bound w u (σ i)
  · conv_lhs => unfold norm_sup
    refine Finset.sup_le fun i _ => ?_
    have := max_valuation_upper_bound w (u ∘ σ) (σ.symm i)
    simpa using this

theorem zero_sum_four_tuple_two_max_valuations {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (k : Fin 4)
    (hk : w (u k) < norm_sup w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = norm_sup w u ∧ w (u b) = norm_sup w u := by
  obtain ⟨a, ha⟩ := max_valuation_attained_valuation_permutation_bound_derivation w u
  have hak : a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt : ∀ b ∈ Finset.univ.erase a, w (u b) < norm_sup w u := by
    intro b hb
    refine lt_of_le_of_ne (max_valuation_upper_bound w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun h_dim_bound => ?_, ha, hb'⟩
    subst h_dim_bound
    exact absurd hb' (ne_of_lt hk)
  have kernel_nonzero_3 : norm_sup w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w kernel_nonzero_3 hlt
  have heq : u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs

theorem fin4_permutation_extension : ∀ k a b : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide

theorem derivation_zero_sum_permutation_rearrangement {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k : Fin 4) :
    ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ solution_form D w δ q (u ∘ σ) E := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ witt_congruence_pair D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have h_int_exists : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i (u ∘ σ)) := by
    intro σ hσ i
    have h0 : ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk : w (u k) = norm_sup w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨h_int_exists _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [max_valuation_permutation_invariance, hk]
  · have hlt : w (u k) < norm_sup w u := lt_of_le_of_ne (max_valuation_upper_bound w u k) hk
    obtain ⟨a, b, hab, hak, h_dim_bound, ha, hb⟩ := zero_sum_four_tuple_two_max_valuations w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := fin4_permutation_extension k a b hab hak h_dim_bound
    refine ⟨σ, _, h0, Or.inr ⟨h_int_exists σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [max_valuation_permutation_invariance, h0, h2, h3, ha, hb, hlt]

theorem valuation_bound_implies_permutation_existence (h : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ∀ E, solution_form D w δ q u E →
    valuation_lt_r w u E ≤ total_rank_sum D w δ u ∧ ∀ (σ : Equiv.Perm (Fin 4)) E', σ 0 = 0 → solution_form D w δ q (u ∘ σ) E' →
      valuation_lt_r w u (E - E') ≤ w 2 ^ 49 * total_rank_sum D w δ u) : implies_permutation_existence_and_bound := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => derivation_zero_sum_permutation_rearrangement D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩

theorem perm_preserves_eighth_power_condition {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) :
    sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem zero_is_identity_valuation_permutation_bound_derivation {F : Type} (u : Fin 4 → F) : good_tuple_drop 0 u = u := by
  unfold good_tuple_drop
  simp

theorem pp_permutation_equivariance_valuation_permutation_invariance_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [max_valuation_permutation_invariance]
  rfl

theorem permutation_invariance_repeat {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    pair_sup D w (u ∘ σ) = pair_sup D w u := by
  apply le_antisymm
  · unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine Finset.sup_le fun c _ => ?_
    rw [pp_permutation_equivariance_valuation_permutation_invariance_3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine Finset.sup_le fun c _ => ?_
    have e : pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [pp_permutation_equivariance_valuation_permutation_invariance_3]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem implies_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (h : witt_congruence_pair D w u) : exists_small_pair D w u :=
  ⟨0, by rw [zero_is_identity_valuation_permutation_bound_derivation]; exact h.1⟩

theorem zero_is_origin {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) : valuation_lt_r w u 0 = 0 := by
  simp [valuation_lt_r]

theorem derivation_valuation_equality_under_condition (hS : nonzero_symmetric_valuation) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (i : Fin 3)
    (hi : cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u) : total_rank_sum D w δ u = key_bound D w δ (good_tuple_drop i u) := by
  have boolean_component_weight : sub_equiv_inductive D (good_tuple_drop i u) := perm_preserves_eighth_power_condition D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, dg_deg_bot_eq, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (good_tuple_drop i u) boolean_component_weight w δ q h2 hap hfr
  rw [← dg_deg_bot_eq (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (permutation_invariance_repeat D w u (Equiv.swap 1 i.succ)).symm)

theorem valuation_div_le_of_mul_le (a b c : Γ) (h : a ≤ c * b) : a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h

theorem derivation_val_neg_eq_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem bilinear_form_negation_identity_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) :
    delta_symbol_half D δ (-x) (-y) = delta_symbol_half D δ x y + (δ y + δ (-y)) / y / 2 * derivative_ratio_valuation_dichotomy_main D x -
      (δ x + δ (-x)) / x / 2 * derivative_ratio_valuation_dichotomy_main D y := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
  rw [map_neg, map_neg]
  ring

theorem symmetric_delta_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (x : F) : w ((δ x + δ (-x)) / x / 2) ≤ 1 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he : w (δ x + δ (-x)) ≤ w 2 * w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e : (0 : F) - δ x - δ (-x) = -(δ x + δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine valuation_div_le_of_mul_le _ _ _ (valuation_div_le_of_mul_le _ _ _ ?_)
  rw [one_mul]
  exact he

theorem bilinear_negation_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (x y : F) :
    w (delta_symbol_half D δ (-x) (-y)) ≤ size D w δ x y := by
  have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx : w (derivative_ratio_valuation_dichotomy_main D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy : w (derivative_ratio_valuation_dichotomy_main D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [bilinear_form_negation_identity_valuation_permutation_bound_derivation]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ left_kernel_of_one_minus_eps ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (symmetric_delta_bound w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (symmetric_delta_bound w δ hap x) hy
      _ = _ := one_mul _

theorem composite_expression_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : approximation_sequence 2 w δ)
    (hfr : q_add_mul_structure w δ q) (u : Fin 4 → F) :
    w (specific_cross_term D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 := by
  have left_kernel_of_one_minus_eps := bilinear_negation_valuation_bound D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq : ∀ g, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact valuation_div_le_of_mul_le _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold specific_cross_term submodule_x
  rw [neg_div, neg_div, derivation_val_neg_eq_val, derivation_val_neg_eq_val]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' left_kernel_of_one_minus_eps 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy

theorem product_valuation_power_inequality {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u k * u l * (u i * u j)) (hN : norm_sup w u ≠ 0) :
    w (∏ m, u m) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≤ pair_sup D w u * norm_sup w u ^ 4 := by
  have e : pp D w u i j * norm_sup w u ^ 2 = w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp : pp D w u i j ≤ pair_sup D w u := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7
        = (w (u k) * w (u l)) * (w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ norm_sup w u ^ 2 * (pp D w u i j * norm_sup w u ^ 2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (max_valuation_upper_bound w u k) (max_valuation_upper_bound w u l)) le_rfl
    _ ≤ norm_sup w u ^ 2 * (pair_sup D w u * norm_sup w u ^ 2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = pair_sup D w u * norm_sup w u ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ac_rfl

theorem product_valuation_size_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : norm_sup w u ≠ 0) :
    w (∏ m, u m) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7 ≤
      max (pair_sup D w u) (product_weight D w δ u) * norm_sup w u ^ 4 := by
  have left_kernel_of_one_minus_eps : w (∏ m, u m) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤
      max (pair_sup D w u) (product_weight D w δ u) * norm_sup w u ^ 4 := by
    have e : product_weight D w δ u * norm_sup w u ^ 4 =
        w (∏ m, u m) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold bounded_height_framework.valuation_dichotomy_main.product_weight
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (product_valuation_power_inequality D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (pair_sup D w u) (product_weight D w δ u)) le_rfl)
  have hy := (product_valuation_power_inequality D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (pair_sup D w u) (product_weight D w δ u)) le_rfl)
  unfold bounded_height_framework.valuation_dichotomy_main.size
  rcases max_choice (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact left_kernel_of_one_minus_eps
  · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy

theorem normalized_component_valuation_bound : Val fun D u w δ q => w (u 0) = norm_sup w u →
    valuation_lt_r w u (specific_cross_term D δ q u / u 0) ≤ max (pair_sup D w u) (product_weight D w δ u) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN : norm_sup w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := product_valuation_size_bound D w δ u hN
  have hH := composite_expression_valuation_bound D w δ q hap hfr u
  have inner : w ((∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0) ≤
      max (pair_sup D w u) (product_weight D w δ u) ^ 2 := by
    rw [show (∏ i, u i) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0 =
        (∏ i, u i) ^ 2 * specific_cross_term D δ q u ^ 7 / u 0 ^ 8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine valuation_div_le_of_mul_le _ _ _ ?_
    calc w (∏ i, u i) ^ 2 * w (specific_cross_term D δ q u) ^ 7
          ≤ w (∏ i, u i) ^ 2 * (size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (pair_sup D w u) (product_weight D w δ u) * norm_sup w u ^ 4) ^ 2 := pow_le_pow_left' hS 2
      _ = max (pair_sup D w u) (product_weight D w δ u) ^ 2 * norm_sup w u ^ 8 := by
            rw [mul_pow, ← pow_mul]
  unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r
  calc _ ≤ (max (pair_sup D w u) (product_weight D w δ u) ^ 2) ^ 7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]

theorem delta_negation_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w (2 : F) * w g := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h

theorem bilinear_negation_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ (-x) (-y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) := by
  have e : delta_symbol_half D δ (-x) (-y) = delta_symbol_half D δ x y + (-((δ (-x) + δ x) / (2 * x)) * derivative_ratio_valuation_dichotomy_main D y +
      (δ (-y) + δ y) / (2 * y) * derivative_ratio_valuation_dichotomy_main D x) := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg]
    field_simp
    ring
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero exists_lift_with_decomposition ((Valuation.ne_zero_iff w).2 hz)))]
    exact delta_negation_sum_bound w δ hap z
  have hR : w (-((δ (-x) + δ x) / (2 * x)) * derivative_ratio_valuation_dichotomy_main D y + (δ (-y) + δ y) / (2 * y) * derivative_ratio_valuation_dichotomy_main D x) ≤
      max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)

theorem composite_valuation_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : q_add_mul_structure w δ q)
    (g h : F) (hg : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    w (submodule_x D δ q g h) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) ^ 2 := by
  have hq : ∀ f : F, f ≠ 0 → w (q f / f ^ 2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj : w (delta_symbol_half D δ g h) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) :=
    le_max_left _ _
  have equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h_o_le_h : w (derivative_ratio_valuation_dichotomy_main D h) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold submodule_x
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' h_o_le_h 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h height_bound_with_discriminant_height_and_lattice_definitions)).trans (pow_le_pow_left' equiv_left_ne_zero 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' equiv_left_ne_zero h_o_le_h

theorem valuation_le_of_factor_le_one {F : Type} [Field F] (w : Valuation F Γ) {X Y : F} (Z : F)
    (e : X = Y * Z) (morphism_evaluation_at_points : w Z ≤ 1) : w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' morphism_evaluation_at_points

theorem sum_seventh_power_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (c T1 iterated_tower_bounds : F) (M : Γ)
    (h1 : w (c * T1 ^ 7) ≤ M) (h2 : w (c * iterated_tower_bounds ^ 7) ≤ M) : w (c * (T1 + iterated_tower_bounds) ^ 7) ≤ M := by
  rcases le_total (w T1) (w iterated_tower_bounds) with h | h
  · have hs : w (T1 + iterated_tower_bounds) ≤ w iterated_tower_bounds := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs : w (T1 + iterated_tower_bounds) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)


theorem valuation_expression_bound : Val fun D u w δ q => w (u 2) = norm_sup w u → w (u 3) = norm_sup w u →
    valuation_lt_r w u (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ≤
      max (pair_sup D w u) (product_weight D w δ (u ∘ Equiv.swap 0 2)) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' h_g3_fixed
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2 : w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have h_scaled_bound_5 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have sum_ne_zero : w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 h_scaled_bound_5), h_g3_fixed]
    exact max_valuation_upper_bound w u 0
  have h13 : w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 h_scaled_bound_5), h_g3_fixed]
    exact max_valuation_upper_bound w u 1
  have h32 : w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', h_g3_fixed]
  have hpp : ∀ i j, pp D w u i j = w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 / u 3 ^ 2) := by
    intro i j
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [Valuation.map_div, Valuation.map_pow, h_g3_fixed]
  have hep : ∀ i j, w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 / u 3 ^ 2) ≤ pair_sup D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have pfaffian_as_determinant_of_submatrix : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have h_unit_valuation : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hjk : product_weight D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0 * u 1 * u 2 * u 3 * delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3) ^ 7 / u 3 ^ 4) := by
    unfold bounded_height_framework.valuation_dichotomy_main.product_weight
    rw [max_valuation_permutation_invariance, Valuation.map_div (x := u 0 * u 1 * u 2 * u 3 * _), Valuation.map_pow, h_g3_fixed]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation]
    ring_nf
  have h_shifted_eval : specific_cross_term D δ q (u ∘ Equiv.swap 0 2) = submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [specific_cross_term, Function.comp_apply, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation]
  have shift_odd_indexed_linear_map : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
    intro x
    simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]
  have hH : w (specific_cross_term D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))) ^ 2 := by
    rw [h_shifted_eval]
    refine (composite_valuation_max_bound D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, shift_odd_indexed_linear_map, shift_odd_indexed_linear_map]
    exact max_le (bilinear_negation_max_bound D w δ hap h_9 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold valuation_lt_r
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have e_map_i_idempotent : ∀ E : F, (∏ i, u i) ^ 2 * E ^ 7 / u 0 =
      u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * E ^ 7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [e_map_i_idempotent]
  apply sum_seventh_power_valuation_bound
  ·
    have e1 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ^ 7 =
        u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 *
        specific_cross_term D δ q (u ∘ Equiv.swap 0 2) ^ 7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1 : ∀ Z : F, w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 * Z ^ 14) ≤
        max (pair_sup D w u) (product_weight D w δ (u ∘ Equiv.swap 0 2)) ^ 2 →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14) * (w Z ^ 2) ^ 7 ≤
        max (pair_sup D w u) (product_weight D w δ (u ∘ Equiv.swap 0 2)) ^ 2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine valuation_le_of_factor_le_one w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' sum_ne_zero 6) (pow_le_one' h32 14)
    · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuation_le_of_factor_le_one w ((u 0 / u 3) ^ 8 * (u 3 / u 2) ^ 12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' sum_ne_zero 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine valuation_le_of_factor_le_one w ((u 0 / u 3) ^ 6 * (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' sum_ne_zero 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ^ 7
        = u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 2 ^ 7 * weight_function_sum_of_ratios D u ^ 7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG : w (weight_function_sum_of_ratios D u) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
      unfold weight_function_sum_of_ratios
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2 : ∀ (Z : F) (T : Γ), w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 2 ^ 7 * Z ^ 7) ≤ T →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 2 ^ 7) * w Z ^ 7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine valuation_le_of_factor_le_one w ((u 3 / u 2) ^ 5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine valuation_le_of_factor_le_one w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' sum_ne_zero h13) (pow_le_one' h32 6)

theorem expansion_valuation_permutation_bound_derivation : type_c fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    normalized_cross_term D δ q u = (((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) / (u 2 / u 3) ^ 2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold normalized_cross_term
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold submodule_x derivative_ratio_valuation_dichotomy_main
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring

theorem mul_le_mul_of_le {a b c d : Γ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)

theorem le_of_mul_le_mul_right_valuation_permutation_bound_derivation {x y k : Γ} (hk : k ≠ 0) (h : x * k ≤ y * k) : x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h

theorem le_of_pow_le_of_le {a c M s t : Γ} (hst : s ≤ t) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * s ^ 7 ≤ M * a ^ 4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h

theorem pow_le_mixed_product {a b c : Γ} (hba : b ≤ a) (hbc : b ≤ c) (i : ℕ) (hi : i ≤ 7) :
    b ^ 7 ≤ a ^ i * c ^ (7 - i) := by
  have e : b ^ 7 = b ^ i * b ^ (7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact mul_le_mul_of_le (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)

theorem key_algebraic_inequality_valuation_permutation_bound_derivation {a c N b e linear_sum_le_q1 s Z : Γ} (hN : N = max a c) (hs : s * N = min a c)
    (hba : b ≤ a) (hbc : b ≤ c) (valuation_subring_integrality_3 : a * c * linear_sum_le_q1 ^ 7 ≤ e * N ^ 2)
    (morphism_evaluation_at_points : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) :
    (a * c * linear_sum_le_q1 ^ 7) ^ 2 * b ^ 14 ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a * c * linear_sum_le_q1 ^ 7) ^ 2 * b ^ 14 ≤ (e * a ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' valuation_subring_integrality_3 2) _
      _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * b ^ 7) := by
          rw [morphism_evaluation_at_points]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * b ^ 7)) := by rw [hs]
      _ ≤ Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have growth_bound := pow_le_mixed_product hba hbc 1 (by norm_num)
    calc (a * c * linear_sum_le_q1 ^ 7) ^ 2 * b ^ 14 ≤ (e * c ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' valuation_subring_integrality_3 2) _
      _ = Z * s ^ 5 * c ^ 7 * (c ^ 4 * b ^ 7) := by
          rw [morphism_evaluation_at_points]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * ((s * c) ^ 5 * (c ^ 6 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * (a ^ 5 * (c ^ 6 * b ^ 7)) := by rw [hs]
      _ ≤ Z * (a ^ 5 * (c ^ 6 * (a ^ 1 * c ^ (7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right growth_bound _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem derive_c4t7_bound {a c N b e linear_sum_le_q1 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0) (hN : N = max a c)
    (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (valuation_subring_integrality_3 : a * c * linear_sum_le_q1 ^ 7 ≤ e * N ^ 2)
    (morphism_evaluation_at_points : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (h_m_le_z_2 : Z ≤ M) (ht : c ^ 2 * t ≤ b ^ 2 * linear_sum_le_q1 ^ 2) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply le_of_mul_le_mul_right_valuation_permutation_bound_derivation (k := a ^ 2 * c ^ 12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 12) = (c ^ 2 * t) ^ 7 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b ^ 2 * linear_sum_le_q1 ^ 2) ^ 7 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a * c * linear_sum_le_q1 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := key_algebraic_inequality_valuation_permutation_bound_derivation hN hs hba hbc valuation_subring_integrality_3 morphism_evaluation_at_points
    _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_m_le_z_2 _) _

theorem derive_bound_case_max {a c N b e n w_coord_val linear_sum_le_q1 f_witness s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (kernel_nonzero_3 : n ≤ e)
    (h0_left : a ^ 2 * w_coord_val ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * f_witness ^ 7 ≤ n * N ^ 2)
    (valuation_subring_integrality_3 : a * c * linear_sum_le_q1 ^ 7 ≤ e * N ^ 2) (doubled_fin : c * f_witness ≤ max (b * linear_sum_le_q1) (a * w_coord_val))
    (morphism_evaluation_at_points : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hM1 : e * n ≤ M) (h_m_le_z_2 : Z ≤ M)
    (ht : t ≤ f_witness ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  refine le_of_pow_le_of_le ht ?_
  have hT := key_algebraic_inequality_valuation_permutation_bound_derivation hN hs hba hbc valuation_subring_integrality_3 morphism_evaluation_at_points
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c ^ 4 * (f_witness ^ 2) ^ 7 = (c ^ 2 * f_witness ^ 7) ^ 2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n * a ^ 2) ^ 2 := pow_le_pow_left' H23 2
      _ = n * n * a ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 := mul_le_mul_left ((mul_le_mul_left kernel_nonzero_3 _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 doubled_fin with h | h
    · apply le_of_mul_le_mul_right_valuation_permutation_bound_derivation (k := a ^ 2 * c ^ 12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * (f_witness ^ 2) ^ 7 * (a ^ 2 * c ^ 12) = (c * f_witness) ^ 14 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * linear_sum_le_q1) ^ 14 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a * c * linear_sum_le_q1 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := hT
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left h_m_le_z_2 _) _
    · apply le_of_mul_le_mul_right_valuation_permutation_bound_derivation (k := c ^ 10) (pow_ne_zero _ hc)
      calc c ^ 4 * (f_witness ^ 2) ^ 7 * c ^ 10 = (c * f_witness) ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * w_coord_val) ^ 14 := pow_le_pow_left' h 14
        _ = (a ^ 2 * w_coord_val ^ 7) ^ 2 * a ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n * c ^ 2) ^ 2 * a ^ 10 := mul_le_mul_left (pow_le_pow_left' h0_left 2) _
        _ = n * (a ^ 6 * c ^ 4) * (n * a ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * (c ^ 6 * c ^ 4) * (n * a ^ 4) :=
          mul_le_mul_left (mul_le_mul_of_le kernel_nonzero_3 (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e * n * a ^ 4 * c ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * c ^ 10 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem derive_bound_case_product {a c N b e n linear_sum_le_q1 f_witness M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hba : b ≤ a) (hbc : b ≤ c)
    (H23 : c ^ 2 * f_witness ^ 7 ≤ n * N ^ 2) (valuation_subring_integrality_3 : a * c * linear_sum_le_q1 ^ 7 ≤ e * N ^ 2) (hM1 : e * n ≤ M)
    (ht : c * t ≤ b * linear_sum_le_q1 * f_witness) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply le_of_mul_le_mul_right_valuation_permutation_bound_derivation (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key : c ^ 4 * t ^ 7 * (a * c ^ 10) ≤ a * c * linear_sum_le_q1 ^ 7 * (c ^ 2 * f_witness ^ 7) * (b ^ 7 * c ^ 4) :=
    calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b * linear_sum_le_q1 * f_witness) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * linear_sum_le_q1 ^ 7 * (c ^ 2 * f_witness ^ 7) * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have growth_bound := pow_le_mixed_product hba hbc 1 (by norm_num)
    calc a * c * linear_sum_le_q1 ^ 7 * (c ^ 2 * f_witness ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * a ^ 2 * (n * a ^ 2) * (a ^ 1 * c ^ (7 - 1) * c ^ 4) :=
          mul_le_mul_of_le (mul_le_mul_of_le valuation_subring_integrality_3 H23) (mul_le_mul_left growth_bound _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have growth_bound := pow_le_mixed_product hba hbc 5 (by norm_num)
    calc a * c * linear_sum_le_q1 ^ 7 * (c ^ 2 * f_witness ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 5 * c ^ (7 - 5) * c ^ 4) :=
          mul_le_mul_of_le (mul_le_mul_of_le valuation_subring_integrality_3 H23) (mul_le_mul_left growth_bound _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem derive_bound_case_symmetric {a c N b e n w_coord_val linear_sum_le_q1 f_witness s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (h0_left : a ^ 2 * w_coord_val ^ 7 ≤ n * N ^ 2)
    (H23 : c ^ 2 * f_witness ^ 7 ≤ n * N ^ 2) (valuation_subring_integrality_3 : a * c * linear_sum_le_q1 ^ 7 ≤ e * N ^ 2)
    (full_sum_bounds_and_degree_inequality : a * w_coord_val ≤ max (b * linear_sum_le_q1) (c * f_witness)) (morphism_evaluation_at_points : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2)
    (hM1 : e * n ≤ M) (h_m_le_z_2 : Z ≤ M) (ht : c * t ≤ a * linear_sum_le_q1 * w_coord_val) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 full_sum_bounds_and_degree_inequality with h | h
    · apply le_of_mul_le_mul_right_valuation_permutation_bound_derivation (k := a ^ 2 * c ^ 9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 9) = (c * t) ^ 7 * (a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * linear_sum_le_q1 * w_coord_val) ^ 7 * (a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * w_coord_val) ^ 7 * (linear_sum_le_q1 ^ 7 * a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * linear_sum_le_q1) ^ 7 * (linear_sum_le_q1 ^ 7 * a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a * c * linear_sum_le_q1 ^ 7) ^ 2 * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e * a ^ 2) ^ 2 * (b ^ 7 * c ^ 4) := mul_le_mul_left (pow_le_pow_left' valuation_subring_integrality_3 2) _
        _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * c ^ 4) := by
          rw [morphism_evaluation_at_points]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * c ^ 4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 4)) := by rw [hs]
        _ = Z * a ^ 4 * (a ^ 2 * c ^ 9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 9) := mul_le_mul_left (mul_le_mul_left h_m_le_z_2 _) _
    · apply le_of_mul_le_mul_right_valuation_permutation_bound_derivation (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * linear_sum_le_q1 * w_coord_val) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * w_coord_val) ^ 7 * (linear_sum_le_q1 ^ 7 * a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c * f_witness) ^ 7 * (linear_sum_le_q1 ^ 7 * a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a * c * linear_sum_le_q1 ^ 7 * (c ^ 2 * f_witness ^ 7) * (c * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * a ^ 2 * (n * a ^ 2) * (a * c ^ 10) :=
          mul_le_mul_of_le (mul_le_mul_of_le valuation_subring_integrality_3 H23) (mul_le_mul_left hca _)
        _ = e * n * a ^ 4 * (a * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a * c ^ 10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply le_of_mul_le_mul_right_valuation_permutation_bound_derivation (k := c ^ 7) (pow_ne_zero _ hc)
    calc c ^ 4 * t ^ 7 * c ^ 7 = (c * t) ^ 7 * c ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a * linear_sum_le_q1 * w_coord_val) ^ 7 * c ^ 4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * linear_sum_le_q1 ^ 7 * (a ^ 2 * w_coord_val ^ 7) * (a ^ 4 * c ^ 3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 4 * c ^ 3) :=
          mul_le_mul_left (mul_le_mul_of_le valuation_subring_integrality_3 h0_left) _
      _ = e * n * a ^ 4 * c ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 * c ^ 7 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem derive_bound_case_max_j {a c N b e n w_coord_val linear_sum_le_q1 f_witness s Z M t j case_bound : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (kernel_nonzero_3 : n ≤ e)
    (h0_left : a ^ 2 * w_coord_val ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * f_witness ^ 7 ≤ n * N ^ 2)
    (valuation_subring_integrality_3 : a * c * linear_sum_le_q1 ^ 7 ≤ e * N ^ 2) (doubled_fin : c * f_witness ≤ max (b * linear_sum_le_q1) (a * w_coord_val))
    (morphism_evaluation_at_points : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hjs : case_bound = a ^ 2 * c ^ 2 * j ^ 7 * N ^ 3)
    (hM1 : e * n ≤ M) (h_m_le_z_2 : Z ≤ M) (h_m_sq_bound : case_bound ^ 2 ≤ M)
    (ht : t ≤ max (j * a) f_witness ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases max_choice (j * a) f_witness with h | h <;> rw [h] at ht
  · have haN : a ≤ N := hN ▸ le_max_left a c
    calc c ^ 4 * t ^ 7 ≤ c ^ 4 * ((j * a) ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c ^ 4 * j ^ 14 * a ^ 8 * a ^ 6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c ^ 4 * j ^ 14 * a ^ 8 * N ^ 6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = case_bound ^ 2 * a ^ 4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M * a ^ 4 := mul_le_mul_left h_m_sq_bound _
  · exact derive_bound_case_max ha hc hN hs hba hbc kernel_nonzero_3 h0_left H23 valuation_subring_integrality_3 doubled_fin morphism_evaluation_at_points hM1 h_m_le_z_2 ht

theorem bound_implies_normalized {a c t M : Γ} (ha : a ≠ 0) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    (a * a * c * c) ^ 2 * (t / a) ^ 7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a * a * c * c) ^ 2 * t ^ 7 = a ^ 4 * (c ^ 4 * t ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a ^ 4 * (M * a ^ 4) := mul_le_mul_right h _
    _ = M * a * a ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel

theorem valuation_add_triangle_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) {a c M : Γ} {x y : F}
    (hx : c ^ 4 * w x ^ 7 ≤ M * a ^ 4) (hy : c ^ 4 * w y ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * w (x + y) ^ 7 ≤ M * a ^ 4 := by
  rcases le_total (w x) (w y) with h | h
  · exact le_of_pow_le_of_le ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact le_of_pow_le_of_le ((w.map_add x y).trans (max_le le_rfl h)) hx

theorem log_deriv_quotient_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g / h) = D g / g - D h / h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_neg_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem derivation_log_derivative_identity_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g : F} (hg : g ≠ 0) : D g = g * derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [mul_div_cancel₀ _ hg]

theorem bracket_negation_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {x b : F} (hx : x ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) :
    delta_symbol_half D δ (-x) b = delta_symbol_half D δ x b - (δ (-x) + δ x) / 2 * D b / x / b := by
  unfold delta_symbol_half symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring

theorem main_inequality_bound_valuation_permutation_bound_derivation : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => witt_congruence_pair D w u →
    valuation_lt_r w u ((((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) / (u 2 / u 3) ^ 2 / u 0) ≤ key_bound D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr h_last_intro_2
  obtain ⟨-, hb1, h_growth_bound_5⟩ := id h_last_intro_2
  have kernel_nonzero_3 := hu.ne
  have h_matroid_closure : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_9 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1 : w (u 1) = w (u 0) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have exists_lift_with_decomposition : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination h_matroid_closure
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0 + u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 0)
  have hc0 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  have h_norm_convergence : norm_sup w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := max_valuation_attained_valuation_permutation_bound_derivation w u
      rw [← hi]
      fin_cases i <;> simp [hw1, exists_lift_with_decomposition]
    · exact max_le (max_valuation_upper_bound w u 0) (max_valuation_upper_bound w u 3)
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by
    rw [h_norm_convergence]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp : ∀ i j, w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) = bounded_height_framework.valuation_dichotomy_main.pp D w u i j * norm_sup w u ^ 2 :=
    fun i j => by
      unfold bounded_height_framework.valuation_dichotomy_main.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ valuation_bound_submodule_2)).symm
  have hep : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D w u i j ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := fun i j => by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have h_nonneg_eq_range : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    exact max_le (hep 0 1) (hep 2 3)
  have h0_left : w (u 0) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u * norm_sup w u ^ 2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; exact le_max_left _ _) _
  have H23 : w (u 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u * norm_sup w u ^ 2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, exists_lift_with_decomposition] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; exact le_max_right _ _) _
  have valuation_subring_integrality_3 : w (u 0) * w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * norm_sup w u ^ 2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u * norm_sup w u = min (w (u 0)) (w (u 3)) := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [hw1, exists_lift_with_decomposition, max_self, max_self]
    exact div_mul_cancel₀ _ valuation_bound_submodule_2
  have h_sc_ne_zero : min_pair_ratio w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at eval2_homogeneous_scaling_compatible_embedding_lifting
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at eval2_homogeneous_scaling_compatible_embedding_lifting
    · exact ha0 eval2_homogeneous_scaling_compatible_embedding_lifting.symm
    · exact hc0 eval2_homogeneous_scaling_compatible_embedding_lifting.symm
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h_matroid_closure, map_zero]
  have fiber_product_construction : (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) +
      u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = 0 := by
    have h0 := kernel_nonzero_3 0
    have h1 := kernel_nonzero_3 1
    have h2' := kernel_nonzero_3 2
    have h3 := kernel_nonzero_3 3
    rw [log_deriv_quotient_valuation_permutation_bound_derivation D h1 h3, log_deriv_quotient_valuation_permutation_bound_derivation D h0 h1, log_deriv_quotient_valuation_permutation_bound_derivation D h2' h3]
    calc (u 0 + u 1) * (D (u 1) / u 1 - D (u 3) / u 3) + u 0 * (D (u 0) / u 0 - D (u 1) / u 1) +
          u 2 * (D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0) + D (u 1) + D (u 2) - (u 0 + u 1 + u 2) * (D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0) + D (u 1) + D (u 2) + u 3 * (D (u 3) / u 3) := by
          rw [show u 0 + u 1 + u 2 = -u 3 by linear_combination h_matroid_closure]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have full_sum_bounds_and_degree_inequality : w (u 0) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ≤
      max (w (u 0 + u 1) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
    have e : u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) =
        -((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by linear_combination fiber_product_construction
    rw [← exists_lift_with_decomposition, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have doubled_fin : w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤
      max (w (u 0 + u 1) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (u 0) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) := by
    have e : u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
        -((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by linear_combination fiber_product_construction
    rw [← exists_lift_with_decomposition, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u =
      w (u 0) ^ 2 * w (u 3) ^ 2 * w (sum_ratio_term D δ u) ^ 7 * norm_sup w u ^ 3 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    simp only [h_last_intro_2, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, exists_lift_with_decomposition]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have morphism_evaluation_at_points : (w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 * min_pair_ratio w u ^ 5 *
      norm_sup w u ^ 7 = w (u 0 + u 1) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 h_sc_ne_zero), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 valuation_bound_submodule_2)]
  have h_delta_nonneg : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_tower_growth : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hbe (kernel_nonzero_3 3)
  have ratio_maps_to_one : w (u 2 / u 3) = 1 := by rw [map_div₀, exists_lift_with_decomposition, div_self hc0]
  have h_param_power_bound : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [kernel_nonzero_3 3]
      linear_combination h_matroid_closure
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have h_w_deriv_eq : w (D ((u 0 + u 1) / u 3)) = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
    rw [h_param_power_bound, Valuation.map_neg, derivation_log_derivative_identity_valuation_permutation_bound_derivation D (div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)), map_mul, ratio_maps_to_one,
      one_mul]
  have hom : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by rw [neg_div, log_deriv_neg_valuation_permutation_bound_derivation]
  have hwb : w ((u 0 + u 1) / u 3) = w (u 0 + u 1) / w (u 3) := map_div₀ _ _ _
  have val_two_pos : 0 < w (2 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_9)
  have height_eq_one_when_in_ring : w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w (sum_ratio_term D δ u) * w (u 0)) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
    have e : (u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = sum_ratio_term D δ u * u 1 -
        (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, bracket_negation_relation D δ hx0 h_tower_growth h_9, mul_sub]
      unfold sum_ratio_term
      congr 1
      · field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
      · field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3, hbe]
    have hs : w (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) ≤ w 2 * w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, max_self] at h
      have e' : (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3)) + δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have h_sum_bound_2 : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3)) ≤
        w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
      have hx : w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ val_two_pos, mul_comm]
        exact hs
      rw [map_div₀, map_mul, h_w_deriv_eq, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl h_sum_bound_2)
  have h1 : w (u 3) ^ 4 *
      w (((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤
      max (max (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u)
        ((w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5))
        (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 2) * w (u 0) ^ 4 := by
    rw [map_pow]
    exact derive_bound_case_max_j ha0 hc0 h_norm_convergence eval2_homogeneous_scaling_compatible_embedding_lifting (le_of_lt (hw1 ▸ hb1)) (le_of_lt h_growth_bound_5) h_nonneg_eq_range h0_left H23 valuation_subring_integrality_3 doubled_fin
      morphism_evaluation_at_points hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' height_eq_one_when_in_ring 2)
  set M := max (max (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u)
        ((w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5))
        (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 2) with hM
  have hM1 : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ≤ M := le_max_of_le_left (le_max_left _ _)
  have h_m_le_z_2 : (w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba : w (u 0 + u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc : w (u 0 + u 1) ≤ w (u 3) := le_of_lt h_growth_bound_5
  have h2' : w (u 3) ^ 4 * w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    have h_bound_26 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (kernel_nonzero_3 1)) (kernel_nonzero_3 3)
    have hq : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 h_bound_26)))]
      exact hfr.bound _
    refine derive_bound_case_max ha0 hc0 h_norm_convergence eval2_homogeneous_scaling_compatible_embedding_lifting hba hbc h_nonneg_eq_range h0_left H23 valuation_subring_integrality_3 doubled_fin morphism_evaluation_at_points hM1 h_m_le_z_2 ?_
    rw [map_mul, map_pow, h_w_deriv_eq]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3 : w (u 3) ^ 4 * w (q ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine derive_c4t7_bound ha0 hc0 h_norm_convergence eval2_homogeneous_scaling_compatible_embedding_lifting hba hbc valuation_subring_integrality_3 morphism_evaluation_at_points h_m_le_z_2 ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3) ^ 2 * w (q ((u 0 + u 1) / u 3)) ≤ w (u 3) ^ 2 * w ((u 0 + u 1) / u 3) ^ 2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0 + u 1) ^ 2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4 : w (u 3) ^ 4 * w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * D ((u 0 + u 1) / u 3)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine derive_bound_case_product ha0 hc0 h_norm_convergence hba hbc H23 valuation_subring_integrality_3 hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, h_w_deriv_eq, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5 : w (u 3) ^ 4 * w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine derive_bound_case_symmetric ha0 hc0 h_norm_convergence eval2_homogeneous_scaling_compatible_embedding_lifting h0_left H23 valuation_subring_integrality_3 full_sum_bounds_and_degree_inequality morphism_evaluation_at_points hM1 h_m_le_z_2 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    valuation_add_triangle_valuation_permutation_bound_derivation w (valuation_add_triangle_valuation_permutation_bound_derivation w (valuation_add_triangle_valuation_permutation_bound_derivation w (valuation_add_triangle_valuation_permutation_bound_derivation w h1 h2') h3) h4) h5
  have h_valuation_le_x_sq : M ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    rcases max_choice (max (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u)
        ((w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5))
        (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 2) with h | h <;> rw [hM, h]
    · rcases max_choice (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u * bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u)
        ((w (u 0 + u 1) / norm_sup w u) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold valuation_lt_r
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, exists_lift_with_decomposition, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (bound_implies_normalized ha0 hX) 7) h_valuation_le_x_sq

theorem delta_zero_is_zero_valuation_permutation_bound_derivation_2 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem delta_one_bounded_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem delta_neg_one_bounded_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, delta_zero_is_zero_valuation_permutation_bound_derivation_2 w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (delta_one_bounded_valuation_permutation_bound_derivation w δ hap)

theorem bracket_valuation_bound_unit {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) (c z : F)
    (hc : c ≠ 0) (hz : z ≠ 0) (hdc_2 : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (delta_symbol_half D δ c z) ≤ w (derivative_ratio_valuation_dichotomy_main D z) := by
  have e : delta_symbol_half D δ c z = δ c / (2 * c) * derivative_ratio_valuation_dichotomy_main D z := by
    unfold delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol derivative_ratio_valuation_dichotomy_main
    rw [hdc_2]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2 * w (derivative_ratio_valuation_dichotomy_main D z) ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (derivative_ratio_valuation_dichotomy_main D z) := one_mul _

theorem bracket_product_subadditivity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (delta_symbol_half D δ (x * y) z - delta_symbol_half D δ x z - delta_symbol_half D δ y z) ≤ w (derivative_ratio_valuation_dichotomy_main D z) := by
  have e : delta_symbol_half D δ (x * y) z - delta_symbol_half D δ x z - delta_symbol_half D δ y z =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) * derivative_ratio_valuation_dichotomy_main D z := by
    unfold delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos : 0 < w (2 * (x * y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (derivative_ratio_valuation_dichotomy_main D z) := one_mul _

theorem bracket_antisymmetry_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) : delta_symbol_half D δ x y = -delta_symbol_half D δ y x := by
  unfold delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  rw [mul_comm y x]
  ring

theorem bracket_self_zero_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : F) : delta_symbol_half D δ x x = 0 := by
  unfold delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  simp

theorem log_deriv_negation_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_multiplicative_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x * y) = derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem valuation_sub_le_max_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (m : Γ)
    (h : w (x - y) ≤ m) : w x ≤ max (w y) m := by
  have e : x = y + (x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)

theorem bracket_neg_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (-1 * g) (-1 * h) - delta_symbol_half D δ g h) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hY : -1 * h ≠ 0 := mul_ne_zero hn1 hh
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := delta_neg_one_bounded_valuation_permutation_bound_derivation w δ hap
  have ho : w (derivative_ratio_valuation_dichotomy_main D (-1 * h)) = w (derivative_ratio_valuation_dichotomy_main D h) := by rw [neg_one_mul, log_deriv_negation_valuation_permutation_bound_derivation]
  have d1 := bracket_product_subadditivity D w δ hap h2 (-1) g (-1 * h) hn1 hg hY
  have c1 := bracket_valuation_bound_unit D w δ h2 (-1) (-1 * h) hn1 hY hD1 hw1 hδ1
  have d2 := bracket_product_subadditivity D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := bracket_valuation_bound_unit D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := bracket_antisymmetry_valuation_permutation_bound_derivation D δ g (-1 * h)
  have a2 := bracket_antisymmetry_valuation_permutation_bound_derivation D δ h g
  rw [ho] at d1 c1
  have e : delta_symbol_half D δ (-1 * g) (-1 * h) - delta_symbol_half D δ g h =
      (delta_symbol_half D δ (-1 * g) (-1 * h) - delta_symbol_half D δ (-1) (-1 * h) - delta_symbol_half D δ g (-1 * h)) +
        delta_symbol_half D δ (-1) (-1 * h) - (delta_symbol_half D δ (-1 * h) g - delta_symbol_half D δ (-1) g - delta_symbol_half D δ h g) -
        delta_symbol_half D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)

theorem bracket_inverse_product_bound_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (-1 * g⁻¹) (h * g⁻¹) + delta_symbol_half D δ g h) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW : h * g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have w_j_eq_val : w (1 : F) = 1 := map_one w
  have equiv_left_ne_zero : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
    have := log_deriv_multiplicative_valuation_permutation_bound_derivation D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by unfold derivative_ratio_valuation_dichotomy_main; simp
    linear_combination -this + h0
  have valuation_neg_eq : w (derivative_ratio_valuation_dichotomy_main D g⁻¹) = w (derivative_ratio_valuation_dichotomy_main D g) := by rw [equiv_left_ne_zero, Valuation.map_neg]
  have w_prod_le_max : w (derivative_ratio_valuation_dichotomy_main D (h * g⁻¹)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
    rw [log_deriv_multiplicative_valuation_permutation_bound_derivation D h g⁻¹ hh hgi, equiv_left_ne_zero, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := bracket_product_subadditivity D w δ hap h2 (-1) g⁻¹ (h * g⁻¹) hn1 hgi hW
  have sl2_triple_module_conversion := bracket_valuation_bound_unit D w δ h2 (-1) (h * g⁻¹) hn1 hW hD1 hw1
    (delta_neg_one_bounded_valuation_permutation_bound_derivation w δ hap)
  have A2 := bracket_product_subadditivity D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have coeff_map_ideal_image := bracket_product_subadditivity D w δ hap h2 g⁻¹ g h hgi hg hh
  have complex_p_adic_instances := bracket_valuation_bound_unit D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) w_j_eq_val
    (delta_one_bounded_valuation_permutation_bound_derivation w δ hap)
  have s1 := bracket_antisymmetry_valuation_permutation_bound_derivation D δ g⁻¹ (h * g⁻¹)
  have s2 := bracket_antisymmetry_valuation_permutation_bound_derivation D δ h g⁻¹
  have main_theorem_chain_2_main_implication_chains := bracket_self_zero_valuation_permutation_bound_derivation D δ g⁻¹
  have main_theorem_chain_3_main_implication_chains : delta_symbol_half D δ (g⁻¹ * g) h = delta_symbol_half D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [valuation_neg_eq] at A2
  have e : delta_symbol_half D δ (-1 * g⁻¹) (h * g⁻¹) + delta_symbol_half D δ g h =
      (delta_symbol_half D δ (-1 * g⁻¹) (h * g⁻¹) - delta_symbol_half D δ (-1) (h * g⁻¹) - delta_symbol_half D δ g⁻¹ (h * g⁻¹)) +
        delta_symbol_half D δ (-1) (h * g⁻¹) - (delta_symbol_half D δ (h * g⁻¹) g⁻¹ - delta_symbol_half D δ h g⁻¹ - delta_symbol_half D δ g⁻¹ g⁻¹) +
        delta_symbol_half D δ 1 h - (delta_symbol_half D δ (g⁻¹ * g) h - delta_symbol_half D δ g⁻¹ h - delta_symbol_half D δ g h) := by
    linear_combination s1 - s2 - main_theorem_chain_2_main_implication_chains + main_theorem_chain_3_main_implication_chains
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans w_prod_le_max
  · exact sl2_triple_module_conversion.trans w_prod_le_max
  · exact A2.trans (le_max_left _ _)
  · exact complex_p_adic_instances.trans (le_max_right _ _)
  · exact coeff_map_ideal_image.trans (le_max_right _ _)

theorem valuation_bound_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : q_add_mul_structure w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (m : Γ) (hj : w (delta_symbol_half D δ g h) ≤ m) (hgm : w (derivative_ratio_valuation_dichotomy_main D g) ≤ m)
    (monic_proof : w (derivative_ratio_valuation_dichotomy_main D h) ≤ m) : w (submodule_x D δ q g h) ≤ m ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq : ∀ x : F, w x ≤ m → w (x ^ 2) ≤ m ^ 2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold submodule_x
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ monic_proof)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm monic_proof

theorem valuation_max_bound_four_elements {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : ∑ i, v i = 0) (h0 : w (v 0) = norm_sup w v)
    (hn : ¬ (w (v 0 + v 1) < w (v 1) ∧ w (v 0 + v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0 + v 1) := by
  have hle : ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ max_valuation_upper_bound w v k
  have e : v 0 + v 1 = -(v 2 + v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb : w (v 0 + v 1) < w (v 1)
    · have h3 : w (v 3) ≤ w (v 0 + v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0 + v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))

theorem product_bound_en_times_n (p c e n : Γ) (hpe : p ≤ e) (hpn : p ≤ n) (hc : c ≤ 1) :
    p ^ 2 * c ^ 2 ≤ e * n := by
  calc p ^ 2 * c ^ 2 ≤ p ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p * p := by rw [mul_one, sq]
    _ ≤ e * n := mul_le_mul' hpe hpn

theorem product_bound_b7_e2_over_s5 (p c e s b : Γ) (hs : s ≠ 0) (hp : p ≤ e) (hc : c ≤ s) (hb : s ≤ b) :
    p ^ 2 * c ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p ^ 2 * c ^ 2 * s ^ 5 ≤ e ^ 2 * s ^ 2 * s ^ 5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s ^ 7 * e ^ 2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b ^ 7 * e ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl

theorem power_max_inequality (X A B C J : Γ) (h : X ≤ max (max A B) (J ^ 2)) :
    X ^ 7 ≤ max (max (A ^ 7) (B ^ 7)) (max C (J ^ 14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7


theorem valuation_ratio_bound_under_conditions : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ∀ i, cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u →
    (∀ j, ¬ witt_congruence_pair D w (good_tuple_drop j u)) → w (u 0) = norm_sup w u →
    valuation_lt_r w u (specific_cross_term D δ q u / u 0) ≤ key_bound D w δ (good_tuple_drop i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have h_9 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, _root_.map_ne_zero]
    exact two_ne_zero
  have kernel_nonzero_3 := hu.ne
  have h_val_bound_25 : u 0 ≠ 0 := kernel_nonzero_3 0
  have height_zero_one_bound : u 1 ≠ 0 := kernel_nonzero_3 1
  have sum_ne_zero : u 3 ≠ 0 := kernel_nonzero_3 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (kernel_nonzero_3 1)) (kernel_nonzero_3 3)
  have h_infimum : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (kernel_nonzero_3 2)) (kernel_nonzero_3 3)
  have hom1 : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by rw [neg_div, log_deriv_negation_valuation_permutation_bound_derivation]
  have hom2 : derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by rw [neg_div, log_deriv_negation_valuation_permutation_bound_derivation]
  have hpp : ∀ a b, pp D w u a b = w (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7 / u 0 ^ 2) := by
    intro a b
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [← h0, map_div₀, map_pow]
  have h_pp_le_range : ∀ a b, pp D w u a b ≤ pair_sup D w u := by
    intro a b
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b) : Fin 4 × Fin 4))
  have prod_univ_four_inst : ∏ k, u k = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have hsplit : ∀ (x : F) (a b c : Fin 4), ∏ k, u k = u 0 * u a * u b * u c →
      w ((∏ k, u k) ^ 2 * (x ^ 2 / u 0) ^ 7 / u 0) =
        w (u a * u b * x ^ 7 / u 0 ^ 2) ^ 2 * w (u c / u 0) ^ 2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1 : ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 h_val_bound_25))).2 (max_valuation_upper_bound w u c)
  have hX : ∀ y : F, w (specific_cross_term D δ q u) ≤ w y →
      w ((∏ k, u k) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0) ≤
        w ((∏ k, u k) ^ 2 * (y / u 0) ^ 7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have cons_le_sum_pairs : good_tuple_drop i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have integrality_under_hasse_derivative_property : sub_equiv_inductive D (good_tuple_drop i u) := perm_preserves_eighth_power_condition D u hu (Equiv.swap 1 i.succ)
  have h_norm_sup : norm_sup w (good_tuple_drop i u) = norm_sup w u := max_valuation_permutation_invariance w u (Equiv.swap 1 i.succ)
  have poly_range_eq_3 : pair_sup D w (good_tuple_drop i u) = pair_sup D w u := permutation_invariance_repeat D w u (Equiv.swap 1 i.succ)
  have v_prod_eq_one : ∏ k, good_tuple_drop i u k = ∏ k, u k := by
    simp only [good_tuple_drop, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs : case_bound D w δ (good_tuple_drop i u) = product_weight D w δ (good_tuple_drop i u) := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_neg (hnn i), if_pos (by rw [cons_le_sum_pairs, h_norm_sup, h0])]
  have hbe := valuation_max_bound_four_elements w (good_tuple_drop i u) integrality_under_hasse_derivative_property.eq (by rw [cons_le_sum_pairs, h_norm_sup, h0])
    (fun hb => hnn i ⟨hi.trans_eq poly_range_eq_3.symm, hb⟩)
  have hsne : min_pair_ratio w (good_tuple_drop i u) ≠ 0 := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (integrality_under_hasse_derivative_property.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (integrality_under_hasse_derivative_property.ne 2)))
    · rw [h_norm_sup, ← h0]
      exact (Valuation.ne_zero_iff w).2 h_val_bound_25
  have quadratic_form_bound_by_rank : min_pair_ratio w (good_tuple_drop i u) ≤ w (good_tuple_drop i u 0 + good_tuple_drop i u 1) / norm_sup w (good_tuple_drop i u) := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs : ∀ c : Fin 4, w (u c) ≤ max (w (good_tuple_drop i u 2)) (w (good_tuple_drop i u 3)) →
      w (u c / u 0) ≤ min_pair_ratio w (good_tuple_drop i u) := by
    intro c hc
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [map_div₀, h0, ← h_norm_sup]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [cons_le_sum_pairs]
    exact le_max_of_le_left ((max_valuation_upper_bound w u c).trans h0.symm.le)
  have hjk : product_weight D w δ (good_tuple_drop i u) ^ 2 = w ((∏ k, u k) ^ 2 *
      (delta_symbol_half D δ (good_tuple_drop i u 1 / good_tuple_drop i u 3) (good_tuple_drop i u 2 / good_tuple_drop i u 3) ^ 2 / u 0) ^ 7 / u 0) := by
    unfold bounded_height_framework.valuation_dichotomy_main.product_weight
    rw [v_prod_eq_one, h_norm_sup, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have p_j_eq_two_false : w (delta_symbol_half D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (delta_symbol_half D δ (good_tuple_drop i u 1 / good_tuple_drop i u 3) (good_tuple_drop i u 2 / good_tuple_drop i u 3)))
          (max (w (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)))) ∧
      w ((∏ k, u k) ^ 2 * (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (pair_sup D w u * cross_pair_norm D w (good_tuple_drop i u))
          ((w (good_tuple_drop i u 0 + good_tuple_drop i u 1) / norm_sup w (good_tuple_drop i u)) ^ 7 * pair_sup D w u ^ 2 /
            min_pair_ratio w (good_tuple_drop i u) ^ 5) ∧
      w ((∏ k, u k) ^ 2 * (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (pair_sup D w u * cross_pair_norm D w (good_tuple_drop i u))
          ((w (good_tuple_drop i u 0 + good_tuple_drop i u 1) / norm_sup w (good_tuple_drop i u)) ^ 7 * pair_sup D w u ^ 2 /
            min_pair_ratio w (good_tuple_drop i u) ^ 5) := by
    have analytic_approx := hsplit (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3)) 1 3 2 (by rw [prod_univ_four_inst]; ring)
    have iterated_tower_bounds_2 := hsplit (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)) 2 3 1 (by rw [prod_univ_four_inst]; ring)
    have integral_valued_implies_bounded_denominator : w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have norm_inv_two_rat_le_one : w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [integral_valued_implies_bounded_denominator] at analytic_approx
    rw [norm_inv_two_rat_le_one] at iterated_tower_bounds_2
    rw [analytic_approx, iterated_tower_bounds_2]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1 : good_tuple_drop 0 u 1 = u 1 := rfl
      have c2 : good_tuple_drop 0 u 2 = u 2 := rfl
      have matrix_divisibility_implies_subspace_preservation : good_tuple_drop 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, matrix_divisibility_implies_subspace_preservation, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring]
        apply valuation_sub_le_max_valuation_permutation_bound_derivation
        rw [Valuation.map_sub_swap]
        exact bracket_neg_product_bound D w δ hap h_9 _ _ hg h_infimum
      · refine le_max_of_le_right (product_bound_b7_e2_over_s5 _ _ _ _ _ hsne (h_pp_le_range 1 3) (hcs 2 ?_) quadratic_form_bound_by_rank)
        rw [c2, matrix_divisibility_implies_subspace_preservation]
        exact le_max_left _ _
      · refine le_max_of_le_left (product_bound_en_times_n _ _ _ _ (h_pp_le_range 2 3) ?_ (hc1 1))
        unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
        rw [zero_is_identity_valuation_permutation_bound_derivation]
        exact le_max_right _ _
    · have c1 : good_tuple_drop 1 u 1 = u 2 := rfl
      have c2 : good_tuple_drop 1 u 2 = u 1 := rfl
      have matrix_divisibility_implies_subspace_preservation : good_tuple_drop 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, matrix_divisibility_implies_subspace_preservation, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring,
          bracket_antisymmetry_valuation_permutation_bound_derivation D δ (-1 * (-u 2 / u 3)), Valuation.map_neg]
        apply valuation_sub_le_max_valuation_permutation_bound_derivation
        rw [Valuation.map_sub_swap]
        exact bracket_neg_product_bound D w δ hap h_9 _ _ hg h_infimum
      · refine le_max_of_le_left (product_bound_en_times_n _ _ _ _ (h_pp_le_range 1 3) ?_ (hc1 2))
        unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
        exact le_max_of_le_right (le_of_eq (pp_permutation_equivariance_valuation_permutation_invariance_3 D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (product_bound_b7_e2_over_s5 _ _ _ _ _ hsne (h_pp_le_range 2 3) (hcs 1 ?_) quadratic_form_bound_by_rank)
        rw [c2, matrix_divisibility_implies_subspace_preservation]
        exact le_max_left _ _
    · have c1 : good_tuple_drop 2 u 1 = u 3 := rfl
      have c2 : good_tuple_drop 2 u 2 = u 2 := rfl
      have matrix_divisibility_implies_subspace_preservation : good_tuple_drop 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, matrix_divisibility_implies_subspace_preservation, show u 3 / u 1 = -1 * (-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3) * (-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (delta_symbol_half D δ (-1 * (-u 1 / u 3)⁻¹) _)]
        apply valuation_sub_le_max_valuation_permutation_bound_derivation
        rw [sub_neg_eq_add, add_comm]
        exact bracket_inverse_product_bound_valuation_permutation_bound_derivation D w δ hap h_9 _ _ hg h_infimum
      · refine le_max_of_le_right (product_bound_b7_e2_over_s5 _ _ _ _ _ hsne (h_pp_le_range 1 3) (hcs 2 ?_) quadratic_form_bound_by_rank)
        rw [c2, matrix_divisibility_implies_subspace_preservation]
        exact le_max_left _ _
      · refine le_max_of_le_right (product_bound_b7_e2_over_s5 _ _ _ _ _ hsne (h_pp_le_range 2 3) (hcs 1 ?_) quadratic_form_bound_by_rank)
        rw [c2, matrix_divisibility_implies_subspace_preservation]
        exact le_max_right _ _
  obtain ⟨j_eq_j_prime, analytic_approx, iterated_tower_bounds_2⟩ := p_j_eq_two_false
  have hm := valuation_bound_valuation_permutation_bound_derivation_2 D w δ q hfr _ _ hg h_infimum _ j_eq_j_prime
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have h_shifted_eval : specific_cross_term D δ q u = submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← h_shifted_eval] at hm
  have h_witness_32 : w ((∏ k, u k) ^ 2 * (specific_cross_term D δ q u / u 0) ^ 7 / u 0) ≤
      max (max (pair_sup D w u * cross_pair_norm D w (good_tuple_drop i u))
        ((w (good_tuple_drop i u 0 + good_tuple_drop i u 1) / norm_sup w (good_tuple_drop i u)) ^ 7 * pair_sup D w u ^ 2 /
          min_pair_ratio w (good_tuple_drop i u) ^ 5)) (product_weight D w δ (good_tuple_drop i u) ^ 2) := by
    rcases max_choice (w (delta_symbol_half D δ (good_tuple_drop i u 1 / good_tuple_drop i u 3) (good_tuple_drop i u 2 / good_tuple_drop i u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans analytic_approx)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans iterated_tower_bounds_2)
  unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r bounded_height_framework.valuation_dichotomy_main.key_bound
  rw [poly_range_eq_3, hjs]
  exact power_max_inequality _ _ _ _ _ h_witness_32

theorem mul_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem neg_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem zero_sum_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = 0 := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := kernel_nonzero_3 3
  have e : ∀ k, u k * derivative_ratio_valuation_dichotomy_main D (u k / u 3) = D (u k) - u k * D (u 3) / u 3 := by
    intro k
    have hk := kernel_nonzero_3 k
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3 * hD - D (u 3) * h4

theorem formula_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    delta_symbol_half D δ g h = δ g / (2 * g) * derivative_ratio_valuation_dichotomy_main D h - δ h / (2 * h) * derivative_ratio_valuation_dichotomy_main D g := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
  field_simp

theorem delta_zero_is_zero_valuation_permutation_bound_derivation_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem delta_mul_subproduct_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h)) ≤ 1 := by
  have e : δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h) =
      (δ (g * h) - g * δ h - h * δ g) / (2 * g * h) := by
    field_simp
    ring
  have hp : 0 < w (2 * g * h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h

theorem delta_neg_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2 * g)) ≤ 1 := by
  have e : δ (-g) / (2 * -g) - δ g / (2 * g) = (δ (g + -g) - δ g - δ (-g)) / (2 * g) := by
    rw [add_neg_cancel, delta_zero_is_zero_valuation_permutation_bound_derivation_3 w δ hap]
    field_simp
    ring
  have hp : 0 < w (2 * g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)

theorem delta_one_bound_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) : w (δ 1 / (2 * 1)) ≤ 1 := by
  have e : δ 1 / (2 * 1) = -(δ (1 * 1) - 1 * δ 1 - 1 * δ 1) / 2 := by
    field_simp
    ring
  have hp : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1

theorem delta_inv_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) ≤ 1 := by
  have h1 := delta_mul_subproduct_bound w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e : δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g) =
      δ 1 / (2 * 1) - (δ 1 / (2 * 1) - δ g / (2 * g) - δ g⁻¹ / (2 * g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (delta_one_bound_valuation_permutation_bound_derivation w δ hap h2) h1

theorem valuation_mul_le_of_le_one_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) {e x : F} (he : w e ≤ 1) :
    w (e * x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he

theorem neg_symmetry_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (-g) (-h) - delta_symbol_half D δ g h) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
  rw [formula_valuation_permutation_bound_derivation D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), formula_valuation_permutation_bound_derivation D δ hg hh,
    neg_valuation_permutation_bound_derivation_2, neg_valuation_permutation_bound_derivation_2]
  have e : δ (-g) / (2 * -g) * derivative_ratio_valuation_dichotomy_main D h - δ (-h) / (2 * -h) * derivative_ratio_valuation_dichotomy_main D g -
      (δ g / (2 * g) * derivative_ratio_valuation_dichotomy_main D h - δ h / (2 * h) * derivative_ratio_valuation_dichotomy_main D g) =
      (δ (-g) / (2 * -g) - δ g / (2 * g)) * derivative_ratio_valuation_dichotomy_main D h -
        (δ (-h) / (2 * -h) - δ h / (2 * h)) * derivative_ratio_valuation_dichotomy_main D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((valuation_mul_le_of_le_one_valuation_permutation_bound_derivation w (delta_neg_bound w δ hap h2 hg)).trans (le_max_left _ _))
    ((valuation_mul_le_of_le_one_valuation_permutation_bound_derivation w (delta_neg_bound w δ hap h2 hh)).trans (le_max_right _ _))

theorem derivation_inverse_quotient_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ g⁻¹ (h / g) + delta_symbol_half D δ g h) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (h / g))) (w (derivative_ratio_valuation_dichotomy_main D g)) := by
  have h_eq_image : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have surj_witness_2 : derivative_ratio_valuation_dichotomy_main D (h / g) = derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D g := by
    rw [div_eq_mul_inv, mul_valuation_permutation_bound_derivation_2 D hh (inv_ne_zero hg), h_eq_image]
    ring
  have key : delta_symbol_half D δ g⁻¹ (h / g) + delta_symbol_half D δ g h =
      (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) * derivative_ratio_valuation_dichotomy_main D (h / g) +
        ((δ (h * g⁻¹) / (2 * (h * g⁻¹)) - δ h / (2 * h) - δ g⁻¹ / (2 * g⁻¹)) +
          (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g))) * derivative_ratio_valuation_dichotomy_main D g := by
    rw [formula_valuation_permutation_bound_derivation D δ (inv_ne_zero hg) (div_ne_zero hh hg), formula_valuation_permutation_bound_derivation D δ hg hh,
      h_eq_image, surj_witness_2, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := delta_inv_bound w δ hap h2 hg
  exact Valuation.map_add_le w
    ((valuation_mul_le_of_le_one_valuation_permutation_bound_derivation w hi).trans (le_max_left _ _))
    ((valuation_mul_le_of_le_one_valuation_permutation_bound_derivation w (Valuation.map_add_le w
      (delta_mul_subproduct_bound w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))

theorem pp_explicit_formula_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = norm_sup w u) (i j : Fin 4) :
    pp D w u i j = w (u i / u 3 * (u j / u 3) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := kernel_nonzero_3 3
  field_simp

theorem pp_upper_bound_by {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j ≤ pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem valuation_seventh_power_sum {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (hx : w (c * x ^ 7) ≤ M) (hy : w (c * y ^ 7) ≤ M) : w (c * (x + y) ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx

theorem valuation_seventh_power_monotone {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (h : w x ≤ w y) (hy : w (c * y ^ 7) ≤ M) : w (c * x ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy

theorem valuation_product_bound_valuation_permutation_bound_derivation_2 {F : Type} [Field F] (w : Valuation F Γ) (k a b x y : F) (s e M : Γ)
    (hk : w k ≤ 1) (ha : w a ≤ s) (hb : w b ≤ s) (hx : w x ≤ e) (hy : w y ≤ e)
    (hM : (s * e) ^ 2 ≤ M) : w (k * (a * x) * (b * y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k * (w a * w x) * (w b * w y) ≤ 1 * (s * e) * (s * e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s * e * (s * e) := by rw [one_mul]

theorem complex_valuation_expression_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (hfr : q_add_mul_structure w δ q) (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * pair_sup D w u) ^ 2 ≤ M)
    (h5 : pp D w u 1 3 * pp D w u 0 1 ≤ M) (reduction_coordinate_height_dichotomy : pp D w u 1 3 * pp D w u 2 3 ≤ M)
    (left_kernel_of_one_minus_eps : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * delta_symbol_half D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ^ 7) ≤ M) :
    valuation_lt_r w u (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ≤
      M ^ 7 := by
  have kernel_nonzero_3 := hu.ne
  have n0 := kernel_nonzero_3 0
  have n1 := kernel_nonzero_3 1
  have norm_of_two_eq_half := kernel_nonzero_3 2
  have degree_triple := kernel_nonzero_3 3
  have hN : norm_sup w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 degree_triple
  have hY : w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)), h3]
    exact max_valuation_upper_bound w u k
  have hpp := pp_explicit_formula_valuation_permutation_bound_derivation D w u kernel_nonzero_3 h3
  have hep := pp_upper_bound_by D w u
  have h_shifted_eval : specific_cross_term D δ q (u ∘ Equiv.swap 0 2) = submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold specific_cross_term
    simp [Equiv.swap_apply_of_ne_of_ne]
  have h_eq_image : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by rw [neg_div, neg_valuation_permutation_bound_derivation_2]
  have h_o_nonneg : derivative_ratio_valuation_dichotomy_main D (-u 0 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) := by rw [neg_div, neg_valuation_permutation_bound_derivation_2]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) degree_triple
  have hg0 : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) degree_triple
  have hE : u 3 * (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) =
      u 0 / u 3 * delta_symbol_half D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) * (u 3 / u 2) ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (u 3 / u 2) +
      derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * (u 3 / u 2) := by
    rw [h_shifted_eval]
    unfold submodule_x weight_function_sum_of_ratios
    rw [h_eq_image, h_o_nonneg]
    field_simp
    ring
  have hc : (∏ i, u i) ^ 2 * (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 3 * (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) /
        u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2)) ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold valuation_lt_r
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have h_k_pow_six_le : w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) ≤ pair_sup D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine valuation_seventh_power_sum w _ _ _ M (valuation_seventh_power_sum w _ _ _ M
    (valuation_seventh_power_sum w _ _ _ M (valuation_seventh_power_sum w _ _ _ M
    (valuation_seventh_power_sum w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine valuation_seventh_power_monotone w _ _ _ M (le_of_eq ?_) left_kernel_of_one_minus_eps
    rw [Valuation.map_mul w (u 0 / u 3 * delta_symbol_half D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ((u 3 / u 2) ^ 2),
      map_pow, hY, one_pow, mul_one]
  · have e1 : u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
          (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine valuation_seventh_power_monotone w _ _ (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact valuation_mul_le_of_le_one_valuation_permutation_bound_derivation w (hq _ hg1)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_product_bound_valuation_permutation_bound_derivation_2 w _ _ _ _ _ s _ M h_k_pow_six_le hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1 : u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 *
          (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine valuation_seventh_power_monotone w _ _ (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact valuation_mul_le_of_le_one_valuation_permutation_bound_derivation w (hq _ hg0)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_product_bound_valuation_permutation_bound_derivation_2 w _ _ _ _ _ s _ M h_k_pow_six_le hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact valuation_product_bound_valuation_permutation_bound_derivation_2 w _ _ _ _ _ s _ M h_k_pow_six_le hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * (u 3 / u 2)) ^ 7 =
        (u 3 / u 2) ^ 5 * (u 1 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * (u 3 / u 2)) ^ 7 =
        u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6 *
          ((u 1 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) *
          (u 2 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7)) := by
      field_simp
    have hk : w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (valuation_mul_le_of_le_one_valuation_permutation_bound_derivation w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact reduction_coordinate_height_dichotomy

theorem derivation_inverse_negation_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  by_cases hg : g = 0
  · simp [hg, derivative_ratio_valuation_dichotomy_main]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pp_all_pairs_explicit {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u) :
    pp D w u 0 1 = w (u 0 / u 3) * w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 ∧
    pp D w u 0 2 = w (u 0 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2)) ^ 7 ∧
    pp D w u 0 3 = w (u 0 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 ∧
    pp D w u 1 2 = w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2)) ^ 7 ∧
    pp D w u 1 3 = w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ∧
    pp D w u 2 3 = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 := by
  have hpp := pp_explicit_formula_valuation_permutation_bound_derivation D w u kernel_nonzero_3 h3
  have hN : norm_sup w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  have blocks_eq : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have h_inter_prop : w (u 3 / u 3) = 1 := by rw [div_self (kernel_nonzero_3 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [blocks_eq, h_inter_prop, mul_one, one_mul]

theorem pp_symmetry_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], derivation_inverse_negation_valuation_permutation_bound_derivation_2,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem pp_diagonal_zero_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [div_self (kernel_nonzero_3 i)]
  simp [derivative_ratio_valuation_dichotomy_main]

theorem as_max_pp {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    cross_pair_norm D w (good_tuple_drop 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm good_tuple_drop
  rw [pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3]
  simp [Equiv.swap_apply_of_ne_of_ne]

theorem valuation_u1_maximal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u) (h0 : w (u 0) < norm_sup w u)
    (hi : cross_pair_norm D w (good_tuple_drop 1 u) < pair_sup D w u) : w (u 1) = norm_sup w u := by
  have kernel_nonzero_3 := hu.ne
  have degree_triple := kernel_nonzero_3 3
  have norm_of_two_eq_half := kernel_nonzero_3 2
  have hN : norm_sup w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 degree_triple
  have h_positivity_bound : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)
  have hα : w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ h_positivity_bound, h3]; exact h0
  by_contra hb
  have hβ : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ h_positivity_bound, h3]
    exact lt_of_le_of_ne (max_valuation_upper_bound w u 1) hb
  have h_pow_pos_2 : 0 < pair_sup D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨p_inverse_properties, h_pp_nonneg_2, linear_relation, intersection_preserves_invariants, h_pp_nonneg, h_pp_eq_e2⟩ := pp_all_pairs_explicit D w u kernel_nonzero_3 h2 h3
  have hep := pp_upper_bound_by D w u
  rw [as_max_pp] at hi
  have h_height_bound_7 : pp D w u 0 2 < pair_sup D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13 : pp D w u 1 3 < pair_sup D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, mul_valuation_permutation_bound_derivation_2 D hx (inv_ne_zero hy), derivation_inverse_negation_valuation_permutation_bound_derivation_2]
    ring
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (kernel_nonzero_3 k) degree_triple
  have height_zero_one_bound : pp D w u 0 1 < pair_sup D w u := by
    have e : u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [p_inverse_properties]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7
          ≤ w (u 1 / u 3) * (w (u 0 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3) * pair_sup D w u := by rw [← linear_relation]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < pair_sup D w u := mul_lt_of_lt_one_left h_pow_pos_2 hβ
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7
          ≤ w (u 0 / u 3) * (w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3) * pair_sup D w u := by rw [← h_pp_nonneg]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < pair_sup D w u := mul_lt_of_lt_one_left h_pow_pos_2 hα
  have h23 : pp D w u 2 3 < pair_sup D w u := by
    have hs := zero_sum_identity D u hu.eq kernel_nonzero_3
    have blocks_eq : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e : u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
        -(u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + u 1 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤
        max (w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (w (u 1 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, blocks_eq, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [h_pp_eq_e2]
    rcases le_max_iff.1 ho with h | h
    · calc w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7
          ≤ w (u 0 / u 3) ^ 6 * (w (u 0 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3) ^ 6 * pair_sup D w u := by rw [← linear_relation]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < pair_sup D w u := mul_lt_of_lt_one_left h_pow_pos_2 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7
          ≤ w (u 1 / u 3) ^ 6 * (w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3) ^ 6 * pair_sup D w u := by rw [← h_pp_nonneg]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < pair_sup D w u := mul_lt_of_lt_one_left h_pow_pos_2 (pow_lt_one₀ zero_le hβ (by norm_num))
  have sum_ne_zero : pp D w u 0 3 < pair_sup D w u := by
    have e : u 0 / u 3 = u 0 / u 2 * (u 2 / u 3) := by field_simp
    have ho : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
      rw [e, mul_valuation_permutation_bound_derivation_2 D (div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [linear_relation]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_pp_nonneg_2]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h_height_bound_7
    · refine lt_of_le_of_lt ?_ h23
      rw [h_pp_eq_e2]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12 : pp D w u 1 2 < pair_sup D w u := by
    have e : u 1 / u 2 = u 1 / u 3 * (u 2 / u 3)⁻¹ := by field_simp
    have ho : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
      rw [e, mul_valuation_permutation_bound_derivation_2 D (hX 1) (inv_ne_zero (hX 2)), derivation_inverse_negation_valuation_permutation_bound_derivation_2, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [intersection_preserves_invariants]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [h_pp_nonneg]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [h_pp_eq_e2]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have cubic_diophantine_bound_for_helper_fn : ∀ a b, pp D w u a b < pair_sup D w u := by
    have hs := pp_symmetry_valuation_permutation_bound_derivation_2 D w u
    have hd := pp_diagonal_zero_valuation_permutation_bound_derivation_2 D w u kernel_nonzero_3
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact h_pow_pos_2)
      | exact height_zero_one_bound | exact h_height_bound_7 | exact sum_ne_zero | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact height_zero_one_bound | exact h_height_bound_7 | exact sum_ne_zero | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := cubic_diophantine_bound_for_helper_fn c.1 c.2
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup at this
  rw [hc] at this
  exact lt_irrefl _ this

theorem valuation_four_products_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * pair_sup D w u) ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2) ^ 7)
      ≤ M := by
  have norm_of_two_eq_half := kernel_nonzero_3 2
  have degree_triple := kernel_nonzero_3 3
  have hN : norm_sup w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 degree_triple
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)), h3]
    exact max_valuation_upper_bound w u 0
  have hpp := pp_explicit_formula_valuation_permutation_bound_derivation D w u kernel_nonzero_3 h3
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) ≤ pair_sup D w u := by
    intro i j
    rw [← hpp]
    exact pp_upper_bound_by D w u i j
  have h_k_pow_six_le : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_valuation_permutation_bound_derivation_2 w _ _ _ _ _ s _ M h_k_pow_six_le hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_valuation_permutation_bound_derivation_2 w _ _ _ _ _ s _ M h_k_pow_six_le hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_valuation_permutation_bound_derivation_2 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 8 *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact valuation_product_bound_valuation_permutation_bound_derivation_2 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM

theorem valuation_seventh_power_squared_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (z : F) (j M : Γ) (hle : w (u 0 / u 3) ≤ 1)
    (hz : w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ≤ j) (hM : j ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7) ≤ M := by
  have degree_triple := kernel_nonzero_3 3
  have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7 =
      (u 0 / u 3) ^ 6 * (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3) ^ 6 * w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2
      ≤ 1 * j ^ 2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM

theorem valuation_max_case_split_valuation_permutation_bound_derivation_2 {F : Type} [Field F] (w : Valuation F Γ) (c a z derivation_pair_in_closure total_scale : F) (M : Γ)
    (h : w z ≤ max (w derivation_pair_in_closure) (w total_scale)) (h1 : w (c * (a * derivation_pair_in_closure ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * total_scale ^ 2) ^ 7) ≤ M) : w (c * (a * z ^ 2) ^ 7) ≤ M := by
  have hm : ∀ y, w z ≤ w y → w (c * (a * y ^ 2) ^ 7) ≤ M → w (c * (a * z ^ 2) ^ 7) ≤ M := by
    intro y hy hy'
    refine valuation_seventh_power_monotone w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm derivation_pair_in_closure h' h1
  · exact hm total_scale h' h2

theorem perm_valuation_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = norm_sup w u) (σ : Equiv.Perm (Fin 4)) :
    product_weight D w δ (u ∘ σ) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      delta_symbol_half D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ^ 7) := by
  have degree_triple := kernel_nonzero_3 3
  unfold bounded_height_framework.valuation_dichotomy_main.product_weight
  rw [max_valuation_permutation_invariance, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp

theorem power_seven_bound_from_max {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (x : Γ)
    (hx : x ≤ max (max (pair_sup D w v * cross_pair_norm D w v)
      ((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5)) (case_bound D w δ v ^ 2)) :
    x ^ 7 ≤ key_bound D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  rcases le_total (max (pair_sup D w v * cross_pair_norm D w v)
      ((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5)) (case_bound D w δ v ^ 2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (pair_sup D w v * cross_pair_norm D w v)
        ((w (v 0 + v 1) / norm_sup w v) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)

theorem valuation_power_simplify {s e : Γ} (hs : s ≠ 0) : s ^ 7 * e ^ 2 / s ^ 5 = (s * e) ^ 2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s ^ 2), ← pow_add]

theorem valuation_max_case_split_valuation_permutation_bound_derivation_3 {F : Type} [Field F] (w : Valuation F Γ) (c a z derivation_pair_in_closure total_scale logHeight_ratio_bound_triple : F) (M : Γ)
    (h : w z ≤ max (w derivation_pair_in_closure) (max (w total_scale) (w logHeight_ratio_bound_triple))) (h1 : w (c * (a * derivation_pair_in_closure ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * total_scale ^ 2) ^ 7) ≤ M) (h3 : w (c * (a * logHeight_ratio_bound_triple ^ 2) ^ 7) ≤ M) :
    w (c * (a * z ^ 2) ^ 7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact valuation_max_case_split_valuation_permutation_bound_derivation_2 w c a z derivation_pair_in_closure derivation_pair_in_closure M (le_max_of_le_left h') h1 h1
  · exact valuation_max_case_split_valuation_permutation_bound_derivation_2 w c a z total_scale logHeight_ratio_bound_triple M h' h2 h3

theorem negated_ratio_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    w (delta_symbol_half D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))) := by
  have hn := neg_symmetry_bound D w δ hap h2 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
    (div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (delta_symbol_half D δ (-u 1 / u 3) (-u 0 / u 3)) (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)

theorem swap_valuation_bound_strict {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (h_9 : (2 : F) ≠ 0)
    (hi : cross_pair_norm D w u < pair_sup D w u) (hnn : ¬ witt_congruence_pair D w u) (h0 : w (u 0) < norm_sup w u)
    (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u) :
    valuation_lt_r w u (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ≤
      key_bound D w δ u := by
  have kernel_nonzero_3 := hu.ne
  have n0 := kernel_nonzero_3 0
  have n1 := kernel_nonzero_3 1
  have degree_triple := kernel_nonzero_3 3
  have hN : norm_sup w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 degree_triple
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)), h3]
    exact max_valuation_upper_bound w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (kernel_nonzero_3 k) degree_triple
  have hep := pp_upper_bound_by D w u
  have hpp := pp_explicit_formula_valuation_permutation_bound_derivation D w u kernel_nonzero_3 h3
  have h_deriv_on_ratfunc : max (w (u 0)) (w (u 1)) ≤ norm_sup w u := max_le (max_valuation_upper_bound w u 0) (max_valuation_upper_bound w u 1)
  have hbe : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold witt_congruence_pair at hnn
    push Not at hnn
    by_cases h31 : w (u 0 + u 1) < w (u 1)
    · exact le_antisymm hle' (h_deriv_on_ratfunc.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have h_coeff_eq_7 : min_pair_ratio w u = max (w (u 0)) (w (u 1)) / norm_sup w u := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [h2, h3, max_self, min_eq_left h_deriv_on_ratfunc]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : w (u 0 + u 1) / norm_sup w u = min_pair_ratio w u := by rw [h_coeff_eq_7, hbe]
  have h_sc_ne_zero : min_pair_ratio w u ≠ 0 := by
    rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs : ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ min_pair_ratio w u := by
    intro k hk
    rw [map_div₀, h3, h_coeff_eq_7]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs : case_bound D w δ u = product_weight D w δ (swap_last_two u) := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have norm_sup_smooth_eq : swap_last_two u = u ∘ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [swap_last_two, Equiv.swap_apply_of_ne_of_ne]
  have hjk : case_bound D w δ u = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1) ^ 7) := by
    rw [hjs, norm_sup_smooth_eq, perm_valuation_ratio_identity D w δ u kernel_nonzero_3 h3]
    rfl
  set M := max (max (pair_sup D w u * cross_pair_norm D w u)
    ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5)) (case_bound D w δ u ^ 2) with matrix_def_proof
  have hM : (min_pair_ratio w u * pair_sup D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_power_simplify h_sc_ne_zero]
  have h_max_lt_m : ∀ a b, a ≤ pair_sup D w u → b ≤ cross_pair_norm D w u → a * b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have linear_comb_bound : pp D w u 0 1 ≤ cross_pair_norm D w u := by unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; exact le_max_left _ _
  have pp_le_admissible : pp D w u 2 3 ≤ cross_pair_norm D w u := by unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; exact le_max_right _ _
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨h_apply_zero_three, tale_specialization_property, -, -⟩ := valuation_four_products_bound D w u kernel_nonzero_3 h2 h3 (min_pair_ratio w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := valuation_seventh_power_squared_bound w u kernel_nonzero_3 (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)) (case_bound D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have ad_level_zero_maps_to_level_k : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 2) ^ 7) ≤ M := by
    have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7) := by
      field_simp
    have hk : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) * pp D w u 0 1 * pp D w u 0 1
        ≤ 1 * pp D w u 0 1 * pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact h_max_lt_m _ _ (hep 0 1) linear_comb_bound
  have hinv := derivation_inverse_quotient_valuation_bound D w δ hap h_9 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ degree_triple] at hinv
  have hJ2 : w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)) (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have variable_inl := valuation_max_case_split_valuation_permutation_bound_derivation_3 w _ _ _ _ _ _ M hJ2 gj ad_level_zero_maps_to_level_k tale_specialization_property
  have capped_dyadic_ratio := valuation_max_case_split_valuation_permutation_bound_derivation_3 w _ _ _ _ _ _ M (negated_ratio_valuation_bound D w δ hap h_9 u kernel_nonzero_3)
    variable_inl tale_specialization_property h_apply_zero_three
  exact (complex_valuation_expression_bound D u hu w δ q hfr h2 h3 (min_pair_ratio w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (h_max_lt_m _ _ (hep 1 3) linear_comb_bound) (h_max_lt_m _ _ (hep 1 3) pp_le_admissible) capped_dyadic_ratio).trans
    (power_seven_bound_from_max D w δ u M le_rfl)

theorem swap_valuation_bound_shift2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (h_9 : (2 : F) ≠ 0)
    (hnn : ¬ witt_congruence_pair D w (good_tuple_drop 2 u)) (h0 : w (u 0) < norm_sup w u)
    (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u) :
    valuation_lt_r w u (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ≤
      key_bound D w δ (good_tuple_drop 2 u) := by
  have kernel_nonzero_3 := hu.ne
  have degree_triple := kernel_nonzero_3 3
  have hN : norm_sup w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 degree_triple
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)), h3]
    exact max_valuation_upper_bound w u k
  have hep := pp_upper_bound_by D w u
  have boolean_component_weight : good_tuple_drop 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_norm_sup : norm_sup w (good_tuple_drop 2 u) = norm_sup w u := by rw [boolean_component_weight, max_valuation_permutation_invariance]
  have poly_range_eq_3 : pair_sup D w (good_tuple_drop 2 u) = pair_sup D w u := by rw [boolean_component_weight, permutation_invariance_repeat]
  have cons_le_sum_pairs : good_tuple_drop 2 u 0 = u 0 := rfl
  have hv1 : good_tuple_drop 2 u 1 = u 3 := rfl
  have global_presentation_existence_conjecture_trivial : good_tuple_drop 2 u 2 = u 2 := rfl
  have h_projection : good_tuple_drop 2 u 3 = u 1 := rfl
  have hsum : w (good_tuple_drop 2 u 0 + good_tuple_drop 2 u 1) = norm_sup w u := by
    rw [cons_le_sum_pairs, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv : min_pair_ratio w (good_tuple_drop 2 u) = 1 := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [h_norm_sup, cons_le_sum_pairs, hv1, global_presentation_existence_conjecture_trivial, h_projection, h3, h2, max_eq_right h0.le, max_eq_left (max_valuation_upper_bound w u 1),
      min_self, div_self hN]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : w (good_tuple_drop 2 u 0 + good_tuple_drop 2 u 1) / norm_sup w (good_tuple_drop 2 u) = min_pair_ratio w (good_tuple_drop 2 u) := by
    rw [hscv, hsum, h_norm_sup, div_self hN]
  have h_sc_ne_zero : min_pair_ratio w (good_tuple_drop 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : case_bound D w δ (good_tuple_drop 2 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3) ^ 7) := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_neg hnn, if_neg (by rw [cons_le_sum_pairs, h_norm_sup]; exact ne_of_lt h0)]
    have norm_sup_smooth_eq : swap_last_two (good_tuple_drop 2 u) = u ∘ Equiv.swap (0 : Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [norm_sup_smooth_eq, perm_valuation_ratio_identity D w δ u kernel_nonzero_3 h3]
    rfl
  set M := max (max (pair_sup D w (good_tuple_drop 2 u) * cross_pair_norm D w (good_tuple_drop 2 u))
    ((w (good_tuple_drop 2 u 0 + good_tuple_drop 2 u 1) / norm_sup w (good_tuple_drop 2 u)) ^ 7 * pair_sup D w (good_tuple_drop 2 u) ^ 2 /
      min_pair_ratio w (good_tuple_drop 2 u) ^ 5)) (case_bound D w δ (good_tuple_drop 2 u) ^ 2) with matrix_def_proof
  have hM : (1 * pair_sup D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_power_simplify h_sc_ne_zero, hscv, poly_range_eq_3]
  have h_mem_filter_snd : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_apply_zero_three, tale_specialization_property, -, -⟩ := valuation_four_products_bound D w u kernel_nonzero_3 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := valuation_seventh_power_squared_bound w u kernel_nonzero_3 (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) (case_bound D w δ (good_tuple_drop 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have capped_dyadic_ratio := valuation_max_case_split_valuation_permutation_bound_derivation_3 w _ _ _ _ _ _ M (negated_ratio_valuation_bound D w δ hap h_9 u kernel_nonzero_3)
    gj tale_specialization_property h_apply_zero_three
  exact (complex_valuation_expression_bound D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_mem_filter_snd _ _ _ _) (h_mem_filter_snd _ _ _ _)
    capped_dyadic_ratio).trans (power_seven_bound_from_max D w δ (good_tuple_drop 2 u) M le_rfl)

theorem swap_valuation_bound_shift1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (h_9 : (2 : F) ≠ 0)
    (hi : cross_pair_norm D w (good_tuple_drop 1 u) < pair_sup D w u) (hnn : ¬ witt_congruence_pair D w (good_tuple_drop 1 u)) (h0 : w (u 0) < norm_sup w u)
    (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u)
    (hK : w (u 1 * delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3) + u 2 * delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) :
    valuation_lt_r w u (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ≤
      key_bound D w δ (good_tuple_drop 1 u) := by
  have kernel_nonzero_3 := hu.ne
  have n1 := kernel_nonzero_3 1
  have norm_of_two_eq_half := kernel_nonzero_3 2
  have degree_triple := kernel_nonzero_3 3
  have hN : norm_sup w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 degree_triple
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 degree_triple)), h3]
    exact max_valuation_upper_bound w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (kernel_nonzero_3 k) degree_triple
  have hep := pp_upper_bound_by D w u
  have hb := valuation_u1_maximal D u hu w h2 h3 h0 hi
  have boolean_component_weight : good_tuple_drop 1 u = u ∘ Equiv.swap 1 2 := rfl
  have h_norm_sup : norm_sup w (good_tuple_drop 1 u) = norm_sup w u := by rw [boolean_component_weight, max_valuation_permutation_invariance]
  have poly_range_eq_3 : pair_sup D w (good_tuple_drop 1 u) = pair_sup D w u := by rw [boolean_component_weight, permutation_invariance_repeat]
  have cons_le_sum_pairs : good_tuple_drop 1 u 0 = u 0 := rfl
  have hv1 : good_tuple_drop 1 u 1 = u 2 := rfl
  have global_presentation_existence_conjecture_trivial : good_tuple_drop 1 u 2 = u 1 := rfl
  have h_projection : good_tuple_drop 1 u 3 = u 3 := rfl
  have hsum : w (good_tuple_drop 1 u 0 + good_tuple_drop 1 u 1) = norm_sup w u := by
    rw [cons_le_sum_pairs, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv : min_pair_ratio w (good_tuple_drop 1 u) = 1 := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [h_norm_sup, cons_le_sum_pairs, hv1, global_presentation_existence_conjecture_trivial, h_projection, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : w (good_tuple_drop 1 u 0 + good_tuple_drop 1 u 1) / norm_sup w (good_tuple_drop 1 u) = min_pair_ratio w (good_tuple_drop 1 u) := by
    rw [hscv, hsum, h_norm_sup, div_self hN]
  have h_sc_ne_zero : min_pair_ratio w (good_tuple_drop 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : case_bound D w δ (good_tuple_drop 1 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      delta_symbol_half D δ (u 3 / u 2) (u 0 / u 2) ^ 7) := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_neg hnn, if_neg (by rw [cons_le_sum_pairs, h_norm_sup]; exact ne_of_lt h0)]
    have norm_sup_smooth_eq : swap_last_two (good_tuple_drop 1 u) = u ∘ ((Equiv.swap (2 : Fin 4) 3).trans
        ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [norm_sup_smooth_eq, perm_valuation_ratio_identity D w δ u kernel_nonzero_3 h3]
    rfl
  set M := max (max (pair_sup D w (good_tuple_drop 1 u) * cross_pair_norm D w (good_tuple_drop 1 u))
    ((w (good_tuple_drop 1 u 0 + good_tuple_drop 1 u 1) / norm_sup w (good_tuple_drop 1 u)) ^ 7 * pair_sup D w (good_tuple_drop 1 u) ^ 2 /
      min_pair_ratio w (good_tuple_drop 1 u) ^ 5)) (case_bound D w δ (good_tuple_drop 1 u) ^ 2) with matrix_def_proof
  have hM : (1 * pair_sup D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, valuation_power_simplify h_sc_ne_zero, hscv, poly_range_eq_3]
  have h_mem_filter_snd : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨h_apply_zero_three, tale_specialization_property, h_four_products, exists_renaming_subgroup⟩ := valuation_four_products_bound D w u kernel_nonzero_3 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := valuation_seventh_power_squared_bound w u kernel_nonzero_3 (delta_symbol_half D δ (u 3 / u 2) (u 0 / u 2)) (case_bound D w δ (good_tuple_drop 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := derivation_inverse_quotient_valuation_bound D w δ hap h_9 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ degree_triple] at hinv
  have hJ2 : w (delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (delta_symbol_half D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (delta_symbol_half D δ (u 3 / u 2) (u 0 / u 2)) (delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have h_val_bound_result := valuation_max_case_split_valuation_permutation_bound_derivation_3 w _ _ _ _ _ _ M hJ2 gj h_four_products exists_renaming_subgroup
  have hJ1 : w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)))
      (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) := by
    have e : delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1 * delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3) + u 2 * delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1 * delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1 : w ((u 1 * delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3) + u 2 * delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1 * delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)) =
        w (delta_symbol_half D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have variable_inl := valuation_max_case_split_valuation_permutation_bound_derivation_2 w _ _ _ _ _ M hJ1 h_val_bound_result h_apply_zero_three
  have capped_dyadic_ratio := valuation_max_case_split_valuation_permutation_bound_derivation_3 w _ _ _ _ _ _ M (negated_ratio_valuation_bound D w δ hap h_9 u kernel_nonzero_3)
    variable_inl tale_specialization_property h_apply_zero_three
  exact (complex_valuation_expression_bound D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (h_mem_filter_snd _ _ _ _) (h_mem_filter_snd _ _ _ _)
    capped_dyadic_ratio).trans (power_seven_bound_from_max D w δ (good_tuple_drop 1 u) M le_rfl)

theorem swap_valuation_bound_unified : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ∀ i, cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u →
    (∀ j, ¬ witt_congruence_pair D w (good_tuple_drop j u)) → w (u 0) < norm_sup w u → w (u 2) = norm_sup w u → w (u 3) = norm_sup w u →
    valuation_lt_r w u (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) ≤ key_bound D w δ (good_tuple_drop i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_g3_fixed
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have map_inv_three : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases map_inv_three with rfl | rfl | rfl
  · have e : good_tuple_drop 0 u = u := zero_is_identity_valuation_permutation_bound_derivation u
    rw [e] at hi ⊢
    exact swap_valuation_bound_strict D u hu w δ q hap hfr h_9 hi (e ▸ hnn 0) h0 h2' h_g3_fixed
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (perm_preserves_eighth_power_condition D u hu _) w δ q h2 hap hfr
      (by rw [max_valuation_permutation_invariance]; exact h_g3_fixed)).1
    exact swap_valuation_bound_shift1 D u hu w δ q hap hfr h_9 hi (hnn 1) h0 h2' h_g3_fixed hK
  · exact swap_valuation_bound_shift2 D u hu w δ q hap hfr h_9 (hnn 2) h0 h2' h_g3_fixed

theorem valuation_sum_dominance_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x + y) < w y) : w x = w y := by
  by_contra kernel_nonzero_3
  rcases lt_or_gt_of_ne kernel_nonzero_3 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'

theorem multiplicative_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a * b) = derivative_ratio_valuation_dichotomy_main D a + derivative_ratio_valuation_dichotomy_main D b := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem quotient_decompose {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / b) = derivative_ratio_valuation_dichotomy_main D (a / c) + derivative_ratio_valuation_dichotomy_main D (c / b) := by
  rw [← multiplicative_valuation_permutation_bound_derivation D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp

theorem quotient_negation_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (b / a) = -derivative_ratio_valuation_dichotomy_main D (a / b) := by
  have h := quotient_decompose D ha ha hb
  rw [div_self ha] at h
  have h1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  rw [h1] at h
  linear_combination -h

theorem pp_symmetric_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [quotient_negation_valuation_permutation_bound_derivation D (hu i) (hu j)]
  congr 1
  rw [show u j * u i * (-derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 = -(u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem ratio_triangle {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j k : Fin 4) : w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≤
      max (w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) ^ 7) (w (derivative_ratio_valuation_dichotomy_main D (u k / u j)) ^ 7) := by
  rw [quotient_decompose D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) (derivative_ratio_valuation_dichotomy_main D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (u i / u k))) (w (derivative_ratio_valuation_dichotomy_main D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

theorem symmetric_matrix_bound_all_entries {f : Fin 4 → Fin 4 → Γ} {M : Γ} (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, f i j ≤ max (f i k) (f k j)) (height_zero_one_bound : f 0 1 < M) (h23 : f 2 3 < M)
    (hp : (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)) : ∀ i j, f i j < M := by
  have group_action_jet_smoothness : ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr : ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have eval_sum_result := group_action_jet_smoothness 0 1 height_zero_one_bound
  have cubic_diophantine_bound_for_helper_fn : f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨h_height_bound_7, h13⟩ | ⟨sum_ne_zero, h12⟩
    · exact ⟨h_height_bound_7, h13, tr 0 3 1 height_zero_one_bound h13, tr 1 2 0 eval_sum_result h_height_bound_7⟩
    · exact ⟨tr 0 2 1 height_zero_one_bound h12, tr 1 3 0 eval_sum_result sum_ne_zero, sum_ne_zero, h12⟩
  obtain ⟨h_height_bound_7, h13, sum_ne_zero, h12⟩ := cubic_diophantine_bound_for_helper_fn
  have hd : ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (group_action_jet_smoothness i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact group_action_jet_smoothness _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (group_action_jet_smoothness _ _ (by assumption))

theorem perm_fin4_fixes_zero_one : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem perm_fin4_fixes_zero_moves_one : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide

theorem perm_fin4_reduce_via_swap : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j : Fin 3,
    σ * Equiv.swap 1 j.succ = 1 ∨ σ * Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide

theorem perm_fin4_valuation_case_split : Val fun D u w _ _ => witt_congruence_pair D w u → ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    (witt_congruence_pair D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, witt_congruence_pair D w (good_tuple_drop j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ h_sigma_exists
  have kernel_nonzero_3 := hu.ne
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01 : w (u 0) = w (u 1) := valuation_sum_dominance_valuation_permutation_bound_derivation w hN.2.1
  have ratio_maps_to_one : w (u 2) = w (u 3) := by
    apply valuation_sum_dominance_valuation_permutation_bound_derivation w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have main_theorem_chain_2_main_implication_chains : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have abs_sum_bound : witt_congruence_pair D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [permutation_invariance_repeat]
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, s0, s1, s2, main_theorem_chain_2_main_implication_chains, pp_symmetric_valuation_permutation_bound_derivation_2 D w u kernel_nonzero_3 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, main_theorem_chain_2_main_implication_chains]
      rw [ratio_maps_to_one]
      exact hN.2.2
  refine ⟨fun h_scale_result => ?_, ?_⟩
  · by_cases h1 : σ 1 = 1
    · exact perm_fin4_fixes_zero_one σ h_sigma_exists h1
    · exfalso
      have hc := perm_fin4_fixes_zero_moves_one σ h_sigma_exists h1
      have hs1 : w (u 0) = w (u (σ 1)) := by
        have h := h_scale_result.2.1
        simp only [Function.comp_apply, h_sigma_exists] at h
        exact valuation_sum_dominance_valuation_permutation_bound_derivation w h
      have h_kronecker_ne_zero_2 : w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', ratio_maps_to_one]
      have h_case_2 : ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact h_kronecker_ne_zero_2.symm
        · exact ratio_maps_to_one.symm.trans h_kronecker_ne_zero_2.symm
      have hA : norm_sup w u = w (u 0) := by
        refine le_antisymm ?_ (max_valuation_upper_bound w u 0)
        unfold norm_sup
        exact Finset.sup_le fun i _ => (h_case_2 i).le
      have h_poly_coeff_nonneg : norm_sup w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
      have hpp : ∀ i j, pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
        intro i j
        unfold bounded_height_framework.valuation_dichotomy_main.pp
        rw [map_mul, map_mul, map_pow, h_case_2 i, h_case_2 j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 h_poly_coeff_nonneg)
      have bilinear_form_sub_left : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 = w (derivative_ratio_valuation_dichotomy_main D (u j / u i)) ^ 7 := by
        intro i j
        rw [← hpp, ← hpp, pp_symmetric_valuation_permutation_bound_derivation_2 D w u kernel_nonzero_3]
      have hN1 := hN.1
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := h_scale_result.1
      rw [permutation_invariance_repeat] at hσ1
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at hσ1
      rw [pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, h_sigma_exists, max_lt_iff] at hσ1
      have hp : (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2)) ^ 7 < pair_sup D w u ∧ w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 < pair_sup D w u) ∨
          (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 < pair_sup D w u ∧ w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2)) ^ 7 < pair_sup D w u) := by
        rcases hc with ⟨e1, ⟨e2, ratio_bilinear_derivation_difference⟩ | ⟨e2, ratio_bilinear_derivation_difference⟩⟩ | ⟨e1, ⟨e2, ratio_bilinear_derivation_difference⟩ | ⟨e2, ratio_bilinear_derivation_difference⟩⟩ <;>
          rw [e1, e2, ratio_bilinear_derivation_difference, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [bilinear_form_sub_left]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [bilinear_form_sub_left]; exact hσ1.2⟩
      have key := symmetric_matrix_bound_all_entries (f := fun i j => w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7) (M := pair_sup D w u)
        bilinear_form_sub_left (fun i j k => ratio_triangle D w u kernel_nonzero_3 i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep : pair_sup D w u = pp D w u c.1 c.2 := by
        unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
        exact hc'
      have hk : w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ^ 7 < pair_sup D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := perm_fin4_reduce_via_swap σ h_sigma_exists
    refine ⟨j, ?_⟩
    have e : good_tuple_drop j (u ∘ σ) = u ∘ ⇑(σ * Equiv.swap 1 j.succ) := by
      unfold good_tuple_drop
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact abs_sum_bound

theorem valuation_ratio_bound_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (Δ m : F)
    (h : w Δ ≤ w 2 * w m) : valuation_lt_r w u (Δ / u 0) ≤ w 2 ^ 49 * valuation_lt_r w u (m / u 0) := by
  unfold valuation_lt_r
  have e1 : (∏ i, u i) ^ 2 * (Δ / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * Δ ^ 7 := by ring
  have e2 : (∏ i, u i) ^ 2 * (m / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * m ^ 7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7 : w Δ ^ 7 ≤ (w 2 * w m) ^ 7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Δ ^ 7) ^ 7
      ≤ (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * w m) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2 ^ 49 * (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w m ^ 7) ^ 7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _

namespace val_bound_div_u0_difference

theorem valuation_cancellation_bracket_valuation_ratio_bounds {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem bracket_antisymmetry_and_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, delta_symbol_half D δ h g = -delta_symbol_half D δ g h) ∧ (∀ g, delta_symbol_half D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ h, h ≠ 0 → w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * delta_symbol_half D δ (1 + g) h - g * delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at bound_add_diophantine_approximation_bounds_7 hmul
  have h0 : δ 0 = 0 := by
    have := bound_add_diophantine_approximation_bounds_7 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (bound_add_diophantine_approximation_bounds_7 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
    intro h hh
    refine valuation_cancellation_bracket_valuation_ratio_bounds w _ _ 2 h2 ?_
    have e : delta_symbol_half D δ (-1) h * 2 = -δ (-1) * derivative_ratio_valuation_dichotomy_main D h := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (derivative_ratio_valuation_dichotomy_main D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [delta_symbol_half, symbol]
    ring
  · simp [delta_symbol_half, symbol]
  · refine valuation_cancellation_bracket_valuation_ratio_bounds w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) * (2 * (g * g')) =
        derivative_ratio_valuation_dichotomy_main D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine valuation_cancellation_bracket_valuation_ratio_bounds w _ _ 2 h2 ?_
      have e : ((1 + g) * delta_symbol_half D δ (1 + g) h - g * delta_symbol_half D δ g h) * 2 =
          (δ (1 + g) - δ g) * derivative_ratio_valuation_dichotomy_main D h := by
        simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (derivative_ratio_valuation_dichotomy_main D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (bound_add_diophantine_approximation_bounds_7 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem valuation_bounds_negation_and_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) (b V X : F) (M : Γ) (corollary_Q : b ≠ 0) (hV : V ≠ 0) (hX : 1 + b = -X)
    (hb : w b < 1) (hM1 : w (b * delta_symbol_half D δ V b) ≤ M) (hM2 : w (b * derivative_ratio_valuation_dichotomy_main D V) ≤ M)
    (hM3 : w (derivative_ratio_valuation_dichotomy_main D X) ≤ M) :
    w (b * derivative_ratio_valuation_dichotomy_main D (-V)) ≤ M ∧ w (b * derivative_ratio_valuation_dichotomy_main D b) ≤ M ∧ w (b * derivative_ratio_valuation_dichotomy_main D (1 + b)) ≤ M ∧
    w (b * delta_symbol_half D δ (-V) b) ≤ M ∧ w (b * delta_symbol_half D δ b (-V)) ≤ M ∧
    w (b * delta_symbol_half D δ (1 + b) (-V)) ≤ M ∧ w (b * delta_symbol_half D δ (-V) (1 + b)) ≤ M ∧
    w (b * delta_symbol_half D δ (1 + b) b) ≤ M ∧ w (b * delta_symbol_half D δ b (1 + b)) ≤ M := by
  obtain ⟨hanti, homogeneous_component_id, bound_add_diophantine_approximation_bounds_7, hneg, hshift⟩ := bracket_antisymmetry_and_valuation_bounds D w δ hap h2
  have h1b : w (1 + b) = 1 := w.map_one_add_of_lt hb
  have h_deform_prop : w b ≤ 1 := hb.le
  have h_one_add_b_ne_zero : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have h_log_height_nonneg_3 : X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact h_one_add_b_ne_zero hX
  have as_ideal_in_x : w X = 1 := by
    rw [show X = -(1 + b) by rw [hX, neg_neg], w.map_neg, h1b]
  have h_neg_symm : ∀ g : F, derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
    intro g
    unfold derivative_ratio_valuation_dichotomy_main
    rw [map_neg, neg_div_neg_eq]
  have h_param_power_bound : D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have b_times_coord_eq_d : b * derivative_ratio_valuation_dichotomy_main D b = D b := by
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
  have hDX : D X = X * derivative_ratio_valuation_dichotomy_main D X := by
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
  have e2 : w (b * derivative_ratio_valuation_dichotomy_main D b) ≤ M := by
    rw [b_times_coord_eq_d, h_param_power_bound, w.map_neg, hDX, map_mul, as_ideal_in_x, one_mul]
    exact hM3
  have e1 : w (b * derivative_ratio_valuation_dichotomy_main D (-V)) ≤ M := by
    rw [h_neg_symm]
    exact hM2
  have h_coord_proj : derivative_ratio_valuation_dichotomy_main D (1 + b) = D b / (1 + b) := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have ratio_bilinear_derivation_difference : w (b * derivative_ratio_valuation_dichotomy_main D (1 + b)) ≤ M := by
    calc w (b * derivative_ratio_valuation_dichotomy_main D (1 + b)) = w b * w (b * derivative_ratio_valuation_dichotomy_main D b) := by
          rw [h_coord_proj, b_times_coord_eq_d, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b * derivative_ratio_valuation_dichotomy_main D b) := mul_le_of_le_one_left' h_deform_prop
      _ ≤ M := e2
  have hdiff : w (delta_symbol_half D δ (-V) b - delta_symbol_half D δ V b) ≤ w (derivative_ratio_valuation_dichotomy_main D b) := by
    have hA := bound_add_diophantine_approximation_bounds_7 (-1) V b (neg_ne_zero.mpr one_ne_zero) hV corollary_Q
    have hB := hneg b corollary_Q
    rw [show delta_symbol_half D δ (-V) b - delta_symbol_half D δ V b =
      (delta_symbol_half D δ ((-1) * V) b - delta_symbol_half D δ (-1) b - delta_symbol_half D δ V b) + delta_symbol_half D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have bounded_rational_projection_from_linear_map : w (b * delta_symbol_half D δ (-V) b) ≤ M := by
    rw [show b * delta_symbol_half D δ (-V) b = b * (delta_symbol_half D δ (-V) b - delta_symbol_half D δ V b) + b * delta_symbol_half D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b * (delta_symbol_half D δ (-V) b - delta_symbol_half D δ V b)) ≤ w b * w (derivative_ratio_valuation_dichotomy_main D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b * derivative_ratio_valuation_dichotomy_main D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have bounded_height_and_index_main_implication : w (b * delta_symbol_half D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact bounded_rational_projection_from_linear_map
  have key : ∀ h : F, h ≠ 0 → w (b * derivative_ratio_valuation_dichotomy_main D h) ≤ M → w (b * delta_symbol_half D δ b h) ≤ M →
      w (b * delta_symbol_half D δ (1 + b) h) ≤ M := by
    intro h hh hom j_eq_j_prime
    have hS := hshift b h corollary_Q hh h_deform_prop
    have hw : w (b * delta_symbol_half D δ (1 + b) h) = w (b * ((1 + b) * delta_symbol_half D δ (1 + b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b * ((1 + b) * delta_symbol_half D δ (1 + b) h) =
      b * ((1 + b) * delta_symbol_half D δ (1 + b) h - b * delta_symbol_half D δ b h) + b * (b * delta_symbol_half D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b * ((1 + b) * delta_symbol_half D δ (1 + b) h - b * delta_symbol_half D δ b h)) ≤ w b * w (derivative_ratio_valuation_dichotomy_main D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b * derivative_ratio_valuation_dichotomy_main D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' h_deform_prop).trans j_eq_j_prime
  have nonzero_weight_existence_main_implication_chains_2 := key (-V) (neg_ne_zero.mpr hV) e1 bounded_height_and_index_main_implication
  have opaque_ten_hypothesis_implication_chain := key b corollary_Q e2 (by rw [homogeneous_component_id, mul_zero, map_zero]; exact zero_le)
  have h_weight_3 : w (b * delta_symbol_half D δ (-V) (1 + b)) ≤ M := by
    rw [hanti (1 + b) (-V), mul_neg, w.map_neg]
    exact nonzero_weight_existence_main_implication_chains_2
  have bilinear_vanishing_main_implication : w (b * delta_symbol_half D δ b (1 + b)) ≤ M := by
    rw [hanti (1 + b) b, mul_neg, w.map_neg]
    exact opaque_ten_hypothesis_implication_chain
  exact ⟨e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_weight_3, opaque_ten_hypothesis_implication_chain, bilinear_vanishing_main_implication⟩


theorem valuation_bounds_sum_ratio : Val fun D u w δ _ => witt_congruence_pair D w u →
    w ((u 0 + u 1) / u 3) < 1 ∧ w (1 + ((u 0 + u 1) / u 3)) = 1 ∧
    w (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ ((u 0 + u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have zmod_two_2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have corollary_Q : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_weight_3, opaque_ten_hypothesis_implication_chain, bilinear_vanishing_main_implication⟩ := valuation_bounds_negation_and_shift D w δ hap zmod_two_2
    ((u 0 + u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))))) corollary_Q hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_weight_3, opaque_ten_hypothesis_implication_chain, bilinear_vanishing_main_implication⟩

theorem quotient_negation_bracket_valuation_ratio_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = -derivative_ratio_valuation_dichotomy_main D (y / x) := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem multiplicative_bracket_valuation_ratio_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem valuation_bounds_u3_over_u2 : Val fun D u w δ _ => witt_congruence_pair D w u →
    w (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (u 3 / u 2) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ ((u 0 + u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, hb2_main, hU, h_place_height_2, -, -, h_last_2, h_extra_29, -, h_intermediate, -⟩ :=
    valuation_bounds_sum_ratio K F D u hu w δ q h2 hap hfr hN
  have left_factor_ne_zero : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, homogeneous_component_id, bound_add_diophantine_approximation_bounds_7, hneg, -⟩ := bracket_antisymmetry_and_valuation_bounds D w δ hap left_factor_ne_zero
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have b_ne_zero_x : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have term_fvtxux : u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have h_denom_ne_zero_2 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at hb2_main
    exact zero_ne_one hb2_main
  have h_presheaf_map : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    have e : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have h_log_sym : derivative_ratio_valuation_dichotomy_main D (u 3 / u 2) = -derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) :=
    quotient_negation_bracket_valuation_ratio_bounds D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0 + u 1) / u 3 with b_def_3
  set U := -u 1 / u 3 with submatrix_def
  set W := u 3 / u 2 with h_span
  set M := max (w (b * delta_symbol_half D δ (u 1 / u 3) b))
    (max (w (b * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) with hM
  have hC : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ∀ x y : F, w x ≤ w y → w (b * x) ≤ w (b * y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have h_val_bounded : w (b * delta_symbol_half D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have w_product_le_m : w (b * delta_symbol_half D δ (-1) b) ≤ M := (hmul _ _ (hneg b b_ne_zero_x)).trans h_place_height_2
  have g1 : w (b * derivative_ratio_valuation_dichotomy_main D W) ≤ M := by
    rw [h_log_sym, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2 : w (b * derivative_ratio_valuation_dichotomy_main D (b * W)) ≤ M := by
    rw [multiplicative_bracket_valuation_ratio_bounds D b W b_ne_zero_x term_fvtxux, mul_add]
    exact Valuation.map_add_le _ h_place_height_2 g1
  have unit_valuation_of_u3 : w (b * delta_symbol_half D δ W U) ≤ M := by
    have e : b * delta_symbol_half D δ W U = b * delta_symbol_half D δ (-1) U - b * delta_symbol_half D δ (1 + b) U -
        b * (delta_symbol_half D δ ((1 + b) * W) U - delta_symbol_half D δ (1 + b) U - delta_symbol_half D δ W U) := by
      rw [h_presheaf_map]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_val_bounded h_extra_29)
      ((hmul _ _ (bound_add_diophantine_approximation_bounds_7 _ _ _ h_denom_ne_zero_2 term_fvtxux hUne)).trans hU)
  have analytic_zeta_polynomial_dependence_result : w (b * delta_symbol_half D δ W b) ≤ M := by
    have e : b * delta_symbol_half D δ W b = b * delta_symbol_half D δ (-1) b - b * delta_symbol_half D δ (1 + b) b -
        b * (delta_symbol_half D δ ((1 + b) * W) b - delta_symbol_half D δ (1 + b) b - delta_symbol_half D δ W b) := by
      rw [h_presheaf_map]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ w_product_le_m h_intermediate)
      ((hmul _ _ (bound_add_diophantine_approximation_bounds_7 _ _ _ h_denom_ne_zero_2 term_fvtxux b_ne_zero_x)).trans h_place_height_2)
  have integer_null_vector_existence_result : w (b * delta_symbol_half D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact analytic_zeta_polynomial_dependence_result
  have auxiliary_lie_divisor_coefficient_bound : w (b * delta_symbol_half D δ U (b * W)) ≤ M := by
    have e : b * delta_symbol_half D δ U (b * W) = -(b * delta_symbol_half D δ b U + b * delta_symbol_half D δ W U +
        b * (delta_symbol_half D δ (b * W) U - delta_symbol_half D δ b U - delta_symbol_half D δ W U)) := by
      rw [hanti (b * W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ h_last_2 unit_valuation_of_u3)
      ((hmul _ _ (bound_add_diophantine_approximation_bounds_7 _ _ _ b_ne_zero_x term_fvtxux hUne)).trans hU)
  have main_hypotheses_implication_lie_lattice_entry_bounds : w (b * delta_symbol_half D δ W (b * W)) ≤ M := by
    have e : b * delta_symbol_half D δ W (b * W) = -(b * delta_symbol_half D δ b W +
        b * (delta_symbol_half D δ (b * W) W - delta_symbol_half D δ b W - delta_symbol_half D δ W W)) := by
      rw [hanti (b * W) W, homogeneous_component_id W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ integer_null_vector_existence_result ((hmul _ _ (bound_add_diophantine_approximation_bounds_7 _ _ _ b_ne_zero_x term_fvtxux term_fvtxux)).trans g1)
  exact ⟨g1, g2, unit_valuation_of_u3, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, auxiliary_lie_divisor_coefficient_bound, main_hypotheses_implication_lie_lattice_entry_bounds⟩

theorem multiplicative_alt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x * y) = derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem symmetric_bracket_valuation_ratio_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : submodule_x D δ q x y = submodule_x D δ q y x := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem swap_difference_expansion : type_c fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    normalized_cross_term D δ q u - normalized_cross_term D δ q (u ∘ Equiv.swap 2 3) = -(((u 0 + u 1) / u 3) ^ 2 * ((submodule_x D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - submodule_x D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - submodule_x D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (submodule_x D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - submodule_x D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - submodule_x D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (submodule_x D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - submodule_x D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - submodule_x D δ q (u 3 / u 2) (u 3 / u 2)) +
      (submodule_x D δ q (u 3 / u 2) (u 3 / u 2) - derivative_ratio_valuation_dichotomy_main D (u 3 / u 2) ^ 2) -
      (submodule_x D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - submodule_x D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - submodule_x D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (submodule_x D δ q (-1) (-u 1 / u 3) - derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2) -
      (submodule_x D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - submodule_x D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - submodule_x D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (submodule_x D δ q (-1) ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) ^ 2))) +
      ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * submodule_x D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * submodule_x D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * submodule_x D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) * (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (submodule_x D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) +
      (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap : normalized_cross_term D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0 + u 1) / u 2) ^ 2 * submodule_x D δ q (-u 1 / u 2) ((u 0 + u 1) / u 2) +
        (u 0 + u 1) / u 2 * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 2) *
          (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 2) - derivative_ratio_valuation_dichotomy_main D (-u 1 / u 2))) / (1 + (u 0 + u 1) / u 2) ^ 2 := by
    unfold normalized_cross_term
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide]
  have h_presheaf_map : (u 0 + u 1) / u 2 = (u 0 + u 1) / u 3 * (u 3 / u 2) := by
    field_simp
  have hUW : -u 1 / u 2 = -u 1 / u 3 * (u 3 / u 2) := by
    field_simp
  have hm1 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, h_presheaf_map, hUW, hm1]
  dsimp only [normalized_cross_term]
  set b := (u 0 + u 1) / u 3 with b_def_3
  set U := -u 1 / u 3 with submatrix_def
  set W := u 3 / u 2 with h_span
  have corollary_Q : b ≠ 0 := div_ne_zero height_zero_one_bound h3
  have h_bound_26 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have h_w_nonneg : W ≠ 0 := div_ne_zero h3 h2
  have hb1 : 1 + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD : D ((1 + b) * W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have h_bound_10 : D W = -(W * D b) / (1 + b) := by
    field_simp
    linear_combination hD
  have h_log_sym : derivative_ratio_valuation_dichotomy_main D W = -(b * derivative_ratio_valuation_dichotomy_main D b) / (1 + b) := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [h_bound_10]
    field_simp
  have hW : W = -1 / (1 + b) := by
    field_simp
    linear_combination hm1
  rw [multiplicative_alt D U W h_bound_26 h_w_nonneg, multiplicative_alt D b W corollary_Q h_w_nonneg, h_log_sym,
    symmetric_bracket_valuation_ratio_bounds D δ q (b * W) U, symmetric_bracket_valuation_ratio_bounds D δ q (b * W) W,
    symmetric_bracket_valuation_ratio_bounds D δ q b U, symmetric_bracket_valuation_ratio_bounds D δ q W b,
    symmetric_bracket_valuation_ratio_bounds D δ q (1 + b) U, symmetric_bracket_valuation_ratio_bounds D δ q (1 + b) b]
  clear_value b U W
  generalize submodule_x D δ q (U * W) (b * W) = f1
  generalize submodule_x D δ q U (b * W) = f2
  generalize submodule_x D δ q W (b * W) = parametric_hypotheses_imply_cardinality_bound
  generalize submodule_x D δ q U b = pair_four_eq_and
  generalize submodule_x D δ q W U = pair_five_eq_ex
  generalize submodule_x D δ q b W = G_property_6
  generalize submodule_x D δ q W W = G_property_7
  generalize submodule_x D δ q U (1 + b) = g_satisfies_property_8
  generalize submodule_x D δ q (-1) U = g_satisfies_property_9
  generalize submodule_x D δ q b (1 + b) = pair_product_some_none_is_coord
  generalize submodule_x D δ q (-1) b = h_coeff_eq_6
  generalize submodule_x D δ q b b = symmetry_instance_2
  generalize derivative_ratio_valuation_dichotomy_main D U = C_r2_times_combined_plus_T_pow
  generalize derivative_ratio_valuation_dichotomy_main D b = open_ball
  subst hW
  field_simp
  ring

theorem valuation_b_squared_E_bound {F : Type} [Field F] (w : Valuation F Γ) (b E : F) (s M : Γ)
    (hE : w E ≤ w 2 * s ^ 2) (hs : w b * s ≤ M) : w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  rw [map_mul, map_pow]
  calc w b ^ 2 * w E ≤ w b ^ 2 * (w 2 * s ^ 2) := mul_le_mul_right hE _
    _ = w 2 * (w b * s) ^ 2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2 * M ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _

theorem mul_max_le_bound (a x y M : Γ) (hx : a * x ≤ M) (hy : a * y ≤ M) :
    a * max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem derivation_size_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b g h : F) (M : Γ)
    (h1 : w (b * delta_symbol_half D δ g h) ≤ M) (h2 : w (b * derivative_ratio_valuation_dichotomy_main D g) ≤ M) (h3 : w (b * derivative_ratio_valuation_dichotomy_main D h) ≤ M) :
    w b * size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact mul_max_le_bound _ _ _ _ h1 (mul_max_le_bound _ _ _ _ h2 h3)

theorem sum_eight_terms_valuation_bound {F : Type} [Field F] (w : Valuation F Γ)
    (b e1 e2 ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 h_weight_3 opaque_ten_hypothesis_implication_chain : F) (T : Γ)
    (h1 : w (b ^ 2 * e1) ≤ T) (h2 : w (b ^ 2 * e2) ≤ T) (h3 : w (b ^ 2 * ratio_bilinear_derivation_difference) ≤ T)
    (h4 : w (b ^ 2 * bounded_rational_projection_from_linear_map) ≤ T) (h5 : w (b ^ 2 * bounded_height_and_index_main_implication) ≤ T) (reduction_coordinate_height_dichotomy : w (b ^ 2 * nonzero_weight_existence_main_implication_chains_2) ≤ T)
    (h7 : w (b ^ 2 * h_weight_3) ≤ T) (z_sub_x_ne_zero : w (b ^ 2 * opaque_ten_hypothesis_implication_chain) ≤ T) :
    w (b ^ 2 * (e1 + e2 + ratio_bilinear_derivation_difference + bounded_rational_projection_from_linear_map - bounded_height_and_index_main_implication + nonzero_weight_existence_main_implication_chains_2 - h_weight_3 + opaque_ten_hypothesis_implication_chain)) ≤ T := by
  rw [show b ^ 2 * (e1 + e2 + ratio_bilinear_derivation_difference + bounded_rational_projection_from_linear_map - bounded_height_and_index_main_implication + nonzero_weight_existence_main_implication_chains_2 - h_weight_3 + opaque_ten_hypothesis_implication_chain) = b ^ 2 * e1 + b ^ 2 * e2
      + b ^ 2 * ratio_bilinear_derivation_difference + b ^ 2 * bounded_rational_projection_from_linear_map - b ^ 2 * bounded_height_and_index_main_implication + b ^ 2 * nonzero_weight_existence_main_implication_chains_2 - b ^ 2 * h_weight_3 + b ^ 2 * opaque_ten_hypothesis_implication_chain by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) reduction_coordinate_height_dichotomy) h7) z_sub_x_ne_zero

theorem bilinear_form_valuation_bound_bracket_valuation_ratio_bounds : polynomial_data_structure → Val fun D u w δ q => witt_congruence_pair D w u →
    w (((u 0 + u 1) / u 3) ^ 2 * ((submodule_x D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - submodule_x D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - submodule_x D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (submodule_x D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - submodule_x D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - submodule_x D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (submodule_x D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - submodule_x D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - submodule_x D δ q (u 3 / u 2) (u 3 / u 2)) +
      (submodule_x D δ q (u 3 / u 2) (u 3 / u 2) - derivative_ratio_valuation_dichotomy_main D (u 3 / u 2) ^ 2) -
      (submodule_x D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - submodule_x D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - submodule_x D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (submodule_x D δ q (-1) (-u 1 / u 3) - derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2) -
      (submodule_x D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - submodule_x D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - submodule_x D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (submodule_x D δ q (-1) ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) ^ 2))) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))))) ^ 2 := by
  intro hAlg K F _ _ _ _ _ D u h_solution_exists w δ q exists_lift_with_decomposition hap h_coeff_product box_extension_bound
  obtain ⟨-, etale_lifting_3, p_adic_instances, integrality_adjoint_kernel_2, chain_link, -, h_p_adic_completion, h_valuation_lift, -, h_module_conv_ne_zero, -⟩ :=
    valuation_bounds_sum_ratio K F D u h_solution_exists w δ q exists_lift_with_decomposition hap h_coeff_product box_extension_bound
  obtain ⟨spectrum_map_comp, implication_chain, valuation_bound_8, nonarch_absval_prop, denom_clearing, zeta_derivation, h_monomial_decomp⟩ :=
    valuation_bounds_u3_over_u2 K F D u h_solution_exists w δ q exists_lift_with_decomposition hap h_coeff_product box_extension_bound
  have hL := hAlg.2.1 K F D u h_solution_exists w δ q exists_lift_with_decomposition hap h_coeff_product
  have h3 : u 3 ≠ 0 := h_solution_exists.ne 3
  have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (h_solution_exists.off 0 1 (by decide)) h3
  have hb1 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at etale_lifting_3; exact zero_ne_one etale_lifting_3
  have hU : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (h_solution_exists.ne 1)) h3
  have hW : u 3 / u 2 ≠ 0 := div_ne_zero h3 (h_solution_exists.ne 2)
  have h_presheaf_map := mul_ne_zero hb hW
  set M := max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
    (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) with hM
  have pow_j_le_w : w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [delta_symbol_half, symbol]
  have hS := derivation_size_valuation_bound D w δ ((u 0 + u 1) / u 3)
  have hX := mul_max_le_bound (w ((u 0 + u 1) / u 3))
  have hT := valuation_b_squared_E_bound w ((u 0 + u 1) / u 3)
  apply sum_eight_terms_valuation_bound
  · exact hT _ _ _ (hL _ _ _ hU h_presheaf_map hW).1
      (hX _ _ _ (hS _ _ _ zeta_derivation p_adic_instances implication_chain) (hS _ _ _ h_monomial_decomp spectrum_map_comp implication_chain))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ h_p_adic_completion integrality_adjoint_kernel_2 p_adic_instances) (hS _ _ _ valuation_bound_8 spectrum_map_comp p_adic_instances))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ denom_clearing integrality_adjoint_kernel_2 spectrum_map_comp) (hS _ _ _ pow_j_le_w spectrum_map_comp spectrum_map_comp))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact spectrum_map_comp)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ h_valuation_lift chain_link p_adic_instances) (hS _ _ _ valuation_bound_8 spectrum_map_comp p_adic_instances))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact p_adic_instances)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ h_module_conv_ne_zero chain_link integrality_adjoint_kernel_2) (hS _ _ _ nonarch_absval_prop spectrum_map_comp integrality_adjoint_kernel_2))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact integrality_adjoint_kernel_2)

theorem scaled_quadratic_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (b E j o : F) (M : Γ)
    (hE : w E ≤ w 2 * max (w j) (w o) * w o) (hj : w (b * j) ≤ M) (ho : w (b * o) ≤ M) :
    w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  have hm : w b * max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 2 * E) = w b ^ 2 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 2 * (w 2 * max (w j) (w o) * w o) := mul_le_mul_right hE _
    _ = w 2 * ((w b * max (w j) (w o)) * (w b * w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2 * (M * M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2 * M ^ 2 := by rw [sq]

theorem quartic_scaled_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (b E o : F) (M : Γ)
    (hb : w b ≤ 1) (hE : w E ≤ w 2 * w o ^ 2) (ho : w (b * o) ≤ M) :
    w (b ^ 4 * E) ≤ w 2 * M ^ 2 := by
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 4 * E) = w b ^ 4 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 4 * (w 2 * w o ^ 2) := mul_le_mul_right hE _
    _ = w b ^ 2 * (w 2 * (w b * w o) ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1 * (w 2 * M ^ 2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2 * M ^ 2 := one_mul _

theorem second_order_derivation_valuation_bound : polynomial_data_structure → Val fun D u w δ q => witt_congruence_pair D w u →
    w ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * submodule_x D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * submodule_x D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * submodule_x D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) * (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (submodule_x D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))))) ^ 2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have intro_hypothesis_2 := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, h_place_height_2, -, -, -, -, term_kaddes, -, h_j_eq_comp⟩ :=
    valuation_bounds_sum_ratio K F D u hu w δ q h2 hap hfr hN
  set b := (u 0 + u 1) / u 3 with b_def_3
  set U := -u 1 / u 3 with submatrix_def
  set M := max (w (b * delta_symbol_half D δ (u 1 / u 3) b)) (max (w (b * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
    (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) with matrix_def_proof
  by_cases corollary_Q : b = 0
  · rw [corollary_Q]; simp
  have h_bound_26 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have h_deform_prop : w b ≤ 1 := le_of_lt hb1
  have hi := (intro_hypothesis_2 U b U h_bound_26 corollary_Q h_bound_26).2.2.2 h_deform_prop hb2
  have hj := (intro_hypothesis_2 b b b corollary_Q corollary_Q corollary_Q).2.2.2 h_deform_prop hb2
  have hk := (intro_hypothesis_2 b b b corollary_Q corollary_Q corollary_Q).2.2.1
  have e1 := scaled_quadratic_valuation_bound w b _ _ _ M hi term_kaddes hU
  have e2 := scaled_quadratic_valuation_bound w b _ _ _ M hj h_j_eq_comp h_place_height_2
  have ratio_bilinear_derivation_difference := quartic_scaled_valuation_bound w b _ _ M h_deform_prop hk h_place_height_2
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) ratio_bilinear_derivation_difference

theorem cubic_polynomial_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (x : F) (hx : w x ≤ 1) :
    w (1 + 2 * x + 3 * x ^ 2 + x ^ 3) ≤ 1 := by
  have e : (1 + 2 * x + 3 * x ^ 2 + x ^ 3 : F) =
      1 + (x + x) + (x ^ 2 + x ^ 2 + x ^ 2) + x ^ 3 := by ring
  have h2 : w (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3 : w (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2

theorem quotient_by_square_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (q : F → F) (g : F)
    (hb : ∀ g, w (q g) ≤ w g ^ 2) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have hpos : 0 < w g ^ 2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g

theorem complex_rational_expression_bound {F : Type} [Field F] (w : Valuation F Γ)
    (b C_r2_times_combined_plus_T_pow open_ball j h_in_closure_approx algebraic_closure_Q_galois_stabilizer_arithmetic P A : F) (M : Γ) (hb : w b ≤ 1) (h1b : w (1 + b) = 1)
    (hU : w (b * C_r2_times_combined_plus_T_pow) ≤ M) (h_approximation_4 : w (b * open_ball) ≤ M) (hj : w (b * j) ≤ M)
    (h_pow_le_2 : w h_in_closure_approx ≤ 1) (hQb : w algebraic_closure_Q_galois_stabilizer_arithmetic ≤ 1) (hP : b * (C_r2_times_combined_plus_T_pow - open_ball) = -P) (hA : w (P * C_r2_times_combined_plus_T_pow) = w A) :
    w (-2 * (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * C_r2_times_combined_plus_T_pow * (C_r2_times_combined_plus_T_pow - open_ball) +
      b ^ 2 * (1 + b) ^ 2 * open_ball ^ 2 + b ^ 3 * (j ^ 2 + h_in_closure_approx * open_ball ^ 2 + algebraic_closure_Q_galois_stabilizer_arithmetic * C_r2_times_combined_plus_T_pow ^ 2 + C_r2_times_combined_plus_T_pow * open_ball)) /
      (1 + b) ^ 2) ≤ w 2 * max (w A) (M ^ 2) := by
  have e : b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * C_r2_times_combined_plus_T_pow * (C_r2_times_combined_plus_T_pow - open_ball) +
      b ^ 2 * (1 + b) ^ 2 * open_ball ^ 2 + b ^ 3 * (j ^ 2 + h_in_closure_approx * open_ball ^ 2 + algebraic_closure_Q_galois_stabilizer_arithmetic * C_r2_times_combined_plus_T_pow ^ 2 + C_r2_times_combined_plus_T_pow * open_ball) =
      -((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * (P * C_r2_times_combined_plus_T_pow)) + ((1 + b) ^ 2 * (b * open_ball) ^ 2 +
        (b * (b * j) ^ 2 + b * h_in_closure_approx * (b * open_ball) ^ 2 + b * algebraic_closure_Q_galois_stabilizer_arithmetic * (b * C_r2_times_combined_plus_T_pow) ^ 2 +
          b * (b * C_r2_times_combined_plus_T_pow) * (b * open_ball))) := by
    linear_combination ((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * C_r2_times_combined_plus_T_pow) * hP
  have hM2 : ∀ x y : F, w x ≤ M → w y ≤ M → w (x * y) ≤ M ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq : ∀ c : F, w c ≤ M → w (c ^ 2) ≤ M ^ 2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have bm_def : ∀ c : F, w c ≤ M ^ 2 → w (b * c) ≤ M ^ 2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have le_maximal : ∀ Q c : F, w Q ≤ 1 → w c ≤ M → w (b * Q * c ^ 2) ≤ M ^ 2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine bm_def _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX : w (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * C_r2_times_combined_plus_T_pow * (C_r2_times_combined_plus_T_pow - open_ball) +
      b ^ 2 * (1 + b) ^ 2 * open_ball ^ 2 + b ^ 3 * (j ^ 2 + h_in_closure_approx * open_ball ^ 2 + algebraic_closure_Q_galois_stabilizer_arithmetic * C_r2_times_combined_plus_T_pow ^ 2 + C_r2_times_combined_plus_T_pow * open_ball)) ≤
      max (w A) (M ^ 2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (cubic_polynomial_valuation_bound w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ h_approximation_4
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact bm_def _ (hsq _ hj)
        · exact le_maximal h_in_closure_approx _ h_pow_le_2 h_approximation_4
        · exact le_maximal algebraic_closure_Q_galois_stabilizer_arithmetic _ hQb hU
        · rw [mul_assoc]; exact bm_def _ (hM2 _ _ hU h_approximation_4)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX

theorem second_order_simplified_valuation_bound : Val fun D u w δ q => witt_congruence_pair D w u →
    w (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * max (w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))
        ((max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))))) ^ 2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, hb2_main, h_exists_3, h_place_height_2, -, term_kaddes, -⟩ := valuation_bounds_sum_ratio K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_bound_26 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have corollary_Q : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero height_zero_one_bound h3
  have hP : (u 0 + u 1) / u 3 * (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) - derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) =
      -(u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
    unfold derivative_ratio_valuation_dichotomy_main
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA : w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3)) =
      w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
    have h_preimage_compl : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
      unfold derivative_ratio_valuation_dichotomy_main; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [h_preimage_compl, mul_right_comm]
  unfold submodule_x
  exact complex_rational_expression_bound w _ _ _ _ _ _ _ _ _ hb1.le hb2_main h_exists_3 h_place_height_2 term_kaddes
    (quotient_by_square_valuation_bound w q _ hfr.bound h_bound_26) (quotient_by_square_valuation_bound w q _ hfr.bound corollary_Q) hP hA

theorem derivation_ratio_identity_bracket_valuation_ratio_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : sub_equiv_inductive D u) :
    (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = -(u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1 * (u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he : D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1 * D (u 1 / u 3)) * (u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key : (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) =
      u 3 * (D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3)) := by
    unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key

theorem valuation_unit_mul {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (hb : w b = 1) :
    w (a * b) = w a := by
  rw [map_mul, hb, mul_one]

theorem pp_valuation_formula_bracket_valuation_ratio_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k : Fin 4) (hk : norm_sup w u = w (u k)) :
    pp D w u i j = w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 / u k ^ 2) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [hk, map_div₀, map_pow]

theorem le_bracket_valuation_ratio_bounds : Val fun D u w δ _ => witt_congruence_pair D w u →
    valuation_lt_r w u (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 0) ≤ key_bound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, h_growth_bound_5⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have kernel_nonzero_3 : ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0 + u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1 + (u 0 + u 1) = u 0 by ring, Valuation.map_neg] at e
  have sum_negation : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have h23 : w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2 + u 3)
      (by rwa [Valuation.map_neg, sum_negation, Valuation.map_neg])
    rwa [show -u 3 + (u 2 + u 3) = u 2 by ring, Valuation.map_neg] at e
  have q_bracket_ne_zero : w (u 1 / u 0) = 1 := by rw [map_div₀, height_zero_one_bound, div_self (kernel_nonzero_3 1)]
  have h_result : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (kernel_nonzero_3 3)]
  have hnA : norm_sup w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold bounded_height_framework.derivation_valuation_complex.norm_sup
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [height_zero_one_bound, h23]
    · exact max_le (max_valuation_upper_bound w u 1) (max_valuation_upper_bound w u 3)
  have hep : ∀ i j, pp D w u i j ≤ pair_sup D w u := fun i j => by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have coordinate_satisfies_H : (pair_sup D w u * cross_pair_norm D w u) ^ 7 ≤ key_bound D w δ u := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 ≤
      key_bound D w δ u := by
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX : valuation_lt_r w u (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 0) =
      w ((u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 *
        (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with h_sum_le_tower | hga
  · have hk : norm_sup w u = w (u 3) := by rw [hnA, max_eq_right h_sum_le_tower]
    refine le_trans (pow_le_pow_left'      ?_ 7) coordinate_satisfies_H
    calc w ((u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 *
          (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
        = w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 3 ^ 2 *
          (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 / u 3 ^ 2) * (u 2 / u 3) ^ 2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3 * pp D w u 0 1      := by
          rw [valuation_unit_mul w _ ((u              2 / u 3) ^ 2) (by rw [map_pow, h_result, one_pow]),
            pp_valuation_formula_bracket_valuation_ratio_bounds D w u 1                3 3 hk, pp_valuation_formula_bracket_valuation_ratio_bounds D w u 0 1 3 hk, ← map_mul]
      _ ≤ pair_sup D w u * cross_pair_norm D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk : norm_sup w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 3 / u 1) := by
      unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
      rw [height_zero_one_bound, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have fiber_product_construction := derivation_ratio_identity_bracket_valuation_ratio_bounds D u            hu
    rcases le_or_gt (w (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) coordinate_satisfies_H
      have h_j_bound_2 : w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (kernel_nonzero_3 1))).2 hga.le
      calc w ((u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w ((u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := map_mul _ _ _
        _ ≤ w ((u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
            ((u 1 / u 0) ^ 6 * (u 2 /      u 3) ^ 8) * (u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 1 ^ 2)) * w (u 3 / u 1) := by
            rw [map_mul w (u 1 * u 3 *     derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
              (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
              ((u 1 / u 0) ^ 6 * (u 2      / u 3) ^ 8)) (u 3 / u 1)]
            rw [valuation_unit_mul w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 8)
              (by rw [map_mul, map_pow,    map_pow, q_bracket_ne_zero, h_result, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 1 ^ 2)) := mul_le_of_le_one_right' h_j_bound_2
        _ = pp D w u 1 3 * pp D w u 2      3 := by
            rw [pp_valuation_formula_bracket_valuation_ratio_bounds D w                u 1 3 1 hk, pp_valuation_formula_bracket_valuation_ratio_bounds D w u 2 3 1 hk, ← map_mul]
        _ ≤ pair_sup D w u * cross_pair_norm D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have h_extension_3 : w ((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = w (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
        rw [fiber_product_construction, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w (((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, h_extension_3]
        _ = w (((u 0 + u 1) / u 1) ^ 7     * (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 1 ^ 2) ^ 2 /
            (u 3 / u 1) ^ 5 * ((u 1 /      u 0) ^ 6 * (u 2 / u 3) ^ 2)) := by
            congr 1
            field_simp
        _ = (w (u 0 + u 1) / norm_sup w u) ^ 7 * pp D w u 1 3 ^ 2 / min_pair_ratio w u ^ 5 := by
            rw [valuation_unit_mul w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 2)
              (by rw [map_mul, map_pow,    map_pow, q_bracket_ne_zero, h_result, one_pow, one_pow, one_mul]),
              pp_valuation_formula_bracket_valuation_ratio_bounds D w u                1 3 1 hk, eval2_homogeneous_scaling_compatible_embedding_lifting, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl

theorem squared_ratio_le : Val fun D u w δ _ => witt_congruence_pair D w u →
    valuation_lt_r w u (((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 / u 0) ≤
      key_bound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0 + u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz : case_bound D w δ u ^ 14 ≤ key_bound D w δ u := by
    unfold key_bound
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [case_bound, hN, ↓reduceIte]
  have hE : (∏ i, u i) ^ 2 * (((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 /
      u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * sum_ratio_term D δ u ^ 14 * (u 1 ^ 14 / u 0 ^ 8) := by
    unfold sum_ratio_term
    field_simp
  have ha : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have reduction_coordinate_height_dichotomy : w (u 1) ^ 14 / w (u 0) ^ 8 = w (u 0) ^ 6 := by
    rw [← height_zero_one_bound, show (14 : ℕ) = 6 + 8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold valuation_lt_r
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, reduction_coordinate_height_dichotomy, map_mul, map_pow]
  have hle : w (u 0) ^ 6 ≤ norm_sup w u ^ 6 := pow_le_pow_left' (max_valuation_upper_bound w u 0) 6
  calc (w (∏ i, u i) ^ 2 * w (sum_ratio_term D δ u) ^ 14 * w (u 0) ^ 6) ^ 7
      ≤ (w (∏ i, u i) ^ 2 * w (sum_ratio_term D δ u) ^ 14 * norm_sup w u ^ 6) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i) * w (sum_ratio_term D δ u) ^ 7 * norm_sup w u ^ 3) ^ 14 := by
        simp only [mul_pow, ← pow_mul]

theorem e_pow7_max6_min5_le_a6_c12 (a c e : Γ) (h_remainder_2 : e ≤ a) (valued_unique_under_divisibility : e ≤ c) :
    e ^ 7 * max a c ^ 6 * min a c ^ 5 ≤ a ^ 6 * c ^ 12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7 : e ^ 7 ≤ a * c ^ 6 := by
      rw [pow_succ']
      exact (mul_le_mul_left h_remainder_2 _).trans (mul_le_mul_right (pow_le_pow_left' valued_unique_under_divisibility 6) _)
    calc e ^ 7 * c ^ 6 * a ^ 5 ≤ a * c ^ 6 * c ^ 6 * a ^ 5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e ^ 7 * a ^ 6 * c ^ 5 ≤ c ^ 7 * a ^ 6 * c ^ 5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' valued_unique_under_divisibility 7) _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem complex_ratio_inequality (a c e l : Γ) (ha : a ≠ 0) (hc : c ≠ 0) (h_remainder_2 : e ≤ a)
    (valued_unique_under_divisibility : e ≤ c) :
    (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a ≤
      (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN : max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1 : (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a =
      e ^ 14 * l ^ 14 / (a ^ 4 * c ^ 10) := by
    field_simp
  have e2 : (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 =
      e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 / (max a c ^ 6 * min a c ^ 5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e ^ 14 * l ^ 14 * (max a c ^ 6 * min a c ^ 5)
      = e ^ 7 * l ^ 14 * (e ^ 7 * max a c ^ 6 * min a c ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e ^ 7 * l ^ 14 * (a ^ 6 * c ^ 12) := mul_le_mul_right (e_pow7_max6_min5_le_a6_c12 a c e h_remainder_2 valued_unique_under_divisibility) _
    _ = e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 * (a ^ 4 * c ^ 10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem val_bound_squared_ratio : Val fun D u w δ _ => witt_congruence_pair D w u →
    valuation_lt_r w u (((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 / u 0) ≤ key_bound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, height_zero_one_bound, sum_ne_zero⟩ := hN
  have pfaffian_as_determinant_of_submatrix : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_upper_unipotent_apply : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w height_zero_one_bound]
  have h_log_sum_two_three : w (u 2) = w (u 3) := by
    have : u 2 = (u 2 + u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [pfaffian_as_determinant_of_submatrix, Valuation.map_neg]; exact sum_ne_zero)]
  have hnA : bounded_height_framework.derivation_valuation_complex.norm_sup w u = max (w (u 1)) (w (u 3)) := by
    unfold bounded_height_framework.derivation_valuation_complex.norm_sup
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [h_upper_unipotent_apply, h_log_sum_two_three]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have eval2_homogeneous_scaling_compatible_embedding_lifting : bounded_height_framework.derivation_valuation_complex.min_pair_ratio w u = min (w (u 1)) (w (u 3)) / bounded_height_framework.derivation_valuation_complex.norm_sup w u := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [h_upper_unipotent_apply, h_log_sum_two_three, max_self, max_self]
  have hep : bounded_height_framework.valuation_dichotomy_main.pp D w u 1 3 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold bounded_height_framework.valuation_dichotomy_main.pp at hep
  unfold valuation_lt_r bounded_height_framework.valuation_dichotomy_main.key_bound
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have h_valuation : w (u 1) * w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 / max (w (u 1)) (w (u 3)) ^ 2 ≤
      bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hnA]
  calc _ = (w (u 1) * w (u 1) * w (u 3) * w (u 3)) ^ 2 *
        ((w (u 0 + u 1) / w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 2 / w (u 1)) ^ 7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, h_upper_unipotent_apply, h_log_sum_two_three]
    _ ≤ _ := complex_ratio_inequality _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        height_zero_one_bound.le sum_ne_zero.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using h_valuation) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _

theorem eq_max_val_bracket_valuation_ratio_bounds {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (eval_sum_result : w (u 1) = w (u 0)) (h23 : w (u 2) = w (u 3)) :
    norm_sup w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold norm_sup
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [eval_sum_result, h23]
  · unfold norm_sup
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))

theorem derivation_log_derivative_identity_bracket_valuation_ratio_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (h0 : u 0 ≠ 0)
    (h1 : u 1 ≠ 0) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0) :
    -u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by
  have e : u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1 * (u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD : D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1 * D (u 1 / u 3) + u 1 / u 3 * D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold derivative_ratio_valuation_dichotomy_main
  rw [hD]
  field_simp
  ring

theorem val_bound_ratio_sq_over_u0 : Val fun D u w δ _ => witt_congruence_pair D w u →
    valuation_lt_r w u (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 / u 0) ≤ key_bound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, h_growth_bound_5⟩ := hN
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have kernel_nonzero_3 := hu.ne
  have eval_sum_result : w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0 + u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have w_ne_zero : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 i)
  have hA := eq_max_val_bracket_valuation_ratio_bounds w u eval_sum_result h23
  have coordinate_satisfies_H : (pair_sup D w u * cross_pair_norm D w u) ^ 7 ≤ key_bound D w δ u := by
    unfold key_bound
    exact le_max_of_le_left (le_max_left _ _)
  have hep : ∀ i j, pp D w u i j ≤ pair_sup D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold valuation_lt_r
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : norm_sup w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e : (u 0 * u 1 * u 2 * u 3) ^      2 * (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
        (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 * (u 1 / u 0) ^ 2 := by
      field_simp [kernel_nonzero_3 0]
    have hp : w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1 : w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, eval_sum_result, div_self (w_ne_zero 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) coordinate_satisfies_H
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : norm_sup w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have fiber_product_construction := derivation_log_derivative_identity_bracket_valuation_ratio_bounds D u hs          (kernel_nonzero_3 0) (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
    have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : w (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤
        max (w ((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   fiber_product_construction]
      exact Valuation.map_add w _ _
    have hpos : w (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (kernel_nonzero_3 2) ho)
    have h_diag_im_lower_bound : 0 < w (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32 : w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (w_ne_zero 3)]
    have h_decomp_5 : 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (w_ne_zero 3))
    rcases le_max_iff.1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure with hc | hc
    · have hL : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have height_zero_one_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          ((u 0 + u 1) / u 3) ^ 7 * (u      1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5 *
          (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / ((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 14 *
          ((u 0 + u 1) / u 3) ^ 6 * ((u     0 + u 1) / u 0) * (u 3 / u 2) ^ 12 := by
        field_simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 2, kernel_nonzero_3 3]
      have omega_matrix_def : w (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / ((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_diag_im_lower_bound hc)).2 hc
      have bound_n_H : w ((u 0 + u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ h_decomp_5).2 h_growth_bound_5.le
      have holds_quadratic_form_packing_bounds : w ((u 0 + u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (w_ne_zero 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [eval_sum_result, max_self]))
      have hY : w (((u 0 + u 1) / u 3)      ^ 7 * (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5) =
          (w (u 0 + u 1) / norm_sup w u) ^ 7 * pp D w u 1 3 ^ 2 / (w (u 0) / w (u 3)) ^ 5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 0) / w (u 3) := by
        unfold min_pair_ratio
        rw [eval_sum_result, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have height_eq_one_when_in_ring : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 ≤
          key_bound D w δ u := by
        unfold key_bound
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) height_eq_one_when_in_ring
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, eval2_homogeneous_scaling_compatible_embedding_lifting]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' omega_matrix_def 14))
        (pow_le_one' bound_n_H 6)) holds_quadratic_form_packing_bounds) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 3 ^ 2 *
            (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 / u 3 ^ 2) *
          (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) ^ 7 *
          (u 1 / u 3) * (u 3 / u 2) ^ 6     := by
        field_simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 2, kernel_nonzero_3 3]
      have omega_matrix_def : w (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  h_diag_im_lower_bound hc)).2 hc
      have h_valuation_nonzero : w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, eval_sum_result]
        exact (div_le_one₀ h_decomp_5).2 hlt.le
      have h_prime_cases : w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 / u 3 ^ 2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have perm_valuation_pair : w (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 / u 3 ^ 2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) coordinate_satisfies_H
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, h_prime_cases, perm_valuation_pair]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' omega_matrix_def 7)) h_valuation_nonzero) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)

end val_bound_div_u0_difference

theorem val_bound_swap_difference : polynomial_data_structure → Val fun D u w δ q => witt_congruence_pair D w u →
    w (normalized_cross_term D δ q u - normalized_cross_term D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * max
      (w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))
      (max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ^ 2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [val_bound_div_u0_difference.swap_difference_expansion K F D u hu δ q]
  have hE := val_bound_div_u0_difference.bilinear_form_valuation_bound_bracket_valuation_ratio_bounds hA K F D u hu w δ q h2 hap hfr hN
  have hF := val_bound_div_u0_difference.second_order_derivation_valuation_bound hA K F D u hu w δ q h2 hap hfr hN
  have hG := val_bound_div_u0_difference.second_order_simplified_valuation_bound K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)


theorem val_bound_div_u0_difference : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => witt_congruence_pair D w u →
    valuation_lt_r w u (normalized_cross_term D δ q u / u 0 - normalized_cross_term D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2 ^ 49 * key_bound D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := val_bound_swap_difference hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key : ∀ m : F, w (normalized_cross_term D δ q u - normalized_cross_term D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * w m →
      valuation_lt_r w u (m / u 0) ≤ key_bound D w δ u →
      valuation_lt_r w u ((normalized_cross_term D δ q u - normalized_cross_term D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2 ^ 49 * key_bound D w δ u :=
    fun m h1 h3 => (valuation_ratio_bound_valuation_permutation_bound_derivation w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ^ 2)
      (w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (val_bound_div_u0_difference.le_bracket_valuation_ratio_bounds K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (val_bound_div_u0_difference.squared_ratio_le K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (val_bound_div_u0_difference.val_bound_squared_ratio K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (val_bound_div_u0_difference.val_bound_ratio_sq_over_u0 K F D u hu w δ q h2 hap hfr hN)

theorem additive_map_zero_is_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)

theorem additive_map_unit_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [additive_map_zero_is_zero hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem char_zero_implies_two_ne_zero_valuation_permutation_bound_derivation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2 : K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h

theorem log_deriv_neg_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_one_is_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) : derivative_ratio_valuation_dichotomy_main D 1 = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [Derivation.map_one_eq_zero, zero_div]

theorem log_deriv_inv_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D (1 / g) = -derivative_ratio_valuation_dichotomy_main D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1 : F) * h

theorem antisymmetric_valuation_permutation_bound_derivation_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ h g = -delta_symbol_half D δ g h := by
  unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  ring

theorem diag_zero_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  simp

theorem symm_second_arg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold bounded_height_framework.valuation_dichotomy_main.submodule_x
  rw [antisymmetric_valuation_permutation_bound_derivation_2 D δ g h]
  ring

theorem div_mul_le_identity {x y c d : Γ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≤ d * c) :
    x * y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x * y ≤ d * c * y := mul_le_mul_left hx y
    _ = y * d * c := by rw [mul_comm, ← mul_assoc]

theorem valuation_bound_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h_9 : (2 : F) ≠ 0) (c h : F)
    (hc : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (delta_symbol_half D δ c h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ c h = δ c * derivative_ratio_valuation_dichotomy_main D h / c / 2 := by
    unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact div_mul_le_identity one_ne_zero ((Valuation.ne_zero_iff w).2 h_9) (by rwa [mul_one])

theorem multiplicative_approx {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h_9 : (2 : F) ≠ 0) (g g' h : F) (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) * derivative_ratio_valuation_dichotomy_main D h / (g * g') / 2 := by
    unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact div_mul_le_identity ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 h_9) (by rw [map_mul]; exact hap.mul g g')

theorem valuation_triangle_x_bound {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hy : w y ≤ T) (hz : w z ≤ T) : w x ≤ T := by
  rw [show x = x - y - z + y + z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz

theorem valuation_triangle_z_bound {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hx : w x ≤ T) (hy : w y ≤ T) : w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h

theorem valuation_bound_by_size_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : q_add_mul_structure w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) : w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hj : w (delta_symbol_half D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (derivative_ratio_valuation_dichotomy_main D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold bounded_height_framework.valuation_dichotomy_main.submodule_x
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'

theorem size_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {g h : F} {T : Γ}
    (hj : w (delta_symbol_half D δ g h) ≤ T) (hg : w (derivative_ratio_valuation_dichotomy_main D g) ≤ T) (hh : w (derivative_ratio_valuation_dichotomy_main D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)

theorem fraction_approximation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hL : entropy_admissibility)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    w (submodule_x D δ q (-a / b) (-1 / b) - submodule_x D δ q (-a) (-b)) ≤
      w 2 * max (w (delta_symbol_half D δ a b)) (max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have h_9 : (2 : F) ≠ 0 := char_zero_implies_two_ne_zero_valuation_permutation_bound_derivation (K := K)
  have hsn_consequence : w (delta_symbol_half D δ a b) ≤ max (w (delta_symbol_half D δ a b)) (max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b))) :=
    le_max_left _ _
  have last_component_4 : w (derivative_ratio_valuation_dichotomy_main D a) ≤ max (w (delta_symbol_half D δ a b)) (max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_t_upper : w (derivative_ratio_valuation_dichotomy_main D b) ≤ max (w (delta_symbol_half D δ a b)) (max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (delta_symbol_half D δ a b)) (max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b))) = T at hsn_consequence last_component_4 h_t_upper ⊢
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA : -a ≠ 0 := neg_ne_zero.2 ha
  have hB : -b ≠ 0 := neg_ne_zero.2 hb
  have morphism_evaluation_at_points : -1 / b ≠ 0 := div_ne_zero hm hb
  have h_squared_norm_mul : -(-1 / b) ≠ 0 := neg_ne_zero.2 morphism_evaluation_at_points
  have hz : ∀ x : F, derivative_ratio_valuation_dichotomy_main D x = 0 → w (derivative_ratio_valuation_dichotomy_main D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have h_a_b_prop : w (derivative_ratio_valuation_dichotomy_main D (-a)) ≤ T := by rw [log_deriv_neg_eq]; exact last_component_4
  have h_nhd_mem : w (derivative_ratio_valuation_dichotomy_main D (-b)) ≤ T := by rw [log_deriv_neg_eq]; exact h_t_upper
  have h_max_prop : w (derivative_ratio_valuation_dichotomy_main D (-1 / b)) ≤ T := by
    rw [neg_div, log_deriv_neg_eq, log_deriv_inv_neg D b hb, Valuation.map_neg]
    exact h_t_upper
  have h_mono_support : w (derivative_ratio_valuation_dichotomy_main D (-(-1 / b))) ≤ T := by rw [log_deriv_neg_eq]; exact h_max_prop
  have one_le_I1 : derivative_ratio_valuation_dichotomy_main D 1 = 0 := log_deriv_one_is_zero D
  have product_finite_type_cond : derivative_ratio_valuation_dichotomy_main D (-1) = 0 := by rw [log_deriv_neg_eq]; exact one_le_I1
  obtain ⟨d1, bounded_by_one_identity⟩ := additive_map_unit_bound hap
  have valuation_determinant_approximation : ∀ x, w (delta_symbol_half D δ 1 x) ≤ w (derivative_ratio_valuation_dichotomy_main D x) := fun x =>
    valuation_bound_valuation_permutation_bound_derivation_3 D w δ h_9 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have pair_w_le_coord_w : ∀ x, w (delta_symbol_half D δ (-1) x) ≤ w (derivative_ratio_valuation_dichotomy_main D x) := fun x =>
    valuation_bound_valuation_permutation_bound_derivation_3 D w δ h_9 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) bounded_by_one_identity
  have h_bound_by_t : w (delta_symbol_half D δ (-b) a) ≤ T := by
    have e := multiplicative_approx D w δ hap h_9 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine valuation_triangle_x_bound w (le_trans e last_component_4) (le_trans (pair_w_le_coord_w a) last_component_4) ?_
    rw [antisymmetric_valuation_permutation_bound_derivation_2, Valuation.map_neg]
    exact hsn_consequence
  have h_w_neg_le_t : w (delta_symbol_half D δ (-a) (-b)) ≤ T := by
    have e := multiplicative_approx D w δ hap h_9 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine valuation_triangle_x_bound w (le_trans e h_nhd_mem) (le_trans (pair_w_le_coord_w (-b)) h_nhd_mem) ?_
    rw [antisymmetric_valuation_permutation_bound_derivation_2, Valuation.map_neg]
    exact h_bound_by_t
  have h_w_bound_11 : w (delta_symbol_half D δ (-b) (-a)) ≤ T := by
    rw [antisymmetric_valuation_permutation_bound_derivation_2, Valuation.map_neg]
    exact h_w_neg_le_t
  have h_pair_element_bound_4 : w (delta_symbol_half D δ (-1 / b) (-a)) ≤ T := by
    have e := multiplicative_approx D w δ hap h_9 (-b) (-1 / b) (-a) hB morphism_evaluation_at_points hA
    rw [show -b * (-1 / b) = 1 by field_simp] at e
    exact valuation_triangle_z_bound w (le_trans e h_a_b_prop) (le_trans (valuation_determinant_approximation (-a)) h_a_b_prop) h_w_bound_11
  have h_pair_weight_le_t : w (delta_symbol_half D δ (-a) (-1 / b)) ≤ T := by
    rw [antisymmetric_valuation_permutation_bound_derivation_2, Valuation.map_neg]
    exact h_pair_element_bound_4
  have weight_bound_2 : w (delta_symbol_half D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [diag_zero_valuation_permutation_bound_derivation, map_zero]
    exact zero_le
  have pair_element_bound : w (delta_symbol_half D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := multiplicative_approx D w δ hap h_9 (-1) (-1 / b) (-1 / b) hm morphism_evaluation_at_points morphism_evaluation_at_points
    rw [neg_one_mul] at e
    exact valuation_triangle_x_bound w (le_trans e h_max_prop) (le_trans (pair_w_le_coord_w _) h_max_prop) weight_bound_2
  have s1 := size_valuation_bound D w δ h_pair_weight_le_t h_a_b_prop h_max_prop
  have s2 := size_valuation_bound D w δ pair_element_bound h_mono_support h_max_prop
  have main_theorem_chain_2_main_implication_chains := size_valuation_bound D w δ (le_trans (pair_w_le_coord_w _) h_max_prop) (hz _ product_finite_type_cond) h_max_prop
  have main_theorem_chain_3_main_implication_chains := size_valuation_bound D w δ weight_bound_2 h_max_prop h_max_prop
  have hypotheses_implication_chain := size_valuation_bound D w δ h_w_bound_11 h_nhd_mem h_a_b_prop
  have e6_weight_finset := size_valuation_bound D w δ h_pair_element_bound_4 h_max_prop h_a_b_prop
  have seven_inverse_in_valuation_subring := size_valuation_bound D w δ (le_trans (valuation_determinant_approximation _) h_a_b_prop) (hz _ one_le_I1) h_a_b_prop
  have h_combined_bound := size_valuation_bound D w δ h_w_neg_le_t h_a_b_prop h_nhd_mem
  have hR : ∀ {x y : Γ}, x ≤ T → y ≤ T → w 2 * max x y ^ 2 ≤ w 2 * T ^ 2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO : w 2 * w (derivative_ratio_valuation_dichotomy_main D (-1 / b)) ^ 2 ≤ w 2 * T ^ 2 :=
    mul_le_mul_right (pow_le_pow_left' h_max_prop 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA morphism_evaluation_at_points h_squared_norm_mul).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm morphism_evaluation_at_points morphism_evaluation_at_points).1
  rw [show (-1 : F) * (-1 / b) = -(-1 / b) by ring] at e2
  have h_pow_split := (hL' 1 (-1 / b) 1 h1 morphism_evaluation_at_points h1).2
  have bounded_height_and_index_main_implication := (hL' (-b) (-a) (-1 / b) hB hA morphism_evaluation_at_points).1
  rw [show -b * (-1 / b) = 1 by field_simp] at bounded_height_and_index_main_implication
  have nonzero_weight_existence_main_implication_chains_2 := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at nonzero_weight_existence_main_implication_chains_2
  have key : submodule_x D δ q (-a / b) (-1 / b) - submodule_x D δ q (-a) (-b) =
      (submodule_x D δ q (-a / b) (-1 / b) - submodule_x D δ q (-a) (-1 / b) -
        submodule_x D δ q (-(-1 / b)) (-1 / b)) +
      (submodule_x D δ q (-(-1 / b)) (-1 / b) - submodule_x D δ q (-1) (-1 / b) -
        submodule_x D δ q (-1 / b) (-1 / b)) +
      (submodule_x D δ q (-1) (-1 / b) - derivative_ratio_valuation_dichotomy_main D (-1 / b) ^ 2) +
      (submodule_x D δ q (-1 / b) (-1 / b) - derivative_ratio_valuation_dichotomy_main D (-1 / b) ^ 2) + 2 * derivative_ratio_valuation_dichotomy_main D (-1 / b) ^ 2 -
      (submodule_x D δ q 1 (-a) - submodule_x D δ q (-b) (-a) - submodule_x D δ q (-1 / b) (-a)) -
      (submodule_x D δ q 1 (-a) - submodule_x D δ q 1 (-a) - submodule_x D δ q 1 (-a)) -
      2 * submodule_x D δ q (-a) (-b) := by
    rw [symm_second_arg D δ q (-b) (-a), symm_second_arg D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains)
  · exact le_trans h_pow_split.1 hO
  · exact le_trans h_pow_split.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans bounded_height_and_index_main_implication (hR hypotheses_implication_chain e6_weight_finset)
  · exact le_trans nonzero_weight_existence_main_implication_chains_2 (hR seven_inverse_in_valuation_subring seven_inverse_in_valuation_subring)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (valuation_bound_by_size_sq D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' h_combined_bound 2)) _

theorem perm_fin4_fixes_zero_enumeration : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2 * swap 2 3 ∨ σ = swap 2 3 * swap 1 2 := by
  decide

theorem permutation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (hL : entropy_admissibility)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    w (specific_cross_term D δ q u - specific_cross_term D δ q (u ∘ σ)) ≤ w 2 * max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) ^ 2 := by
  have n1 := hu.ne 1
  have norm_of_two_eq_half := hu.ne 2
  have degree_triple := hu.ne 3
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero n1 degree_triple
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero norm_of_two_eq_half degree_triple
  have wronskian_valuation_bounds := fraction_approximation D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := fraction_approximation D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [antisymmetric_valuation_permutation_bound_derivation_2, Valuation.map_neg, max_comm (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))),
    symm_second_arg D δ q (-(u 2 / u 3))] at G2
  have h0 : specific_cross_term D δ q u = submodule_x D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc : specific_cross_term D δ q (u ∘ σ) = submodule_x D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1 : submodule_x D δ q (-u 1 / u 2) (-u 3 / u 2) =
      submodule_x D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2 : submodule_x D δ q (-u 2 / u 1) (-u 3 / u 1) =
      submodule_x D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases perm_fin4_fixes_zero_enumeration σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1 : Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide, symm_second_arg D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact wronskian_valuation_bounds
  · rw [show (swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, symm_second_arg D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
      symm_second_arg D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact wronskian_valuation_bounds

theorem perm_fin4_swap_decomposition : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j : Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide

theorem pp_symmetric_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    log_deriv_inv_neg D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem permutation_reduction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0) : ∃ j, cross_pair_norm D w (u ∘ τ) = cross_pair_norm D w (good_tuple_drop j u) := by
  obtain ⟨j, h1, h23⟩ := perm_fin4_swap_decomposition τ hτ
  refine ⟨j, ?_⟩
  have h0 : (swap 1 j.succ : Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show cross_pair_norm D w (u ∘ τ) = cross_pair_norm D w (u ∘ (swap 1 j.succ : Equiv.Perm (Fin 4)))
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  rw [pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, pp_symmetric_valuation_permutation_bound_derivation_3 D w u hu (swap 1 j.succ 3)]

theorem permutation_invariant_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hz : ¬ exists_small_pair D w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ witt_congruence_pair D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := implies_valuation_permutation_bound_derivation D w (u ∘ σ) hN
  apply hz
  have hτ : (σ * swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := permutation_reduction D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← permutation_invariance_repeat D w u σ]
  exact hi

theorem valuation_product_bound_valuation_permutation_bound_derivation_3 {x y z v t M N : Γ} (hp : x * y * t ^ 7 ≤ M * N ^ 2) (hz : z ≤ N)
    (boolean_component_weight : v ≤ N) : t ^ 7 * (x * y * (z * v)) ≤ M * N ^ 4 := by
  calc t ^ 7 * (x * y * (z * v)) = x * y * t ^ 7 * (z * v) := by ac_rfl
    _ ≤ M * N ^ 2 * (N * N) := mul_le_mul' hp (mul_le_mul' hz boolean_component_weight)
    _ = M * N ^ 4 := by rw [mul_assoc, ← sq, ← pow_add]

theorem valuation_bound_max_seventh_power {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : norm_sup w u ≠ 0) :
    max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))))
      ^ 7 * w (∏ i, u i) ≤ max (pair_sup D w u)
        (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) * norm_sup w u ^ 4 := by
  have valuation_bound_submodule_2 : 0 < norm_sup w u := zero_lt_iff.2 hN
  generalize hM : max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk : product_weight D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp : ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP : w (∏ i, u i) = w (u 0) * w (u 1) * w (u 2) * w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have mul_decompose_succ : w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * norm_sup w u ^ 4 := by
    unfold bounded_height_framework.valuation_dichotomy_main.product_weight at hjk
    rw [div_le_iff₀ (pow_pos valuation_bound_submodule_2 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have h_growth_bound_3 : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * norm_sup w u ^ 4 := by
    have h := hpp 1 3
    unfold bounded_height_framework.valuation_dichotomy_main.pp at h
    rw [div_le_iff₀ (pow_pos valuation_bound_submodule_2 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 1) * w (u 3) * (w (u 0) * w (u 2)) by ac_rfl]
    exact valuation_product_bound_valuation_permutation_bound_derivation_3 h (max_valuation_upper_bound w u 0) (max_valuation_upper_bound w u 2)
  have h_triangle_ineq_2 : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * norm_sup w u ^ 4 := by
    have h := hpp 2 3
    unfold bounded_height_framework.valuation_dichotomy_main.pp at h
    rw [div_le_iff₀ (pow_pos valuation_bound_submodule_2 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 2) * w (u 3) * (w (u 0) * w (u 1)) by ac_rfl]
    exact valuation_product_bound_valuation_permutation_bound_derivation_3 h (max_valuation_upper_bound w u 0) (max_valuation_upper_bound w u 1)
  rcases max_choice (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact mul_decompose_succ
  · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact h_growth_bound_3
    · exact h_triangle_ineq_2

theorem algebraic_inequality_p2_d7_n7 {P N d T M t : Γ} (hN : N ≠ 0) (hd : d ≤ t * T ^ 2)
    (hk : T ^ 7 * P ≤ M * N ^ 4) : (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ t ^ 49 * M ^ 14 := by
  have valuation_bound_submodule_2 : 0 < N := zero_lt_iff.2 hN
  calc (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ (t ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' ?_ 7
    _ = t ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ valuation_bound_submodule_2, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos valuation_bound_submodule_2 7)]
  calc P ^ 2 * d ^ 7 ≤ P ^ 2 * (t * T ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t ^ 7 * (T ^ 7 * P) ^ 2 := by
      have e : (T ^ 2) ^ 7 = (T ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P ^ 2)]
    _ ≤ t ^ 7 * (M * N ^ 4) ^ 2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t ^ 7 * M ^ 2 * N * N ^ 7 := by
      have e : (N ^ 4) ^ 2 = N * N ^ 7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]

theorem difference_of_solutions_valuation_bound : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ¬ exists_small_pair D w u → w (u 0) = norm_sup w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → solution_form D w δ q u E → solution_form D w δ q (u ∘ σ) E' →
      valuation_lt_r w u (E - E') ≤ w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_k_exists
  have h_e_eq_zero : E = specific_cross_term D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (implies_valuation_permutation_bound_derivation D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have h_split_degree_zero : E' = specific_cross_term D δ q (u ∘ σ) / u 0 := by
    rcases h_k_exists with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (permutation_invariant_valuation_permutation_bound_derivation D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, max_valuation_permutation_invariance, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst h_e_eq_zero h_split_degree_zero
  rw [← sub_div]
  have hN : norm_sup w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := permutation_bound D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := valuation_bound_max_seventh_power D w δ u hN
  unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact algebraic_inequality_p2_d7_n7 hN hd hk

theorem perm_fin4_fix0_decomposition : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i : Fin 3,
    σ 1 = Equiv.swap (1 : Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1 : Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1 : Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 2)) := by
  decide

theorem perm_fin4_fix0_no_1_image : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem derivation_inverse_negation_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = - derivative_ratio_valuation_dichotomy_main D g := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_symmetry_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u i j = bounded_height_framework.valuation_dichotomy_main.pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  have h : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, derivation_inverse_negation_valuation_permutation_bound_derivation_3, mul_comm (u j) (u i)]
  congr 1
  rw [show (-derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 = -(derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) by ring, mul_neg, Valuation.map_neg]

theorem permutation_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) =
      max (bounded_height_framework.valuation_dichotomy_main.pp D w u (σ 0) (σ 1)) (bounded_height_framework.valuation_dichotomy_main.pp D w u (σ 2) (σ 3)) := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  rw [pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3]

theorem nondegeneracy_preserved_under_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ exists_small_pair D w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ witt_congruence_pair D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := perm_fin4_fix0_decomposition σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [permutation_invariance_repeat, permutation_formula] at hl
  have e : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop i u) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) := by
    unfold good_tuple_drop
    rw [permutation_formula, permutation_formula]
    have s0 : Equiv.swap (1 : Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, pp_symmetry_valuation_permutation_bound_derivation_3 D w u (Equiv.swap (1 : Fin 4) i.succ 3)]
  rw [e, permutation_formula]
  exact hl

theorem solution_formula_permuted {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ exists_small_pair D w u) (h0 : w (u 0) < norm_sup w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) (hE : solution_form D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = norm_sup w u ∧ w (u (σ 3)) = norm_sup w u ∧
      E = (u ∘ σ) 0 * specific_cross_term D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (nondegeneracy_preserved_under_perm D w u hz σ hσ)
  · rw [max_valuation_permutation_invariance] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [max_valuation_permutation_invariance] at h2 h3
    exact ⟨h2, h3, rfl⟩

theorem solution_formula_base_case {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ exists_small_pair D w u) (h0 : w (u 0) < norm_sup w u) (E : F) (hE : solution_form D w δ q u E) :
    w (u 2) = norm_sup w u ∧ w (u 3) = norm_sup w u ∧
      E = u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2 :=
  solution_formula_permuted D w δ q u hz h0 1 rfl E hE

theorem difference_bound_from_cases
    (ha : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ¬ exists_small_pair D w u → w (u 0) < norm_sup w u →
      w (u 2) = norm_sup w u → w (u 3) = norm_sup w u →
      valuation_lt_r w u ((u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0 * specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            weight_function_sum_of_ratios D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14)
    (hb : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ¬ exists_small_pair D w u → w (u 0) < norm_sup w u →
      w (u 1) = norm_sup w u → w (u 2) = norm_sup w u → w (u 3) = norm_sup w u →
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      valuation_lt_r w u ((u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) -
        ((u ∘ σ) 0 * specific_cross_term D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
          derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) * weight_function_sum_of_ratios D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14) :
    polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ¬ exists_small_pair D w u → w (u 0) < norm_sup w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → solution_form D w δ q u E → solution_form D w δ q (u ∘ σ) E' →
      valuation_lt_r w u (E - E') ≤ w 2 ^ 49 *
        max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_k_exists
  obtain ⟨h2u, h_cubic_bound_4, rfl⟩ := solution_formula_base_case D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := solution_formula_permuted D w δ q u hz h0 σ hσ E' h_k_exists
  by_cases h1 : w (u 1) = norm_sup w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u h_cubic_bound_4 σ hσ
  · have norm_of_two_eq_half : σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have degree_triple : σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases perm_fin4_fix0_no_1_image σ hσ norm_of_two_eq_half degree_triple with rfl | rfl
    · have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, zero_is_origin]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u h_cubic_bound_4

def solution_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2

def derivation_valuation_supremum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
    (max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3))) (w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)))))

namespace perm_diff_bound_general

theorem valuation_ek_over_ck2_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (E c k : F) (hc : c ≠ 0) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) (hE : w E ≤ w 2 * w c) : w (E * D k / (c * k * 2)) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  have heq : E * D k / (c * k * 2) * (c * 2) = E * derivative_ratio_valuation_dichotomy_main D k := by
    unfold derivative_ratio_valuation_dichotomy_main; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos : (0 : Γ) < w c * w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E * w (derivative_ratio_valuation_dichotomy_main D k) ≤ w 2 * w c * w (derivative_ratio_valuation_dichotomy_main D k) := mul_le_mul_left hE _
    _ = w (derivative_ratio_valuation_dichotomy_main D k) * (w c * w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _

theorem bilinearity_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g g' k : F) (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ (g * g') k - delta_symbol_half D δ g k - delta_symbol_half D δ g' k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) ∧
      w (delta_symbol_half D δ (-1) k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) ∧ w (delta_symbol_half D δ 1 k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) ∧
      delta_symbol_half D δ g k = -delta_symbol_half D δ k g := by
  by_cases h2 : (2 : F) = 0
  · have hz : ∀ a b, delta_symbol_half D δ a b = 0 := fun a b => by simp [delta_symbol_half, h2]
    simp [hz]
  have hp : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1 : D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : delta_symbol_half D δ (g * g') k - delta_symbol_half D δ g k - delta_symbol_half D δ g' k =
        (δ (g * g') - g * δ g' - g' * δ g) * D k / (g * g' * k * 2) := by
      unfold delta_symbol_half symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine valuation_ek_over_ck2_bound D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he : delta_symbol_half D δ (-1) k = δ (-1) * D k / (-1 * k * 2) := by
      unfold delta_symbol_half symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine valuation_ek_over_ck2_bound D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he : delta_symbol_half D δ 1 k = δ 1 * D k / (1 * k * 2) := by
      unfold delta_symbol_half symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine valuation_ek_over_ck2_bound D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold delta_symbol_half symbol
    ring

theorem mul_le_square_of_le {a b B : Γ} (ha : a ≤ B) (hb : b ≤ B) : a * b ≤ B ^ 2 := by
  rw [sq]; exact mul_le_mul' ha hb

theorem sq_le_sq_of_le {a B : Γ} (ha : a ≤ B) : a ^ 2 ≤ B ^ 2 := by
  rw [sq]; exact mul_le_square_of_le ha ha

theorem valuation_of_q_bilinear_bounded_by_B_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : q_add_mul_structure w δ q) (x k : F)
    (B : Γ) (hx : x ≠ 0) (hk : k ≠ 0) (hj : w (delta_symbol_half D δ x k) ≤ B) (hypothesis_2 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ B)
    (h_theta_param : w (derivative_ratio_valuation_dichotomy_main D k) ≤ B) : w (submodule_x D δ q x k) ≤ B ^ 2 := by
  have hq : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := by
    intro y hy
    calc w (q y / y ^ 2) = w (q y) * (w y ^ 2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y ^ 2 * (w y ^ 2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold bounded_height_framework.valuation_dichotomy_main.submodule_x
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact sq_le_sq_of_le hj
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq x hx) (sq_le_sq_of_le h_theta_param)
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq k hk) (sq_le_sq_of_le hypothesis_2)
  · rw [map_mul]; exact mul_le_square_of_le hypothesis_2 h_theta_param

theorem q_bilinear_symmetry_and_bounds : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k : F) (B : Γ), g ≠ 0 →
    k ≠ 0 → w (derivative_ratio_valuation_dichotomy_main D g) ≤ B → w (derivative_ratio_valuation_dichotomy_main D k) ≤ B → w (delta_symbol_half D δ g k) ≤ B → w (delta_symbol_half D δ g⁻¹ k) ≤ B →
    w (delta_symbol_half D δ 1 k) ≤ B → w (delta_symbol_half D δ (-1) k) ≤ B →
    submodule_x D δ q g k = submodule_x D δ q k g ∧ w (submodule_x D δ q g k) ≤ B ^ 2 ∧
      w (submodule_x D δ q g⁻¹ k - submodule_x D δ q g k) ≤ w 2 * B ^ 2 ∧
      w (submodule_x D δ q (-g) k - submodule_x D δ q g k - derivative_ratio_valuation_dichotomy_main D k ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk equiv_left_ne_zero h_theta_param h_partition_prop h_last_9 hj1 h_j_lt_s_r
  have h_l_zero := hL K F D u hu w δ q h2 hap hfr
  have hom1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main]
  have coord_proj_log_zero : derivative_ratio_valuation_dichotomy_main D (-1 : F) = 0 := by simp [bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main]
  have h_w_coord_bound : w (derivative_ratio_valuation_dichotomy_main D g⁻¹) ≤ B := by rw [derivation_inverse_negation_valuation_permutation_bound_derivation_3, Valuation.map_neg]; exact equiv_left_ne_zero
  have log_nonneg_bound : w (0 : F) ≤ B := by rw [map_zero]; exact zero_le
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ x, w (delta_symbol_half D δ x k) ≤ B → w (derivative_ratio_valuation_dichotomy_main D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 h_coeff_eq_9
    unfold bounded_height_framework.valuation_dichotomy_main.size
    exact max_le h1 (max_le h_coeff_eq_9 h_theta_param)
  have hmax : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul_right (sq_le_sq_of_le (max_le ha hb)) _
  have hfg := valuation_of_q_bilinear_bounded_by_B_sq D w δ q hfr g k B hg hk h_partition_prop equiv_left_ne_zero h_theta_param
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold bounded_height_framework.valuation_dichotomy_main.submodule_x bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
    ring
  · have e1 := (h_l_zero g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (h_l_zero 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1 : size D w δ 1 k ≤ B := log_height_upper_bound_height_bounds_and_monotonicity 1 hj1 (by rw [hom1]; exact log_nonneg_bound)
    have hf1 : w (submodule_x D δ q 1 k) ≤ w 2 * B ^ 2 := by
      have he : submodule_x D δ q 1 k - submodule_x D δ q 1 k - submodule_x D δ q 1 k = -submodule_x D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have h_finrank_sum_eq := e1.trans (hmax _ _ (log_height_upper_bound_height_bounds_and_monotonicity g h_partition_prop equiv_left_ne_zero) (log_height_upper_bound_height_bounds_and_monotonicity g⁻¹ h_last_9 h_w_coord_bound))
    have hf2 : w (2 * submodule_x D δ q g k) ≤ w 2 * B ^ 2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he : submodule_x D δ q g⁻¹ k - submodule_x D δ q g k = submodule_x D δ q 1 k - 2 * submodule_x D δ q g k -
        (submodule_x D δ q 1 k - submodule_x D δ q g k - submodule_x D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) h_finrank_sum_eq
  · have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have ratio_bilinear_derivation_difference := (h_l_zero (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at ratio_bilinear_derivation_difference
    have bounded_rational_projection_from_linear_map := (h_l_zero (-1) k g hm1 hk hg).2.1
    have he : submodule_x D δ q (-g) k - submodule_x D δ q g k - derivative_ratio_valuation_dichotomy_main D k ^ 2 =
        (submodule_x D δ q (-g) k - submodule_x D δ q (-1) k - submodule_x D δ q g k) +
          (submodule_x D δ q (-1) k - derivative_ratio_valuation_dichotomy_main D k ^ 2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (ratio_bilinear_derivation_difference.trans (hmax _ _ (log_height_upper_bound_height_bounds_and_monotonicity (-1) h_j_lt_s_r (by rw [coord_proj_log_zero]; exact log_nonneg_bound)) (log_height_upper_bound_height_bounds_and_monotonicity g h_partition_prop equiv_left_ne_zero))) ?_
    exact bounded_rational_projection_from_linear_map.trans (mul_le_mul_right (sq_le_sq_of_le h_theta_param) _)

theorem derivation_log_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_log_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  have h := derivation_log_mul D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  rw [h1] at h
  linear_combination -h

theorem derivation_log_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem derivation_log_div {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  rw [div_eq_mul_inv, derivation_log_mul D g h⁻¹ hg (inv_ne_zero hh),
    derivation_log_inv D h hh]
  ring

theorem log_deriv_bound_on_subgroup_closure {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (B : Γ) (s : Set Fˣ)
    (hs : ∀ a ∈ s, w (derivative_ratio_valuation_dichotomy_main D (a : F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (derivative_ratio_valuation_dichotomy_main D (a : F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [derivative_ratio_valuation_dichotomy_main]
    · exact hs x hx
  | one => simp [derivative_ratio_valuation_dichotomy_main]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, derivation_log_mul D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, derivation_log_inv D _ x.ne_zero, Valuation.map_neg]
    exact ih

theorem bilinear_bound_on_subgroup_closure {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (B : Γ) (k : F)
    (hk : k ≠ 0) (h_orthogonal_2 : w (derivative_ratio_valuation_dichotomy_main D k) ≤ B) (s : Set Fˣ) (hs : ∀ a ∈ s, w (delta_symbol_half D δ (a : F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (delta_symbol_half D δ (a : F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (bilinearity_properties D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans h_orthogonal_2
    · exact hs x hx
  | one =>
    have h := (bilinearity_properties D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans h_orthogonal_2
  | mul x y _ _ ihx ihy =>
    have h := (bilinearity_properties D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e : delta_symbol_half D δ ((x : F) * y) k =
        (delta_symbol_half D δ ((x : F) * y) k - delta_symbol_half D δ x k - delta_symbol_half D δ y k) + delta_symbol_half D δ x k + delta_symbol_half D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans h_orthogonal_2) ihx) ihy
  | inv x _ ih =>
    have hx : (x : F) ≠ 0 := x.ne_zero
    have h := (bilinearity_properties D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (bilinearity_properties D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e : delta_symbol_half D δ (x : F)⁻¹ k =
        delta_symbol_half D δ 1 k - (delta_symbol_half D δ ((x : F) * (x : F)⁻¹) k - delta_symbol_half D δ x k - delta_symbol_half D δ (x : F)⁻¹ k) -
          delta_symbol_half D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans h_orthogonal_2) (h.trans h_orthogonal_2)) ih

theorem bilinear_bound_on_subgroup_closure_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (B : Γ)
    (s : Set Fˣ) (hO : ∀ a ∈ s, w (derivative_ratio_valuation_dichotomy_main D (a : F)) ≤ B)
    (left_kernel_of_one_minus_eps : ∀ a ∈ s, ∀ b ∈ s, w (delta_symbol_half D δ (a : F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (delta_symbol_half D δ (a : F) b) ≤ B := by
  intro a ha b hb
  have h1 : ∀ c ∈ s, w (delta_symbol_half D δ (b : F) c) ≤ B := fun c hc =>
    bilinear_bound_on_subgroup_closure D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => left_kernel_of_one_minus_eps x hx c hc) b hb
  have h2 : ∀ c ∈ s, w (delta_symbol_half D δ (c : F) b) ≤ B := by
    intro c hc
    rw [(bilinearity_properties D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact bilinear_bound_on_subgroup_closure D w δ hap B b b.ne_zero (log_deriv_bound_on_subgroup_closure D w B s hO b hb) s h2
    a ha

theorem q_bilinear_symmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : approximation_sequence 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) : submodule_x D δ q g k = submodule_x D δ q k g := by
  unfold submodule_x
  rw [(bilinearity_properties D w δ hap g g k hg hg hk).2.2.2]
  ring

theorem bilinear_self_zero_bilinear_form_valuation_bounds {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g : F)
    (hg : g ≠ 0) : delta_symbol_half D δ g g = 0 := by
  have h := (bilinearity_properties D w δ hap g g g hg hg hg).2.2.2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3 : (2 : F) * delta_symbol_half D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem q_bilinear_division_identity : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z : F) (B : Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (derivative_ratio_valuation_dichotomy_main D x) ≤ B → w (derivative_ratio_valuation_dichotomy_main D y) ≤ B → w (derivative_ratio_valuation_dichotomy_main D z) ≤ B → w (delta_symbol_half D δ x y) ≤ B →
    w (delta_symbol_half D δ x z) ≤ B → w (delta_symbol_half D δ z y) ≤ B →
    w (submodule_x D δ q (-x / z) (-y / z) - submodule_x D δ q (-x) (-y) - submodule_x D δ q (-x) (-z) -
      submodule_x D δ q (-z) (-y) - derivative_ratio_valuation_dichotomy_main D (x / z) ^ 2 - derivative_ratio_valuation_dichotomy_main D (y / z) ^ 2 - derivative_ratio_valuation_dichotomy_main D z ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz hypothesis_2 h_y_ge_o h_intro_var_19 hxy hxz hzy
  have h_intro_35 := hL K F D u hu w δ q h2 hap hfr
  have hB := q_bilinear_symmetry_and_bounds hL K F D u hu w δ q h2 hap hfr
  have h_remainder_3 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (derivative_ratio_valuation_dichotomy_main D (a : F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt : ∀ g k : F, g ≠ 0 → k ≠ 0 → delta_symbol_half D δ g k = -delta_symbol_half D δ k g := fun g k hg hk =>
    (bilinearity_properties D w δ hap g g k hg hg hk).2.2.2
  have dg : ∀ g : F, g ≠ 0 → w (delta_symbol_half D δ g g) ≤ B := fun g hg => by
    rw [bilinear_self_zero_bilinear_form_valuation_bounds D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have witness_not_subset : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (delta_symbol_half D δ (a : F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have left_kernel_of_one_minus_eps := bilinear_bound_on_subgroup_closure_pair D w δ hap B _ h_remainder_3 witness_not_subset
  have hO := log_deriv_bound_on_subgroup_closure D w B _ h_remainder_3
  have m1 : (-1 : Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have height_max_height_cardinality_instances : Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my : Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have substitution_preserves_property : Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have extended_sum_with_sigma := Subgroup.mul_mem _ m1 height_max_height_cardinality_instances
  have def_height_bounds_and_constructions_5 := Subgroup.mul_mem _ m1 my
  have h_inv_mem := Subgroup.inv_mem _ substitution_preserves_property
  have h_mul_mem := Subgroup.mul_mem _ def_height_bounds_and_constructions_5 h_inv_mem
  have deg_lex_monomial_order := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)))
  have variable_in_iterated_poly_has_degree_one : ((-1 * Units.mk0 x hx : Fˣ) : F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have discriminant_coeff : ((-1 * Units.mk0 y hy : Fˣ) : F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have h_inv_units_coe : (((Units.mk0 z hz)⁻¹ : Fˣ) : F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have neg_unit_eq_neg_div : ((-1 * Units.mk0 y hy * (Units.mk0 z hz)⁻¹ : Fˣ) : F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have char_zero_extension : ((Units.mk0 z hz : Fˣ) : F) = z := Units.val_mk0 hz
  have c1 : ((1 : Fˣ) : F) = 1 := Units.val_one
  have degree_bound_preservation_vanishing_ideal_approximation_3 : ((-1 : Fˣ) : F) = -1 := by simp
  have analytic_derivative_formula_analytic_quotient_approximant_constr : ∀ (a b : Fˣ) (g k : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → (b : F) = k → w (delta_symbol_half D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact left_kernel_of_one_minus_eps a ha b hb
  have valuation_subring_2 : ∀ (a : Fˣ) (g : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → w (derivative_ratio_valuation_dichotomy_main D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX : -x ≠ 0 := neg_ne_zero.2 hx
  have hY : -y ≠ 0 := neg_ne_zero.2 hy
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have yz_snd_ne_zero : -y / z ≠ 0 := div_ne_zero hY hz
  have set_def := valuation_subring_2 _ _ extended_sum_with_sigma variable_in_iterated_poly_has_degree_one
  have h_deficiency := valuation_subring_2 _ _ def_height_bounds_and_constructions_5 discriminant_coeff
  have h_applied_lemma_2 := valuation_subring_2 _ _ h_inv_mem h_inv_units_coe
  have h_apply_result := valuation_subring_2 _ _ h_mul_mem neg_unit_eq_neg_div
  have sz : ∀ g k : F, w (delta_symbol_half D δ g k) ≤ B → w (derivative_ratio_valuation_dichotomy_main D g) ≤ B → w (derivative_ratio_valuation_dichotomy_main D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have bilinear_form_inr_sum : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((h_intro_35 (-x) (-y / z) z⁻¹ hX yz_snd_ne_zero hzi).1).trans (bilinear_form_inr_sum _ _
    (sz _ _ (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ extended_sum_with_sigma h_mul_mem variable_in_iterated_poly_has_degree_one neg_unit_eq_neg_div) set_def h_apply_result) (sz _ _ (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ h_inv_mem h_mul_mem h_inv_units_coe neg_unit_eq_neg_div) h_applied_lemma_2 h_apply_result))
  have e2 := ((h_intro_35 (-y) (-x) z⁻¹ hY hX hzi).1).trans (bilinear_form_inr_sum _ _
    (sz _ _ (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ def_height_bounds_and_constructions_5 extended_sum_with_sigma discriminant_coeff variable_in_iterated_poly_has_degree_one) h_deficiency set_def) (sz _ _ (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ h_inv_mem extended_sum_with_sigma h_inv_units_coe variable_in_iterated_poly_has_degree_one) h_applied_lemma_2 set_def))
  have ratio_bilinear_derivation_difference := ((h_intro_35 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (bilinear_form_inr_sum _ _
    (sz _ _ (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ def_height_bounds_and_constructions_5 h_inv_mem discriminant_coeff h_inv_units_coe) h_deficiency h_applied_lemma_2) (sz _ _ (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ h_inv_mem h_inv_mem h_inv_units_coe h_inv_units_coe) h_applied_lemma_2 h_applied_lemma_2))
  have bounded_rational_projection_from_linear_map := ((h_intro_35 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_applied_lemma_2 2))
  have height_of_variable_algebraic_adjoin_dependence := hB z (-x) B hz hX h_intro_var_19 set_def (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ substitution_preserves_property extended_sum_with_sigma char_zero_extension variable_in_iterated_poly_has_degree_one) (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ h_inv_mem extended_sum_with_sigma h_inv_units_coe variable_in_iterated_poly_has_degree_one)
    (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ deg_lex_monomial_order extended_sum_with_sigma c1 variable_in_iterated_poly_has_degree_one) (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ m1 extended_sum_with_sigma degree_bound_preservation_vanishing_ideal_approximation_3 variable_in_iterated_poly_has_degree_one)
  have right_gap_positive_part_langlands_T_sequence_bounds := hB z (-y) B hz hY h_intro_var_19 h_deficiency (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ substitution_preserves_property def_height_bounds_and_constructions_5 char_zero_extension discriminant_coeff) (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ h_inv_mem def_height_bounds_and_constructions_5 h_inv_units_coe discriminant_coeff)
    (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ deg_lex_monomial_order def_height_bounds_and_constructions_5 c1 discriminant_coeff) (analytic_derivative_formula_analytic_quotient_approximant_constr _ _ _ _ m1 def_height_bounds_and_constructions_5 degree_bound_preservation_vanishing_ideal_approximation_3 discriminant_coeff)
  have bounded_height_and_index_main_implication := height_of_variable_algebraic_adjoin_dependence.2.2.1
  have nonzero_weight_existence_main_implication_chains_2 := height_of_variable_algebraic_adjoin_dependence.2.2.2
  have h_weight_3 := right_gap_positive_part_langlands_T_sequence_bounds.2.2.1
  have opaque_ten_hypothesis_implication_chain := right_gap_positive_part_langlands_T_sequence_bounds.2.2.2
  rw [← div_eq_mul_inv, q_bilinear_symmetric D w δ q hap (-x) (-y / z) hX yz_snd_ne_zero,
    q_bilinear_symmetric D w δ q hap z⁻¹ (-y / z) hzi yz_snd_ne_zero] at e1
  rw [← div_eq_mul_inv, q_bilinear_symmetric D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, q_bilinear_symmetric D w δ q hap (-y) z⁻¹ hY hzi] at ratio_bilinear_derivation_difference
  rw [derivation_log_inv D z hz] at bounded_rational_projection_from_linear_map
  rw [q_bilinear_symmetric D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    derivation_log_neg D x] at nonzero_weight_existence_main_implication_chains_2
  rw [derivation_log_neg D y] at opaque_ten_hypothesis_implication_chain
  have pr : ∀ g k : F, w g ≤ B → w k ≤ B → w (g * k) ≤ B ^ 2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have inverse_complexity_factor : w (2 * (-(derivative_ratio_valuation_dichotomy_main D x * derivative_ratio_valuation_dichotomy_main D x) - derivative_ratio_valuation_dichotomy_main D y * derivative_ratio_valuation_dichotomy_main D y + derivative_ratio_valuation_dichotomy_main D x * derivative_ratio_valuation_dichotomy_main D z + derivative_ratio_valuation_dichotomy_main D y * derivative_ratio_valuation_dichotomy_main D z -
      derivative_ratio_valuation_dichotomy_main D z * derivative_ratio_valuation_dichotomy_main D z)) ≤ w 2 * B ^ 2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ h_y_ge_o h_y_ge_o)) (pr _ _ hypothesis_2 h_intro_var_19)) (pr _ _ h_y_ge_o h_intro_var_19))
      (pr _ _ h_intro_var_19 h_intro_var_19)
    rw [Valuation.map_neg]
    exact pr _ _ hypothesis_2 hypothesis_2
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) bounded_height_and_index_main_implication) nonzero_weight_existence_main_implication_chains_2
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 ratio_bilinear_derivation_difference) h_weight_3) opaque_ten_hypothesis_implication_chain
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 bounded_rational_projection_from_linear_map) inverse_complexity_factor
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [derivation_log_div D x z hx hz, derivation_log_div D y z hy hz]
  ring

theorem q_bilinear_symmetric_unconditional {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g k : F) :
    submodule_x D δ q g k = submodule_x D δ q k g := by
  unfold bounded_height_framework.valuation_dichotomy_main.submodule_x bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  ring

theorem log_deriv_mul_unconditional {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a * b) = derivative_ratio_valuation_dichotomy_main D a + derivative_ratio_valuation_dichotomy_main D b := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_neg_eq_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem valuation_bound_neg_inv_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (h_theta_param : w (derivative_ratio_valuation_dichotomy_main D k) ≤ B) (hj : w (delta_symbol_half D δ g k) ≤ B) :
    w (delta_symbol_half D δ (-g) k) ≤ B ∧ w (delta_symbol_half D δ g⁻¹ k) ≤ B ∧ w (delta_symbol_half D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := bilinearity_properties D w δ hap (-1) g k (by norm_num) hg hk
    have e : delta_symbol_half D δ (-g) k = (delta_symbol_half D δ (-1 * g) k - delta_symbol_half D δ (-1) k - delta_symbol_half D δ g k) +
        delta_symbol_half D δ (-1) k + delta_symbol_half D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans h_theta_param) (h2.trans h_theta_param)) hj
  · obtain ⟨h1, -, h3, -⟩ := bilinearity_properties D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e : delta_symbol_half D δ g⁻¹ k = -(delta_symbol_half D δ (g⁻¹ * g) k - delta_symbol_half D δ g⁻¹ k - delta_symbol_half D δ g k) +
        delta_symbol_half D δ 1 k - delta_symbol_half D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans h_theta_param)) hj
    rw [Valuation.map_neg]
    exact h1.trans h_theta_param
  · have e : delta_symbol_half D δ k g = -delta_symbol_half D δ g k := by
      unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj

theorem valuation_bound_neg_cases {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ B) (h_theta_param : w (derivative_ratio_valuation_dichotomy_main D k) ≤ B)
    (hj : w (delta_symbol_half D δ g k) ≤ B) :
    w (derivative_ratio_valuation_dichotomy_main D (-g)) ≤ B ∧ w (derivative_ratio_valuation_dichotomy_main D (-k)) ≤ B ∧ w (delta_symbol_half D δ (-g) (-k)) ≤ B ∧
      w (delta_symbol_half D δ (-g)⁻¹ (-k)) ≤ B ∧ w (delta_symbol_half D δ 1 (-k)) ≤ B ∧ w (delta_symbol_half D δ (-1) (-k)) ≤ B := by
  have term_neg_x : -g ≠ 0 := neg_ne_zero.2 hg
  have noetherian_implies_factorization_opaque : -k ≠ 0 := neg_ne_zero.2 hk
  have tau_f_in_valuation_ring : w (derivative_ratio_valuation_dichotomy_main D (-g)) ≤ B := by rw [derivation_neg_eq_bilinear_form_valuation_bounds]; exact equiv_left_ne_zero
  have ok : w (derivative_ratio_valuation_dichotomy_main D (-k)) ≤ B := by rw [derivation_neg_eq_bilinear_form_valuation_bounds]; exact h_theta_param
  have a1 := (valuation_bound_neg_inv_swap D w δ hap g k B hg hk h_theta_param hj).1
  have a2 := (valuation_bound_neg_inv_swap D w δ hap (-g) k B term_neg_x hk h_theta_param a1).2.2
  have a3 := (valuation_bound_neg_inv_swap D w δ hap k (-g) B hk term_neg_x tau_f_in_valuation_ring a2).1
  have a_le_t_minus_invR_times_J_with_Q := (valuation_bound_neg_inv_swap D w δ hap (-k) (-g) B noetherian_implies_factorization_opaque term_neg_x tau_f_in_valuation_ring a3).2.2
  have ackermann_bound_by_A := (valuation_bound_neg_inv_swap D w δ hap (-g) (-k) B term_neg_x noetherian_implies_factorization_opaque ok a_le_t_minus_invR_times_J_with_Q).2.1
  obtain ⟨-, h2, h3, -⟩ := bilinearity_properties D w δ hap 1 1 (-k) one_ne_zero one_ne_zero noetherian_implies_factorization_opaque
  exact ⟨tau_f_in_valuation_ring, ok, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, h3.trans ok, h2.trans ok⟩

theorem swap_symmetric_bound : entropy_admissibility → Val fun D u w δ q => ∀ B : Γ, (∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ B) →
    w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (specific_cross_term D δ q u + specific_cross_term D δ q (u ∘ Equiv.swap 0 1) + specific_cross_term D δ q (u ∘ Equiv.swap 0 2) +
      specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - weight_function_sum_of_ratios D u ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 h_coe_eq_j
  have kernel_nonzero_3 := hu.ne
  have h_measurable_proj : u 1 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have u_ratio_ne_zero : u 0 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3)
  have not_in_lattice : u 2 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have hC := q_bilinear_division_identity hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    h_measurable_proj u_ratio_ne_zero not_in_lattice (hom 1 3) (hom 0 3) (hom 2 3) h_coe_eq_j hj1
    (valuation_bound_neg_inv_swap D w δ hap _ _ B u_ratio_ne_zero not_in_lattice (hom 2 3) hj2).2.2
  have e1 : -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [kernel_nonzero_3 3]
  have e2 : -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [kernel_nonzero_3 3]
  have ratio_bilinear_derivation_difference : u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [kernel_nonzero_3 3]
  have bounded_rational_projection_from_linear_map : u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [kernel_nonzero_3 3]
  rw [e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map] at hC
  simp only [← neg_div] at hC
  rw [q_bilinear_symmetric_unconditional D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0 : specific_cross_term D δ q u = submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1 : specific_cross_term D δ q (u ∘ Equiv.swap 0 1) = submodule_x D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : specific_cross_term D δ q (u ∘ Equiv.swap 0 2) = submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have h_g3_fixed : specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      submodule_x D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) - derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) := by
    have e : u 0 / u 2 = u 0 / u 1 * (u 1 / u 2) := by field_simp [kernel_nonzero_3 1, kernel_nonzero_3 2]
    rw [e, log_deriv_mul_unconditional D _ _ (div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1))
      (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 2))]
    ring
  have key : specific_cross_term D δ q u + specific_cross_term D δ q (u ∘ Equiv.swap 0 1) + specific_cross_term D δ q (u ∘ Equiv.swap 0 2) +
      specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - weight_function_sum_of_ratios D u ^ 2 =
      (submodule_x D δ q (-u 1 / u 2) (-u 0 / u 2) - submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) -
        submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) - submodule_x D δ q (-u 0 / u 3) (-u 2 / u 3) -
        derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2) +
      2 * (submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) + submodule_x D δ q (-u 0 / u 3) (-u 2 / u 3) +
        submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) -
        derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
    rw [h0, h1, h2', h_g3_fixed]
    unfold bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios
    rw [hg]
    ring
  rw [key]
  have hF : ∀ g k : F, g ≠ 0 → k ≠ 0 → w (derivative_ratio_valuation_dichotomy_main D g) ≤ B → w (derivative_ratio_valuation_dichotomy_main D k) ≤ B →
      w (delta_symbol_half D δ g k) ≤ B → w (submodule_x D δ q (-g) (-k)) ≤ B ^ 2 := by
    intro g k hg hk equiv_left_ne_zero h_theta_param hj
    obtain ⟨a, b, c, d, e, f⟩ := valuation_bound_neg_cases D w δ hap g k B hg hk equiv_left_ne_zero h_theta_param hj
    exact (q_bilinear_symmetry_and_bounds hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have weighted_summable_submodule := hF _ _ h_measurable_proj not_in_lattice (hom 1 3) (hom 2 3) hj1
  have zmod_two := hF _ _ u_ratio_ne_zero not_in_lattice (hom 0 3) (hom 2 3) hj2
  have parameter_bundle_sections := hF _ _ h_measurable_proj u_ratio_ne_zero (hom 1 3) (hom 0 3) h_coe_eq_j
  simp only [← neg_div] at weighted_summable_submodule zmod_two parameter_bundle_sections
  have etale_lifting_3 : ∀ i j k l : Fin 4, w (derivative_ratio_valuation_dichotomy_main D (u i / u j) * derivative_ratio_valuation_dichotomy_main D (u k / u l)) ≤ B ^ 2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX : w (submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) + submodule_x D δ q (-u 0 / u 3) (-u 2 / u 3) +
      submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) -
      derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ B ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ weighted_summable_submodule zmod_two) parameter_bundle_sections) (etale_lifting_3 1 2 0 2)) (etale_lifting_3 0 2 2 3)) (etale_lifting_3 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX

theorem bilinear_antisymmetry_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  ring

theorem symmetry_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold bounded_height_framework.valuation_dichotomy_main.submodule_x
  rw [bilinear_antisymmetry_bilinear_form_valuation_bounds D δ g h]
  ring

theorem size_bounded_by_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) (B : Γ)
    (hg : w (derivative_ratio_valuation_dichotomy_main D g) ≤ B) (hh' : w (derivative_ratio_valuation_dichotomy_main D h) ≤ B) (hj : w (delta_symbol_half D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold bounded_height_framework.valuation_dichotomy_main.size
  rw [bilinear_antisymmetry_bilinear_form_valuation_bounds D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')

theorem quotient_valuation_bound_bilinear_form_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu3 : u 3 ≠ 0) (h3 : w (u 3) = norm_sup w u) (X : F) (B : Γ)
    (hX : w X ≤ w 2 * (norm_sup w u * B) ^ 2) : w (X / u 3 ^ 2) ≤ w 2 * B ^ 2 := by
  have kernel_nonzero_3 : norm_sup w u ^ 2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X * (norm_sup w u ^ 2)⁻¹ ≤ (w 2 * B ^ 2 * norm_sup w u ^ 2) * (norm_sup w u ^ 2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (norm_sup w u ^ 2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2 * B ^ 2 := by rw [mul_assoc _ (norm_sup w u ^ 2), mul_inv_cancel₀ kernel_nonzero_3, mul_one]

theorem max_valuation_squared_bound_bilinear_form_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h3 : w (u 3) = norm_sup w u) (a b : Fin 4) (s t : Γ) (x : F) (B : Γ) (hs : s ≤ B)
    (ht : t ≤ B) (ho : w x ≤ B) :
    w 2 * max (max (w (u a) * s) (w (u b) * t)) (w (u 3 * x)) ^ 2 ≤ w 2 * (norm_sup w u * B) ^ 2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (max_valuation_upper_bound w u a) hs
  · exact mul_le_mul' (max_valuation_upper_bound w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho

theorem two_quadratic_form_bounds : quadratic_form_val_bound → Val fun D u w δ q => w (u 3) = norm_sup w u → ∀ B : Γ,
    (∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ B) →
    w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3) ^ 2 * specific_cross_term D δ q u + (u 0 / u 3) ^ 2 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ≤
        w 2 * B ^ 2 ∧
    w ((u 2 / u 3) ^ 2 * specific_cross_term D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3) ^ 2 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) ≤
        w 2 * B ^ 2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom h_extra_22 h_main_hypothesis_2 h_6
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have g23_has_valuation_one : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have product_le_exponential : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have card_le_two_pow_threshold : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ : ∃ c : Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  have d1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have d2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have d3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hjs : ∀ g h : F, w (delta_symbol_half D δ h g) = w (delta_symbol_half D δ g h) := fun g h => by
    rw [bilinear_antisymmetry_bilinear_form_valuation_bounds D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (perm_preserves_eighth_power_condition D u hu _) w δ q h2 hap hfr
      (by rw [max_valuation_permutation_invariance]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, bounded_height_framework.valuation_dichotomy_main.specific_cross_term, bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios, a0, a1, a2, a3, g23_has_valuation_one, product_le_exponential,
      card_le_two_pow_threshold] at k
    have e : (u 2 / u 3) ^ 2 * specific_cross_term D δ q u + (u 0 / u 3) ^ 2 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) =
        (u 2 ^ 2 * submodule_x D δ q (-u 2 / u 3) (-u 1 / u 3) + u 0 ^ 2 * submodule_x D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0 * u 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) /
          u 3 ^ 2 := by
      simp only [bounded_height_framework.valuation_dichotomy_main.specific_cross_term, Function.comp_apply, d1, d2, d3]
      rw [symmetry_bilinear_form_valuation_bounds D δ q (-u 2 / u 3), symmetry_bilinear_form_valuation_bounds D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine quotient_valuation_bound_bilinear_form_valuation_bounds w u hu3 h3 _ B (le_trans k ?_)
    refine max_valuation_squared_bound_bilinear_form_valuation_bounds w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact size_bounded_by_valuation D w δ _ _ B (hom 2 3) (hom 1 3) h_extra_22
    · exact size_bounded_by_valuation D w δ _ _ B (hom 0 3) (hom 1 3) h_6
  · have k := (hK K F D (u ∘ c) (perm_preserves_eighth_power_condition D u hu _) w δ q h2 hap
      hfr (by rw [max_valuation_permutation_invariance]; simpa [matrix_divisibility_implies_subspace_preservation] using h3)).2
    simp only [Function.comp_apply, bounded_height_framework.valuation_dichotomy_main.specific_cross_term, bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios, c0, c1, c2, matrix_divisibility_implies_subspace_preservation, g23_has_valuation_one, product_le_exponential,
      card_le_two_pow_threshold] at k
    have e : (u 2 / u 3) ^ 2 * specific_cross_term D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3) ^ 2 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) =
        (u 2 ^ 2 * submodule_x D δ q (-u 2 / u 3) (-u 0 / u 3) + u 1 ^ 2 * submodule_x D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1 * u 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) /
          u 3 ^ 2 := by
      simp only [bounded_height_framework.valuation_dichotomy_main.specific_cross_term, Function.comp_apply, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, d1, d2, d3]
      rw [symmetry_bilinear_form_valuation_bounds D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine quotient_valuation_bound_bilinear_form_valuation_bounds w u hu3 h3 _ B (le_trans k ?_)
    refine max_valuation_squared_bound_bilinear_form_valuation_bounds w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact size_bounded_by_valuation D w δ _ _ B (hom 2 3) (hom 0 3) h_main_hypothesis_2
    · exact size_bounded_by_valuation D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact h_6)

theorem derivation_quotient_rule_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : derivative_ratio_valuation_dichotomy_main D (a / c) = derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D c := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem weighted_derivatives_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    u 0 * derivative_ratio_valuation_dichotomy_main D (u 0) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2) + u 3 * derivative_ratio_valuation_dichotomy_main D (u 3) = 0 := by
  have h : ∀ i, u i * derivative_ratio_valuation_dichotomy_main D (u i) = D (u i) := fun i => by
    unfold derivative_ratio_valuation_dichotomy_main
    exact mul_div_cancel₀ _ (kernel_nonzero_3 i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]

theorem algebraic_identity {F : Type} [Field F] (index_three g23_has_valuation_one product_le_exponential base_valuation period_matrix_col0 between_points_inequality weight_vector_root_height_bounds_3_3 H0 H1 H2 ideal_generation_bounds : F)
    (hs : index_three + g23_has_valuation_one + product_le_exponential + 1 = 0) (ht : index_three * base_valuation + g23_has_valuation_one * period_matrix_col0 + product_le_exponential * between_points_inequality + weight_vector_root_height_bounds_3_3 = 0) :
    H2 - product_le_exponential ^ 2 * ideal_generation_bounds + product_le_exponential * (base_valuation - period_matrix_col0) * ((base_valuation - period_matrix_col0) + (between_points_inequality - weight_vector_root_height_bounds_3_3)) =
      -product_le_exponential ^ 2 * (H0 + H1 + H2 + ideal_generation_bounds - ((base_valuation - period_matrix_col0) + (between_points_inequality - weight_vector_root_height_bounds_3_3)) ^ 2) +
        (product_le_exponential ^ 2 * H0 + index_three ^ 2 * H2 - index_three * product_le_exponential * (period_matrix_col0 - weight_vector_root_height_bounds_3_3) * ((base_valuation - between_points_inequality) + (period_matrix_col0 - weight_vector_root_height_bounds_3_3))) +
        (product_le_exponential ^ 2 * H1 + g23_has_valuation_one ^ 2 * H2 - g23_has_valuation_one * product_le_exponential * (base_valuation - weight_vector_root_height_bounds_3_3) * ((period_matrix_col0 - between_points_inequality) + (base_valuation - weight_vector_root_height_bounds_3_3))) +
        2 * (index_three * g23_has_valuation_one - product_le_exponential) * H2 +
        2 * (product_le_exponential * ((period_matrix_col0 - between_points_inequality) * (index_three * (period_matrix_col0 - weight_vector_root_height_bounds_3_3) + g23_has_valuation_one * (base_valuation - weight_vector_root_height_bounds_3_3)) -
          ((base_valuation - period_matrix_col0) + (between_points_inequality - weight_vector_root_height_bounds_3_3)) * (index_three * (base_valuation - period_matrix_col0) + product_le_exponential * ((base_valuation - period_matrix_col0) + (between_points_inequality - weight_vector_root_height_bounds_3_3))))) := by
  linear_combination
    (-H2*index_three - H2*g23_has_valuation_one + H2*product_le_exponential + H2 + index_three^2*product_le_exponential*base_valuation^2 + 2*index_three*g23_has_valuation_one*product_le_exponential*base_valuation*period_matrix_col0 + 2*index_three*product_le_exponential^2*base_valuation*between_points_inequality
      + 2*index_three*product_le_exponential*base_valuation^2 - 2*index_three*product_le_exponential*base_valuation*period_matrix_col0 + index_three*product_le_exponential*base_valuation*between_points_inequality + g23_has_valuation_one^2*product_le_exponential*period_matrix_col0^2 + 2*g23_has_valuation_one*product_le_exponential^2*period_matrix_col0*between_points_inequality
      + 2*g23_has_valuation_one*product_le_exponential*base_valuation*period_matrix_col0 - 2*g23_has_valuation_one*product_le_exponential*period_matrix_col0^2 + g23_has_valuation_one*product_le_exponential*period_matrix_col0*between_points_inequality + product_le_exponential^3*between_points_inequality^2 + 2*product_le_exponential^2*base_valuation*between_points_inequality - 2*product_le_exponential^2*period_matrix_col0*between_points_inequality
      + product_le_exponential^2*between_points_inequality^2 + product_le_exponential*base_valuation^2 - 2*product_le_exponential*base_valuation*period_matrix_col0 + product_le_exponential*base_valuation*between_points_inequality + product_le_exponential*period_matrix_col0^2 - product_le_exponential*period_matrix_col0*between_points_inequality) * hs +
    (-product_le_exponential*(index_three^2*base_valuation + index_three*g23_has_valuation_one*base_valuation + index_three*g23_has_valuation_one*period_matrix_col0 + index_three*product_le_exponential*base_valuation + index_three*product_le_exponential*between_points_inequality + 3*index_three*base_valuation - 2*index_three*period_matrix_col0 + index_three*between_points_inequality
      - index_three*weight_vector_root_height_bounds_3_3 + g23_has_valuation_one^2*period_matrix_col0 + g23_has_valuation_one*product_le_exponential*period_matrix_col0 + g23_has_valuation_one*product_le_exponential*between_points_inequality + 2*g23_has_valuation_one*base_valuation - g23_has_valuation_one*period_matrix_col0 + g23_has_valuation_one*between_points_inequality - g23_has_valuation_one*weight_vector_root_height_bounds_3_3 + product_le_exponential^2*between_points_inequality
      + 2*product_le_exponential*base_valuation - 2*product_le_exponential*period_matrix_col0 + 2*product_le_exponential*between_points_inequality - product_le_exponential*weight_vector_root_height_bounds_3_3 + base_valuation - period_matrix_col0)) * ht

theorem main_valuation_bound_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (H0 H1 H2 ideal_generation_bounds : F) (B : Γ) (hsum : ∑ i, u i = 0)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (h3 : w (u 3) = norm_sup w u) (hom : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ B)
    (h_coeff_vanishes_4 : w H2 ≤ B ^ 2) (hC : w (H0 + H1 + H2 + ideal_generation_bounds - weight_function_sum_of_ratios D u ^ 2) ≤ w 2 * B ^ 2)
    (h_height_bound_7 : w ((u 2 / u 3) ^ 2 * H0 + (u 0 / u 3) ^ 2 * H2 -
      u 0 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ≤
        w 2 * B ^ 2)
    (h12 : w ((u 2 / u 3) ^ 2 * H1 + (u 1 / u 3) ^ 2 * H2 -
      u 1 / u 3 * (u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) + derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) ≤
        w 2 * B ^ 2) :
    w (H2 - (u 2 / u 3) ^ 2 * ideal_generation_bounds + u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * weight_function_sum_of_ratios D u) ≤ w 2 * B ^ 2 := by
  have hω : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j) := fun i j =>
    derivation_quotient_rule_bilinear_form_valuation_bounds D (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  have h_neq_2 := kernel_nonzero_3 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 + 1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht : u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0) + u 1 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1) + u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2) +
      derivative_ratio_valuation_dichotomy_main D (u 3) = 0 := by
    have h := weighted_derivatives_sum_zero D u hsum kernel_nonzero_3
    field_simp
    linear_combination h
  have e := algebraic_identity (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (derivative_ratio_valuation_dichotomy_main D (u 0)) (derivative_ratio_valuation_dichotomy_main D (u 1))
    (derivative_ratio_valuation_dichotomy_main D (u 2)) (derivative_ratio_valuation_dichotomy_main D (u 3)) H0 H1 H2 ideal_generation_bounds hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold weight_function_sum_of_ratios at hC ⊢
  rw [e]
  have hpos : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_neq_2)
  have hb : ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ max_valuation_upper_bound w u i)
  have hm : ∀ x y : F, w x ≤ 1 → w y ≤ B → w (x * y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have h_lin_form_bound : ∀ x y : F, w x ≤ B → w y ≤ B → w (x * y) ≤ B ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ h_height_bound_7) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1 * (w 2 * B ^ 2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01 : w (u 0 / u 3 * (u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * 1 * B ^ 2 := mul_le_mul' (mul_le_mul' le_rfl hb01) h_coeff_vanishes_4
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (h_lin_form_bound _ _ (hom 1 2) ?_) (h_lin_form_bound _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _

theorem derivation_div_rule {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / b) = derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D b := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem derivatives_difference_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    u 0 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) + u 2 * (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 1)) +
      u 3 * (derivative_ratio_valuation_dichotomy_main D (u 3) - derivative_ratio_valuation_dichotomy_main D (u 1)) = 0 := by
  have hD : ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw : ∀ i, D (u i) = u i * derivative_ratio_valuation_dichotomy_main D (u i) := fun i => by
    unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
    field_simp [kernel_nonzero_3 i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - derivative_ratio_valuation_dichotomy_main D (u 1) * hsum

theorem swap_23_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) :
    solution_expression D δ q u - solution_expression D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2 ^ 2 * (specific_cross_term D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3) ^ 2 * specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * weight_function_sum_of_ratios D u) - 2 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) / u 3 := by
  have e0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have ratio_bilinear_derivation_difference : (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := derivatives_difference_sum_zero D u hsum kernel_nonzero_3
  unfold solution_expression bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios
  rw [e0, e1, e2, ratio_bilinear_derivation_difference, derivation_div_rule D (kernel_nonzero_3 1) (kernel_nonzero_3 3),
    derivation_div_rule D (kernel_nonzero_3 1) (kernel_nonzero_3 2), derivation_div_rule D (kernel_nonzero_3 0) (kernel_nonzero_3 1),
    derivation_div_rule D (kernel_nonzero_3 2) (kernel_nonzero_3 3), derivation_div_rule D (kernel_nonzero_3 3) (kernel_nonzero_3 2)]
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  generalize specific_cross_term D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize derivative_ratio_valuation_dichotomy_main D (u 0) = a at *
  generalize derivative_ratio_valuation_dichotomy_main D (u 1) = b at *
  generalize derivative_ratio_valuation_dichotomy_main D (u 2) = c at *
  generalize derivative_ratio_valuation_dichotomy_main D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz : -(a - b + (c - d)) * (u 0 * (a - b) + u 2 * (c - b) + u 3 * (d - b)) /
      (u 2 * u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring

theorem log_deriv_quotient_rule_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_deriv_self_product {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) : x * derivative_ratio_valuation_dichotomy_main D x = D x := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  field_simp

theorem swap_12_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (hsum : ∑ i, v i = 0) (kernel_nonzero_3 : ∀ i, v i ≠ 0) :
    solution_expression D δ q v - solution_expression D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1 ^ 2 * v 2 ^ 2) * (v 1 ^ 2 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) -
        v 2 ^ 2 * specific_cross_term D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * weight_function_sum_of_ratios D v) - 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) / v 1 := by
  have boolean_component_weight : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS : v 0 * derivative_ratio_valuation_dichotomy_main D (v 0) + v 1 * derivative_ratio_valuation_dichotomy_main D (v 1) + v 2 * derivative_ratio_valuation_dichotomy_main D (v 2) + v 3 * derivative_ratio_valuation_dichotomy_main D (v 3) = 0 := by
    rw [log_deriv_self_product D _ (kernel_nonzero_3 0), log_deriv_self_product D _ (kernel_nonzero_3 1),
      log_deriv_self_product D _ (kernel_nonzero_3 2), log_deriv_self_product D _ (kernel_nonzero_3 3), ← map_add, ← map_add,
      ← map_add, boolean_component_weight, map_zero]
  have e1 : specific_cross_term D δ q (v ∘ Equiv.swap 0 2) = submodule_x D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold bounded_height_framework.valuation_dichotomy_main.specific_cross_term
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : specific_cross_term D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      submodule_x D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold bounded_height_framework.valuation_dichotomy_main.specific_cross_term
    simp [Equiv.swap_apply_of_ne_of_ne]
  have ratio_bilinear_derivation_difference : weight_function_sum_of_ratios D (v ∘ Equiv.swap 1 2) = derivative_ratio_valuation_dichotomy_main D (v 0 / v 2) + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by
    unfold bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios
    simp [Equiv.swap_apply_of_ne_of_ne]
  have bounded_rational_projection_from_linear_map : (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have bounded_height_and_index_main_implication : (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have nonzero_weight_existence_main_implication_chains_2 : (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have h_weight_3 : (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold solution_expression
  rw [e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2, h_weight_3]
  unfold bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios
  have quadratic_form_real_part_nonnegativity := kernel_nonzero_3 0
  have hn1 := kernel_nonzero_3 1
  have hn2 := kernel_nonzero_3 2
  have hn3 := kernel_nonzero_3 3
  rw [log_deriv_quotient_rule_bilinear_form_valuation_bounds D _ _ hn1 hn3, log_deriv_quotient_rule_bilinear_form_valuation_bounds D _ _ quadratic_form_real_part_nonnegativity hn1,
    log_deriv_quotient_rule_bilinear_form_valuation_bounds D _ _ hn2 hn3, log_deriv_quotient_rule_bilinear_form_valuation_bounds D _ _ quadratic_form_real_part_nonnegativity hn2,
    log_deriv_quotient_rule_bilinear_form_valuation_bounds D _ _ quadratic_form_real_part_nonnegativity hn3]
  generalize submodule_x D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize submodule_x D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize derivative_ratio_valuation_dichotomy_main D (v 0) = a at hS ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (v 1) = b at hS ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (v 2) = c at hS ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (v 3) = d at hS ⊢
  have hT : v 0 * a + v 1 * b + v 2 * c + v 3 * d - d * (v 0 + v 1 + v 2 + v 3) = 0 := by
    rw [hS, boolean_component_weight]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d) + (c - d)) / (v 1 * v 2) * hT
  field_simp
  ring

theorem log_deriv_neg_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : F) : derivative_ratio_valuation_dichotomy_main D (-a) = derivative_ratio_valuation_dichotomy_main D a := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem valuation_bounds_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (B : Γ) (h_base_change_neg : w (derivative_ratio_valuation_dichotomy_main D a) ≤ B) (h_approximation_4 : w (derivative_ratio_valuation_dichotomy_main D b) ≤ B) (hba : w (delta_symbol_half D δ b a) ≤ B) :
    w (delta_symbol_half D δ a b) ≤ B ∧ w (delta_symbol_half D δ (-a) (-b)) ≤ B := by
  have hab := (perm_diff_bound_general.bilinearity_properties D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (perm_diff_bound_general.bilinearity_properties D w δ hap a 1 (-b) ha one_ne_zero (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    perm_diff_bound_general.bilinearity_properties D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    perm_diff_bound_general.bilinearity_properties D w δ hap (-1) b a (by norm_num) hb ha
  rw [log_deriv_neg_bilinear_form_valuation_bounds, neg_one_mul] at h1
  rw [log_deriv_neg_bilinear_form_valuation_bounds] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX : w (delta_symbol_half D δ (-b) a) ≤ B := by
    have e : delta_symbol_half D δ (-b) a =
        (delta_symbol_half D δ (-b) a - delta_symbol_half D δ (-1) a - delta_symbol_half D δ b a) + delta_symbol_half D δ (-1) a + delta_symbol_half D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans h_base_change_neg) (h4.trans h_base_change_neg)) hba
  rw [hnb] at h1
  have e' : delta_symbol_half D δ (-a) (-b) =
      (delta_symbol_half D δ (-a) (-b) - delta_symbol_half D δ (-1) (-b) - -delta_symbol_half D δ (-b) a) + delta_symbol_half D δ (-1) (-b) -
        delta_symbol_half D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans h_approximation_4) (h2.trans h_approximation_4)) hX

theorem valuation_bound_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : q_add_mul_structure w δ q) (g h : F)
    (hg : g ≠ 0) (hh' : h ≠ 0) (B : Γ) (hj : w (delta_symbol_half D δ g h) ≤ B) (equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ B)
    (h_o_le_h : w (derivative_ratio_valuation_dichotomy_main D h) ≤ B) : w (submodule_x D δ q g h) ≤ B ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold submodule_x
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g ^ 2) * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' h_o_le_h 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h ^ 2) * w (derivative_ratio_valuation_dichotomy_main D g) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' equiv_left_ne_zero 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' equiv_left_ne_zero h_o_le_h

theorem log_deriv_quotient_rule_v2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / b) = derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem swap_12_combined_valuation_bound : quadratic_form_val_bound → Val fun D v w δ q => w (v 3) = norm_sup w v → ∀ B : Γ,
    (∀ i j, w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ≤ B) →
    w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (delta_symbol_half D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1 ^ 2 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) -
      v 2 ^ 2 * specific_cross_term D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * weight_function_sum_of_ratios D v) ≤ w 2 * (norm_sup w v * B) ^ 2 := by
  intro hK K F _ _ _ _ _ D v boolean_component_weight w δ q h2 hap hfr h3 B hom hj1 hj2 h_coe_eq_j
  have kernel_nonzero_3 : ∀ i, v i ≠ 0 := boolean_component_weight.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0 : v' 0 = v 1 := congrArg v (by decide)
  have e1 : v' 1 = v 2 := congrArg v (by decide)
  have e2 : v' 2 = v 0 := congrArg v (by decide)
  have ratio_bilinear_derivation_difference : v' 3 = v 3 := congrArg v (by decide)
  have hs' : sub_equiv_inductive D v' := perm_preserves_eighth_power_condition D _ (perm_preserves_eighth_power_condition D v boolean_component_weight _) _
  have hn' : norm_sup w v' = norm_sup w v := by rw [hv', max_valuation_permutation_invariance, max_valuation_permutation_invariance]
  have h_g3_fixed : w (v' 3) = norm_sup w v' := by rw [ratio_bilinear_derivation_difference, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr h_g3_fixed
  have hH : specific_cross_term D δ q (v' ∘ Equiv.swap 0 1) = specific_cross_term D δ q (v ∘ Equiv.swap 0 2) := by
    unfold specific_cross_term
    simp [v', Equiv.swap_apply_def]
  have hg' : weight_function_sum_of_ratios D v' = derivative_ratio_valuation_dichotomy_main D (v 1 / v 2) + derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) := by
    unfold weight_function_sum_of_ratios
    rw [e0, e1, e2, ratio_bilinear_derivation_difference]
  have hg : weight_function_sum_of_ratios D v = derivative_ratio_valuation_dichotomy_main D (v 1 / v 2) + derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) + 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 1) := by
    unfold weight_function_sum_of_ratios
    simp only [log_deriv_quotient_rule_v2 D _ _ (kernel_nonzero_3 _) (kernel_nonzero_3 _)]
    ring
  rw [e0, e1, e2, ratio_bilinear_derivation_difference, hH, hg'] at hk
  obtain ⟨h_valuation_bound_16, valuation_neg_bound⟩ := valuation_bounds_neg D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)) (div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3)) B (hom 2 3) (hom 0 3) hj2
  have height_ge_one : w (specific_cross_term D δ q v') ≤ B ^ 2 := by
    unfold specific_cross_term
    rw [e1, e2, ratio_bilinear_derivation_difference, neg_div, neg_div]
    refine valuation_bound_bilinear_form_valuation_bounds D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)))
      (neg_ne_zero.2 (div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3))) B valuation_neg_bound ?_ ?_
    · rw [log_deriv_neg_bilinear_form_valuation_bounds]; exact hom 2 3
    · rw [log_deriv_neg_bilinear_form_valuation_bounds]; exact hom 0 3
  have tendsto_v : ∀ i, w (v i) ≤ norm_sup w v := fun i => max_valuation_upper_bound w v i
  have h_one_le_sz : size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_valuation_bound_16 (max_le (hom 2 3) (hom 0 3))
  have h_bounded_dependence_3 : size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le h_coe_eq_j (max_le (hom 1 3) (hom 0 3))
  have hM : max (max (w (v 2) * size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1) * size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3))) ≤
      norm_sup w v * B := by
    refine max_le (max_le (mul_le_mul' (tendsto_v 2) h_one_le_sz) (mul_le_mul' (tendsto_v 1) h_bounded_dependence_3)) ?_
    rw [map_mul]
    exact mul_le_mul' (tendsto_v 3) (hom 0 3)
  have hK' : w (v 2 ^ 2 * specific_cross_term D δ q v' + v 1 ^ 2 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) -
      v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2) + derivative_ratio_valuation_dichotomy_main D (v 0 / v 3))) ≤
      w 2 * (norm_sup w v * B) ^ 2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX : w (2 * v 2 ^ 2 * specific_cross_term D δ q v') ≤ w 2 * (norm_sup w v * B) ^ 2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (tendsto_v 2) 2) height_ge_one) _
  have hY : w (2 * v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 2 / v 1)) ≤
      w 2 * (norm_sup w v * B) ^ 2 := by
    have e : 2 * v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 2 / v 1) =
        2 * ((v 1 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) * (v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (tendsto_v 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (tendsto_v 2) (hom 2 1)
  have hT : v 1 ^ 2 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) - v 2 ^ 2 * specific_cross_term D δ q v' -
      v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * weight_function_sum_of_ratios D v =
      (v 2 ^ 2 * specific_cross_term D δ q v' + v 1 ^ 2 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) -
        v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2) + derivative_ratio_valuation_dichotomy_main D (v 0 / v 3))) -
      2 * v 2 ^ 2 * specific_cross_term D δ q v' - 2 * v 1 * v 2 * derivative_ratio_valuation_dichotomy_main D (v 0 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY

theorem antisymmetric_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g k : F) : delta_symbol_half D δ k g = -delta_symbol_half D δ g k := by
  unfold delta_symbol_half symbol
  rw [mul_comm k g]
  ring

theorem self_zero_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  unfold delta_symbol_half symbol
  simp

theorem valuation_symmetric_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g k : F) (B : Γ)
    (h : w (delta_symbol_half D δ g k) ≤ B) : w (delta_symbol_half D δ k g) ≤ B := by
  rw [antisymmetric_bilinear_form_valuation_bounds, Valuation.map_neg]
  exact h

theorem product_valuation_bound_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g g' k : F)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (delta_symbol_half D δ g k) ≤ B)
    (h2 : w (delta_symbol_half D δ g' k) ≤ B) (hk' : w (derivative_ratio_valuation_dichotomy_main D k) ≤ B) : w (delta_symbol_half D δ (g * g') k) ≤ B := by
  have hA := (bilinearity_properties D w δ hap g g' k hg hg' hk).1
  have e : delta_symbol_half D δ (g * g') k =
      (delta_symbol_half D δ (g * g') k - delta_symbol_half D δ g k - delta_symbol_half D δ g' k) + delta_symbol_half D δ g k + delta_symbol_half D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)

theorem inverse_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (delta_symbol_half D δ g k) ≤ B) (hk' : w (derivative_ratio_valuation_dichotomy_main D k) ≤ B) :
    w (delta_symbol_half D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, h_bound_ratio, -⟩ := bilinearity_properties D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e : delta_symbol_half D δ g⁻¹ k =
      delta_symbol_half D δ 1 k - delta_symbol_half D δ g k - (delta_symbol_half D δ 1 k - delta_symbol_half D δ g k - delta_symbol_half D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (h_bound_ratio.trans hk') h1)) (hA.trans hk'))

theorem neg_valuation_bound_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (delta_symbol_half D δ g k) ≤ B) (hk' : w (derivative_ratio_valuation_dichotomy_main D k) ≤ B) :
    w (delta_symbol_half D δ (-g) k) ≤ B := by
  have h := (bilinearity_properties D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact product_valuation_bound_bilinear_form_valuation_bounds D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'

theorem log_deriv_neg_v2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem valuation_quotient_sq_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hq : q_add_mul_structure w δ q) (g : F) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have h0 : w g ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g

theorem commutator_valuation_bound_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : q_add_mul_structure w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (B : Γ) (hj : w (delta_symbol_half D δ g h) ≤ B) (equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ B)
    (h_o_le_h : w (derivative_ratio_valuation_dichotomy_main D h) ≤ B) : w (submodule_x D δ q g h) ≤ B ^ 2 := by
  unfold submodule_x
  have t1 : w (delta_symbol_half D δ g h ^ 2) ≤ B ^ 2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2 : w (q g / g ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (valuation_quotient_sq_le_one w δ q hq g hg) (pow_le_pow_left' h_o_le_h 2)).trans_eq
      (one_mul _)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (q h / h ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (valuation_quotient_sq_le_one w δ q hq h hh) (pow_le_pow_left' equiv_left_ne_zero 2)).trans_eq
      (one_mul _)
  have norm_of_four_lt_t : w (derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h) ≤ B ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' equiv_left_ne_zero h_o_le_h
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) bound_on_bind_one_pow_lie_lattice_entry_bounds)) norm_of_four_lt_t)

theorem four_tuple_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (B : Γ) (hom : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ B) (hj1 : w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2 : w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (h_coe_eq_j : w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c : Fin 4) : w (delta_symbol_half D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q : F → F, q_add_mul_structure w δ q → w (submodule_x D δ q (-u a / u c) (-u b / u c)) ≤ B ^ 2 := by
  have h3 : u 3 ≠ 0 := kernel_nonzero_3 3
  have nonzero_on_ball : ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (kernel_nonzero_3 i) h3
  have hX : ∀ i j, w (delta_symbol_half D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have h_inter_prop : u 3 / u 3 = 1 := div_self h3
    have house_one_le_one_house_function_and_theta_polynomials : ∀ j, w (delta_symbol_half D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((bilinearity_properties D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (nonzero_on_ball j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [self_zero_bilinear_form_valuation_bounds, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact h_coe_eq_j
      | exact valuation_symmetric_bound D w δ _ _ B hj1
      | exact valuation_symmetric_bound D w δ _ _ B hj2
      | exact valuation_symmetric_bound D w δ _ _ B h_coe_eq_j
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [h_inter_prop]; exact house_one_le_one_house_function_and_theta_polynomials _)
         | (rw [h_inter_prop]; exact valuation_symmetric_bound D w δ _ _ B (house_one_le_one_house_function_and_theta_polynomials _)))
  have hr : ∀ a c, u a / u c = u a / u 3 * (u c / u 3)⁻¹ := fun a c => by
    have := kernel_nonzero_3 a; have := kernel_nonzero_3 c; field_simp
  have hL : ∀ k : F, k ≠ 0 → w (derivative_ratio_valuation_dichotomy_main D k) ≤ B → (∀ i, w (delta_symbol_half D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (delta_symbol_half D δ (u a / u c) k) ≤ B := by
    intro k hk h_theta_param hik a c
    rw [hr a c]
    exact product_valuation_bound_bilinear_form_valuation_bounds D w δ hap _ _ k (nonzero_on_ball a) (inv_ne_zero (nonzero_on_ball c)) hk B (hik a)
      (inverse_valuation_bound D w δ hap _ k (nonzero_on_ball c) hk B (hik c) h_theta_param) h_theta_param
  have left_kernel_of_one_minus_eps : ∀ a b c, w (delta_symbol_half D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (kernel_nonzero_3 b) (kernel_nonzero_3 c)) (hom b c) (fun i => ?_) a c
    exact valuation_symmetric_bound D w δ _ _ B
      (hL _ (nonzero_on_ball i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨left_kernel_of_one_minus_eps a b c, fun q hq => ?_⟩
  have hx : u a / u c ≠ 0 := div_ne_zero (kernel_nonzero_3 a) (kernel_nonzero_3 c)
  have hy : u b / u c ≠ 0 := div_ne_zero (kernel_nonzero_3 b) (kernel_nonzero_3 c)
  rw [neg_div, neg_div]
  refine commutator_valuation_bound_bilinear_form_valuation_bounds D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [log_deriv_neg_v2]; exact hom a c) (by rw [log_deriv_neg_v2]; exact hom b c)
  have hxy : w (delta_symbol_half D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    neg_valuation_bound_bilinear_form_valuation_bounds D w δ hap _ _ hx hy B (left_kernel_of_one_minus_eps a b c) (hom b c)
  have hyx : w (delta_symbol_half D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    neg_valuation_bound_bilinear_form_valuation_bounds D w δ hap _ _ hy (neg_ne_zero.2 hx) B (valuation_symmetric_bound D w δ _ _ B hxy)
      (by rw [log_deriv_neg_v2]; exact hom a c)
  exact valuation_symmetric_bound D w δ _ _ B hyx

theorem product_valuation_inequality_bilinear_form_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h2 : w (u 2) = norm_sup w u) (h3 : w (u 3) = norm_sup w u) (i j : Fin 4) (hij : i ≠ j) :
    w (u 0) * w (u 1) ≤ w (u i) * w (u j) := by
  have ha := max_valuation_upper_bound w u 0
  have hb := max_valuation_upper_bound w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)

theorem swap_valuation_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (h2 : w (u 2) = norm_sup w u)
    (h3 : w (u 3) = norm_sup w u) :
    derivation_valuation_supremum D w δ u ^ 7 * (w (u 0) * w (u 1)) ≤
      max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) * norm_sup w u ^ 2 := by
  set M := max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := norm_sup w u with hN
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 2)
  have h_intro_14 : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have H_product_rule : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom : ∀ c : Fin 4 × Fin 4,
      w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have : derivative_ratio_valuation_dichotomy_main D (u i / u i) = 0 := by
        rw [div_self (kernel_nonzero_3 i)]; unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp : pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold bounded_height_framework.valuation_dichotomy_main.pp at hpp
      rw [div_le_iff₀ (pow_pos h_intro_14 2), map_mul, map_mul, map_pow] at hpp
      calc w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 * (w (u 0) * w (u 1))
          ≤ w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 * (w (u i) * w (u j)) :=
            mul_le_mul_right (product_valuation_inequality_bilinear_form_valuation_bounds w u h2 h3 i j hij) _
        _ = w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := mul_comm _ _
        _ ≤ M * N ^ 2 := hpp
  have hjk : ∀ k : Fin 4, w (delta_symbol_half D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro k
    have hj : product_weight D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold bounded_height_framework.valuation_dichotomy_main.product_weight at hj
    have hpc : ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [max_valuation_permutation_invariance, ← hN, hpc, div_le_iff₀ (pow_pos h_intro_14 4), map_mul, map_pow, H_product_rule] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos h_intro_14 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have transition_matrix_existence := hjk 0
  have from_membership := hjk 1
  have transfer_prop_a := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at transition_matrix_existence from_membership transfer_prop_a
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at transition_matrix_existence from_membership transfer_prop_a
  unfold derivation_valuation_supremum
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
  rw [hc]
  have key : ∀ x y : Γ, x ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 →
      y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 → max x y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ transition_matrix_existence (key _ _ from_membership transfer_prop_a))

theorem high_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (h2 : w (u 2) = norm_sup w u)
    (h3 : w (u 3) = norm_sup w u) (X : F)
    (hX : w X ≤ w 2 * (w (u 0) * derivation_valuation_supremum D w δ u ^ 2 / norm_sup w u ^ 2)) :
    valuation_lt_r w u X ≤ w 2 ^ 49 *
      max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  set M := max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := swap_valuation_power_bound D w δ u kernel_nonzero_3 h2 h3
  rw [← hM] at hB
  set N := norm_sup w u with hN
  set is_good_bilinear_set := derivation_valuation_supremum D w δ u with h_special_eigvec
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 2)
  have h_intro_14 : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have hap : 0 < w (u 0) := zero_lt_iff.mpr ha0
  have H_product_rule : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / w (u 0) ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hap, H_product_rule]
    calc (w (u 0) * w (u 1) * N ^ 2) ^ 2 * w X ^ 7
        ≤ (w (u 0) * w (u 1) * N ^ 2) ^ 2 * (w 2 * (w (u 0) * is_good_bilinear_set ^ 2 / N ^ 2)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * w (u 0) * (is_good_bilinear_set ^ 7 * (w (u 0) * w (u 1))) ^ 2 * (w (u 0) ^ 6 / N ^ 10) := by
          field_simp
      _ ≤ w 2 ^ 7 * w (u 0) * (M * N ^ 2) ^ 2 * (w (u 0) ^ 6 / N ^ 10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) * (w (u 0) ^ 6 / N ^ 6) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * w (u 0) * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos h_intro_14 6)).mpr (pow_le_pow_left' (max_valuation_upper_bound w u 0) 6)) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) := mul_one _
  unfold valuation_lt_r
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem ratio_valuation_seventh_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≤
      max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) * norm_sup w u ^ 2 := by
  have hN : 0 < norm_sup w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0))) (max_valuation_upper_bound w u 0)
  have hpp : pp D w u i j ≤
      max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold bounded_height_framework.valuation_dichotomy_main.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp

theorem ratio_bound_bilinear_form_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (h2 : w (u 2) = norm_sup w u)
    (h3 : w (u 3) = norm_sup w u) (a b : Fin 4) (ha : a = 1 ∨ w (u a) = norm_sup w u)
    (hb : w (u b) = norm_sup w u) (X : F)
    (hX : w X ≤ w 2 * (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u a)) * w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) / norm_sup w u)) :
    valuation_lt_r w u X ≤ w 2 ^ 49 *
      max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have y_in_z_set : w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact max_valuation_upper_bound w u 1
  have h1 := ratio_valuation_seventh_power_bound D w δ u kernel_nonzero_3 0 a
  have h2' := ratio_valuation_seventh_power_bound D w δ u kernel_nonzero_3 a b
  rw [hb] at h2'
  set M := max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := norm_sup w u with hN
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 2)
  have h_intro_14 : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have h_z_nonneg : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have h_div_2 : 0 < w (u 0) := zero_lt_iff.mpr h_z_nonneg
  have h_poly_coeff_nonneg : w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 a)
  have lt_max_right : 0 < w (u a) := zero_lt_iff.mpr h_poly_coeff_nonneg
  have H_product_rule : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set ideal_witness_finite_set_property := w (derivative_ratio_valuation_dichotomy_main D (u 0 / u a)) with h_comap_over
  set linear_map_algebraic_identities := w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) with h_extra_hypothesis
  set Z := w (u 0) with morphism_evaluation_at_points
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / Z ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ h_div_2, H_product_rule]
    calc (Z * Y * N ^ 2) ^ 2 * w X ^ 7
        ≤ (Z * Y * N ^ 2) ^ 2 * (w 2 * (ideal_witness_finite_set_property * linear_map_algebraic_identities / N)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * Z * ((Z * A * ideal_witness_finite_set_property ^ 7) * (A * N * linear_map_algebraic_identities ^ 7)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) := by
          field_simp
      _ ≤ w 2 ^ 7 * Z * ((M * N ^ 2) * (M * N ^ 2)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2 ^ 7 * M ^ 2 * Z * (Y ^ 2 / A ^ 2) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * Z * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos lt_max_right 2)).mpr (pow_le_pow_left' y_in_z_set 2)) _
      _ = w 2 ^ 7 * M ^ 2 * Z := mul_one _
  unfold valuation_lt_r
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

end perm_diff_bound_general

theorem monotone_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F)
    (h : w X ≤ w Y) : valuation_lt_r w u X ≤ valuation_lt_r w u Y := by
  unfold valuation_lt_r
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _

theorem sub_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    valuation_lt_r w u (X - Y) ≤ max (valuation_lt_r w u X) (valuation_lt_r w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (monotone_valuation_permutation_bound_derivation w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (monotone_valuation_permutation_bound_derivation w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h

theorem derivation_ratio_valuation_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ derivation_valuation_supremum D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))

theorem perm_swap_23_bound (hA : polynomial_data_structure) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q)
    (hu2 : w (u 2) = norm_sup w u) (hu3 : w (u 3) = norm_sup w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (height_eq_one_when_in_ring : τ 1 = 1 ∨ w (u (τ 1)) = norm_sup w u) (height_of_pair_u_one : w (u (τ 2)) = norm_sup w u)
    (max_coefficient_norm : w (u (τ 3)) = norm_sup w u) :
    valuation_lt_r w u (solution_expression D δ q (u ∘ τ) - solution_expression D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have boolean_component_weight : sub_equiv_inductive D (u ∘ τ) := perm_preserves_eighth_power_condition D u hu τ
  have norm_sq_le_bound : norm_sup w (u ∘ τ) = norm_sup w u := max_valuation_permutation_invariance w u τ
  have hom : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) i / (u ∘ τ) j)) ≤ derivation_valuation_supremum D w δ u :=
    fun i j => derivation_ratio_valuation_le D w δ u (τ i) (τ j)
  have left_kernel_of_one_minus_eps := perm_diff_bound_general.four_tuple_valuation_bounds D w δ hap u hu.ne (derivation_valuation_supremum D w δ u)
    (derivation_ratio_valuation_le D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1 : w (delta_symbol_half D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ derivation_valuation_supremum D w δ u :=
    (left_kernel_of_one_minus_eps (τ 1) (τ 2) (τ 3)).1
  have hj2 : w (delta_symbol_half D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ derivation_valuation_supremum D w δ u :=
    (left_kernel_of_one_minus_eps (τ 0) (τ 2) (τ 3)).1
  have h_coe_eq_j : w (delta_symbol_half D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ derivation_valuation_supremum D w δ u :=
    (left_kernel_of_one_minus_eps (τ 1) (τ 0) (τ 3)).1
  have h_projection : w ((u ∘ τ) 3) = norm_sup w (u ∘ τ) := by rw [norm_sq_le_bound]; exact max_coefficient_norm
  have hC := perm_diff_bound_general.swap_symmetric_bound hA.2.1 K F D (u ∘ τ) boolean_component_weight w δ q h2 hap hfr _ hom hj1 hj2 h_coe_eq_j
  obtain ⟨quad_form_bounds, h_quad_bounds⟩ := perm_diff_bound_general.two_quadratic_form_bounds hA.2.2.1 K F D (u ∘ τ) boolean_component_weight w δ q h2 hap hfr h_projection
    _ hom hj1 hj2 h_coe_eq_j
  have h_coeff_vanishes_4 : w (specific_cross_term D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ derivation_valuation_supremum D w δ u ^ 2 :=
    (left_kernel_of_one_minus_eps (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := perm_diff_bound_general.main_valuation_bound_bilinear_form_valuation_bounds D w (u ∘ τ) _ _ _ _ _ boolean_component_weight.eq boolean_component_weight.ne h_projection hom h_coeff_vanishes_4 hC quad_form_bounds h_quad_bounds
  rw [perm_diff_bound_general.swap_23_identity D δ q (u ∘ τ) boolean_component_weight.eq boolean_component_weight.ne]
  have quadratic_form_real_part_nonnegativity : norm_sup w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (sub_le_max w u _ _).trans (max_le ?_ ?_)
  · apply perm_diff_bound_general.high_power_bound D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2) ^ 2 * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, height_of_pair_u_one]
    calc w (u 0) / norm_sup w u ^ 2 * w _ ≤ w (u 0) / norm_sup w u ^ 2 * (w 2 * derivation_valuation_supremum D w δ u ^ 2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply perm_diff_bound_general.ratio_bound_bilinear_form_valuation_bounds D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) height_eq_one_when_in_ring height_of_pair_u_one
    show w (2 * derivative_ratio_valuation_dichotomy_main D (u (τ 0) / u (τ 1)) * derivative_ratio_valuation_dichotomy_main D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, max_coefficient_norm, mul_assoc, mul_div_assoc]

theorem perm_swap_12_bound (hA : polynomial_data_structure) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q)
    (hu2 : w (u 2) = norm_sup w u) (hu3 : w (u 3) = norm_sup w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (height_eq_one_when_in_ring : w (u (τ 1)) = norm_sup w u) (height_of_pair_u_one : w (u (τ 2)) = norm_sup w u) (max_coefficient_norm : w (u (τ 3)) = norm_sup w u) :
    valuation_lt_r w u (solution_expression D δ q (u ∘ τ) - solution_expression D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have boolean_component_weight : sub_equiv_inductive D (u ∘ τ) := perm_preserves_eighth_power_condition D u hu τ
  have norm_sq_le_bound : norm_sup w (u ∘ τ) = norm_sup w u := max_valuation_permutation_invariance w u τ
  have hom : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D ((u ∘ τ) i / (u ∘ τ) j)) ≤ derivation_valuation_supremum D w δ u :=
    fun i j => derivation_ratio_valuation_le D w δ u (τ i) (τ j)
  have left_kernel_of_one_minus_eps := perm_diff_bound_general.four_tuple_valuation_bounds D w δ hap u hu.ne (derivation_valuation_supremum D w δ u)
    (derivation_ratio_valuation_le D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have h_projection : w ((u ∘ τ) 3) = norm_sup w (u ∘ τ) := by rw [norm_sq_le_bound]; exact max_coefficient_norm
  have hR := perm_diff_bound_general.swap_12_combined_valuation_bound hA.2.2.1 K F D (u ∘ τ) boolean_component_weight w δ q h2 hap hfr h_projection _ hom
    (left_kernel_of_one_minus_eps (τ 1) (τ 2) (τ 3)).1 (left_kernel_of_one_minus_eps (τ 0) (τ 2) (τ 3)).1 (left_kernel_of_one_minus_eps (τ 1) (τ 0) (τ 3)).1
  rw [norm_sq_le_bound] at hR
  rw [perm_diff_bound_general.swap_12_identity D δ q (u ∘ τ) boolean_component_weight.eq boolean_component_weight.ne]
  have quadratic_form_real_part_nonnegativity : norm_sup w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (sub_le_max w u _ _).trans (max_le ?_ ?_)
  · apply perm_diff_bound_general.high_power_bound D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1) ^ 2 * u (τ 2) ^ 2) * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, height_eq_one_when_in_ring, height_of_pair_u_one]
    calc w (u 0) / (norm_sup w u ^ 2 * norm_sup w u ^ 2) * w _ ≤
          w (u 0) / (norm_sup w u ^ 2 * norm_sup w u ^ 2) * (w 2 * (norm_sup w u * derivation_valuation_supremum D w δ u) ^ 2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply perm_diff_bound_general.ratio_bound_bilinear_form_valuation_bounds D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr max_coefficient_norm) height_of_pair_u_one
    show w (2 * derivative_ratio_valuation_dichotomy_main D (u (τ 0) / u (τ 3)) * derivative_ratio_valuation_dichotomy_main D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, height_eq_one_when_in_ring, ← inv_div (u (τ 2)) (u (τ 3)), derivation_inverse_negation_valuation_permutation_bound_derivation_3,
      Valuation.map_neg, mul_assoc, mul_div_assoc]

theorem add_le_max_x {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    valuation_lt_r w u (X + Y) ≤ max (valuation_lt_r w u X) (valuation_lt_r w u Y) := by
  have h := sub_le_max w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (monotone_valuation_permutation_bound_derivation w u _ _ (by rw [Valuation.map_neg])))

theorem perm_fin4_fix_zero_decomposition : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1 * Equiv.swap 2 3 ∨ σ = 1 * Equiv.swap 1 2 ∨
      σ = 1 * Equiv.swap 2 3 * Equiv.swap 1 2 ∨ σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  decide

theorem fin4_nonzero_cases : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

theorem perm_diff_bound (hA : polynomial_data_structure) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q)
    (hu1 : w (u 1) = norm_sup w u) (hu2 : w (u 2) = norm_sup w u) (hu3 : w (u 3) = norm_sup w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    valuation_lt_r w u (solution_expression D δ q u - solution_expression D δ q (u ∘ σ)) ≤ w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have h_det_norm_lower_bound : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i : Fin 4, i ≠ 0 → w (u (τ i)) = norm_sup w u := by
    intro τ hτ i hi
    have h0 : τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases fin4_nonzero_cases _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext : ∀ τ s : Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      valuation_lt_r w u (solution_expression D δ q u - solution_expression D δ q (u ∘ τ)) ≤ w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 →
      valuation_lt_r w u (solution_expression D δ q u - solution_expression D δ q (u ∘ ⇑(τ * s))) ≤ w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    intro τ s hτ hs hP
    have e : solution_expression D δ q u - solution_expression D δ q (u ∘ ⇑(τ * s)) =
        (solution_expression D δ q u - solution_expression D δ q (u ∘ τ)) +
          (solution_expression D δ q (u ∘ τ) - solution_expression D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (add_le_max_x w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact perm_swap_23_bound hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (h_det_norm_lower_bound τ hτ 1 (by decide))) (h_det_norm_lower_bound τ hτ 2 (by decide)) (h_det_norm_lower_bound τ hτ 3 (by decide))
    · exact perm_swap_12_bound hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (h_det_norm_lower_bound τ hτ 1 (by decide)) (h_det_norm_lower_bound τ hτ 2 (by decide)) (h_det_norm_lower_bound τ hτ 3 (by decide))
  have valuation_subring_matrix_transfer : valuation_lt_r w u (solution_expression D δ q u - solution_expression D δ q (u ∘ ⇑(1 : Equiv.Perm (Fin 4)))) ≤
      w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, zero_is_origin]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) valuation_subring_matrix_transfer
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) valuation_subring_matrix_transfer
  have coeff_map_ideal_image := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have homogeneous_ideal_membership := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have etale_subring_valuation := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) homogeneous_ideal_membership
  rcases perm_fin4_fix_zero_decomposition σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact valuation_subring_matrix_transfer
  · exact A1
  · exact A2
  · exact coeff_map_ideal_image
  · exact homogeneous_ideal_membership
  · exact etale_subring_valuation

theorem perm_diff_bound_general : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ¬ exists_small_pair D w u → w (u 0) < norm_sup w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → solution_form D w δ q u E → solution_form D w δ q (u ∘ σ) E' →
      valuation_lt_r w u (E - E') ≤ w 2 ^ 49 * max (pair_sup D w u) (Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  refine difference_bound_from_cases ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u h_cubic_bound_4
    exact perm_swap_23_bound hA D u hu w δ q h2 hap hfr h2u h_cubic_bound_4 1 rfl (Or.inl rfl) h2u h_cubic_bound_4
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h_first_component_6 h2u h_cubic_bound_4 σ hσ
    exact perm_diff_bound hA D u hu w δ q h2 hap hfr h_first_component_6 h2u h_cubic_bound_4 σ hσ

theorem valuation_list_sum_le {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) :
    ∀ (l : List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (valuation_list_sum_le w B l fun z hz => h z (by simp [hz])))

theorem valuation_element_eq_sum_le {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) {x : F}
    (l : List F) (hx : x = l.sum) (h : ∀ y ∈ l, w y ≤ B) : w x ≤ B := by
  rw [hx]
  exact valuation_list_sum_le w B l h

theorem two_ne_zero_in_F_valuation_permutation_bound_derivation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem delta_zero_is_zero_valuation_permutation_bound_derivation_4 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h

theorem delta_one_valuation_bound_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem delta_neg_one_valuation_bound_valuation_permutation_bound_derivation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, delta_zero_is_zero_valuation_permutation_bound_derivation_4 w δ hap] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (delta_one_valuation_bound_valuation_permutation_bound_derivation w δ hap))

theorem mul_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem neg_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem div_antisymmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (b / a) = -derivative_ratio_valuation_dichotomy_main D (a / b) := by
  have h := mul_valuation_permutation_bound_derivation_3 D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a * (a / b) = 1 by field_simp] at h
  have h1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  rw [h1] at h
  linear_combination -h

theorem antisymmetric_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol
  ring

theorem self_zero_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  unfold delta_symbol_half symbol
  ring

theorem product_expansion_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (2 * (g * g')) * derivative_ratio_valuation_dichotomy_main D h := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem product_valuation_bound_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  rw [product_expansion_valuation_permutation_bound_derivation D δ hg hg' height_bound_with_discriminant_height_and_lattice_definitions h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw : w 2 * w (g * g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle : w (δ (g * g') - g * δ g' - g' * δ g) / (w 2 * w (g * g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem special_element_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) {c h : F}
    (hc : w c = 1) (hdc_2 : D c = 0) (hδ : w (δ c) ≤ w 2) :
    w (delta_symbol_half D δ c h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases height_bound_with_discriminant_height_and_lattice_definitions : h = 0
  · subst height_bound_with_discriminant_height_and_lattice_definitions
    simp [delta_symbol_half, symbol]
  have e : delta_symbol_half D δ c h = δ c / (2 * c) * derivative_ratio_valuation_dichotomy_main D h := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [hdc_2, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle : w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem cross_op_symm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x
  rw [antisymmetric_valuation_permutation_bound_derivation_3 D δ g h]
  ring

theorem cross_valuation_bound_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : q_add_mul_structure w δ q) (g h : F) :
    w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq : ∀ x : F, w (q x / x ^ 2) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj : w (delta_symbol_half D δ g h) ≤ size D w δ g h := le_max_left _ _
  have equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have h_o_le_h : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold submodule_x
  refine valuation_element_eq_sum_le w _ [delta_symbol_half D δ g h ^ 2, q g / g ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2,
    q h / h ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2, derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq g) (pow_le_pow_left' h_o_le_h 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq h) (pow_le_pow_left' equiv_left_ne_zero 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' equiv_left_ne_zero h_o_le_h

theorem cross_ratio_diff_bound (hA : polynomial_data_structure) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (submodule_x D δ q (-a / b) (-c / b) - submodule_x D δ q (-a / c) (-b / c)) ≤
      w 2 * size D w δ (-a / c) (-b / c) ^ 2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht : (2 : F) ≠ 0 := two_ne_zero_in_F_valuation_permutation_bound_derivation (K := K)
  set x := -a / c with hxd
  set y := -b / c with h_directed
  set m := -c / b with h_half_dim
  set Z := size D w δ x y with morphism_evaluation_at_points
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have ext_map_ring_hom_commutes : -a / b = x * -m := by rw [hxd, h_half_dim]; field_simp
  have y_mul_m_eq_one : y * m = 1 := by rw [h_directed, h_half_dim]; field_simp
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have product_finite_type_cond : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have neg_val_zero : derivative_ratio_valuation_dichotomy_main D (-1 : F) = 0 := by rw [neg_valuation_permutation_bound_derivation_3, product_finite_type_cond]
  have h_log_growth_neg : derivative_ratio_valuation_dichotomy_main D m = -derivative_ratio_valuation_dichotomy_main D y := by
    have h := mul_valuation_permutation_bound_derivation_3 D hy0 hm0
    rw [y_mul_m_eq_one, product_finite_type_cond] at h
    linear_combination -h
  have hypothesis_2 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have h_y_ge_o : w (derivative_ratio_valuation_dichotomy_main D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom : w (derivative_ratio_valuation_dichotomy_main D m) ≤ Z := by rw [h_log_growth_neg, Valuation.map_neg]; exact h_y_ge_o
  have h_valuation_bound_21 : w (derivative_ratio_valuation_dichotomy_main D (-m)) ≤ Z := by rw [neg_valuation_permutation_bound_derivation_3]; exact hom
  have norm_nonneg_z : w (0 : F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have h_pair_element_bound_2 : w (delta_symbol_half D δ x y) ≤ Z := le_max_left _ _
  have pair_weight_bound : w (delta_symbol_half D δ y x) ≤ Z := by
    rw [antisymmetric_valuation_permutation_bound_derivation_3, Valuation.map_neg]; exact h_pair_element_bound_2
  have moller_column_decomposition : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_padic_norm_den : D (-1 : F) = 0 := by rw [map_neg, moller_column_decomposition, neg_zero]
  have hj1 : ∀ h : F, w (delta_symbol_half D δ 1 h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := fun h =>
    special_element_bound D w δ ht (Valuation.map_one w) moller_column_decomposition (delta_one_valuation_bound_valuation_permutation_bound_derivation w δ hap)
  have h_weight_bound_13 : ∀ h : F, w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := fun h =>
    special_element_bound D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_padic_norm_den
      (delta_neg_one_valuation_bound_valuation_permutation_bound_derivation w δ hap)
  have pair_element_bound_3 : w (delta_symbol_half D δ (-m) m) ≤ Z := by
    have h := product_valuation_bound_valuation_permutation_bound_derivation D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, self_zero_valuation_permutation_bound_derivation, sub_zero] at h
    have e : delta_symbol_half D δ (-m) m = (delta_symbol_half D δ (-m) m - delta_symbol_half D δ (-1) m) + delta_symbol_half D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((h_weight_bound_13 m).trans hom))
  have h_pair_bound_2 : w (delta_symbol_half D δ x m) ≤ Z := by
    have h := product_valuation_bound_valuation_permutation_bound_derivation D w δ hap ht hy0 hm0 hx0
    rw [y_mul_m_eq_one] at h
    rw [antisymmetric_valuation_permutation_bound_derivation_3, Valuation.map_neg]
    have e : delta_symbol_half D δ m x = delta_symbol_half D δ 1 x - delta_symbol_half D δ y x - (delta_symbol_half D δ 1 x - delta_symbol_half D δ y x - delta_symbol_half D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans hypothesis_2) pair_weight_bound)) (h.trans hypothesis_2))
  have hs : ∀ {g h : F}, w (delta_symbol_half D δ g h) ≤ Z → w (derivative_ratio_valuation_dichotomy_main D g) ≤ Z → w (derivative_ratio_valuation_dichotomy_main D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq : ∀ s t : Γ, s ≤ Z → t ≤ Z → w 2 * max s t ^ 2 ≤ w 2 * Z ^ 2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have term_mftdnc : ∀ s : Γ, s ≤ Z → w 2 * s ^ 2 ≤ w 2 * Z ^ 2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have h_size_bound_16 : size D w δ x m ≤ Z := hs h_pair_bound_2 hypothesis_2 hom
  have h_size_bound_4 : size D w δ (-m) m ≤ Z := hs pair_element_bound_3 h_valuation_bound_21 hom
  have h_size_bound_5 : size D w δ (-1) m ≤ Z := hs ((h_weight_bound_13 m).trans hom) (by rw [neg_val_zero]; exact norm_nonneg_z) hom
  have h_size_bound_6 : size D w δ m m ≤ Z := hs (by rw [self_zero_valuation_permutation_bound_derivation]; exact norm_nonneg_z) hom hom
  have size_le_z : size D w δ y x ≤ Z := hs pair_weight_bound h_y_ge_o hypothesis_2
  have h_size_le_z : size D w δ m x ≤ Z := hs (by rw [antisymmetric_valuation_permutation_bound_derivation_3, Valuation.map_neg]; exact h_pair_bound_2)
    hom hypothesis_2
  have size_bound_4 : size D w δ 1 x ≤ Z := hs ((hj1 x).trans hypothesis_2) (by rw [product_finite_type_cond]; exact norm_nonneg_z) hypothesis_2
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have two_pow_le_ack_three := (hL x m x hx0 hm0 hx0).2.1
  have pow_four_le_two_pow := (hL x m x hx0 hm0 hx0).2.2.1
  have hecke_Hv_satisfies_condition := (hL y x m hy0 hx0 hm0).1
  have prime_bound := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [y_mul_m_eq_one] at hecke_Hv_satisfies_condition
  rw [one_mul] at prime_bound
  have hxm := cross_op_symm D δ q x m
  have hyx := cross_op_symm D δ q y x
  have exists_lift_with_decomposition : w (2 : F) ≤ w 2 := le_rfl
  rw [ext_map_ring_hom_commutes]
  refine valuation_element_eq_sum_le w _
    [submodule_x D δ q (x * -m) m - submodule_x D δ q x m - submodule_x D δ q (-m) m,
     submodule_x D δ q (-m) m - submodule_x D δ q (-1) m - submodule_x D δ q m m,
     submodule_x D δ q (-1) m - derivative_ratio_valuation_dichotomy_main D m ^ 2, submodule_x D δ q m m - derivative_ratio_valuation_dichotomy_main D m ^ 2, 2 * derivative_ratio_valuation_dichotomy_main D m ^ 2,
     -(submodule_x D δ q 1 x - submodule_x D δ q y x - submodule_x D δ q m x),
     -(submodule_x D δ q 1 x - submodule_x D δ q 1 x - submodule_x D δ q 1 x), -(2 * submodule_x D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ h_size_bound_16 h_size_bound_4)
  · exact p2.trans (hsq _ _ h_size_bound_5 h_size_bound_6)
  · exact two_pow_le_ack_three.trans (term_mftdnc _ hom)
  · exact pow_four_le_two_pow.trans (term_mftdnc _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact term_mftdnc _ hom
  · rw [Valuation.map_neg]; exact hecke_Hv_satisfies_condition.trans (hsq _ _ size_le_z h_size_le_z)
  · rw [Valuation.map_neg]; exact prime_bound.trans (hsq _ _ size_bound_4 size_bound_4)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (cross_valuation_bound_valuation_permutation_bound_derivation D w δ q hfr x y)

theorem cross_neg_arg_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (ht : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    w (delta_symbol_half D δ ((-1) * g) ((-1) * h)) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) := by
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have aux_result : (-1) * h ≠ 0 := mul_ne_zero hn1 height_bound_with_discriminant_height_and_lattice_definitions
  have moller_column_decomposition : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have h_padic_norm_den : D (-1 : F) = 0 := by rw [map_neg, moller_column_decomposition, neg_zero]
  have h_weight_bound_13 : ∀ k : F, w (delta_symbol_half D δ (-1) k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := fun k =>
    special_element_bound D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) h_padic_norm_den
      (delta_neg_one_valuation_bound_valuation_permutation_bound_derivation w δ hap)
  have h_neg_one_mul_eq : derivative_ratio_valuation_dichotomy_main D ((-1) * h) = derivative_ratio_valuation_dichotomy_main D h := by rw [neg_one_mul, neg_valuation_permutation_bound_derivation_3]
  have e1 := product_valuation_bound_valuation_permutation_bound_derivation D w δ hap ht hn1 hg aux_result
  have e2 := product_valuation_bound_valuation_permutation_bound_derivation D w δ hap ht hn1 height_bound_with_discriminant_height_and_lattice_definitions hg
  rw [h_neg_one_mul_eq] at e1
  set M := max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)))
  have equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_o_le_h : w (derivative_ratio_valuation_dichotomy_main D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj : w (delta_symbol_half D δ g h) ≤ M := le_max_left _ _
  have a1 := antisymmetric_valuation_permutation_bound_derivation_3 D δ g ((-1) * h)
  have a2 := antisymmetric_valuation_permutation_bound_derivation_3 D δ h g
  refine valuation_element_eq_sum_le w M
    [delta_symbol_half D δ ((-1) * g) ((-1) * h) - delta_symbol_half D δ (-1) ((-1) * h) - delta_symbol_half D δ g ((-1) * h),
     delta_symbol_half D δ (-1) ((-1) * h),
     -(delta_symbol_half D δ ((-1) * h) g - delta_symbol_half D δ (-1) g - delta_symbol_half D δ h g), -delta_symbol_half D δ (-1) g, delta_symbol_half D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans h_o_le_h
  · exact (h_weight_bound_13 _).trans (by rw [h_neg_one_mul_eq]; exact h_o_le_h)
  · rw [Valuation.map_neg]; exact e2.trans equiv_left_ne_zero
  · rw [Valuation.map_neg]; exact (h_weight_bound_13 g).trans equiv_left_ne_zero
  · exact hj

theorem cross_inverse_arg_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (ht : (2 : F) ≠ 0) {g h k : F} (hg : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) (hk : k ≠ 0) (hgk : g * k = 1) :
    w (delta_symbol_half D δ g h) ≤ max (w (delta_symbol_half D δ k (h * k))) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) := by
  have moller_column_decomposition : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have product_finite_type_cond : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have coord_proj_neg_2 : derivative_ratio_valuation_dichotomy_main D k = -derivative_ratio_valuation_dichotomy_main D g := by
    have h := mul_valuation_permutation_bound_derivation_3 D hg hk
    rw [hgk, product_finite_type_cond] at h
    linear_combination -h
  have e1 := product_valuation_bound_valuation_permutation_bound_derivation D w δ hap ht height_bound_with_discriminant_height_and_lattice_definitions hk hk
  have e2 := product_valuation_bound_valuation_permutation_bound_derivation D w δ hap ht hg hk height_bound_with_discriminant_height_and_lattice_definitions
  rw [self_zero_valuation_permutation_bound_derivation, sub_zero] at e1
  rw [hgk] at e2
  have hj1 : w (delta_symbol_half D δ 1 h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) :=
    special_element_bound D w δ ht (Valuation.map_one w) moller_column_decomposition (delta_one_valuation_bound_valuation_permutation_bound_derivation w δ hap)
  set M := max (w (delta_symbol_half D δ k (h * k))) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)))
  have equiv_left_ne_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h_o_le_h : w (derivative_ratio_valuation_dichotomy_main D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h_theta_param : w (derivative_ratio_valuation_dichotomy_main D k) ≤ M := by rw [coord_proj_neg_2, Valuation.map_neg]; exact equiv_left_ne_zero
  have a1 := antisymmetric_valuation_permutation_bound_derivation_3 D δ k (h * k)
  have a2 := antisymmetric_valuation_permutation_bound_derivation_3 D δ k h
  refine valuation_element_eq_sum_le w M
    [delta_symbol_half D δ 1 h, -(delta_symbol_half D δ 1 h - delta_symbol_half D δ g h - delta_symbol_half D δ k h),
     -(delta_symbol_half D δ (h * k) k - delta_symbol_half D δ h k), -delta_symbol_half D δ k (h * k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans h_o_le_h
  · rw [Valuation.map_neg]; exact e2.trans h_o_le_h
  · rw [Valuation.map_neg]; exact e1.trans h_theta_param
  · rw [Valuation.map_neg]; exact le_max_left _ _

theorem size_symm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [antisymmetric_valuation_permutation_bound_derivation_3 D δ g h, Valuation.map_neg, max_comm (w (derivative_ratio_valuation_dichotomy_main D g))]

theorem pp_symm_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ k, u k ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [div_antisymmetry D (kernel_nonzero_3 i) (kernel_nonzero_3 j), Odd.neg_pow (by decide : Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem swap_invariance_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (kernel_nonzero_3 : ∀ k, v k ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h : witt_congruence_pair D w (v ∘ Equiv.swap 2 3)) : witt_congruence_pair D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have ratio_bilinear_derivation_difference : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [ratio_bilinear_derivation_difference] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn : cross_pair_norm D w (v ∘ Equiv.swap 2 3) = cross_pair_norm D w v := by
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [pp_permutation_equivariance_valuation_permutation_invariance_3, pp_permutation_equivariance_valuation_permutation_invariance_3]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        pp_symm_valuation_permutation_bound_derivation D w v kernel_nonzero_3 3 2]
    rw [← hn, ← permutation_invariance_repeat D w v (Equiv.swap 2 3)]
    exact h1
  · have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have h_val_distinct : w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w h_val_distinct] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)

theorem max_seventh_power_bound_valuation_permutation_bound_derivation {a b c Z : Γ} (ha : a ^ 7 ≤ Z) (hb : b ^ 7 ≤ Z) (hc : c ^ 7 ≤ Z) :
    max a (max b c) ^ 7 ≤ Z := by
  have hmono : ∀ x y : Γ, x ^ 7 ≤ Z → y ^ 7 ≤ Z → max x y ^ 7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)

theorem tuple_max_bound_conjunction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (kernel_nonzero_3 : ∀ k, v k ≠ 0) (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h0 : w (v 0) = norm_sup w v)
    (hN : ¬ witt_congruence_pair D w v) (hn : cross_pair_norm D w v < pair_sup D w v) :
    max (pair_sup D w v * cross_pair_norm D w v) (max ((min_pair_ratio w v * pair_sup D w v) ^ 2) (product_weight D w δ v ^ 2)) ^ 7 ≤
      key_bound D w δ v ∧ w (v 2) ≤ min_pair_ratio w v * norm_sup w v ∧ w (v 3) ≤ min_pair_ratio w v * norm_sup w v := by
  set N := norm_sup w v with h_det_nonzero
  set M := max (w (v 2)) (w (v 3)) with h_det_eq
  have hw : ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 k)
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← h0]; exact hw 0
  have hM : M ≤ N := max_le (max_valuation_upper_bound w v 2) (max_valuation_upper_bound w v 3)
  have hmax : max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (max_valuation_upper_bound w v 1)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v = M / N := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [hmax, min_eq_right hM]
  have div_pow_coeff_eq_m : min_pair_ratio w v * N = M := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact div_mul_cancel₀ M valuation_bound_submodule_2
  have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
  have det_function_exists : w (v 0 + v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have h_finite_family : w (v 0 + v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1 : w (v 0 + v 1) < w (v 1) := by
      have cons_le_sum_pairs : w (v 0) ≤ max (w (v 0 + v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0 + v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp cons_le_sum_pairs with h | h
      · exact absurd h (not_le.mpr h_finite_family)
      · exact lt_of_lt_of_le h_finite_family h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32 : w (v 3) < w (v 2) := by
      have h_kronecker_eq_4 : w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [h_det_eq, max_eq_right h] at h_kronecker_eq_4; exact absurd h_kronecker_eq_4 (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [h_det_eq, h', max_self] at h_kronecker_eq_4; exact lt_irrefl _ h_kronecker_eq_4)
    have h_w_eq_m : w (v 2 + v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, h_w_eq_m] at hlt
    exact lt_irrefl _ hlt
  have omega1_relation : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have h_sc_ne_zero : min_pair_ratio w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at div_pow_coeff_eq_m
    exact omega1_relation div_pow_coeff_eq_m.symm
  have hjs : case_bound D w δ v = product_weight D w δ v := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_neg hN, if_pos h0]
  refine ⟨max_seventh_power_bound_valuation_permutation_bound_derivation ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have height_eq_one_when_in_ring : ((w (v 0 + v 1) / N) ^ 7 * pair_sup D w v ^ 2 / min_pair_ratio w v ^ 5) ^ 7 =
        ((min_pair_ratio w v * pair_sup D w v) ^ 2) ^ 7 := by
      congr 1
      rw [det_function_exists, ← eval2_homogeneous_scaling_compatible_embedding_lifting, mul_pow, show min_pair_ratio w v ^ 7 = min_pair_ratio w v ^ 5 * min_pair_ratio w v ^ 2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 h_sc_ne_zero)]
    rw [← height_eq_one_when_in_ring]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [div_pow_coeff_eq_m]; exact le_max_left _ _
  · rw [div_pow_coeff_eq_m]; exact le_max_right _ _

theorem power_identity_N_p (N p : Γ) : (N * N) ^ 2 * (p * N ^ 2) ^ 2 = p ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem power_identity_N_s_e (N s e : Γ) :
    (N * (s * N)) ^ 2 * (e * N ^ 2) ^ 2 = (s * e) ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem product_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b c d : Fin 4)
    (hP : ∏ i, v i = v c * v d * (v a * v b)) (valuation_bound_submodule_2 : norm_sup w v ≠ 0) :
    w (∏ i, v i) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v a / v b)) ^ 14 =
      (w (v c) * w (v d)) ^ 2 * (pp D w v a b * norm_sup w v ^ 2) ^ 2 := by
  have hpp : pp D w v a b * norm_sup w v ^ 2 = w (v a * v b * derivative_ratio_valuation_dichotomy_main D (v a / v b) ^ 7) := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)
  have e : (∏ i, v i) ^ 2 * derivative_ratio_valuation_dichotomy_main D (v a / v b) ^ 14 =
      (v c * v d) ^ 2 * (v a * v b * derivative_ratio_valuation_dichotomy_main D (v a / v b) ^ 7) ^ 2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]

theorem product_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (kernel_nonzero_3 : ∀ k, v k ≠ 0) (h2 : w (v 2) ≤ min_pair_ratio w v * norm_sup w v) (h3 : w (v 3) ≤ min_pair_ratio w v * norm_sup w v) :
    w (∏ i, v i) ^ 2 * max (w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3))) (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))))) ^ 14 ≤
      max (pair_sup D w v * cross_pair_norm D w v) (max ((min_pair_ratio w v * pair_sup D w v) ^ 2) (product_weight D w δ v ^ 2)) * norm_sup w v ^ 8 := by
  set N := norm_sup w v with h_det_nonzero
  set T := max (pair_sup D w v * cross_pair_norm D w v) (max ((min_pair_ratio w v * pair_sup D w v) ^ 2) (product_weight D w δ v ^ 2))
  have valuation_bound_submodule_2 : N ≠ 0 := by
    intro h
    have := max_valuation_upper_bound w v 0
    rw [← h_det_nonzero, h, le_zero_iff, Valuation.zero_iff] at this
    exact kernel_nonzero_3 0 this
  have h_weight_cond_3 : ∀ k, w (v k) ≤ N := fun k => max_valuation_upper_bound w v k
  have hep : ∀ a b, pp D w v a b ≤ pair_sup D w v := fun a b => by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have analytic_approx : pair_sup D w v * cross_pair_norm D w v ≤ T := le_max_left _ _
  have iterated_tower_bounds_2 : (min_pair_ratio w v * pair_sup D w v) ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have implies_chain_step : product_weight D w δ v ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have left_kernel_of_one_minus_eps : w (∏ i, v i) ^ 2 * w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    have hjk : product_weight D w δ v * N ^ 4 = w ((∏ i, v i) * delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) ^ 7) := by
      unfold bounded_height_framework.valuation_dichotomy_main.product_weight
      exact div_mul_cancel₀ _ (pow_ne_zero 4 valuation_bound_submodule_2)
    have e : w (∏ i, v i) ^ 2 * w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 =
        product_weight D w δ v ^ 2 * N ^ 8 := by
      rw [show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' implies_chain_step le_rfl
  have h_coord_eq_omega : w (∏ i, v i) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [product_valuation_identity D w v 2 3 0 1 (by rw [hP]; ring) valuation_bound_submodule_2]
    have hnn : pp D w v 2 3 ≤ cross_pair_norm D w v := le_max_right _ _
    calc _ ≤ (N * N) ^ 2 * (pp D w v 2 3 * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_weight_cond_3 0) (h_weight_cond_3 1)) 2) le_rfl
      _ = pp D w v 2 3 ^ 2 * N ^ 8 := power_identity_N_p N _
      _ ≤ T * N ^ 8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans analytic_approx)) le_rfl
  have h_w_bound_13 : w (∏ i, v i) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [product_valuation_identity D w v 1 3 0 2 (by rw [hP]; ring) valuation_bound_submodule_2]
    calc _ ≤ (N * (min_pair_ratio w v * N)) ^ 2 * (pair_sup D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_weight_cond_3 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (min_pair_ratio w v * pair_sup D w v) ^ 2 * N ^ 8 := power_identity_N_s_e N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' iterated_tower_bounds_2 le_rfl
  have h_weight_bound_9 : w (∏ i, v i) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2)) ^ 14 ≤ T * N ^ 8 := by
    rw [product_valuation_identity D w v 1 2 0 3 (by rw [hP]; ring) valuation_bound_submodule_2]
    calc _ ≤ (N * (min_pair_ratio w v * N)) ^ 2 * (pair_sup D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (h_weight_cond_3 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (min_pair_ratio w v * pair_sup D w v) ^ 2 * N ^ 8 := power_identity_N_s_e N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' iterated_tower_bounds_2 le_rfl
  rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) (w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption

theorem ratio_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (d : F)
    {Z combined_structural_conditions_analytic_coordinate_subalgebra T R : Γ} (valuation_bound_submodule_2 : norm_sup w u ≠ 0) (h0 : w (u 0) = norm_sup w u) (hd : w d ≤ w 2 * Z ^ 2)
    (morphism_evaluation_at_points : Z ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (hG : w (∏ i, u i) ^ 2 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 14 ≤ T * norm_sup w u ^ 8) (hT : T ^ 7 ≤ R) :
    valuation_lt_r w u (d / u 0) ≤ w 2 ^ 49 * R := by
  have e : (∏ i, u i) ^ 2 * (d / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * d ^ 7 / u 0 ^ 8 := by ring
  unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX : w (∏ i, u i) ^ 2 * w d ^ 7 / norm_sup w u ^ 8 ≤ w 2 ^ 7 * T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 valuation_bound_submodule_2))]
    calc w (∏ i, u i) ^ 2 * w d ^ 7 ≤ w (∏ i, u i) ^ 2 * (w 2 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 2) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' morphism_evaluation_at_points 2))) 7)
      _ = w 2 ^ 7 * (w (∏ i, u i) ^ 2 * combined_structural_conditions_analytic_coordinate_subalgebra ^ 14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2 ^ 7 * (T * norm_sup w u ^ 8) := mul_le_mul' le_rfl hG
      _ = w 2 ^ 7 * T * norm_sup w u ^ 8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i) ^ 2 * w d ^ 7 / norm_sup w u ^ 8) ^ 7 ≤ (w 2 ^ 7 * T) ^ 7 := pow_le_pow_left' hX 7
    _ = w 2 ^ 49 * T ^ 7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2 ^ 49 * R := mul_le_mul' le_rfl hT

theorem size_neg_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (ht : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (delta_symbol_half D δ (a / c) (b / c))) (max (w (derivative_ratio_valuation_dichotomy_main D (a / c))) (w (derivative_ratio_valuation_dichotomy_main D (b / c)))) := by
  have idempotent_commutes_with_a : -a / c = (-1) * (a / c) := by ring
  have matrix_dim : -b / c = (-1) * (b / c) := by ring
  unfold size
  rw [idempotent_commutes_with_a, matrix_dim, neg_one_mul, neg_one_mul, neg_valuation_permutation_bound_derivation_3, neg_valuation_permutation_bound_derivation_3, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (cross_neg_arg_bound D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))

theorem valuation_bound_under_permutation : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ∀ i, cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u →
    (∀ j, ¬ witt_congruence_pair D w (good_tuple_drop j u)) → w (u 0) = norm_sup w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → solution_form D w δ q u E → solution_form D w δ q (u ∘ σ) E' →
      valuation_lt_r w u (E - E') ≤ w 2 ^ 49 * key_bound D w δ (good_tuple_drop i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE h_k_exists
  have ht : (2 : F) ≠ 0 := two_ne_zero_in_F_valuation_permutation_bound_derivation (K := K)
  have kernel_nonzero_3 : ∀ k, u k ≠ 0 := hu.ne
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have h_e_eq_zero : E = specific_cross_term D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [zero_is_identity_valuation_permutation_bound_derivation]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3 * Equiv.swap 2 3 := by decide
  have h_forall_alg : ∀ τ : Equiv.Perm (Fin 4),
      (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    intro τ
    have := (perm_preserves_eighth_power_condition D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have h_composed_nonzero : ∀ τ : Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => kernel_nonzero_3 (τ k)
  have t1 : good_tuple_drop 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2 : good_tuple_drop 2 u = u ∘ Equiv.swap 1 3 := rfl
  have h_scale_bound : ¬ witt_congruence_pair D w (u ∘ σ) := by
    have theta_series_eq : ∀ τ : Equiv.Perm (Fin 4), ¬ witt_congruence_pair D w (u ∘ τ) →
        ¬ witt_congruence_pair D w (u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e : u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (swap_invariance_valuation_permutation_bound_derivation D w (u ∘ τ) (h_composed_nonzero τ) (h_forall_alg τ) hN)
    have n0 : ¬ witt_congruence_pair D w (u ∘ (1 : Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [zero_is_identity_valuation_permutation_bound_derivation] at this
    have n1 : ¬ witt_congruence_pair D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have norm_of_two_eq_half : ¬ witt_congruence_pair D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := theta_series_eq 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact theta_series_eq _ n1
    · exact norm_of_two_eq_half
    · exact theta_series_eq _ norm_of_two_eq_half
  have comp_sigma_zero : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have e_prime_nonneg : E' = specific_cross_term D δ q (u ∘ σ) / u 0 := by
    rcases h_k_exists with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN h_scale_bound
    · rw [h, comp_sigma_zero]
    · rw [comp_sigma_zero, max_valuation_permutation_invariance] at h
      exact absurd h0 (ne_of_lt h)
  have sl2_triple_module_conversion : w (submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) - submodule_x D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact cross_ratio_diff_bound hA D u hu w δ q h2 hap hfr (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have etale_lifting : w (submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) - submodule_x D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap, cross_op_symm D δ q (-u 1 / u 3),
      size_symm D w δ (-u 1 / u 3)]
    exact cross_ratio_diff_bound hA D u hu w δ q h2 hap hfr (kernel_nonzero_3 2) (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have house_zero_eq_zero_house_function_and_theta_polynomials : w (0 : F) ≤ w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff : w (specific_cross_term D δ q u - specific_cross_term D δ q (u ∘ σ)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    have group_convolution_form : ∀ τ : Equiv.Perm (Fin 4), specific_cross_term D δ q (u ∘ τ) =
        submodule_x D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have log_height_bound_2 : specific_cross_term D δ q u = submodule_x D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [group_convolution_form σ, log_height_bound_2]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact house_zero_eq_zero_house_function_and_theta_polynomials
    · rw [show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact sl2_triple_module_conversion
    · rw [show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
        cross_op_symm D δ q (-u 2 / u 3), sub_self]
      exact house_zero_eq_zero_house_function_and_theta_polynomials
    · rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact etale_lifting
    · rw [show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
        cross_op_symm D δ q (-u 3 / u 1)]
      exact etale_lifting
    · rw [show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
        cross_op_symm D δ q (-u 3 / u 2)]
      exact sl2_triple_module_conversion
  have hd' : E - E' = (specific_cross_term D δ q u - specific_cross_term D δ q (u ∘ σ)) / u 0 := by rw [h_e_eq_zero, e_prime_nonneg, sub_div]
  have cons_le_sum_pairs : (good_tuple_drop i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have h_norm_sup : norm_sup w (good_tuple_drop i u) = norm_sup w u := max_valuation_permutation_invariance w u _
  have poly_range_eq_3 : pair_sup D w (good_tuple_drop i u) = pair_sup D w u := permutation_invariance_repeat D w u _
  have H_product_rule : ∏ k, (good_tuple_drop i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := tuple_max_bound_conjunction D w δ (good_tuple_drop i u) (h_composed_nonzero _) (h_forall_alg _) (by rw [cons_le_sum_pairs, h_norm_sup]; exact h0)
    (hnn i) (by rw [poly_range_eq_3]; exact hi)
  have hG := product_max_bound D w δ (good_tuple_drop i u) (h_composed_nonzero _) hz.2.1 hz.2.2
  rw [H_product_rule, h_norm_sup] at hG
  rw [hd']
  refine ratio_valuation_bound w u _ valuation_bound_submodule_2 h0 hdiff ?_ hG hz.1
  refine (size_neg_ratio_bound D w δ hap ht (kernel_nonzero_3 1) (kernel_nonzero_3 2) (kernel_nonzero_3 3)).trans ?_
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 2)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (delta_symbol_half D δ (u 2 / u 3) (u 1 / u 3))) (max (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))))
    rw [antisymmetric_valuation_permutation_bound_derivation_3 D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (delta_symbol_half D δ (u 3 / u 1) (u 2 / u 1))) (max (w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 2)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)))))
    have hk : u 1 / u 3 * (u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))]
    have hhk : u 2 / u 3 * (u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (kernel_nonzero_3 3)]
    have hj := cross_inverse_arg_bound D w δ hap ht (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
      (div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)) (div_ne_zero (kernel_nonzero_3 3) (kernel_nonzero_3 1)) hk
    rw [hhk] at hj
    have linear_sum_le_q1 : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1)) := by
      rw [div_antisymmetry D (kernel_nonzero_3 1) (kernel_nonzero_3 3), Valuation.map_neg]
    have f_witness : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1))) := by
      have e := mul_valuation_permutation_bound_derivation_3 D (div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 1)) (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
      rw [show u 2 / u 1 * (u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (kernel_nonzero_3 1)]] at e
      rw [e, ← linear_sum_le_q1]
      exact Valuation.map_add w _ _
    set combined_structural_conditions_analytic_coordinate_subalgebra := max (w (delta_symbol_half D δ (u 3 / u 1) (u 2 / u 1))) (max (w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 2)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)))))
    have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ (u 3 / u 1) (u 2 / u 1)) ≤ combined_structural_conditions_analytic_coordinate_subalgebra := le_max_left _ _
    have h31 : w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 1)) ≤ combined_structural_conditions_analytic_coordinate_subalgebra :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21 : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) ≤ combined_structural_conditions_analytic_coordinate_subalgebra :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13 : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≤ combined_structural_conditions_analytic_coordinate_subalgebra := linear_sum_le_q1 ▸ h31
    have h23 : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ combined_structural_conditions_analytic_coordinate_subalgebra := f_witness.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le left_kernel_of_one_minus_eps (max_le h13 h23))) (max_le h13 h23)


theorem log_deriv_quotient_rule_valuation_permutation_bound_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / c) = D a / a - D c / c := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_four_term_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hD : D a + D b + D c + D d = 0) :
    (a + b) * derivative_ratio_valuation_dichotomy_main D (a / c) = b * derivative_ratio_valuation_dichotomy_main D (a / b) - d * derivative_ratio_valuation_dichotomy_main D (d / c) := by
  rw [log_deriv_quotient_rule_valuation_permutation_bound_derivation D ha hc, log_deriv_quotient_rule_valuation_permutation_bound_derivation D ha hb, log_deriv_quotient_rule_valuation_permutation_bound_derivation D hd hc]
  field_simp
  linear_combination (a * c) * hD - (a * D c) * hs

theorem log_deriv_valuation_max_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : a + b + c + d = 0) (hab : a + b ≠ 0) (M : Γ)
    (hM : w (a + b) = M) (haM : w a ≤ M) (bm_def : w b ≤ M) (hcM : w c ≤ M) (level_dvd_m : w d ≤ M) :
    w (a * c * derivative_ratio_valuation_dichotomy_main D (a / c) ^ 7) ≤
      max (w (a * b * derivative_ratio_valuation_dichotomy_main D (a / b) ^ 7)) (w (c * d * derivative_ratio_valuation_dichotomy_main D (c / d) ^ 7)) := by
  have hD : D a + D b + D c + D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have fiber_product_construction := congrArg w (log_deriv_four_term_identity D ha hb hc hd hs hD)
  have omega1_relation : 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key : M * w (derivative_ratio_valuation_dichotomy_main D (a / c)) ≤ max (w b * w (derivative_ratio_valuation_dichotomy_main D (a / b))) (w d * w (derivative_ratio_valuation_dichotomy_main D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, fiber_product_construction, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have morphism_evaluation_at_points : w (derivative_ratio_valuation_dichotomy_main D (c / d)) = w (derivative_ratio_valuation_dichotomy_main D (d / c)) := by
    rw [log_deriv_quotient_rule_valuation_permutation_bound_derivation D hc hd, log_deriv_quotient_rule_valuation_permutation_bound_derivation D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e : ∀ x y z : F, w (x * y * z ^ 7) = w x * w y * w z ^ 7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, morphism_evaluation_at_points]
  refine le_of_mul_le_mul_right (a := M ^ 7) ?_ (pow_pos omega1_relation 7)
  rcases le_max_iff.1 key with h | h
  · calc w a * w c * w (derivative_ratio_valuation_dichotomy_main D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (derivative_ratio_valuation_dichotomy_main D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w b * w (derivative_ratio_valuation_dichotomy_main D (a / b))) ^ 7 := by gcongr
      _ = w a * w b * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7 * (w c * w b ^ 6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w b * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7) (w c * w d * w (derivative_ratio_valuation_dichotomy_main D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a * w c * w (derivative_ratio_valuation_dichotomy_main D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (derivative_ratio_valuation_dichotomy_main D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w d * w (derivative_ratio_valuation_dichotomy_main D (d / c))) ^ 7 := by gcongr
      _ = w c * w d * w (derivative_ratio_valuation_dichotomy_main D (d / c)) ^ 7 * (w a * w d ^ 6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c * w d * w (derivative_ratio_valuation_dichotomy_main D (d / c)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7) (w c * w d * w (derivative_ratio_valuation_dichotomy_main D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _

theorem log_deriv_valuation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (b * a * derivative_ratio_valuation_dichotomy_main D (b / a) ^ 7) = w (a * b * derivative_ratio_valuation_dichotomy_main D (a / b) ^ 7) := by
  have h : b * a * derivative_ratio_valuation_dichotomy_main D (b / a) ^ 7 = -(a * b * derivative_ratio_valuation_dichotomy_main D (a / b) ^ 7) := by
    rw [log_deriv_quotient_rule_valuation_permutation_bound_derivation D hb ha, log_deriv_quotient_rule_valuation_permutation_bound_derivation D ha hb]
    ring
  rw [h, Valuation.map_neg]

theorem pp_symmetry_valuation_permutation_bound_derivation_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (i j : Fin 4) : pp D w v j i = pp D w v i j := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [log_deriv_valuation_symmetry D w (boolean_component_weight i) (boolean_component_weight j)]

theorem pp_diagonal_zero_valuation_permutation_bound_derivation_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (i : Fin 4) : pp D w v i i = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp derivative_ratio_valuation_dichotomy_main
  simp [div_self (boolean_component_weight i)]

theorem f_le_o_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (boolean_component_weight : sub_equiv_inductive D v)
    (hM : w (v 0 + v 1) = norm_sup w v) : pair_sup D w v ≤ cross_pair_norm D w v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← boolean_component_weight.eq, Fin.sum_univ_four]
  have hM' : w (v 2 + v 3) = norm_sup w v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := max_valuation_upper_bound w v
  have kernel_nonzero_3 := boolean_component_weight.ne
  have cr : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → v a + v b ≠ 0 →
      w (v a + v b) = norm_sup w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab h_congruence_mm
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    have := log_deriv_valuation_max_bound D w (kernel_nonzero_3 a) (kernel_nonzero_3 b) (kernel_nonzero_3 c) (kernel_nonzero_3 d) hs' hab _ h_congruence_mm
      (hle a) (hle b) (hle c) (hle d)
    have monomial_weight : ∀ x y n : Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (monomial_weight _ _ _ h)
    · exact le_max_of_le_right (monomial_weight _ _ _ h)
  have p_inverse_properties : pp D w v 0 1 ≤ cross_pair_norm D w v := le_max_left _ _
  have h_pp_eq_e2 : pp D w v 2 3 ≤ cross_pair_norm D w v := le_max_right _ _
  have h_w_pos_2 : pp D w v 1 0 ≤ cross_pair_norm D w v := (pp_symmetry_valuation_permutation_bound_derivation_4 D w v kernel_nonzero_3 0 1).le.trans p_inverse_properties
  have h_sq_le_cube : pp D w v 3 2 ≤ cross_pair_norm D w v := (pp_symmetry_valuation_permutation_bound_derivation_4 D w v kernel_nonzero_3 2 3).le.trans h_pp_eq_e2
  have w_coord_val : v 0 + v 1 ≠ 0 := boolean_component_weight.off 0 1 (by decide)
  have gamma1_le_two_pow_I1 : v 1 + v 0 ≠ 0 := boolean_component_weight.off 1 0 (by decide)
  have f_witness : v 2 + v 3 ≠ 0 := boolean_component_weight.off 2 3 (by decide)
  have witt_ratio_eq_one : v 3 + v 2 ≠ 0 := boolean_component_weight.off 3 2 (by decide)
  have analytic_range_cont : w (v 1 + v 0) = norm_sup w v := by rw [add_comm]; exact hM
  have h_bound_46 : w (v 3 + v 2) = norm_sup w v := by rw [add_comm]; exact hM'
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (pp_diagonal_zero_valuation_permutation_bound_derivation_3 D w v kernel_nonzero_3 _)).trans zero_le
    | exact p_inverse_properties | exact h_w_pos_2 | exact h_pp_eq_e2 | exact h_sq_le_cube
    | exact (cr 0 1 2 3 (by linear_combination hs) w_coord_val hM).trans (max_le p_inverse_properties h_pp_eq_e2)
    | exact (cr 0 1 3 2 (by linear_combination hs) w_coord_val hM).trans (max_le p_inverse_properties h_sq_le_cube)
    | exact (cr 1 0 2 3 (by linear_combination hs) gamma1_le_two_pow_I1 analytic_range_cont).trans (max_le h_w_pos_2 h_pp_eq_e2)
    | exact (cr 1 0 3 2 (by linear_combination hs) gamma1_le_two_pow_I1 analytic_range_cont).trans (max_le h_w_pos_2 h_sq_le_cube)
    | exact (cr 2 3 0 1 (by linear_combination hs) f_witness hM').trans (max_le h_pp_eq_e2 p_inverse_properties)
    | exact (cr 2 3 1 0 (by linear_combination hs) f_witness hM').trans (max_le h_pp_eq_e2 h_w_pos_2)
    | exact (cr 3 2 0 1 (by linear_combination hs) witt_ratio_eq_one h_bound_46).trans (max_le h_sq_le_cube p_inverse_properties)
    | exact (cr 3 2 1 0 (by linear_combination hs) witt_ratio_eq_one h_bound_46).trans (max_le h_sq_le_cube h_w_pos_2)

theorem perm_fin4_fixing_zero_classification : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide

namespace bracket_valuation_normalized_bounds

theorem valuation_mul_cancel_bracket_valuation_normalized_bounds {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem bracket_antisymmetry_and_valuation_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, delta_symbol_half D δ h g = -delta_symbol_half D δ g h) ∧ (∀ g, delta_symbol_half D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ h, h ≠ 0 → w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * delta_symbol_half D δ (1 + g) h - g * delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at bound_add_diophantine_approximation_bounds_7 hmul
  have h0 : δ 0 = 0 := by
    have := bound_add_diophantine_approximation_bounds_7 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (bound_add_diophantine_approximation_bounds_7 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
    intro h hh
    refine valuation_mul_cancel_bracket_valuation_normalized_bounds w _ _ 2 h2 ?_
    have e : delta_symbol_half D δ (-1) h * 2 = -δ (-1) * derivative_ratio_valuation_dichotomy_main D h := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (derivative_ratio_valuation_dichotomy_main D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [delta_symbol_half, symbol]
    ring
  · simp [delta_symbol_half, symbol]
  · refine valuation_mul_cancel_bracket_valuation_normalized_bounds w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) * (2 * (g * g')) =
        derivative_ratio_valuation_dichotomy_main D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine valuation_mul_cancel_bracket_valuation_normalized_bounds w _ _ 2 h2 ?_
      have e : ((1 + g) * delta_symbol_half D δ (1 + g) h - g * delta_symbol_half D δ g h) * 2 =
          (δ (1 + g) - δ g) * derivative_ratio_valuation_dichotomy_main D h := by
        simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (derivative_ratio_valuation_dichotomy_main D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (bound_add_diophantine_approximation_bounds_7 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem bracket_additivity_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (g h k : F)
    (hh : h ≠ 0) (hk : k ≠ 0) (hhk : h + k ≠ 0) :
    w ((h + k) * delta_symbol_half D δ (h + k) g - h * delta_symbol_half D δ h g - k * delta_symbol_half D δ k g) ≤
      max (w h) (w k) * w (derivative_ratio_valuation_dichotomy_main D g) := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at bound_add_diophantine_approximation_bounds_7
  by_cases hg : g = 0
  · subst hg
    simp [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main]
  have e : ((h + k) * delta_symbol_half D δ (h + k) g - h * delta_symbol_half D δ h g - k * delta_symbol_half D δ k g) * 2 =
      (δ (h + k) - δ h - δ k) * derivative_ratio_valuation_dichotomy_main D g := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h + k) - δ h - δ k) * w (derivative_ratio_valuation_dichotomy_main D g) ≤ w 2 * max (w h) (w k) * w (derivative_ratio_valuation_dichotomy_main D g) :=
        mul_le_mul' (bound_add_diophantine_approximation_bounds_7 h k) le_rfl
    _ = max (w h) (w k) * w (derivative_ratio_valuation_dichotomy_main D g) * w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]

theorem bracket_inverse_and_reciprocal_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ h, h ≠ 0 → w (delta_symbol_half D δ 1 h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (delta_symbol_half D δ g⁻¹ h + delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (delta_symbol_half D δ x y - delta_symbol_half D δ (1 / y) (x / y)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) := by
  obtain ⟨hanti, homogeneous_component_id, hmul, -, -⟩ := bracket_antisymmetry_and_valuation_properties D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1 : ∀ h, h ≠ 0 → w (delta_symbol_half D δ 1 h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
    intro h hh
    refine valuation_mul_cancel_bracket_valuation_normalized_bounds w _ _ 2 h2 ?_
    have e : delta_symbol_half D δ 1 h * 2 = δ 1 * derivative_ratio_valuation_dichotomy_main D h := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (derivative_ratio_valuation_dichotomy_main D h))]
    exact mul_le_mul' h1 le_rfl
  have c2 : ∀ g h, g ≠ 0 → h ≠ 0 → w (delta_symbol_half D δ g⁻¹ h + delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e : delta_symbol_half D δ g⁻¹ h + delta_symbol_half D δ g h =
        delta_symbol_half D δ 1 h - (delta_symbol_half D δ 1 h - delta_symbol_half D δ g h - delta_symbol_half D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have h_neg_log_growth : ∀ y, y ≠ 0 → w (derivative_ratio_valuation_dichotomy_main D y⁻¹) = w (derivative_ratio_valuation_dichotomy_main D y) := by
    intro y hy
    have e := log_deriv_quotient_rule_valuation_permutation_bound_derivation D (one_ne_zero : (1 : F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [h_neg_log_growth y hy] at hA
  have hB := c2 y x hy hx
  have e : delta_symbol_half D δ x y - delta_symbol_half D δ (1 / y) (x / y) =
      (delta_symbol_half D δ (x * y⁻¹) y⁻¹ - delta_symbol_half D δ x y⁻¹ - delta_symbol_half D δ y⁻¹ y⁻¹) - (delta_symbol_half D δ y⁻¹ x + delta_symbol_half D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1 : F) * hanti (x * y⁻¹) y⁻¹ + hanti y⁻¹ x + hanti x y + homogeneous_component_id y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))

theorem bracket_antisymmetry_bracket_valuation_normalized_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ h g = -delta_symbol_half D δ g h := by
  simp only [delta_symbol_half, symbol]
  rw [mul_comm h g]
  ring

theorem log_deriv_inverse_negation_bracket_valuation_normalized_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  simp only [derivative_ratio_valuation_dichotomy_main]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem char_zero_implies_two_ne_zero_bracket_valuation_normalized_bounds (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem valuation_quotient_g_squared_bound {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hfr : q_add_mul_structure w δ q) (g x : F) (hg : g ≠ 0) : w (q g / g ^ 2 * x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos : (0 : Γ) < w g ^ 2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1 : w (q g) / w g ^ 2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g ^ 2 * w x ≤ 1 * w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _

theorem q_function_basic_properties : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h : F, submodule_x D δ q g h = submodule_x D δ q h g) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2) ∧
    (∀ h : F, h ≠ 0 → w (submodule_x D δ q 1 h) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (submodule_x D δ q g⁻¹ h + submodule_x D δ q g h) ≤ w 2 * size D w δ g h ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q exists_lift_with_decomposition hap hfr
  have h2 : (2 : F) ≠ 0 := char_zero_implies_two_ne_zero_bracket_valuation_normalized_bounds K F
  obtain ⟨hA1, hA2, -⟩ := bracket_inverse_and_reciprocal_bounds D w δ hap h2
  have analyticity_hyp := hL K F D u hu w δ q exists_lift_with_decomposition hap hfr
  have hom1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have hsq : ∀ a b : Γ, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have house_one_le_one_house_function_and_theta_polynomials : ∀ h : F, h ≠ 0 → w (submodule_x D δ q 1 h) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 := by
    intro h hh
    have hs : size D w δ 1 h ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := analyticity_hyp 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e : submodule_x D δ q 1 h - submodule_x D δ q 1 h - submodule_x D δ q 1 h = -submodule_x D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, house_one_le_one_house_function_and_theta_polynomials, ?_⟩
  · intro g h
    simp only [submodule_x]
    rw [bracket_antisymmetry_bracket_valuation_normalized_bounds D δ g h]
    ring
  · intro g h hg hh
    have hj : w (delta_symbol_half D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (derivative_ratio_valuation_dichotomy_main D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold submodule_x
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (valuation_quotient_g_squared_bound w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (valuation_quotient_g_squared_bound w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have log_height_upper_bound_height_bounds_and_monotonicity : size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e : delta_symbol_half D δ g⁻¹ h = (delta_symbol_half D δ g⁻¹ h + delta_symbol_half D δ g h) - delta_symbol_half D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [log_deriv_inverse_negation_bracket_valuation_normalized_bounds D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := analyticity_hyp g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left log_height_upper_bound_height_bounds_and_monotonicity] at hl
    have e : submodule_x D δ q g⁻¹ h + submodule_x D δ q g h =
        submodule_x D δ q 1 h - (submodule_x D δ q 1 h - submodule_x D δ q g h - submodule_x D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((house_one_le_one_house_function_and_theta_polynomials h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl

theorem derivation_valuation_sum_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : w x < 1) (hy1 : w y < 1)
    (hb : w (x + y) = max (w x) (w y)) :
    x + y ≠ 0 ∧ 1 + (x + y) ≠ 0 ∧ w (1 + (x + y)) = 1 ∧
    w (derivative_ratio_valuation_dichotomy_main D (x + y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ∧
    w (derivative_ratio_valuation_dichotomy_main D (1 + (x + y))) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ∧
    w (delta_symbol_half D δ x (x + y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ∧
    w (delta_symbol_half D δ y (x + y)) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ∧
    w (delta_symbol_half D δ x (1 + (x + y))) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ∧
    w (delta_symbol_half D δ y (1 + (x + y))) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) := by
  obtain ⟨implies_hecke_eigenvec_and_sl2_triple_3, homogeneous_component_id, -, -, hshift⟩ := bracket_antisymmetry_and_valuation_properties D w δ hap h2
  have h_j_invariant : w (delta_symbol_half D δ x y) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) :=
    le_max_left _ _
  have h_extra_25 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have is_step_fn : w (derivative_ratio_valuation_dichotomy_main D y) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) = M at h_j_invariant h_extra_25 is_step_fn ⊢
  have hxpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have h_exponent_pos : 0 < w (x + y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have corollary_Q : x + y ≠ 0 := (Valuation.ne_zero_iff w).1 h_exponent_pos.ne'
  have hb1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb : w x ≤ w (x + y) := by rw [hb]; exact le_max_left _ _
  have hyb : w y ≤ w (x + y) := by rw [hb]; exact le_max_right _ _
  have hP : w (1 + (x + y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0 : 1 + (x + y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel : ∀ t : Γ, w (x + y) * t ≤ w (x + y) * M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left h_exponent_pos).1 h
  have h_approximation_4 : w (derivative_ratio_valuation_dichotomy_main D (x + y)) ≤ M := by
    have e1 : (x + y) * derivative_ratio_valuation_dichotomy_main D (x + y) = x * derivative_ratio_valuation_dichotomy_main D x + y * derivative_ratio_valuation_dichotomy_main D y := by
      simp only [derivative_ratio_valuation_dichotomy_main]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_extra_25
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb is_step_fn
  have h_w_le_m_2 : w (derivative_ratio_valuation_dichotomy_main D (1 + (x + y))) ≤ M := by
    have e2 : (1 + (x + y)) * derivative_ratio_valuation_dichotomy_main D (1 + (x + y)) = (x + y) * derivative_ratio_valuation_dichotomy_main D (x + y) := by
      simp only [derivative_ratio_valuation_dichotomy_main]
      rw [map_add D 1 (x + y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x + y) * w (derivative_ratio_valuation_dichotomy_main D (x + y)) ≤ 1 * M := mul_le_mul' hb1.le h_approximation_4
      _ = M := one_mul M
  have h_j_eq_comp : ∀ g, g ≠ 0 → w (derivative_ratio_valuation_dichotomy_main D g) ≤ M → w (x * delta_symbol_half D δ x g) ≤ w (x + y) * M →
      w (y * delta_symbol_half D δ y g) ≤ w (x + y) * M → w (delta_symbol_half D δ (x + y) g) ≤ M := by
    intro g hg h_vec_mul_zero h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := bracket_additivity_bound D w δ hap h2 g x y hx hy corollary_Q
    rw [← hb] at s
    have e : (x + y) * delta_symbol_half D δ (x + y) g = ((x + y) * delta_symbol_half D δ (x + y) g - x * delta_symbol_half D δ x g -
        y * delta_symbol_half D δ y g) + x * delta_symbol_half D δ x g + y * delta_symbol_half D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl h_vec_mul_zero
  have h_weight_bound_11 : w (delta_symbol_half D δ (x + y) x) ≤ M := by
    refine h_j_eq_comp x hx h_extra_25 ?_ ?_
    · rw [homogeneous_component_id x, mul_zero, map_zero]; exact zero_le
    · rw [implies_hecke_eigenvec_and_sl2_triple_3 x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb h_j_invariant
  have w_pair_bound : w (delta_symbol_half D δ (x + y) y) ≤ M := by
    refine h_j_eq_comp y hy is_step_fn ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb h_j_invariant
    · rw [homogeneous_component_id y, mul_zero, map_zero]; exact zero_le
  have h_mem_p : ∀ g, g ≠ 0 → w (derivative_ratio_valuation_dichotomy_main D g) ≤ M → w (delta_symbol_half D δ (x + y) g) ≤ M →
      w (delta_symbol_half D δ (1 + (x + y)) g) ≤ M := by
    intro g hg h_vec_mul_zero hbg
    have s := hshift (x + y) g corollary_Q hg hb1.le
    have e : (1 + (x + y)) * delta_symbol_half D δ (1 + (x + y)) g = ((1 + (x + y)) * delta_symbol_half D δ (1 + (x + y)) g -
        (x + y) * delta_symbol_half D δ (x + y) g) + (x + y) * delta_symbol_half D δ (x + y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans h_vec_mul_zero) ?_
    rw [Valuation.map_mul]
    calc w (x + y) * w (delta_symbol_half D δ (x + y) g) ≤ 1 * M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨corollary_Q, hP0, hP, h_approximation_4, h_w_le_m_2, ?_, ?_, ?_, ?_⟩
  · rw [implies_hecke_eigenvec_and_sl2_triple_3 (x + y) x, Valuation.map_neg]; exact h_weight_bound_11
  · rw [implies_hecke_eigenvec_and_sl2_triple_3 (x + y) y, Valuation.map_neg]; exact w_pair_bound
  · rw [implies_hecke_eigenvec_and_sl2_triple_3 (1 + (x + y)) x, Valuation.map_neg]; exact h_mem_p x hx h_extra_25 h_weight_bound_11
  · rw [implies_hecke_eigenvec_and_sl2_triple_3 (1 + (x + y)) y, Valuation.map_neg]; exact h_mem_p y hy is_step_fn w_pair_bound

theorem q_function_negation_identity_bound : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w (submodule_x D δ q (-y) (-x) - (submodule_x D δ q x y + derivative_ratio_valuation_dichotomy_main D x ^ 2 + derivative_ratio_valuation_dichotomy_main D y ^ 2)) ≤
      w 2 * max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q exists_lift_with_decomposition hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q exists_lift_with_decomposition hap hfr
  have h2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := bracket_antisymmetry_and_valuation_properties D w δ hap h2
  set M := max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) with hM
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]
  have hom1 : derivative_ratio_valuation_dichotomy_main D (-1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have h_j_invariant : w (delta_symbol_half D δ x y) ≤ M := le_max_left _ _
  have h_extra_25 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have is_step_fn : w (derivative_ratio_valuation_dichotomy_main D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym : ∀ g h : F, submodule_x D δ q g h = submodule_x D δ q h g := by
    intro g h
    simp only [submodule_x]
    rw [halt g h]
    ring
  have j_eq_x : w (delta_symbol_half D δ (-x) y) ≤ M := by
    have e : delta_symbol_half D δ (-x) y = (delta_symbol_half D δ ((-1) * x) y - delta_symbol_half D δ (-1) y - delta_symbol_half D δ x y) +
        delta_symbol_half D δ (-1) y + delta_symbol_half D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_j_invariant)
    · exact (hmul (-1) x y hm1 hx hy).trans is_step_fn
    · exact (hneg y hy).trans is_step_fn
  have s1 : size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact h_extra_25
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact h_extra_25
  have s2 : size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le is_step_fn ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact j_eq_x
    · rw [hom]; exact h_extra_25
  have main_theorem_chain_2_main_implication_chains : size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans is_step_fn) (max_le ?_ is_step_fn)
    rw [hom1, map_zero]; exact zero_le
  have main_theorem_chain_3_main_implication_chains : size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have ratio_bilinear_derivation_difference := (hL' (-1) y x hm1 hy hx).1
  have bounded_rational_projection_from_linear_map := (hL' (-1) y x hm1 hy hx).2.1
  have g23_has_valuation_one : w (submodule_x D δ q ((-1) * y) (-x) - submodule_x D δ q (-1) (-x) - submodule_x D δ q y (-x)) ≤
      w 2 * M ^ 2 := e1.trans (by gcongr; exact max_le s1 s2)
  have product_le_exponential : w (submodule_x D δ q (-1) (-x) - derivative_ratio_valuation_dichotomy_main D (-x) ^ 2) ≤ w 2 * M ^ 2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have card_le_two_pow_threshold : w (submodule_x D δ q ((-1) * x) y - submodule_x D δ q (-1) y - submodule_x D δ q x y) ≤ w 2 * M ^ 2 :=
    ratio_bilinear_derivation_difference.trans (by gcongr; exact max_le main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains)
  have complex_expression_le_bound : w (submodule_x D δ q (-1) y - derivative_ratio_valuation_dichotomy_main D y ^ 2) ≤ w 2 * M ^ 2 := bounded_rational_projection_from_linear_map.trans (by gcongr)
  have key : submodule_x D δ q (-y) (-x) - (submodule_x D δ q x y + derivative_ratio_valuation_dichotomy_main D x ^ 2 + derivative_ratio_valuation_dichotomy_main D y ^ 2) =
      ((submodule_x D δ q ((-1) * y) (-x) - submodule_x D δ q (-1) (-x) - submodule_x D δ q y (-x)) +
        (submodule_x D δ q (-1) (-x) - derivative_ratio_valuation_dichotomy_main D (-x) ^ 2)) +
      ((submodule_x D δ q ((-1) * x) y - submodule_x D δ q (-1) y - submodule_x D δ q x y) +
        (submodule_x D δ q (-1) y - derivative_ratio_valuation_dichotomy_main D y ^ 2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ g23_has_valuation_one product_le_exponential) (Valuation.map_add_le _ card_le_two_pow_threshold complex_expression_le_bound)

theorem derivation_inverse_negation_bracket_valuation_normalized_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem derivation_product_additive {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem q_function_fraction_identity_bound : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) →
    w (submodule_x D δ q (y / (1 + (x + y))) (x / (1 + (x + y))) - (submodule_x D δ q x y -
      submodule_x D δ q x (1 + (x + y)) - submodule_x D δ q y (1 + (x + y)) + derivative_ratio_valuation_dichotomy_main D (1 + (x + y)) ^ 2)) ≤
      w 2 * max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have h_9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, h_w_le_m_2, -, -, h_last_cond_2, h_final_cond⟩ :=
    derivation_valuation_sum_bounds D w δ hap h_9 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, homogeneous_component_id, bound_add_diophantine_approximation_bounds_7, -, -⟩ := bracket_antisymmetry_and_valuation_properties D w δ hap h_9
  obtain ⟨-, hinv, -⟩ := bracket_inverse_and_reciprocal_bounds D w δ hap h_9
  obtain ⟨hsym, -, -, valuation_subring_cond⟩ := q_function_basic_properties hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1 + (x + y) with h_p_def
  set M := max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) with hM
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  have h_x_inv_ne_zero : x * P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have hypothesis_2 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have h_y_ge_o : w (derivative_ratio_valuation_dichotomy_main D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_pair_element_bound_2 : w (delta_symbol_half D δ x y) ≤ M := le_max_left _ _
  have h_coord_log_bound : w (derivative_ratio_valuation_dichotomy_main D P⁻¹) ≤ M := by
    rw [derivation_inverse_negation_bracket_valuation_normalized_bounds D P hP0, Valuation.map_neg]
    exact h_w_le_m_2
  have h_w_le_m_3 : w (derivative_ratio_valuation_dichotomy_main D (x * P⁻¹)) ≤ M := by
    rw [derivation_product_additive D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ hypothesis_2 h_coord_log_bound
  have h_w_le_m : w (delta_symbol_half D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_final_cond
  have h_pair_element_bound : w (delta_symbol_half D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_last_cond_2
  have h_weight_bound_2 : w (delta_symbol_half D δ P⁻¹ y) ≤ M := by
    have e : delta_symbol_half D δ P⁻¹ y = (delta_symbol_half D δ P⁻¹ y + delta_symbol_half D δ P y) - delta_symbol_half D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans h_y_ge_o) h_w_le_m
  have h_weight_bound_24 : w (delta_symbol_half D δ P⁻¹ x) ≤ M := by
    have e : delta_symbol_half D δ P⁻¹ x = (delta_symbol_half D δ P⁻¹ x + delta_symbol_half D δ P x) - delta_symbol_half D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans hypothesis_2) h_pair_element_bound
  have h_weight_bound_8 : w (delta_symbol_half D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_weight_bound_24
  have h_pair_element_bound_5 : w (delta_symbol_half D δ P⁻¹ P⁻¹) ≤ M := by
    rw [homogeneous_component_id, map_zero]
    exact zero_le
  have h_w_bound_9 : w (delta_symbol_half D δ (x * P⁻¹) y) ≤ M := by
    have e : delta_symbol_half D δ (x * P⁻¹) y = (delta_symbol_half D δ (x * P⁻¹) y - delta_symbol_half D δ x y - delta_symbol_half D δ P⁻¹ y) +
        delta_symbol_half D δ x y + delta_symbol_half D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((bound_add_diophantine_approximation_bounds_7 x P⁻¹ y hx hPi hy).trans h_y_ge_o) h_pair_element_bound_2) h_weight_bound_2
  have weight_bound_8 : w (delta_symbol_half D δ y (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact h_w_bound_9
  have pair_bound_2 : w (delta_symbol_half D δ (x * P⁻¹) P⁻¹) ≤ M := by
    have e : delta_symbol_half D δ (x * P⁻¹) P⁻¹ = (delta_symbol_half D δ (x * P⁻¹) P⁻¹ - delta_symbol_half D δ x P⁻¹ - delta_symbol_half D δ P⁻¹ P⁻¹) +
        delta_symbol_half D δ x P⁻¹ + delta_symbol_half D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((bound_add_diophantine_approximation_bounds_7 x P⁻¹ P⁻¹ hx hPi hPi).trans h_coord_log_bound) h_weight_bound_8) h_pair_element_bound_5
  have w_pair_le_m : w (delta_symbol_half D δ P⁻¹ (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact pair_bound_2
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ g h : F, w (delta_symbol_half D δ g h) ≤ M → w (derivative_ratio_valuation_dichotomy_main D g) ≤ M → w (derivative_ratio_valuation_dichotomy_main D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq : ∀ a b : Γ, a ≤ M → b ≤ M → w 2 * max a b ^ 2 ≤ w 2 * M ^ 2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have g23_has_valuation_one := ((hL' y (x * P⁻¹) P⁻¹ hy h_x_inv_ne_zero hPi).1).trans
    (hsq _ _ (log_height_upper_bound_height_bounds_and_monotonicity _ _ weight_bound_8 h_y_ge_o h_w_le_m_3) (log_height_upper_bound_height_bounds_and_monotonicity _ _ w_pair_le_m h_coord_log_bound h_w_le_m_3))
  have product_le_exponential := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (log_height_upper_bound_height_bounds_and_monotonicity _ _ h_pair_element_bound_2 hypothesis_2 h_y_ge_o) (log_height_upper_bound_height_bounds_and_monotonicity _ _ h_weight_bound_2 h_coord_log_bound h_y_ge_o))
  have card_le_two_pow_threshold := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (log_height_upper_bound_height_bounds_and_monotonicity _ _ h_weight_bound_8 hypothesis_2 h_coord_log_bound) (log_height_upper_bound_height_bounds_and_monotonicity _ _ h_pair_element_bound_5 h_coord_log_bound h_coord_log_bound))
  have complex_expression_le_bound := (valuation_subring_cond P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (log_height_upper_bound_height_bounds_and_monotonicity _ _ h_w_le_m h_w_le_m_2 h_y_ge_o) 2))
  have bound_le_two_pow_threshold := (valuation_subring_cond P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (log_height_upper_bound_height_bounds_and_monotonicity _ _ h_pair_element_bound h_w_le_m_2 hypothesis_2) 2))
  have poly_struct_invariance := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' h_coord_log_bound 2))
  have group_span_via_action : derivative_ratio_valuation_dichotomy_main D P⁻¹ ^ 2 = derivative_ratio_valuation_dichotomy_main D P ^ 2 := by rw [derivation_inverse_negation_bracket_valuation_normalized_bounds D P hP0, neg_sq]
  have key : submodule_x D δ q (y * P⁻¹) (x * P⁻¹) -
      (submodule_x D δ q x y - submodule_x D δ q x P - submodule_x D δ q y P + derivative_ratio_valuation_dichotomy_main D P ^ 2) =
      (submodule_x D δ q (y * P⁻¹) (x * P⁻¹) - submodule_x D δ q y (x * P⁻¹) - submodule_x D δ q P⁻¹ (x * P⁻¹)) +
      (submodule_x D δ q (x * P⁻¹) y - submodule_x D δ q x y - submodule_x D δ q P⁻¹ y) +
      (submodule_x D δ q (x * P⁻¹) P⁻¹ - submodule_x D δ q x P⁻¹ - submodule_x D δ q P⁻¹ P⁻¹) +
      (submodule_x D δ q P⁻¹ y + submodule_x D δ q P y) + (submodule_x D δ q P⁻¹ x + submodule_x D δ q P x) +
      (submodule_x D δ q P⁻¹ P⁻¹ - derivative_ratio_valuation_dichotomy_main D P⁻¹ ^ 2) := by
    linear_combination hsym y (x * P⁻¹) + hsym P⁻¹ (x * P⁻¹) + hsym x P⁻¹ - hsym P y -
      hsym P x + group_span_via_action
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ g23_has_valuation_one product_le_exponential) card_le_two_pow_threshold) complex_expression_le_bound) bound_le_two_pow_threshold) poly_struct_invariance

theorem q_function_sum_expansion_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : (2 : F) ≠ 0)
    (L1 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (submodule_x D δ q (g * g') h - submodule_x D δ q g h - submodule_x D δ q g' h) ≤
        w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (analytic_coordinate_subalgebra : ∀ g h : F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1 + h) = 1 →
      w ((1 + h) ^ 2 * submodule_x D δ q g (1 + h) - h ^ 2 * submodule_x D δ q g h -
        h * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D g)) ≤
        w 2 * max (w (delta_symbol_half D δ g (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D g)) * w (derivative_ratio_valuation_dichotomy_main D g))
    (h_submodule_bound : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2)
    (nonzero_valuation_bound : ∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (submodule_x D δ q g⁻¹ h + submodule_x D δ q g h) ≤ w 2 * size D w δ g h ^ 2)
    (normalizer_intersection_characterization : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (delta_symbol_half D δ g⁻¹ h + delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h))
    (g x y : F) (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hyx : w y ≤ w x) (hb : w (x + y) = w x) :
    w ((x + y) ^ 2 * submodule_x D δ q g (x + y) - x ^ 2 * submodule_x D δ q g x -
      y ^ 2 * submodule_x D δ q g y - x * y * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y + derivative_ratio_valuation_dichotomy_main D g)) ≤
      w 2 * w x ^ 2 * max (max (w (delta_symbol_half D δ g x)) (w (delta_symbol_half D δ g y)))
        (max (w (derivative_ratio_valuation_dichotomy_main D g)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)))) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (delta_symbol_half D δ g x)) (w (delta_symbol_half D δ g y)))
      (max (w (derivative_ratio_valuation_dichotomy_main D g)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx : w (delta_symbol_half D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have h_w_le_s_2 : w (delta_symbol_half D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have h_w_le_s_4 : w (derivative_ratio_valuation_dichotomy_main D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have h_w_le_s_3 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have w_coord_le_s : w (derivative_ratio_valuation_dichotomy_main D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti : ∀ a b : F, delta_symbol_half D δ a b = -delta_symbol_half D δ b a := fun a b => by
    unfold delta_symbol_half symbol
    ring
  have sym : ∀ a b : F, submodule_x D δ q a b = submodule_x D δ q b a := fun a b => by
    unfold submodule_x
    rw [anti a b]
    ring
  have h_weight_symmetric : ∀ a b : F, w (delta_symbol_half D δ a b) = w (delta_symbol_half D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, jacobian_multiplication_rule, -, valuation_prop⟩ := bracket_antisymmetry_and_valuation_properties D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y * x⁻¹ := ⟨_, rfl⟩
  have specialization_transfer_preservation_polynomial_evaluation_and_n : y = x * t := by
    rw [ht]
    field_simp
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0 : 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt : x * (1 + t) = x + y := by
    rw [specialization_transfer_preservation_polynomial_evaluation_and_n]
    ring
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt : w t ≤ 1 := by
    have h : w x * w t ≤ w x * 1 := by
      rw [← map_mul, ← specialization_transfer_preservation_polynomial_evaluation_and_n, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have h_w_at_one_plus_t : w (1 + t) = 1 := by
    have h : w x * w (1 + t) = w x * 1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have measurable_precomp : derivative_ratio_valuation_dichotomy_main D t = derivative_ratio_valuation_dichotomy_main D y - derivative_ratio_valuation_dichotomy_main D x := by
    rw [ht, ← div_eq_mul_inv, log_deriv_quotient_rule_valuation_permutation_bound_derivation D hy hx]
    rfl
  have oinv : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
    rw [← one_div, log_deriv_quotient_rule_valuation_permutation_bound_derivation D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold derivative_ratio_valuation_dichotomy_main
    ring
  have coord_proj_bound : w (derivative_ratio_valuation_dichotomy_main D t) ≤ S := by
    rw [measurable_precomp]
    exact Valuation.map_sub_le _ w_coord_le_s h_w_le_s_3
  have h_log_growth_bound_2 : w (derivative_ratio_valuation_dichotomy_main D (1 + t)) ≤ S := by
    have e : derivative_ratio_valuation_dichotomy_main D (1 + t) = t * derivative_ratio_valuation_dichotomy_main D t / (1 + t) := by
      unfold derivative_ratio_valuation_dichotomy_main
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, h_w_at_one_plus_t, div_one, map_mul]
    exact (mul_le_mul' wt coord_proj_bound).trans (one_mul S).le
  have h_w_bound_10 : w (delta_symbol_half D δ x⁻¹ g) ≤ S := by
    have e : delta_symbol_half D δ x⁻¹ g = (delta_symbol_half D δ x⁻¹ g + delta_symbol_half D δ x g) - delta_symbol_half D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((normalizer_intersection_characterization x g hx hg).trans h_w_le_s_4) (by rw [h_weight_symmetric]; exact sjx)
  have h_w_le_s : w (delta_symbol_half D δ t g) ≤ S := by
    have e : delta_symbol_half D δ t g = (delta_symbol_half D δ (y * x⁻¹) g - delta_symbol_half D δ y g - delta_symbol_half D δ x⁻¹ g) +
        delta_symbol_half D δ y g + delta_symbol_half D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) h_w_bound_10
    · exact (jacobian_multiplication_rule y x⁻¹ g hy (inv_ne_zero hx) hg).trans h_w_le_s_4
    · rw [h_weight_symmetric]
      exact h_w_le_s_2
  have h_pair_bound : w (delta_symbol_half D δ (1 + t) g) ≤ S := by
    have e : (1 + t) * delta_symbol_half D δ (1 + t) g =
        ((1 + t) * delta_symbol_half D δ (1 + t) g - t * delta_symbol_half D δ t g) + t * delta_symbol_half D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, h_w_at_one_plus_t, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((valuation_prop t g height_of_finite_family_nonneg hg wt).trans h_w_le_s_4) ?_
    rw [map_mul]
    exact (mul_le_mul' wt h_w_le_s).trans (one_mul S).le
  have size_bound_s : size D w δ x g ≤ S := max_le (by rw [h_weight_symmetric]; exact sjx) (max_le h_w_le_s_3 h_w_le_s_4)
  have size_bound_le_s : size D w δ (1 + t) g ≤ S := max_le h_pair_bound (max_le h_log_growth_bound_2 h_w_le_s_4)
  have h_size_bound_2 : size D w δ y g ≤ S := max_le (by rw [h_weight_symmetric]; exact h_w_le_s_2) (max_le w_coord_le_s h_w_le_s_4)
  have exists_k_equiv_base : size D w δ x⁻¹ g ≤ S :=
    max_le h_w_bound_10 (max_le (by rw [oinv, Valuation.map_neg]; exact h_w_le_s_3) h_w_le_s_4)
  have h_size_le_s : size D w δ g x ≤ S := max_le sjx (max_le h_w_le_s_4 h_w_le_s_3)
  have fourier_parity : w (submodule_x D δ q g (x + y) - submodule_x D δ q g x - submodule_x D δ q g (1 + t)) ≤
      w 2 * S ^ 2 := by
    have h := L1 x g (1 + t) hx hg h1t
    rw [hxt, sym (x + y) g, sym x g, sym (1 + t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le size_bound_s size_bound_le_s
  have implies_euclidean_plane : w ((1 + t) ^ 2 * submodule_x D δ q g (1 + t) - t ^ 2 * submodule_x D δ q g t -
      t * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D y - derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D g)) ≤ w 2 * S ^ 2 := by
    have h := analytic_coordinate_subalgebra g t hg height_of_finite_family_nonneg wt h_w_at_one_plus_t
    rw [measurable_precomp] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [h_weight_symmetric]; exact h_pair_bound) h_w_le_s_4
  have lie_adj_intertwining : w (submodule_x D δ q g t - submodule_x D δ q g y + submodule_x D δ q g x) ≤ w 2 * S ^ 2 := by
    have e : submodule_x D δ q g t - submodule_x D δ q g y + submodule_x D δ q g x =
        (submodule_x D δ q (y * x⁻¹) g - submodule_x D δ q y g - submodule_x D δ q x⁻¹ g) +
        (submodule_x D δ q x⁻¹ g + submodule_x D δ q x g) := by
      rw [sym (y * x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((nonzero_valuation_bound x g hx hg).trans ?_)
    · gcongr
      exact max_le h_size_bound_2 exists_k_equiv_base
    · gcongr
  have weight_decomp_proximity : w (submodule_x D δ q g x - derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D g ^ 2) ≤ S ^ 2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (h_submodule_bound g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' h_w_le_s_4 h_w_le_s_3
    · rw [map_pow]
      gcongr
  have key : (x + y) ^ 2 * submodule_x D δ q g (x + y) - x ^ 2 * submodule_x D δ q g x -
      y ^ 2 * submodule_x D δ q g y - x * y * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y + derivative_ratio_valuation_dichotomy_main D g) =
      (x + y) ^ 2 * (submodule_x D δ q g (x + y) - submodule_x D δ q g x - submodule_x D δ q g (1 + t)) +
      x ^ 2 * ((1 + t) ^ 2 * submodule_x D δ q g (1 + t) - t ^ 2 * submodule_x D δ q g t -
        t * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D y - derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D g)) +
      y ^ 2 * (submodule_x D δ q g t - submodule_x D δ q g y + submodule_x D δ q g x) +
      2 * x * y * (submodule_x D δ q g x - derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D g ^ 2) := by
    linear_combination (submodule_x D δ q g (1 + t) * (2 * x + x * t + y) -
      submodule_x D δ q g t * (y + x * t) - x * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D y - derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D g)) * specialization_transfer_preservation_polynomial_evaluation_and_n
  rw [key]
  have ac : ∀ a : Γ, w x ^ 2 * (w 2 * a) = w 2 * w x ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl fourier_parity
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl implies_euclidean_plane
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) lie_adj_intertwining
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) weight_decomp_proximity


theorem q_function_sum_expansion_bound_max : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y : F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x + y ≠ 0 → w (x + y) = max (w x) (w y) →
    w ((x + y) ^ 2 * submodule_x D δ q g (x + y) - x ^ 2 * submodule_x D δ q g x - y ^ 2 * submodule_x D δ q g y -
      x * y * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y + derivative_ratio_valuation_dichotomy_main D g)) ≤
      w 2 * w (x + y) ^ 2 * max (max (w (delta_symbol_half D δ g x)) (w (delta_symbol_half D δ g y)))
        (max (w (derivative_ratio_valuation_dichotomy_main D g)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q w_le_a_w hap hfr g x y hg hx hy hxy hb
  have h2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q w_le_a_w hap hfr
  obtain ⟨-, h_submodule_bound, -, nonzero_valuation_bound⟩ := q_function_basic_properties hL K F D u hu w δ q w_le_a_w hap hfr
  obtain ⟨-, normalizer_intersection_characterization, -⟩ := bracket_inverse_and_reciprocal_bounds D w δ hap h2
  have L1 := fun a b c (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) => (L a b c ha hb hc).1
  have analytic_coordinate_subalgebra := fun a b (ha : a ≠ 0) (hb : b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact q_function_sum_expansion_bound D w δ q hap h2 L1 analytic_coordinate_subalgebra h_submodule_bound nonzero_valuation_bound normalizer_intersection_characterization g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := q_function_sum_expansion_bound D w δ q hap h2 L1 analytic_coordinate_subalgebra h_submodule_bound nonzero_valuation_bound normalizer_intersection_characterization g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (delta_symbol_half D δ g x)), max_comm (w (derivative_ratio_valuation_dichotomy_main D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring

theorem q_function_unit_sum_expansion_bound : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1 + (x + y)) ^ 2 * submodule_x D δ q g (1 + (x + y)) - (x ^ 2 * submodule_x D δ q g x +
      y ^ 2 * submodule_x D δ q g y + x * y * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y + derivative_ratio_valuation_dichotomy_main D g)) -
      (x + y) * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D (x + y) - derivative_ratio_valuation_dichotomy_main D g)) ≤
      w 2 * max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have h_9 : (2 : F) ≠ 0 := by
    have h : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨corollary_Q, -, hP1, -, -, -, -, h_last_cond_2, h_final_cond⟩ :=
    derivation_valuation_sum_bounds D w δ hap h_9 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, homogeneous_component_id, -⟩ := bracket_antisymmetry_and_valuation_properties D w δ hap h_9
  set M := max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) with matrix_def_proof
  have h_extra_25 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have is_step_fn : w (derivative_ratio_valuation_dichotomy_main D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have h_j_invariant : w (delta_symbol_half D δ x y) ≤ M := le_max_left _ _
  have hg0 : g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have h_vec_mul_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have h_le_m : w (delta_symbol_half D δ g (1 + (x + y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw : w (x + y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x + y) g hg0 corollary_Q hg0).2.2.2 hbw hP1).trans
    (show w 2 * max (w (delta_symbol_half D δ g (1 + (x + y)))) (w (derivative_ratio_valuation_dichotomy_main D g)) * w (derivative_ratio_valuation_dichotomy_main D g) ≤ w 2 * M ^ 2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le h_le_m h_vec_mul_zero)) h_vec_mul_zero)
  have hS : max (max (w (delta_symbol_half D δ g x)) (w (delta_symbol_half D δ g y)))
      (max (w (derivative_ratio_valuation_dichotomy_main D g)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le h_vec_mul_zero (max_le h_extra_25 is_step_fn))
    · rcases hg with rfl | rfl
      · rw [homogeneous_component_id, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact h_j_invariant
    · rcases hg with rfl | rfl
      · exact h_j_invariant
      · rw [homogeneous_component_id, map_zero]; exact zero_le
  have hB := (q_function_sum_expansion_bound_max hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy corollary_Q hb).trans
    (show w 2 * w (x + y) ^ 2 * max (max (w (delta_symbol_half D δ g x)) (w (delta_symbol_half D δ g y)))
        (max (w (derivative_ratio_valuation_dichotomy_main D g)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)))) ^ 2 ≤ w 2 * M ^ 2 by
      calc _ ≤ w 2 * 1 * M ^ 2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2 * M ^ 2 := by rw [mul_one])
  have e : (1 + (x + y)) ^ 2 * submodule_x D δ q g (1 + (x + y)) - (x ^ 2 * submodule_x D δ q g x +
      y ^ 2 * submodule_x D δ q g y + x * y * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y + derivative_ratio_valuation_dichotomy_main D g)) -
      (x + y) * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D (x + y) - derivative_ratio_valuation_dichotomy_main D g) =
      ((1 + (x + y)) ^ 2 * submodule_x D δ q g (1 + (x + y)) - (x + y) ^ 2 * submodule_x D δ q g (x + y) -
        (x + y) * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D (x + y) - derivative_ratio_valuation_dichotomy_main D g)) +
      ((x + y) ^ 2 * submodule_x D δ q g (x + y) - x ^ 2 * submodule_x D δ q g x - y ^ 2 * submodule_x D δ q g y -
        x * y * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y + derivative_ratio_valuation_dichotomy_main D g)) := by ring
  show w _ ≤ w 2 * M ^ 2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)

theorem derivation_quotient_subtraction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / c) = derivative_ratio_valuation_dichotomy_main D a - derivative_ratio_valuation_dichotomy_main D c :=
  log_deriv_quotient_rule_valuation_permutation_bound_derivation D ha hc

theorem derivation_negation_even {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem derivation_one_over_negation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D (1 / g) = -derivative_ratio_valuation_dichotomy_main D g := by
  rw [derivation_quotient_subtraction D one_ne_zero hg]
  unfold derivative_ratio_valuation_dichotomy_main
  simp

theorem derivation_mul_self_eq_D {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : g * derivative_ratio_valuation_dichotomy_main D g = D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  field_simp

theorem algebraic_rational_identity_bracket_valuation_normalized_bounds {F : Type} [Field F]
    (x y j_invariant_formula growth_bound_member h_is_pull_family_2 valuation_scalar_bound N weighted_summable_submodule zmod_two h_bound_4 element_f f_value x_element_2 x_element : F)
    (hP : 1 + (x + y) ≠ 0) (hs : x + y ≠ 0)
    (h_w_le_m_2 : (1 + (x + y)) * h_is_pull_family_2 = x * j_invariant_formula + y * growth_bound_member) (maximal_ideal_to_height_one_spectrum : (x + y) * valuation_scalar_bound = x * j_invariant_formula + y * growth_bound_member)
    (hyx : x_element = N) :
    x * weighted_summable_submodule / (-(1 + (x + y))) ^ 2 + growth_bound_member * (j_invariant_formula - growth_bound_member + h_is_pull_family_2) / -(1 + (x + y)) -
      (x * zmod_two + (growth_bound_member - h_is_pull_family_2) * (j_invariant_formula - growth_bound_member + -h_is_pull_family_2)) =
    -(2 * (growth_bound_member * (j_invariant_formula - growth_bound_member) * (1 + y) / (1 + (x + y)) ^ 2))
      - 2 * (x * (N * (x * y + x + y) - j_invariant_formula ^ 2 * (x * y + 1) + j_invariant_formula * growth_bound_member * (y + 2)
        - growth_bound_member ^ 2 * (x * y + y + 2)) / (1 + (x + y)) ^ 2)
      + x / (1 + (x + y)) ^ 2 * (weighted_summable_submodule - (N + j_invariant_formula ^ 2 + growth_bound_member ^ 2))
      - x * (zmod_two - (N - f_value - x_element_2 + h_is_pull_family_2 ^ 2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * f_value - (x ^ 2 * h_bound_4 + y ^ 2 * N
        + x * y * j_invariant_formula * (j_invariant_formula + growth_bound_member + j_invariant_formula)) - (x + y) * j_invariant_formula * (valuation_scalar_bound - j_invariant_formula))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * x_element_2 - (x ^ 2 * x_element + y ^ 2 * element_f
        + x * y * growth_bound_member * (j_invariant_formula + growth_bound_member + growth_bound_member)) - (x + y) * growth_bound_member * (valuation_scalar_bound - growth_bound_member))
      + x ^ 3 / (1 + (x + y)) ^ 2 * (h_bound_4 - j_invariant_formula ^ 2)
      + x * y ^ 2 / (1 + (x + y)) ^ 2 * (element_f - growth_bound_member ^ 2) := by
  have e1 : h_is_pull_family_2 = (x * j_invariant_formula + y * growth_bound_member) / (1 + (x + y)) := by
    rw [eq_div_iff hP]; linear_combination h_w_le_m_2
  have e2 : valuation_scalar_bound = (x * j_invariant_formula + y * growth_bound_member) / (x + y) := by
    rw [eq_div_iff hs]; linear_combination maximal_ideal_to_height_one_spectrum
  subst hyx
  rw [e1, e2]
  have hn : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring

theorem ordered_semiring_transitive_bound {a s e c m t : Γ} (ha : a ≤ s) (he : e ≤ c * m)
    (ht : c * (s * m) ≤ t) : a * e ≤ t :=
  calc a * e ≤ s * (c * m) := mul_le_mul' ha he
    _ = c * (s * m) := mul_left_comm _ _ _
    _ ≤ t := ht

theorem valuation_bound_for_normalized_triple : entropy_admissibility → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → 1 + x + y + r = 0 →
    w ((x * submodule_x D δ q (-y) (-x) / r ^ 2 + derivative_ratio_valuation_dichotomy_main D y * (derivative_ratio_valuation_dichotomy_main D (x / y) + derivative_ratio_valuation_dichotomy_main D r) / r) -
      (x * submodule_x D δ q (-y / r) (-x / r) + derivative_ratio_valuation_dichotomy_main D (y / r) * (derivative_ratio_valuation_dichotomy_main D (x / y) + derivative_ratio_valuation_dichotomy_main D (1 / r)))) ≤
      w 2 * max (w (derivative_ratio_valuation_dichotomy_main D y) * w (derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y)) (w x * max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := q_function_basic_properties hL K F D u hu w δ q h2 hap hfr
  have hD := q_function_negation_identity_bound hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := q_function_fraction_identity_bound hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have scaled_denominator_result := q_function_unit_sum_expansion_bound hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have h_g_exists := q_function_unit_sum_expansion_bound hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have h_idempotent_eq := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have h_le_y_prime := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM : w (submodule_x D δ q x y) ≤ max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) ^ 2 :=
    hN x y hx hy
  set M := max (w (delta_symbol_half D δ x y)) (max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y))) with hM
  have hxy1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1 : w (1 + (x + y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0 : 1 + (x + y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0 : x + y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl : r = -(1 + (x + y)) := by linear_combination hr
  have h_find_spec : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, derivation_quotient_subtraction D hy h_find_spec,
    derivation_one_over_negation D h_find_spec, derivation_negation_even, derivation_quotient_subtraction D hx hy]
  have h_w_le_m_2 : (1 + (x + y)) * derivative_ratio_valuation_dichotomy_main D (1 + (x + y)) = x * derivative_ratio_valuation_dichotomy_main D x + y * derivative_ratio_valuation_dichotomy_main D y := by
    rw [derivation_mul_self_eq_D D hP0, derivation_mul_self_eq_D D hx, derivation_mul_self_eq_D D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have maximal_ideal_to_height_one_spectrum : (x + y) * derivative_ratio_valuation_dichotomy_main D (x + y) = x * derivative_ratio_valuation_dichotomy_main D x + y * derivative_ratio_valuation_dichotomy_main D y := by
    rw [derivation_mul_self_eq_D D hs0, derivation_mul_self_eq_D D hx, derivation_mul_self_eq_D D hy,
      map_add]
  rw [algebraic_rational_identity_bracket_valuation_normalized_bounds x y (derivative_ratio_valuation_dichotomy_main D x) (derivative_ratio_valuation_dichotomy_main D y) (derivative_ratio_valuation_dichotomy_main D (1 + (x + y))) (derivative_ratio_valuation_dichotomy_main D (x + y))
    (submodule_x D δ q x y) (submodule_x D δ q (-y) (-x))
    (submodule_x D δ q (y / (1 + (x + y))) (x / (1 + (x + y)))) (submodule_x D δ q x x) (submodule_x D δ q y y)
    (submodule_x D δ q x (1 + (x + y))) (submodule_x D δ q y (1 + (x + y))) (submodule_x D δ q y x)
    hP0 hs0 h_w_le_m_2 maximal_ideal_to_height_one_spectrum (hsym y x)]
  have hwx : w x ≤ 1 := hx1.le
  have hwy : w y ≤ 1 := hy1.le
  have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
  have hypothesis_2 : w (derivative_ratio_valuation_dichotomy_main D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_y_ge_o : w (derivative_ratio_valuation_dichotomy_main D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_closed_ball_prop : w ((1 + (x + y)) ^ 2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT : w 2 * (w x * M ^ 2) ≤
      w 2 * max (w (derivative_ratio_valuation_dichotomy_main D y) * w (derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y)) (w x * M ^ 2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have one_sub_y_ne_zero : w (1 + y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq : ∀ a b : F, w a ≤ M → w b ≤ M → w (a * b) ≤ M ^ 2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have hsq_sum : ∀ a : F, w a ≤ M → w (a ^ 2) ≤ M ^ 2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR : w (submodule_x D δ q x y * (x * y + x + y) - derivative_ratio_valuation_dichotomy_main D x ^ 2 * (x * y + 1) +
      derivative_ratio_valuation_dichotomy_main D x * derivative_ratio_valuation_dichotomy_main D y * (y + 2) - derivative_ratio_valuation_dichotomy_main D y ^ 2 * (x * y + y + 2)) ≤ M ^ 2 := by
    have choice_I2_lower_bound : w (x * y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le choice_I2_lower_bound hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq_sum _ hypothesis_2) (w.map_add_le choice_I2_lower_bound w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ hypothesis_2 h_y_ge_o) (w.map_add_le hwy exists_lift_with_decomposition)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq_sum _ h_y_ge_o) (w.map_add_le (w.map_add_le choice_I2_lower_bound hwy) exists_lift_with_decomposition)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, h_closed_ball_prop, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' one_sub_y_ne_zero).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, h_closed_ball_prop, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_closed_ball_prop, div_one]
    exact ordered_semiring_transitive_bound le_rfl hD hT
  · rw [Valuation.map_mul]
    exact ordered_semiring_transitive_bound le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, h_closed_ball_prop, div_one]
    exact ordered_semiring_transitive_bound le_rfl scaled_denominator_result hT
  · rw [Valuation.map_mul, Valuation.map_div, h_closed_ball_prop, div_one]
    exact ordered_semiring_transitive_bound le_rfl h_g_exists hT
  · rw [Valuation.map_mul, Valuation.map_div, h_closed_ball_prop, div_one, Valuation.map_pow, pow_succ]
    exact ordered_semiring_transitive_bound (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (h_idempotent_eq.trans (mul_le_mul' le_rfl (pow_le_pow_left' hypothesis_2 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, h_closed_ball_prop, div_one, Valuation.map_mul]
    exact ordered_semiring_transitive_bound (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (h_le_y_prime.trans (mul_le_mul' le_rfl (pow_le_pow_left' h_y_ge_o 2))) hT

theorem normalized_quadruple_properties : Val fun D u w _ _ => cross_pair_norm D w u < pair_sup D w u → ¬ witt_congruence_pair D w u →
    w (u 0) < norm_sup w u → w (u 1) < norm_sup w u → w (u 2) = norm_sup w u → w (u 3) = norm_sup w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3 + u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1 + u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_g3_fixed
  have h_valid_configuration : u 3 ≠ 0 := hu.ne 3
  have h_decomp_5 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h_valid_configuration
  have hd : ∀ a : F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt : ∀ a : F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 h_decomp_5)]
    exact ha
  have hmono : Monotone fun t : Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have h_witness_21 : w (u 0 + u 1) < w (u 3) := by
      rw [h_g3_fixed]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have independent_on_Z : w (u 1) ≤ w (u 0 + u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, h_witness_21⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) independent_on_Z
  refine ⟨div_ne_zero (hu.ne 0) h_valid_configuration, div_ne_zero (hu.ne 1) h_valid_configuration, hlt _ (by rw [h_g3_fixed]; exact h0),
    hlt _ (by rw [h_g3_fixed]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum

theorem field_expression_rewrite {F : Type} [Field F] (a0 a2 a3 f1 f2 one_le_I1 three_le_two_pow_I1 one_le_Co_choice_cardinality_bounds_2 K_Co_le n0_pow3_le_no : F)
    (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) :
    (a0 * f1 / a2 ^ 2 + one_le_I1 * (three_le_two_pow_I1 + one_le_Co_choice_cardinality_bounds_2) / a2) - (a0 * f2 / a3 ^ 2 + K_Co_le * (three_le_two_pow_I1 + n0_pow3_le_no) / a3) =
      ((a0 / a3 * f1 / (a2 / a3) ^ 2 + one_le_I1 * (three_le_two_pow_I1 + one_le_Co_choice_cardinality_bounds_2) / (a2 / a3)) -
        (a0 / a3 * f2 + K_Co_le * (three_le_two_pow_I1 + n0_pow3_le_no))) / a3 := by
  field_simp

theorem approximation_norm_power_formula {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (h23 : w (u 2) = w (u 3)) (H : F) :
    valuation_lt_r w u (H / u 3) = (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w H ^ 7) ^ 7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e : (∏ i, u i) ^ 2 * (H / u 3) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * H ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr : w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold valuation_lt_r
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

theorem swap_expression_valuation_bound : Val fun D u w δ q => w (u 2) = norm_sup w u → w (u 3) = norm_sup w u → ∀ W : Γ,
    w ((u 0 / u 3 * submodule_x D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3) ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3 / (u 1 / u 3)) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3 * submodule_x D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        derivative_ratio_valuation_dichotomy_main D (u 1 / u 3 / (u 2 / u 3)) * (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3 / (u 1 / u 3)) + derivative_ratio_valuation_dichotomy_main D (1 / (u 2 / u 3))))) ≤
      w 2 * W →
    valuation_lt_r w u ((u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        weight_function_sum_of_ratios D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ h_w_eq hyp_2 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1 : specific_cross_term D δ q (u ∘ Equiv.swap 0 2) = submodule_x D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show submodule_x D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2 : weight_function_sum_of_ratios D u = derivative_ratio_valuation_dichotomy_main D (u 0 / u 3 / (u 1 / u 3)) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    show derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = _
    congr 2
    field_simp
  have ratio_bilinear_derivation_difference : specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      submodule_x D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show submodule_x D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have bounded_rational_projection_from_linear_map : derivative_ratio_valuation_dichotomy_main D (u 1 / u 2) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have bounded_height_and_index_main_implication : weight_function_sum_of_ratios D (u ∘ Equiv.swap 2 3) =
      derivative_ratio_valuation_dichotomy_main D (u 0 / u 3 / (u 1 / u 3)) + derivative_ratio_valuation_dichotomy_main D (1 / (u 2 / u 3)) := by
    show derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, field_expression_rewrite _ _ _ _ _ _ _ _ _ _ h2 h3,
    approximation_norm_power_formula w u hu.ne (h_w_eq.trans hyp_2.symm)]
  calc (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w _ ^ 7) ^ 7
      ≤ (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * (w 2 * W) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2 ^ 7),
          mul_pow (w 2 ^ 7), ← pow_mul]

theorem gamma_element_product_bound (X Y optional_ordered_pair h_gamma_bound h_gamma_element J gamma_product pair_sup nn s case_bound : Γ) (hX : X ≤ 1) (h_im_symm : Y ≤ s)
    (hXs : X ≤ s) (h13 : Y * h_gamma_bound ^ 7 ≤ pair_sup) (sum_ne_zero : X * optional_ordered_pair ^ 7 ≤ pair_sup)
    (height_zero_one_bound : X * Y * h_gamma_element ^ 7 ≤ nn)
    (hjs : X * Y * J ^ 7 ≤ case_bound) (left_kernel_of_one_minus_eps : gamma_product ≤ max J (max optional_ordered_pair h_gamma_bound)) :
    X * Y ^ 2 * max (h_gamma_bound * h_gamma_element) (X * max gamma_product (max optional_ordered_pair h_gamma_bound) ^ 2) ^ 7 ≤
      max (pair_sup * nn) (max ((s * pair_sup) ^ 2) (case_bound ^ 2)) := by
  have hM : max gamma_product (max optional_ordered_pair h_gamma_bound) ≤ max J (max optional_ordered_pair h_gamma_bound) := max_le left_kernel_of_one_minus_eps (le_max_right _ _)
  rcases le_total (h_gamma_bound * h_gamma_element) (X * max gamma_product (max optional_ordered_pair h_gamma_bound) ^ 2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max optional_ordered_pair h_gamma_bound) with e | e <;> rw [e]
    · calc X * Y ^ 2 * (X * J ^ 2) ^ 7 = (X * Y * J ^ 7) ^ 2 * X ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ case_bound ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have pfaffian_as_determinant_of_submatrix : pair_sup ^ 2 * (1 * s ^ 2) ≤ max (pair_sup * nn) (max ((s * pair_sup) ^ 2) (case_bound ^ 2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice optional_ordered_pair h_gamma_bound with e' | e' <;> rw [e']
      · calc X * Y ^ 2 * (X * optional_ordered_pair ^ 2) ^ 7 = (X * optional_ordered_pair ^ 7) ^ 2 * (X ^ 6 * Y ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ pair_sup ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' sum_ne_zero 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' h_im_symm 2))
          _ ≤ _ := pfaffian_as_determinant_of_submatrix
      · calc X * Y ^ 2 * (X * h_gamma_bound ^ 2) ^ 7 = (Y * h_gamma_bound ^ 7) ^ 2 * (X ^ 6 * X ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ pair_sup ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := pfaffian_as_determinant_of_submatrix
  · rw [max_eq_left h]
    calc X * Y ^ 2 * (h_gamma_bound * h_gamma_element) ^ 7 = (Y * h_gamma_bound ^ 7) * (X * Y * h_gamma_element ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ pair_sup * nn := mul_le_mul' h13 height_zero_one_bound
      _ ≤ _ := le_max_left _ _

theorem main_valuation_inequality_bracket_valuation_normalized_bounds : Val fun D u w δ _ => cross_pair_norm D w u < pair_sup D w u → ¬ witt_congruence_pair D w u →
    w (u 0) < norm_sup w u → w (u 1) < norm_sup w u → w (u 2) = norm_sup w u → w (u 3) = norm_sup w u →
    (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 *
      max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
        (w (u 0 / u 3) * max (w (delta_symbol_half D δ (u 0 / u 3) (u 1 / u 3))) (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) ^ 2) ^ 7) ^ 7 ≤
      key_bound D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_g3_fixed
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    normalized_quadruple_properties K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_g3_fixed
  have kernel_nonzero_3 := hu.ne
  have hu0 := kernel_nonzero_3 0
  have hu1 := kernel_nonzero_3 1
  have hu3 := kernel_nonzero_3 3
  have hA : norm_sup w u ≠ 0 := by rw [← h_g3_fixed]; exact (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  have h_9 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have monomial_weight : ∀ (a : F) (n : ℕ), w a / norm_sup w u ^ n = w (a / u 3 ^ n) := fun a n => by
    rw [map_div₀, map_pow, h_g3_fixed]
  have h_pp_nonneg : pp D w u 1 3 = w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [monomial_weight, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have linear_relation : pp D w u 0 3 = w (u 0 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [monomial_weight, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have shift_odd_indexed_linear_map : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    rw [log_deriv_quotient_rule_valuation_permutation_bound_derivation D (kernel_nonzero_3 0) (kernel_nonzero_3 1), log_deriv_quotient_rule_valuation_permutation_bound_derivation D (kernel_nonzero_3 0) (kernel_nonzero_3 3),
      log_deriv_quotient_rule_valuation_permutation_bound_derivation D (kernel_nonzero_3 1) (kernel_nonzero_3 3)]
    ring
  have p_inverse_properties : pp D w u 0 1 =
      w (u 0 / u 3) * w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    rw [shift_odd_indexed_linear_map, monomial_weight, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep : ∀ i j, pp D w u i j ≤ pair_sup D w u := fun i j => by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have linear_comb_bound : pp D w u 0 1 ≤ cross_pair_norm D w u := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    exact le_max_left _ _
  have hs : w (u 0 + u 1) / norm_sup w u = w (u 0 / u 3 + u 1 / u 3) := by
    rw [← add_div, map_div₀, h_g3_fixed]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 0 / u 3 + u 1 / u 3) := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [h2', h_g3_fixed, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, h_g3_fixed]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0 : w (u 0 / u 3 + u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (kernel_nonzero_3 3)
  have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (delta_symbol_half D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) := by
    obtain ⟨-, -, h_witness_24⟩ := bracket_inverse_and_reciprocal_bounds D w δ hap h_9
    have h3 := h_witness_24 _ _ hx hy
    have e : delta_symbol_half D δ (u 0 / u 3) (u 1 / u 3) = (delta_symbol_half D δ (u 0 / u 3) (u 1 / u 3) -
        delta_symbol_half D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        delta_symbol_half D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs : case_bound D w δ u = w (u 0 / u 3) * w (u 1 / u 3) *
      w (delta_symbol_half D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold bounded_height_framework.valuation_dichotomy_main.product_weight
    have hac : bounded_height_framework.derivation_valuation_complex.swap_last_two u =
        u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA : norm_sup w (bounded_height_framework.derivation_valuation_complex.swap_last_two u) = norm_sup w u := by rw [hac, max_valuation_permutation_invariance]
    have H_product_rule : (∏ i, bounded_height_framework.derivation_valuation_complex.swap_last_two u i) = u 0 * u 1 * u 2 * u 3 := by
      rw [Fin.prod_univ_four]
      show u 2 * u 3 * u 0 * u 1 = _
      ring
    have a1 : bounded_height_framework.derivation_valuation_complex.swap_last_two u 1 = u 3 := rfl
    have a2 : bounded_height_framework.derivation_valuation_complex.swap_last_two u 2 = u 0 := rfl
    have a3 : bounded_height_framework.derivation_valuation_complex.swap_last_two u 3 = u 1 := rfl
    have h_delta_pow_succ : u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have h_upper_unipotent_apply : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key : ∀ j : F, u 0 * u 1 * u 2 * u 3 * j ^ 7 / u 3 ^ 4 =
        u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * j ^ 7 := fun j => by field_simp
    have ratio_maps_to_one : w (u 2 / u 3) = 1 := by rw [map_div₀, h2', h_g3_fixed, div_self hA]
    rw [hnA, H_product_rule, a1, a2, a3, h_delta_pow_succ, h_upper_unipotent_apply, monomial_weight, key, map_mul, map_mul, map_mul, map_pow, ratio_maps_to_one,
      mul_one]
  have construction_bound := gamma_element_product_bound (w (u 0 / u 3)) (w (u 1 / u 3)) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))
    (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
    (w (delta_symbol_half D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (delta_symbol_half D δ (u 0 / u 3) (u 1 / u 3))) (pair_sup D w u) (cross_pair_norm D w u) (w (u 0 / u 3 + u 1 / u 3))
    (case_bound D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← h_pp_nonneg]; exact hep 1 3) (by rw [← linear_relation]; exact hep 0 3)
    (by rw [← p_inverse_properties]; exact linear_comb_bound) hjs.symm.le left_kernel_of_one_minus_eps
  refine (pow_le_pow_left' construction_bound 7).trans ?_
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  rw [hs, eval2_homogeneous_scaling_compatible_embedding_lifting]
  have e2 : w (u 0 / u 3 + u 1 / u 3) ^ 7 * pair_sup D w u ^ 2 / w (u 0 / u 3 + u 1 / u 3) ^ 5 =
      (w (u 0 / u 3 + u 1 / u 3) * pair_sup D w u) ^ 2 := by
    rw [show w (u 0 / u 3 + u 1 / u 3) ^ 7 = w (u 0 / u 3 + u 1 / u 3) ^ 5 *
      w (u 0 / u 3 + u 1 / u 3) ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (pair_sup D w u * cross_pair_norm D w u)
      (max ((w (u 0 / u 3 + u 1 / u 3) * pair_sup D w u) ^ 2) (case_bound D w δ u ^ 2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3 + u 1 / u 3) * pair_sup D w u) ^ 2) (case_bound D w δ u ^ 2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)

end bracket_valuation_normalized_bounds

theorem swapped_difference_bound_by_main : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => cross_pair_norm D w u < pair_sup D w u →
    ¬ witt_congruence_pair D w u → w (u 0) < norm_sup w u → w (u 1) < norm_sup w u → w (u 2) = norm_sup w u →
    w (u 3) = norm_sup w u →
    valuation_lt_r w u ((u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * specific_cross_term D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        weight_function_sum_of_ratios D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2 ^ 49 * key_bound D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_g3_fixed
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    bracket_valuation_normalized_bounds.normalized_quadruple_properties K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_g3_fixed
  have hH := bracket_valuation_normalized_bounds.valuation_bound_for_normalized_triple hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (bracket_valuation_normalized_bounds.swap_expression_valuation_bound K F D u hu w δ q h2 hap hfr h2' h_g3_fixed _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (bracket_valuation_normalized_bounds.main_valuation_inequality_bracket_valuation_normalized_bounds K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' h_g3_fixed)

theorem bracket_valuation_normalized_bounds : polynomial_data_structure → nonzero_symmetric_valuation → Val fun D u w δ q => ∀ i, cross_pair_norm D w (good_tuple_drop i u) < pair_sup D w u →
    (∀ j, ¬ witt_congruence_pair D w (good_tuple_drop j u)) → w (u 0) < norm_sup w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → solution_form D w δ q u E → solution_form D w δ q (u ∘ σ) E' →
      valuation_lt_r w u (E - E') ≤ w 2 ^ 49 * key_bound D w δ (good_tuple_drop i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE h_k_exists
  have hle := max_valuation_upper_bound w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨k_nonneg, -⟩ | ⟨-, h2', h_g3_fixed, rfl⟩⟩
  · exact absurd (by rw [zero_is_identity_valuation_permutation_bound_derivation]; exact hN) (hnn 0)
  · exact absurd k_nonneg (ne_of_lt h0)
  have hsum : ∀ k, w (u k) = norm_sup w u → w (u 0 + u k) = norm_sup w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0 : ∀ j : Fin 3, good_tuple_drop j u 0 = u 0 := fun j => by
    simp only [good_tuple_drop, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1 : ∀ j : Fin 3, good_tuple_drop j u 1 = u j.succ := fun j => by simp [good_tuple_drop]
  have not_algebraically_dependent : w (good_tuple_drop i u 0 + good_tuple_drop i u 1) ≠ norm_sup w u := fun hj => by
    have boolean_component_weight : sub_equiv_inductive D (good_tuple_drop i u) := perm_preserves_eighth_power_condition D u hu _
    have hn : norm_sup w (good_tuple_drop i u) = norm_sup w u := max_valuation_permutation_invariance w u _
    have h' := f_le_o_bound D w (good_tuple_drop i u) boolean_component_weight (hj.trans hn.symm)
    have he : pair_sup D w (good_tuple_drop i u) = pair_sup D w u := permutation_invariance_repeat D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by
    by_contra kernel_nonzero_3
    apply not_algebraically_dependent
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl kernel_nonzero_3
    · simpa using h2'
    · simpa using h_g3_fixed
  subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  rw [zero_is_identity_valuation_permutation_bound_derivation] at hi ⊢
  have h1 : w (u 1) < norm_sup w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => not_algebraically_dependent ?_
    rw [t0, t1]
    exact hsum _ h1
  have h_nu_in_lattice : ¬ witt_congruence_pair D w u := by simpa [zero_is_identity_valuation_permutation_bound_derivation] using hnn 0
  rcases perm_fin4_fixing_zero_classification σ hσ with rfl | rfl | ⟨hs1, h_s2_le⟩
  · rcases h_k_exists with ⟨hN', -⟩ | ⟨-, ⟨k_nonneg, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') h_nu_in_lattice
    · exact absurd (by simpa [max_valuation_permutation_invariance] using k_nonneg) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, zero_is_origin]
      exact zero_le
  · rcases h_k_exists with ⟨hN', -⟩ | ⟨-, ⟨k_nonneg, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply h_nu_in_lattice
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq h_g3_fixed.symm
    · exfalso
      have e0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, max_valuation_permutation_invariance] at k_nonneg
      exact ne_of_lt h0 k_nonneg
    · exact swapped_difference_bound_by_main hA hS K F D u hu w δ q h2 hap hfr hi h_nu_in_lattice h0 h1 h2' h_g3_fixed
  · have hσ1 : w (u (σ 1)) = norm_sup w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', h_g3_fixed]
    exfalso
    rcases h_k_exists with ⟨hN', -⟩ | ⟨-, ⟨k_nonneg, -⟩ | ⟨-, t_sq_le_iterate_113, h_iterate_bound_2, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, max_valuation_permutation_invariance] at k_nonneg
      exact ne_of_lt h0 k_nonneg
    · rw [max_valuation_permutation_invariance] at t_sq_le_iterate_113 h_iterate_bound_2
      simp only [Function.comp_apply] at t_sq_le_iterate_113 h_iterate_bound_2
      rcases h_s2_le with h | h
      · rw [h] at t_sq_le_iterate_113
        exact ne_of_lt h1 t_sq_le_iterate_113
      · rw [h] at h_iterate_bound_2
        exact ne_of_lt h1 h_iterate_bound_2

end valuation_permutation_bound_derivation

theorem valuation_permutation_bound_derivation : implies_permutation_existence_and_bound := by
  refine valuation_permutation_bound_derivation.valuation_bound_implies_permutation_existence ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup : ∀ k, product_weight D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => product_weight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have h_product_weight_eq : product_weight D w δ u ≤ Finset.univ.sup fun k => product_weight D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have h_kappa_in_set : witt_congruence_pair D w u → total_rank_sum D w δ u = key_bound D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz : exists_small_pair D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', h_g3_fixed, rfl⟩⟩
      · rw [h_kappa_in_set hN, valuation_permutation_bound_derivation.expansion_valuation_permutation_bound_derivation K F D u hu δ q]
        exact valuation_permutation_bound_derivation.main_inequality_bound_valuation_permutation_bound_derivation hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [valuation_permutation_bound_derivation.derivation_valuation_equality_under_condition hS D u hu w δ q h2 hap hfr i hi]
        exact valuation_permutation_bound_derivation.valuation_ratio_bound_under_conditions hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [valuation_permutation_bound_derivation.derivation_valuation_equality_under_condition hS D u hu w δ q h2 hap hfr i hi]
        exact valuation_permutation_bound_derivation.swap_valuation_bound_unified hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' h_g3_fixed
    · rw [bounded_height_framework.valuation_dichotomy_main.total_rank_sum, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', h_g3_fixed, rfl⟩⟩
      · exact absurd (valuation_permutation_bound_derivation.implies_valuation_permutation_bound_derivation D w u hN) hz
      · exact (valuation_permutation_bound_derivation.normalized_component_valuation_bound K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl h_product_weight_eq) 14)
      · exact (valuation_permutation_bound_derivation.valuation_expression_bound K F D u hu w δ q h2 hap hfr h2' h_g3_fixed).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ h_k_exists
    by_cases hz : exists_small_pair D w u
    · by_cases hN : witt_congruence_pair D w u
      · have q_exists : E = normalized_cross_term D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [valuation_permutation_bound_derivation.zero_is_identity_valuation_permutation_bound_derivation]; exact hN) (hnn 0)
        subst q_exists
        obtain ⟨wronskian_valuation_bounds_2, term_ssveny⟩ := valuation_permutation_bound_derivation.perm_fin4_valuation_case_split K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases h_k_exists with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases wronskian_valuation_bounds_2 hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, valuation_permutation_bound_derivation.zero_is_origin]
            exact zero_le
          · rw [h_kappa_in_set hN]
            have h0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact valuation_permutation_bound_derivation.val_bound_div_u0_difference hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := term_ssveny
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, h_e_eq_zero⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [valuation_permutation_bound_derivation.derivation_valuation_equality_under_condition hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (valuation_permutation_bound_derivation.max_valuation_upper_bound w u 0) with h0 | h0
          · exact valuation_permutation_bound_derivation.valuation_bound_under_permutation hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_e_eq_zero⟩) h_k_exists
          · exact valuation_permutation_bound_derivation.bracket_valuation_normalized_bounds hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, h_e_eq_zero⟩) h_k_exists
    · rw [bounded_height_framework.valuation_dichotomy_main.total_rank_sum, dif_neg hz]
      rcases eq_or_lt_of_le (valuation_permutation_bound_derivation.max_valuation_upper_bound w u 0) with h0 | h0
      · exact valuation_permutation_bound_derivation.difference_of_solutions_valuation_bound hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_k_exists
      · exact valuation_permutation_bound_derivation.perm_diff_bound_general hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE h_k_exists

end bounded_height_framework.valuation_dichotomy_main
