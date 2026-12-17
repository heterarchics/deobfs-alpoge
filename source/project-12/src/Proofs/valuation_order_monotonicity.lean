import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField


namespace valuation_order_monotonicity_2

def derivation_quotient_expr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem valuation_inequality_valuation_order_monotonicity_3 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ')
    (hle : γ ≤ γ') : valuation_int_part γ' ≤ valuation_int_part γ := by
  unfold log_cubed_bound at hl
  unfold valuation_int_part
  rw [dif_neg h0] at hl ⊢
  rw [dif_neg h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem valuation_equality_implies_element_equality {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ')
    (ho : valuation_int_part γ = valuation_int_part γ') : γ = γ' := by
  unfold log_cubed_bound at hl
  unfold valuation_int_part at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem valuation_bound_equality_valuation_order_monotonicity_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.base_valuation g) : ∀ d, S.w d g = S.base_valuation g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have quadratic_form_real_part_nonnegativity : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ valuation_int_part (S.w e g) := by
    intro e
    have := valuation_inequality_valuation_order_monotonicity_3 (hn e) quadratic_form_real_part_nonnegativity (S.size e g) (h e)
    rw [S.valuation_int_zero g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => valuation_int_part (S.w e g) := S.fin g
  have house_zero_eq_zero_house_function_and_theta_polynomials : valuation_int_part (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact valuation_equality_implies_element_equality (hn d) quadratic_form_real_part_nonnegativity (S.size d g) (by rw [house_zero_eq_zero_house_function_and_theta_polynomials, S.valuation_int_zero g])

theorem negative_valuation_bound {γ : Γ} (h : log_cubed_bound γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [log_cubed_bound] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : log_cubed_bound (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [log_cubed_bound, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem zero_valuation_inequality {γ : Γ} (h0 : γ ≠ 0) (specialized_chart_implication : valuation_int_part γ = 0) (h : γ < 1) : log_cubed_bound γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : log_cubed_bound (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [log_cubed_bound, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : valuation_int_part (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [valuation_int_part, h0]
    rw [e] at specialized_chart_implication
    exact neg_eq_zero.mp specialized_chart_implication
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem valuation_strict_monotonicity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y : F} (h : S.base_valuation x < S.base_valuation y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.base_valuation y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have h_directed : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using h_directed
  have hg : S.base_valuation (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.base_valuation (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := zero_valuation_inequality hg0 (S.valuation_int_zero _) hg
  rw [← S.size d] at hlg
  have hd := negative_valuation_bound hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ h_directed).mp hd

theorem max_valuation_formula {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_sup
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem valuation_product_bound_valuation_order_monotonicity_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : term_qmmesj S.base_valuation c < 1) :
    term_qmmesj (S.w d) c < 1 ∧ term_qmmesj (S.w d) (swap_last_two c) = 1 := by
  have valuation_bound_submodule_2 : 0 < norm_sup S.base_valuation c := by
    rw [max_valuation_formula]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have height_zero_one_bound : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < max (S.base_valuation (c 2)) (S.base_valuation (c 3)) := by
    have h : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < norm_sup S.base_valuation c := (div_lt_one₀ valuation_bound_submodule_2).mp hem
    rw [max_valuation_formula] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, h_degree_bound⟩ : ∃ j, S.base_valuation (c j) = max (S.base_valuation (c 2)) (S.base_valuation (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.base_valuation (c 2)) (S.base_valuation (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have moller_character_formula := valuation_strict_monotonicity S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) height_zero_one_bound)
  have moller_column_decomposition := valuation_strict_monotonicity S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) height_zero_one_bound)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt moller_character_formula moller_column_decomposition) (h_degree_bound _)
  have h_det_nonzero : norm_sup (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [max_valuation_formula, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold term_qmmesj
    rw [h_det_nonzero]
    exact (div_lt_one₀ hpos).mpr hlt
  · have norm_sup_smooth_eq : norm_sup (S.w d) (swap_last_two c) = norm_sup (S.w d) c := by
      rw [max_valuation_formula, max_valuation_formula (S.w d) c, max_comm]
      simp [swap_last_two]
    unfold term_qmmesj
    rw [norm_sup_smooth_eq, h_det_nonzero]
    simp only [swap_last_two]
    exact div_self hpos.ne'


theorem derivation_valuation_bound_step (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (i : Fin 3) (s : Bool)
    (hs : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (conditional_swap s (flat_case_split (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (conditional_swap s' (flat_case_split (algebraMap K F z) i a)) ∧
      case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) =
        def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s' (flat_case_split (algebraMap K F z) i a)) ∧
      case_split_companion_value D (S.w d) (S.δ d) a (algebraMap K F z) =
        conditional_bound_or_sup D (S.w d) (S.δ d) (conditional_swap s' (flat_case_split (algebraMap K F z) i a)) ∧
      (term_qmmesj S.base_valuation (conditional_swap s (flat_case_split (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.base_valuation 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := valuation_strict_monotonicity S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, lift_zeros_mod_nilpotent, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, lift_zeros_mod_nilpotent, fun hem => ?_⟩
  by_contra kernel_nonzero_3
  have hacc : ∀ b : Fin 4 → F, swap_last_two (swap_last_two b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have pointwise_eq_hyp : conditional_swap s' (flat_case_split (algebraMap K F z) i a) =
      swap_last_two (conditional_swap s (flat_case_split (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [conditional_swap, hacc] at kernel_nonzero_3 ⊢
  have h_solution_exists := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) hw0 S.alpha_idempotent_on_projection hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := valuation_product_bound_valuation_order_monotonicity_3 S d (conditional_swap s (flat_case_split (algebraMap K F z) i a)) h_solution_exists.ne hem
  have hR : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (swap_last_two (conditional_swap s (flat_case_split (algebraMap K F z) i a))) := by
    rw [← pointwise_eq_hyp]; exact hs'
  unfold def_valuation_family_main_theorem_9 at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem lex_val_of_multiplicative (u : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold log_cubed_bound; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem neg_lex_order_of_multiplicative (u : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold valuation_int_part; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem lt_of_val_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [lex_val_of_multiplicative, lex_val_of_multiplicative] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem val_le_of_le_valuation_order_monotonicity_3_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [lex_val_of_multiplicative, lex_val_of_multiplicative]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem val_strict_lt_of_same_order_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : valuation_int_part x = valuation_int_part y) (h : x < y) :
    log_cubed_bound x < log_cubed_bound y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [lex_val_of_multiplicative, lex_val_of_multiplicative]
  rw [neg_lex_order_of_multiplicative, neg_lex_order_of_multiplicative, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem val_mul_valuation_order_monotonicity_3_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, lex_val_of_multiplicative, lex_val_of_multiplicative, lex_val_of_multiplicative,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem val_pow_valuation_order_monotonicity_3 {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, lex_val_of_multiplicative]
    rfl
  | succ n ih =>
    rw [pow_succ, val_mul_valuation_order_monotonicity_3_2 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem val_max {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (max x y) = max (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (val_le_of_le_valuation_order_monotonicity_3_2 hx hy h)]
  · rw [max_eq_left h, max_eq_left (val_le_of_le_valuation_order_monotonicity_3_2 hy hx h)]

theorem val_min {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (min x y) = min (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (val_le_of_le_valuation_order_monotonicity_3_2 hx hy h)]
  · rw [min_eq_right h, min_eq_right (val_le_of_le_valuation_order_monotonicity_3_2 hy hx h)]

theorem min_max_val_positive {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem o_lt_pow8_iff_val_lt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    term_ajacic w b < min_pair_ratio w b ^ 8 ↔
      w (diff_eighth_powers b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < norm_sup w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold term_ajacic min_pair_ratio
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem val_min_max_commute {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    log_cubed_bound (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (log_cubed_bound (w (b 0))) (log_cubed_bound (w (b 1)))) (max (log_cubed_bound (w (b 2))) (log_cubed_bound (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [val_min, val_max (h 0) (h 1), val_max (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem derivation_preserves_o_lt_pow8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : term_ajacic S.base_valuation b < min_pair_ratio S.base_valuation b ^ 8)
    (d : S.Dir) : term_ajacic (S.w d) b < min_pair_ratio (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (min_max_val_positive w b hb))
  rw [o_lt_pow8_iff_val_lt _ b hb] at h ⊢
  by_cases hbe : diff_eighth_powers b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.base_valuation (diff_eighth_powers b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (diff_eighth_powers b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.base_valuation (b 0)) (S.base_valuation (b 1))) (max (S.base_valuation (b 2)) (S.base_valuation (b 3))) =
      S.base_valuation (b i) := by
    rcases max_choice (S.base_valuation (b 0)) (S.base_valuation (b 1)) with h1 | h1 <;>
    rcases max_choice (S.base_valuation (b 2)) (S.base_valuation (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.base_valuation (b 0)) (S.base_valuation (b 1))) (max (S.base_valuation (b 2)) (S.base_valuation (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : valuation_int_part (S.base_valuation (diff_eighth_powers b)) =
      valuation_int_part (min (max (S.base_valuation (b 0)) (S.base_valuation (b 1))) (max (S.base_valuation (b 2)) (S.base_valuation (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.valuation_int_zero, S.valuation_int_zero]
  have omega1_relation : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (min_max_val_positive w b hb)
  have hl := val_strict_lt_of_same_order_lt h0 (hM _) ho h
  apply lt_of_val_lt hd (hM _)
  rw [val_pow_valuation_order_monotonicity_3 (omega1_relation _), val_min_max_commute _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem lt_of_val_lt_gamma {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [log_cubed_bound, log_cubed_bound, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem val_strict_lt_of_same_order_gamma {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = valuation_int_part γ')
    (hlt : γ < γ') : log_cubed_bound γ < log_cubed_bound γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [valuation_int_part, valuation_int_part, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [log_cubed_bound, log_cubed_bound, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem valuation_strict_order_from_primary {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.base_valuation x < S.base_valuation y) (d : S.Dir) : S.w d x < S.w d y := by
  apply lt_of_val_lt_gamma ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact val_strict_lt_of_same_order_gamma (S.base_valuation.ne_zero_iff.mpr hx) (S.base_valuation.ne_zero_iff.mpr hy)
    ((S.valuation_int_zero x).trans (S.valuation_int_zero y).symm) h

theorem valuation_eighth_power_sum_constraint_valuation_order_monotonicity_3 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le' (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le' (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have z_sub_x_ne_zero : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_right z_sub_x_ne_zero, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have z_sub_x_ne_zero : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_left z_sub_x_ne_zero, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem valuation_eighth_power_sum_directional {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : term_qmmesj S.base_valuation c < 1) (d : S.Dir) :
    S.w d (c 3) = norm_sup (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.base_valuation (c j) ≠ 0 := fun j => S.base_valuation.ne_zero_iff.mpr (hc j)
  have hnA : 0 < norm_sup S.base_valuation c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.base_valuation (c i)) (Finset.mem_univ 3))
  have hm : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < norm_sup S.base_valuation c := by
    have h := hem
    rw [term_qmmesj] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : norm_sup S.base_valuation c ≤
      max (max (S.base_valuation (c 0)) (S.base_valuation (c 1))) (max (S.base_valuation (c 2)) (S.base_valuation (c 3))) := by
    unfold norm_sup
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.base_valuation (c 0)) (S.base_valuation (c 1)) < max (S.base_valuation (c 2)) (S.base_valuation (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.base_valuation (c 0)) (S.base_valuation (c 1))) (max (S.base_valuation (c 2)) (S.base_valuation (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := valuation_eighth_power_sum_constraint_valuation_order_monotonicity_3 S.base_valuation c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have relative_measure_of_cell_submodule : S.w d (c 0) < S.w d (c 3) :=
    valuation_strict_order_from_primary S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    valuation_strict_order_from_primary S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := valuation_eighth_power_sum_constraint_valuation_order_monotonicity_3 (S.w d) c heq (lt_of_lt_of_le relative_measure_of_cell_submodule (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact relative_measure_of_cell_submodule.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem gamma_nonzero_is_multiplicative_lex {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem w_component_first_of_lex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold log_cubed_bound
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w_component_second_of_lex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w_multiplicative {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' := by
  obtain ⟨u, rfl⟩ := gamma_nonzero_is_multiplicative_lex h
  obtain ⟨v, rfl⟩ := gamma_nonzero_is_multiplicative_lex h'
  rw [← WithZero.coe_mul, w_component_first_of_lex, w_component_first_of_lex, w_component_first_of_lex,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem w_inverse {γ : Γ} (h : γ ≠ 0) : log_cubed_bound γ⁻¹ = -log_cubed_bound γ := by
  obtain ⟨u, rfl⟩ := gamma_nonzero_is_multiplicative_lex h
  rw [← WithZero.coe_inv, w_component_first_of_lex, w_component_first_of_lex, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem w_division {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ / γ') = log_cubed_bound γ - log_cubed_bound γ' := by
  rw [div_eq_mul_inv, w_multiplicative h (inv_ne_zero h'), w_inverse h',
    sub_eq_add_neg]

theorem w_nat_pow {γ : Γ} (h : γ ≠ 0) (n : ℕ) : log_cubed_bound (γ ^ n) = n * log_cubed_bound γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, w_component_first_of_lex]
    rfl
  | succ n ih =>
    rw [pow_succ, w_multiplicative (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem w_monotone {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    log_cubed_bound γ ≤ log_cubed_bound γ' := by
  obtain ⟨u, rfl⟩ := gamma_nonzero_is_multiplicative_lex h
  obtain ⟨v, rfl⟩ := gamma_nonzero_is_multiplicative_lex h'
  rw [w_component_first_of_lex, w_component_first_of_lex]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem w_strict_monotone {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := gamma_nonzero_is_multiplicative_lex h
  obtain ⟨v, rfl⟩ := gamma_nonzero_is_multiplicative_lex h'
  rw [w_component_first_of_lex, w_component_first_of_lex] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem w_strict_mono_same_second_component {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = valuation_int_part γ')
    (hl : γ < γ') : log_cubed_bound γ < log_cubed_bound γ' := by
  obtain ⟨u, rfl⟩ := gamma_nonzero_is_multiplicative_lex h
  obtain ⟨v, rfl⟩ := gamma_nonzero_is_multiplicative_lex h'
  rw [w_component_first_of_lex, w_component_first_of_lex]
  rw [w_component_second_of_lex, w_component_second_of_lex, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem w_preserves_max {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (max γ γ') = max (log_cubed_bound γ) (log_cubed_bound γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (w_monotone h h' hl)]
  · rw [max_eq_left hl, max_eq_left (w_monotone h' h hl)]

theorem w_preserves_min {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (min γ γ') = min (log_cubed_bound γ) (log_cubed_bound γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (w_monotone h h' hl)]
  · rw [min_eq_right hl, min_eq_right (w_monotone h' h hl)]

theorem log_cubed_bound_at_one_is_zero_valuation_order_monotonicity_3 : log_cubed_bound (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w_component_first_of_lex]
  rfl

theorem valuation_one_eq_zero_valuation_order_monotonicity_3 : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w_component_second_of_lex]
  rfl

theorem valuation_mul_additive_valuation_order_monotonicity_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    valuation_int_part (γ * γ') = valuation_int_part γ + valuation_int_part γ' := by
  obtain ⟨u, rfl⟩ := gamma_nonzero_is_multiplicative_lex h
  obtain ⟨v, rfl⟩ := gamma_nonzero_is_multiplicative_lex h'
  rw [← WithZero.coe_mul, w_component_second_of_lex, w_component_second_of_lex, w_component_second_of_lex,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem valuation_inv_neg_valuation_order_monotonicity_3 {γ : Γ} (h : γ ≠ 0) : valuation_int_part γ⁻¹ = -valuation_int_part γ := by
  obtain ⟨u, rfl⟩ := gamma_nonzero_is_multiplicative_lex h
  rw [← WithZero.coe_inv, w_component_second_of_lex, w_component_second_of_lex, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem valuation_div_zero_valuation_order_monotonicity_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = 0)
    (ho' : valuation_int_part γ' = 0) : valuation_int_part (γ / γ') = 0 := by
  rw [div_eq_mul_inv, valuation_mul_additive_valuation_order_monotonicity_3 h (inv_ne_zero h'), valuation_inv_neg_valuation_order_monotonicity_3 h', ho, ho']
  rfl

theorem valuation_pow_zero {γ : Γ} (h : γ ≠ 0) (ho : valuation_int_part γ = 0) (n : ℕ) : valuation_int_part (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, valuation_one_eq_zero_valuation_order_monotonicity_3]
  | succ n ih => rw [pow_succ, valuation_mul_additive_valuation_order_monotonicity_3 (pow_ne_zero n h) h, ih, ho]; rfl

theorem valuation_max_zero {γ γ' : Γ} (ho : valuation_int_part γ = 0) (ho' : valuation_int_part γ' = 0) :
    valuation_int_part (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem valuation_min_zero {γ γ' : Γ} (ho : valuation_int_part γ = 0) (ho' : valuation_int_part γ' = 0) :
    valuation_int_part (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem max_ne_zero_of_ne_zero {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem min_ne_zero_of_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem valuation_mul_additive_field {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : log_cubed_bound (w (x * y)) = log_cubed_bound (w x) + log_cubed_bound (w y) := by
  rw [map_mul, w_multiplicative ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem valuation_div_subtractive_field {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : log_cubed_bound (w (x / y)) = log_cubed_bound (w x) - log_cubed_bound (w y) := by
  rw [map_div₀, w_division ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem valuation_pow_linear_field {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : log_cubed_bound (w (x ^ n)) = n * log_cubed_bound (w x) := by
  rw [map_pow, w_nat_pow ((Valuation.ne_zero_iff w).2 hx)]

theorem eq_max_four {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_sup
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]
  try rfl

theorem invariant_under_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w (swap_last_two c) = norm_sup w c := by
  rw [eq_max_four, eq_max_four]
  exact max_comm _ _

theorem derivation_pow_eight {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  try ring

theorem derivation_quotient_eq_lam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam pairwise_wronskian
  field_simp
  try ring

theorem log_deriv_ratio_c1_c3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * pairwise_wronskian D c 1 0 / (c 1 * diff_eighth_powers c)) + 2 ^ 3 * (pairwise_wronskian D c 3 1 / (c 1 * c 3)) := by
  unfold diff_eighth_powers
  rw [Derivation.leibniz_div, map_sub, derivation_pow_eight, derivation_pow_eight,
    derivation_pow_eight]
  simp only [smul_eq_mul]
  unfold pairwise_wronskian
  field_simp
  try ring

theorem log_deriv_ratio_c2_c3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : diff_eighth_powers c ≠ 0) :
    D (diff_eighth_powers c / c 3 ^ 8) / (diff_eighth_powers c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * pairwise_wronskian D c 3 2 / (c 3 * diff_eighth_powers c) := by
  have e : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, derivation_pow_eight, derivation_pow_eight]
  simp only [smul_eq_mul]
  unfold pairwise_wronskian
  field_simp
  try ring

theorem symbol_difference_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  try ring

theorem valuation_bound_ex_over_x {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem valuation_bounds_existence_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (h2 : (2 : F) ≠ 0) (exists_lift_with_decomposition : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : diff_eighth_powers c ≠ 0) (hp : pairwise_wronskian D c 0 1 ≠ 0) (hp' : pairwise_wronskian D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : def_valuation_family_main_theorem_9 D w δ c) (hz : def_valuation_family_main_theorem_10 D w δ c = X ^ 2) (hI : term_ajacic w c < min_pair_ratio w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (pairwise_wronskian D c i j) ≤ E) ∧
      max (log_cubed_bound (w (pairwise_wronskian D c 0 1))) (log_cubed_bound (w (pairwise_wronskian D c 2 3))) + log_cubed_bound E - 4 * log_cubed_bound (norm_sup w c) ≤ log_cubed_bound X ∧
      2 * log_cubed_bound E + log_cubed_bound (w (diff_eighth_powers c)) - 6 * log_cubed_bound (norm_sup w c) -
        6 * min (max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1)))) (max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3)))) <
        log_cubed_bound X ∧
      log_cubed_bound (w (diff_eighth_powers c)) <
        8 * min (max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1)))) (max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3)))) := by
  have boolean_component_weight : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) :=
    ⟨_, rfl⟩
  have h_e_bounded : ∀ i j, w (pairwise_wronskian D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_e_eq_zero : E ≠ 0 := by
    intro h
    have := h_e_bounded 0 1
    rw [h] at this
    exact boolean_component_weight hp (le_antisymm this zero_le)
  have omega1_relation : max (w (c 0)) (w (c 1)) ≠ 0 := max_ne_zero_of_ne_zero (boolean_component_weight (hc 0))
  have valuation_bound_submodule_2 : max (w (c 2)) (w (c 3)) ≠ 0 := max_ne_zero_of_ne_zero (boolean_component_weight (hc 2))
  have log_cubed_max_eq : log_cubed_bound (max (w (c 0)) (w (c 1))) = max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1))) :=
    w_preserves_max (boolean_component_weight (hc 0)) (boolean_component_weight (hc 1))
  have h_log_cubed_eq_10 : log_cubed_bound (max (w (c 2)) (w (c 3))) = max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3))) :=
    w_preserves_max (boolean_component_weight (hc 2)) (boolean_component_weight (hc 3))
  have finite_prod_swap : valuation_int_part (max (w (c 0)) (w (c 1))) = 0 := valuation_max_zero (specialized_chart_implication _) (specialized_chart_implication _)
  have is_open_n : valuation_int_part (max (w (c 2)) (w (c 3))) = 0 := valuation_max_zero (specialized_chart_implication _) (specialized_chart_implication _)
  have hT : norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    eq_max_four w c
  have valuation_subring_integral_2 : norm_sup w c ≠ 0 := by rw [hT]; exact max_ne_zero_of_ne_zero omega1_relation
  have h_is_open_t : valuation_int_part (norm_sup w c) = 0 := by rw [hT]; exact valuation_max_zero finite_prod_swap is_open_n
  have log_cubed_sup_bound : log_cubed_bound (norm_sup w c) = max (max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1))))
      (max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3)))) := by
    rw [hT, w_preserves_max omega1_relation valuation_bound_submodule_2, log_cubed_max_eq, h_log_cubed_eq_10]
  have h_pow_pos_2 : pair_sup D w c ≠ 0 := by
    unfold pair_sup; rw [← hE]; exact div_ne_zero h_e_eq_zero (pow_ne_zero _ valuation_subring_integral_2)
  have hep : log_cubed_bound (pair_sup D w c) = log_cubed_bound E - 2 * log_cubed_bound (norm_sup w c) := by
    unfold pair_sup
    rw [← hE, w_division h_e_eq_zero (pow_ne_zero _ valuation_subring_integral_2), w_nat_pow valuation_subring_integral_2]
    push_cast; ring
  have n_small_m_ne_zero : cross_pair_norm D w c ≠ 0 := by
    unfold cross_pair_norm; exact div_ne_zero (max_ne_zero_of_ne_zero (boolean_component_weight hp)) (pow_ne_zero _ valuation_subring_integral_2)
  have hnn : log_cubed_bound (cross_pair_norm D w c) =
      max (log_cubed_bound (w (pairwise_wronskian D c 0 1))) (log_cubed_bound (w (pairwise_wronskian D c 2 3))) - 2 * log_cubed_bound (norm_sup w c) := by
    unfold cross_pair_norm
    rw [w_division (max_ne_zero_of_ne_zero (boolean_component_weight hp)) (pow_ne_zero _ valuation_subring_integral_2),
      w_preserves_max (boolean_component_weight hp) (boolean_component_weight hp'), w_nat_pow valuation_subring_integral_2]
    push_cast; ring
  have hnab_bound : term_ajacic w c ≠ 0 := by unfold term_ajacic; exact div_ne_zero (boolean_component_weight hbe) (pow_ne_zero _ valuation_subring_integral_2)
  have hnb : log_cubed_bound (term_ajacic w c) = log_cubed_bound (w (diff_eighth_powers c)) - 8 * log_cubed_bound (norm_sup w c) := by
    unfold term_ajacic
    rw [w_division (boolean_component_weight hbe) (pow_ne_zero _ valuation_subring_integral_2), w_nat_pow valuation_subring_integral_2]
    push_cast; ring
  have valuation_int_zero_2 : valuation_int_part (term_ajacic w c) = 0 := by
    unfold term_ajacic
    exact valuation_div_zero_valuation_order_monotonicity_3 (boolean_component_weight hbe) (pow_ne_zero _ valuation_subring_integral_2) (specialized_chart_implication _)
      (valuation_pow_zero valuation_subring_integral_2 h_is_open_t _)
  have h_sc_ne_zero : min_pair_ratio w c ≠ 0 := by
    unfold min_pair_ratio; exact div_ne_zero (min_ne_zero_of_ne_zero omega1_relation valuation_bound_submodule_2) valuation_subring_integral_2
  have h_val_zero : valuation_int_part (min_pair_ratio w c) = 0 := by
    unfold min_pair_ratio
    exact valuation_div_zero_valuation_order_monotonicity_3 (min_ne_zero_of_ne_zero omega1_relation valuation_bound_submodule_2) valuation_subring_integral_2
      (valuation_min_zero finite_prod_swap is_open_n) h_is_open_t
  have eval2_homogeneous_scaling_compatible_embedding_lifting : log_cubed_bound (min_pair_ratio w c) = min (max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1))))
      (max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3)))) - log_cubed_bound (norm_sup w c) := by
    unfold min_pair_ratio
    rw [w_division (min_ne_zero_of_ne_zero omega1_relation valuation_bound_submodule_2) valuation_subring_integral_2,
      w_preserves_min omega1_relation valuation_bound_submodule_2, log_cubed_max_eq, h_log_cubed_eq_10]
  have h_pow_ne_zero_3 : term_qmmesj w c ≠ 0 := by unfold term_qmmesj; exact div_ne_zero omega1_relation valuation_subring_integral_2
  have h_valuation_zero_6 : valuation_int_part (term_qmmesj w c) = 0 := by unfold term_qmmesj; exact valuation_div_zero_valuation_order_monotonicity_3 omega1_relation valuation_subring_integral_2 finite_prod_swap h_is_open_t
  have log_cubed_bound_eq_2 : log_cubed_bound (term_qmmesj w c) = max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1))) - log_cubed_bound (norm_sup w c) := by
    unfold term_qmmesj; rw [w_division omega1_relation valuation_subring_integral_2, log_cubed_max_eq]
  have hem : log_cubed_bound (term_qmmesj w c) = log_cubed_bound (min_pair_ratio w c) := by
    unfold def_valuation_family_main_theorem_9 at hR
    split_ifs at hR with h
    · have h1 := w_strict_mono_same_second_component h_pow_ne_zero_3 one_ne_zero (by rw [h_valuation_zero_6, valuation_one_eq_zero_valuation_order_monotonicity_3]) h
      rw [log_cubed_bound_at_one_is_zero_valuation_order_monotonicity_3, log_cubed_bound_eq_2, log_cubed_sup_bound] at h1
      rw [log_cubed_bound_eq_2, eval2_homogeneous_scaling_compatible_embedding_lifting, log_cubed_sup_bound]
      rcases le_total (max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1))))
        (max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ term_qmmesj w c := not_lt.1 h
      have h_coeff_eq_9 := w_monotone one_ne_zero h_pow_ne_zero_3 h1
      rw [log_cubed_bound_at_one_is_zero_valuation_order_monotonicity_3, log_cubed_bound_eq_2, log_cubed_sup_bound] at h_coeff_eq_9
      have h_remainder_2 : term_qmmesj w (swap_last_two c) = max (w (c 2)) (w (c 3)) / norm_sup w c := by
        unfold term_qmmesj; rw [invariant_under_valuation_order_monotonicity_3]; rfl
      have h3 := congrArg log_cubed_bound (hR.1)
      rw [h_remainder_2, log_cubed_bound_at_one_is_zero_valuation_order_monotonicity_3, w_division valuation_bound_submodule_2 valuation_subring_integral_2, h_log_cubed_eq_10, log_cubed_sup_bound] at h3
      rw [log_cubed_bound_eq_2, eval2_homogeneous_scaling_compatible_embedding_lifting, log_cubed_sup_bound]
      have hAB : max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1))) ≤ max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3))) := by
        have := le_max_left (max (log_cubed_bound (w (c 0))) (log_cubed_bound (w (c 1))))
          (max (log_cubed_bound (w (c 2))) (log_cubed_bound (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have h_log_height_nonneg_3 : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have padic_val_bound : (cross_pair_norm D w c * pair_sup D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_left _ _)
  have h_card_sum : term_hjnnub D w c ≤ X ^ 2 := by
    rw [← hz]; unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_right _ _)
  have choice_I2_lower_bound := w_monotone (pow_ne_zero 2 (mul_ne_zero n_small_m_ne_zero h_pow_pos_2)) h_log_height_nonneg_3 padic_val_bound
  rw [w_nat_pow (mul_ne_zero n_small_m_ne_zero h_pow_pos_2), w_nat_pow hX,
    w_multiplicative n_small_m_ne_zero h_pow_pos_2, hnn, hep] at choice_I2_lower_bound
  have h_lift_decomposition : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact boolean_component_weight (pow_ne_zero _ h2)
  have h_log_cubed_neg_5 : log_cubed_bound (w 2) < 0 := by
    have := w_strict_mono_same_second_component (boolean_component_weight h2) one_ne_zero (by rw [specialized_chart_implication, valuation_one_eq_zero_valuation_order_monotonicity_3]) exists_lift_with_decomposition
    rwa [log_cubed_bound_at_one_is_zero_valuation_order_monotonicity_3] at this
  have h_log_cubed_eq_6 : log_cubed_bound (w 4) = 2 * log_cubed_bound (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, valuation_pow_linear_field w h2]; push_cast; ring
  have zero_character_bounded_denominator : w 4 * term_qmmesj w c ^ 8 ≠ 0 := mul_ne_zero h_lift_decomposition (pow_ne_zero _ h_pow_ne_zero_3)
  have hI' := w_strict_mono_same_second_component hnab_bound (pow_ne_zero 8 h_sc_ne_zero)
    (by rw [valuation_int_zero_2, valuation_pow_zero h_sc_ne_zero h_val_zero]) hI
  rw [w_nat_pow h_sc_ne_zero] at hI'
  push_cast at hI'
  have h_deriv_on_ratfunc : log_cubed_bound (max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8)) < 8 * log_cubed_bound (min_pair_ratio w c) := by
    rw [w_preserves_max hnab_bound zero_character_bounded_denominator, w_multiplicative h_lift_decomposition (pow_ne_zero _ h_pow_ne_zero_3),
      w_nat_pow h_pow_ne_zero_3, hem, h_log_cubed_eq_6]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : term_hjnnub D w c ≠ 0 := by
    unfold term_hjnnub
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound))
      (mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3) (max_ne_zero_of_ne_zero hnab_bound))
  have choice_alpha_exponential_bound := w_monotone hp0 h_log_height_nonneg_3 h_card_sum
  unfold term_hjnnub at choice_alpha_exponential_bound
  rw [w_division (mul_ne_zero (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound))
      (mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3) (max_ne_zero_of_ne_zero hnab_bound)),
    w_multiplicative (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound),
    w_multiplicative (pow_ne_zero _ h_pow_ne_zero_3) (max_ne_zero_of_ne_zero hnab_bound),
    w_nat_pow h_pow_pos_2, w_nat_pow hnab_bound, w_nat_pow h_pow_ne_zero_3,
    w_nat_pow hX, hem, hep, hnb] at choice_alpha_exponential_bound
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at h_deriv_on_ratfunc hI'
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at choice_alpha_exponential_bound
  rw [hnb] at hI'
  push_cast at choice_I2_lower_bound choice_alpha_exponential_bound
  refine ⟨E, h_e_eq_zero, h_e_bounded, by linarith, by linarith, by linarith⟩

theorem dir_difference_valuation_bound_valuation_order_monotonicity_3 (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (term_kkkmqk : normalization_structure D S.base_valuation S.δ0 b X)
    (hI : term_ajacic S.base_valuation b < min_pair_ratio S.base_valuation b ^ 8) (d : S.Dir) :
    S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have sub_equiv_inductive_4 : sub_equiv_inductive D b := by
    rw [hb]; exact (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) exists_lift_with_decomposition S.alpha_idempotent_on_projection hz' ha (i, false)).1
  obtain ⟨heq, kernel_nonzero_3, hoff, norm_bound_exp⟩ := sub_equiv_inductive_4
  have hbe : diff_eighth_powers b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have h_subset_orbit : valuation_int_part X = 0 := htop.1.2.1
  have boolean_component_weight : ∀ {x : F}, x ≠ 0 → S.base_valuation x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have specialized_chart_implication := S.valuation_int_zero
  have h_log_cubed_neg_5 : log_cubed_bound (S.base_valuation 2) < 0 := by
    have := w_strict_mono_same_second_component (boolean_component_weight h2) one_ne_zero (by rw [specialized_chart_implication, valuation_one_eq_zero_valuation_order_monotonicity_3]) exists_lift_with_decomposition
    rwa [log_cubed_bound_at_one_is_zero_valuation_order_monotonicity_3] at this
  have directed_by_r : ∃ E : Γ, E ≠ 0 ∧ S.base_valuation (pairwise_wronskian D b 3 1) ≤ E ∧
      max (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 0 1))) (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 2 3))) + log_cubed_bound E - 4 * log_cubed_bound (norm_sup S.base_valuation b) ≤
        log_cubed_bound X ∧
      2 * log_cubed_bound E + log_cubed_bound (S.base_valuation (diff_eighth_powers b)) - 6 * log_cubed_bound (norm_sup S.base_valuation b) -
        6 * min (max (log_cubed_bound (S.base_valuation (b 0))) (log_cubed_bound (S.base_valuation (b 1))))
          (max (log_cubed_bound (S.base_valuation (b 2))) (log_cubed_bound (S.base_valuation (b 3)))) < log_cubed_bound X ∧
      log_cubed_bound (S.base_valuation (diff_eighth_powers b)) < 8 * min (max (log_cubed_bound (S.base_valuation (b 0))) (log_cubed_bound (S.base_valuation (b 1))))
                       (max (log_cubed_bound (S.base_valuation (b 2))) (log_cubed_bound (S.base_valuation (b 3)))) := by
    obtain ⟨s, hRs, h_coeff_bounded_2, -⟩ := term_kkkmqk.1
    cases s
    · obtain ⟨E, h_e_eq_zero, h_e_bounded, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := valuation_bounds_existence_2 D S.base_valuation S.δ0 b X specialized_chart_implication h2 exists_lift_with_decomposition kernel_nonzero_3 hbe
        (norm_bound_exp 0 1 (by decide)) (norm_bound_exp 2 3 (by decide)) hX hRs h_coeff_bounded_2 hI
      exact ⟨E, h_e_eq_zero, h_e_bounded 3 1, c1, c2, matrix_divisibility_implies_subspace_preservation⟩
    · have h_index_eq_2 : diff_eighth_powers (swap_last_two b) = diff_eighth_powers b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have h_count_eq : term_ajacic S.base_valuation (swap_last_two b) = term_ajacic S.base_valuation b := by
        unfold term_ajacic; rw [h_index_eq_2, invariant_under_valuation_order_monotonicity_3]
      have h_div_pow_eq : min_pair_ratio S.base_valuation (swap_last_two b) = min_pair_ratio S.base_valuation b := by
        unfold min_pair_ratio; rw [invariant_under_valuation_order_monotonicity_3, min_comm]; rfl
      obtain ⟨E, h_e_eq_zero, h_e_bounded, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := valuation_bounds_existence_2 D S.base_valuation S.δ0 (swap_last_two b) X specialized_chart_implication h2
        exists_lift_with_decomposition (fun j => by fin_cases j <;> exact kernel_nonzero_3 _) (h_index_eq_2 ▸ hbe)
        (norm_bound_exp 2 3 (by decide)) (norm_bound_exp 0 1 (by decide)) hX hRs h_coeff_bounded_2
        (by rw [h_count_eq, h_div_pow_eq]; exact hI)
      have e1 : max (log_cubed_bound (S.base_valuation (pairwise_wronskian D (swap_last_two b) 0 1))) (log_cubed_bound (S.base_valuation (pairwise_wronskian D (swap_last_two b) 2 3))) =
          max (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 0 1))) (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 2 3))) := max_comm _ _
      have e2 : min (max (log_cubed_bound (S.base_valuation (swap_last_two b 0))) (log_cubed_bound (S.base_valuation (swap_last_two b 1))))
          (max (log_cubed_bound (S.base_valuation (swap_last_two b 2))) (log_cubed_bound (S.base_valuation (swap_last_two b 3)))) =
          min (max (log_cubed_bound (S.base_valuation (b 0))) (log_cubed_bound (S.base_valuation (b 1))))
            (max (log_cubed_bound (S.base_valuation (b 2))) (log_cubed_bound (S.base_valuation (b 3)))) := min_comm _ _
      rw [e1, invariant_under_valuation_order_monotonicity_3] at c1
      rw [e2, invariant_under_valuation_order_monotonicity_3, h_index_eq_2] at c2
      rw [e2, h_index_eq_2] at matrix_divisibility_implies_subspace_preservation
      exact ⟨E, h_e_eq_zero, h_e_bounded 1 3, c1, c2, matrix_divisibility_implies_subspace_preservation⟩
  obtain ⟨E, h_e_eq_zero, h_subspace_preserved, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := directed_by_r
  have h_log_cubed_eq_7 : log_cubed_bound (S.base_valuation (b 0)) = log_cubed_bound (S.base_valuation (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.base_valuation (b 0 ^ 8) < S.base_valuation (b 1 ^ 8) :=
        w_strict_monotone (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 0))) (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 1)))
          (by rw [valuation_pow_linear_field _ (kernel_nonzero_3 0), valuation_pow_linear_field _ (kernel_nonzero_3 1)]; push_cast
              linarith)
      have e := congrArg log_cubed_bound (Valuation.map_sub_eq_of_lt_right S.base_valuation hw)
      rw [valuation_pow_linear_field _ (kernel_nonzero_3 1)] at e
      push_cast at e
      have hm := min_le_left (max (log_cubed_bound (S.base_valuation (b 0))) (log_cubed_bound (S.base_valuation (b 1))))
        (max (log_cubed_bound (S.base_valuation (b 2))) (log_cubed_bound (S.base_valuation (b 3))))
      have h_deriv_on_ratfunc := max_eq_right hlt.le
      have : log_cubed_bound (S.base_valuation (diff_eighth_powers b)) = 8 * log_cubed_bound (S.base_valuation (b 1)) := e
      linarith
    · have hw : S.base_valuation (b 1 ^ 8) < S.base_valuation (b 0 ^ 8) :=
        w_strict_monotone (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 1))) (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 0)))
          (by rw [valuation_pow_linear_field _ (kernel_nonzero_3 0), valuation_pow_linear_field _ (kernel_nonzero_3 1)]; push_cast
              linarith)
      have e := congrArg log_cubed_bound (Valuation.map_sub_eq_of_lt_left S.base_valuation hw)
      rw [valuation_pow_linear_field _ (kernel_nonzero_3 0)] at e
      push_cast at e
      have hm := min_le_left (max (log_cubed_bound (S.base_valuation (b 0))) (log_cubed_bound (S.base_valuation (b 1))))
        (max (log_cubed_bound (S.base_valuation (b 2))) (log_cubed_bound (S.base_valuation (b 3))))
      have h_deriv_on_ratfunc := max_eq_left hlt.le
      have : log_cubed_bound (S.base_valuation (diff_eighth_powers b)) = 8 * log_cubed_bound (S.base_valuation (b 0)) := e
      linarith
  have h_index_one_expand : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
  have h_log_cubed_eq_12 : log_cubed_bound (S.base_valuation (b 2)) = log_cubed_bound (S.base_valuation (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.base_valuation (b 2 ^ 8) < S.base_valuation (b 3 ^ 8) :=
        w_strict_monotone (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 2))) (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 3)))
          (by rw [valuation_pow_linear_field _ (kernel_nonzero_3 2), valuation_pow_linear_field _ (kernel_nonzero_3 3)]; push_cast
              linarith)
      have e := congrArg log_cubed_bound (Valuation.map_sub_eq_of_lt_right S.base_valuation hw)
      rw [valuation_pow_linear_field _ (kernel_nonzero_3 3), ← h_index_one_expand] at e
      push_cast at e
      have hm := min_le_right (max (log_cubed_bound (S.base_valuation (b 0))) (log_cubed_bound (S.base_valuation (b 1))))
        (max (log_cubed_bound (S.base_valuation (b 2))) (log_cubed_bound (S.base_valuation (b 3))))
      have h_deriv_on_ratfunc := max_eq_right hlt.le
      linarith
    · have hw : S.base_valuation (b 3 ^ 8) < S.base_valuation (b 2 ^ 8) :=
        w_strict_monotone (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 3))) (boolean_component_weight (pow_ne_zero _ (kernel_nonzero_3 2)))
          (by rw [valuation_pow_linear_field _ (kernel_nonzero_3 2), valuation_pow_linear_field _ (kernel_nonzero_3 3)]; push_cast
              linarith)
      have e := congrArg log_cubed_bound (Valuation.map_sub_eq_of_lt_left S.base_valuation hw)
      rw [valuation_pow_linear_field _ (kernel_nonzero_3 2), ← h_index_one_expand] at e
      push_cast at e
      have hm := min_le_right (max (log_cubed_bound (S.base_valuation (b 0))) (log_cubed_bound (S.base_valuation (b 1))))
        (max (log_cubed_bound (S.base_valuation (b 2))) (log_cubed_bound (S.base_valuation (b 3))))
      have h_deriv_on_ratfunc := max_eq_left hlt.le
      linarith
  have hτ : log_cubed_bound (norm_sup S.base_valuation b) = max (log_cubed_bound (S.base_valuation (b 1))) (log_cubed_bound (S.base_valuation (b 3))) := by
    rw [eq_max_four, w_preserves_max (max_ne_zero_of_ne_zero (boolean_component_weight (kernel_nonzero_3 0)))
      (max_ne_zero_of_ne_zero (boolean_component_weight (kernel_nonzero_3 2))), w_preserves_max (boolean_component_weight (kernel_nonzero_3 0)) (boolean_component_weight (kernel_nonzero_3 1)),
      w_preserves_max (boolean_component_weight (kernel_nonzero_3 2)) (boolean_component_weight (kernel_nonzero_3 3)), h_log_cubed_eq_7, h_log_cubed_eq_12, max_self, max_self]
  rw [h_log_cubed_eq_7, h_log_cubed_eq_12, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (log_cubed_bound (S.base_valuation (b 1))) (log_cubed_bound (S.base_valuation (b 3)))
  have hε : log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 1)) ≤ log_cubed_bound E :=
    w_monotone (boolean_component_weight (norm_bound_exp 3 1 (by decide))) h_e_eq_zero h_subspace_preserved
  have h_prime_cases : log_cubed_bound (S.base_valuation (pairwise_wronskian D b 2 3)) = log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 2)) := by
    rw [show pairwise_wronskian D b 2 3 = -pairwise_wronskian D b 3 2 by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have h_eval_ne_zero_4 : log_cubed_bound (S.base_valuation (pairwise_wronskian D b 1 0)) = log_cubed_bound (S.base_valuation (pairwise_wronskian D b 0 1)) := by
    rw [show pairwise_wronskian D b 1 0 = -pairwise_wronskian D b 0 1 by unfold pairwise_wronskian; ring, Valuation.map_neg]
  have h_lam_nonneg : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (norm_bound_exp 3 1 (by decide)) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have is_homogeneous : log_cubed_bound (S.base_valuation (lam D b)) =
      log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 1)) - log_cubed_bound (S.base_valuation (b 1)) - log_cubed_bound (S.base_valuation (b 3)) := by
    unfold lam
    rw [valuation_div_subtractive_field _ (norm_bound_exp 3 1 (by decide)) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)),
      valuation_mul_additive_field _ (kernel_nonzero_3 1) (kernel_nonzero_3 3)]
    ring
  have hm1 := le_max_left (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 0 1))) (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 2 3)))
  have exponential_inverse_for_level_two := le_max_right (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 0 1))) (log_cubed_bound (S.base_valuation (pairwise_wronskian D b 2 3)))
  have corollary_Q := kernel_nonzero_3 0
  have hb1 := kernel_nonzero_3 1
  have hb2 := kernel_nonzero_3 2
  have h_growth_bound_5 := kernel_nonzero_3 3
  have h_instance_2 := norm_bound_exp 3 1 (by decide)
  have h_mod_three := norm_bound_exp 3 2 (by decide)
  have apply_2 := norm_bound_exp 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.base_valuation (S.δ d x - S.δ0 x - φ * D x) ≤ S.base_valuation 2 * S.base_valuation x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : diff_eighth_powers b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h_growth_bound_5)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_growth_bound_5
  have hdiff : def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b =
      diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (diff_eighth_powers b / b 3 ^ 8) - S.δ0 (diff_eighth_powers b / b 3 ^ 8) - φ * D (diff_eighth_powers b / b 3 ^ 8)) /
          (diff_eighth_powers b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8))) := by
    have e : def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b = diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold def_valuation_family_main_theorem_3; ring
    rw [e, symbol_difference_identity D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have log_bound : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (valuation_bound_ex_over_x _ _ _ _ _ hg (he _)) ?_
      rw [derivation_quotient_eq_lam D b hb1 h_growth_bound_5]
      apply w_strict_monotone (boolean_component_weight (by simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5])) hX
      simp (disch := simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5]) only [valuation_mul_additive_field,
        valuation_div_subtractive_field, valuation_pow_linear_field]
      push_cast
      linarith
    · rcases le_total (log_cubed_bound (S.base_valuation (b 3))) (log_cubed_bound (S.base_valuation (b 1))) with hle | hle
      · have h_max_eq_left := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [log_deriv_ratio_c2_c3 D b h_growth_bound_5 heq hbe]
        refine lt_of_le_of_lt (valuation_bound_ex_over_x _ _ _ _ _ hh (he _)) ?_
        apply w_strict_monotone (boolean_component_weight (by simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5, hb2, h_mod_three])) hX
        simp (disch := simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5, hb2, h_mod_three]) only [valuation_mul_additive_field,
          valuation_div_subtractive_field, valuation_pow_linear_field]
        push_cast
        linarith
      · have h_max_eq_left := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [log_deriv_ratio_c1_c3 D b hb1 h_growth_bound_5 hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (valuation_bound_ex_over_x _ _ _ _ _ hh (he _)) ?_
          apply w_strict_monotone (boolean_component_weight (by simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5, corollary_Q, apply_2])) hX
          simp (disch := simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5, corollary_Q, apply_2]) only
            [valuation_mul_additive_field, valuation_div_subtractive_field, valuation_pow_linear_field]
          push_cast
          linarith
        · refine lt_of_le_of_lt (valuation_bound_ex_over_x _ _ _ _ _ hh (he _)) ?_
          apply w_strict_monotone (boolean_component_weight (by simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5, h_instance_2])) hX
          simp (disch := simp [hbe, h_lam_nonneg, h2, hb1, h_growth_bound_5, h_instance_2]) only
            [valuation_mul_additive_field, valuation_div_subtractive_field, valuation_pow_linear_field]
          push_cast
          linarith
  by_cases moller_character_formula : def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b = 0
  · rw [moller_character_formula, map_zero]; exact zero_lt_iff.2 hX
  · apply w_strict_monotone ((Valuation.ne_zero_iff _).2 moller_character_formula) hX
    rw [S.size]
    exact w_strict_mono_same_second_component (boolean_component_weight moller_character_formula) hX (by rw [specialized_chart_implication, h_subset_orbit]) log_bound

theorem lex_val_first_component (a : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold log_cubed_bound
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem lex_val_second_component_negated (a : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem lex_val_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, lex_val_first_component, lex_val_first_component, lex_val_first_component, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem lex_val_inv {x : Γ} (hx : x ≠ 0) : log_cubed_bound x⁻¹ = -log_cubed_bound x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, lex_val_first_component, lex_val_first_component, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem lex_val_div {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y := by
  rw [div_eq_mul_inv, lex_val_mul hx (inv_ne_zero hy), lex_val_inv hy]; ring

theorem lex_val_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, lex_val_first_component]; simp
  | succ n ih =>
    rw [pow_succ, lex_val_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem lex_val_monotone {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [lex_val_first_component, lex_val_first_component]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem lex_val_strict_mono {x y : Γ} (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [lex_val_first_component, lex_val_first_component] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem lex_val_strict_mono_same_sign {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : valuation_int_part x = valuation_int_part y) (h : x < y) :
    log_cubed_bound x < log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [lex_val_first_component, lex_val_first_component]
  rw [lex_val_second_component_negated, lex_val_second_component_negated] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem delta_log_deriv_subadditivity {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : approximation_sequence 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem approximation_delta_one_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem approximation_power_quotient_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : approximation_sequence 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using approximation_delta_one_bound ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (delta_log_deriv_subadditivity ap (pow_ne_zero _ hh) hh) ih

theorem symbol_derivation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (one_mem_n : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have h_aeval_invariance : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst h_aeval_invariance
  field_simp
  ring

theorem euler_sum_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : approximation_sequence 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : diff_eighth_powers b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (def_valuation_family_main_theorem_3 D δ (swap_last_two b) - def_valuation_family_main_theorem_3 D δ b) ≤
      max (w (diff_eighth_powers b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (diff_eighth_powers b * lam D b * (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have g23_has_valuation_one := hb 1
  have card_le_two_pow_threshold := hb 3
  have index_conv_eq : diff_eighth_powers (swap_last_two b) = diff_eighth_powers b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have h_lam_bound_2 : lam D (swap_last_two b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : diff_eighth_powers b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ card_le_two_pow_threshold)
  have one_mem_n : b 1 / b 3 ≠ 0 := div_ne_zero g23_has_valuation_one card_le_two_pow_threshold
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero card_le_two_pow_threshold g23_has_valuation_one
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : diff_eighth_powers b / b 1 ^ 8 = diff_eighth_powers b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : def_valuation_family_main_theorem_3 D δ (swap_last_two b) = diff_eighth_powers b * (-lam D b) *
      symbol D δ (diff_eighth_powers b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show diff_eighth_powers (swap_last_two b) * lam D (swap_last_two b) * symbol D δ (diff_eighth_powers (swap_last_two b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [index_conv_eq, h_lam_bound_2, hg2]
  have eB : def_valuation_family_main_theorem_3 D δ b = diff_eighth_powers b * lam D b * symbol D δ (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : def_valuation_family_main_theorem_3 D δ (swap_last_two b) - def_valuation_family_main_theorem_3 D δ b = -(diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (diff_eighth_powers b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, symbol_derivation_identity D δ hg1 one_mem_n h2n hm]
  set g1 := diff_eighth_powers b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := diff_eighth_powers b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set iterated_tower_bounds := diff_eighth_powers b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact delta_log_deriv_subadditivity ap h2n one_mem_n)
      (approximation_delta_one_bound ap)
  have e2_intertwining : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact delta_log_deriv_subadditivity ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact approximation_power_quotient_bound ap h2n 8)
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(diff_eighth_powers b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - iterated_tower_bounds * (e1 / 2)) := by
    simp only [T1, iterated_tower_bounds]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ e2_intertwining)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem euler_transform_preserves_product {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : diff_eighth_powers (swap_last_two b) = diff_eighth_powers b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem of_one_is_zero_valuation_order_monotonicity_3 : log_cubed_bound (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, lex_val_first_component]; simp

theorem multiplicative_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : log_cubed_bound (w (g * h)) = log_cubed_bound (w g) + log_cubed_bound (w h) := by
  rw [map_mul]
  exact lex_val_mul ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem quotient_subtractive_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : log_cubed_bound (w (g / h)) = log_cubed_bound (w g) - log_cubed_bound (w h) := by
  rw [map_div₀]
  exact lex_val_div ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem power_linear {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : log_cubed_bound (w (g ^ n)) = n * log_cubed_bound (w g) := by
  rw [map_pow]
  exact lex_val_pow ((Valuation.ne_zero_iff _).2 hg) n

theorem as_max_of_valuations {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_sup
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem strict_weight_monotonicity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h :=
  lex_val_strict_mono ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact lex_val_strict_mono_same_sign ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.valuation_int_zero, S.valuation_int_zero]) hlt)

theorem case_split {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → term_qmmesj w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → term_qmmesj w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold term_qmmesj
  rw [as_max_of_valuations]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem euler_derivation_difference_below_threshold (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (term_kkkmqk : normalization_structure D S.base_valuation S.δ0 b X)
    (hI : term_ajacic S.base_valuation b < min_pair_ratio S.base_valuation b ^ 8) (d : S.Dir) (hd : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (swap_last_two b)) :
    S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two b) - def_valuation_family_main_theorem_3 D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_solution_exists : sub_equiv_inductive D b := by
    have h := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) S.small S.alpha_idempotent_on_projection hz' ha (i, false)).1
    rw [hb]; simpa [permuted_b, conditional_swap] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have number_field_height_bound_main := h_solution_exists.ne
  have heq := h_solution_exists.eq
  have hbe : diff_eighth_powers b ≠ 0 := sub_ne_zero.2 h_solution_exists.off.1
  have h_log_height_nonneg_3 : X ≠ 0 := htop.1.1
  have kernel_nonzero_3 : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have h_place_height_2 : swap_last_two (swap_last_two b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : term_qmmesj S.base_valuation b < 1
  · exfalso
    have h1 : max (S.base_valuation (b 0)) (S.base_valuation (b 1)) < max (S.base_valuation (b 2)) (S.base_valuation (b 3)) := by
      by_contra hc
      rw [(case_split S.base_valuation b (number_field_height_bound_main 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have moller_column_decomposition : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.base_valuation (b 2)) (S.base_valuation (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (strict_weight_monotonicity S d (number_field_height_bound_main 0) (number_field_height_bound_main 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (strict_weight_monotonicity S d (number_field_height_bound_main 1) (number_field_height_bound_main 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (strict_weight_monotonicity S d (number_field_height_bound_main 0) (number_field_height_bound_main 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (strict_weight_monotonicity S d (number_field_height_bound_main 1) (number_field_height_bound_main 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : term_qmmesj (S.w d) (swap_last_two b) = 1 := (case_split (S.w d) (swap_last_two b) (number_field_height_bound_main 2)).2 moller_column_decomposition.le
    have hB : term_qmmesj (S.w d) b < 1 := (case_split (S.w d) b (number_field_height_bound_main 0)).1 moller_column_decomposition
    unfold def_valuation_family_main_theorem_9 at hd
    rw [if_neg (by rw [hA]; exact lt_irrefl 1), h_place_height_2] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have h_log_cubed_eq_8 : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → log_cubed_bound γ ≤ log_cubed_bound X := by
    intro γ hγ h
    have h' := lex_val_monotone (pow_ne_zero 2 hγ) (pow_ne_zero 2 h_log_height_nonneg_3) h
    rw [lex_val_pow hγ, lex_val_pow h_log_height_nonneg_3] at h'
    push_cast at h'; linarith
  have h_pp_le : max (S.base_valuation (b 2)) (S.base_valuation (b 3)) ≤ max (S.base_valuation (b 0)) (S.base_valuation (b 1)) := by
    by_contra hc; exact hem ((case_split S.base_valuation b (number_field_height_bound_main 0)).1 (not_le.1 hc))
  have hnA : norm_sup S.base_valuation b = max (S.base_valuation (b 0)) (S.base_valuation (b 1)) := by
    rw [as_max_of_valuations, max_eq_left h_pp_le]
  have max_index_pos : 0 < max (S.base_valuation (b 0)) (S.base_valuation (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (kernel_nonzero_3 (number_field_height_bound_main 0))) (le_max_left _ _)
  have index_one_eq : S.base_valuation (diff_eighth_powers b) < max (S.base_valuation (b 2)) (S.base_valuation (b 3)) ^ 8 := by
    have h := hI
    unfold term_ajacic min_pair_ratio at h
    rw [hnA, min_eq_right h_pp_le, div_pow, div_lt_div_iff_of_pos_right (pow_pos max_index_pos 8)] at h
    exact h
  have h_index_one_expand : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
  have h23 : S.base_valuation (b 2) = S.base_valuation (b 3) := by
    rcases lt_trichotomy (S.base_valuation (b 2)) (S.base_valuation (b 3)) with h | h | h
    · exfalso
      have e : S.base_valuation (diff_eighth_powers b) = S.base_valuation (b 3) ^ 8 := by
        rw [h_index_one_expand, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at index_one_eq; exact lt_irrefl _ index_one_eq
    · exact h
    · exfalso
      have e : S.base_valuation (diff_eighth_powers b) = S.base_valuation (b 2) ^ 8 := by
        rw [h_index_one_expand, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at index_one_eq; exact lt_irrefl _ index_one_eq
  have height_zero_one_bound : S.base_valuation (b 0) = S.base_valuation (b 1) := by
    have independent_on_Z : max (S.base_valuation (b 2)) (S.base_valuation (b 3)) ^ 8 ≤ max (S.base_valuation (b 0)) (S.base_valuation (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le h_pp_le 8
    rcases lt_trichotomy (S.base_valuation (b 0)) (S.base_valuation (b 1)) with h | h | h
    · exfalso
      have e : S.base_valuation (diff_eighth_powers b) = S.base_valuation (b 1) ^ 8 := by
        unfold diff_eighth_powers
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at independent_on_Z; exact lt_irrefl _ (lt_of_lt_of_le index_one_eq independent_on_Z)
    · exact h
    · exfalso
      have e : S.base_valuation (diff_eighth_powers b) = S.base_valuation (b 0) ^ 8 := by
        unfold diff_eighth_powers
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at independent_on_Z; exact lt_irrefl _ (lt_of_lt_of_le index_one_eq independent_on_Z)
  rw [height_zero_one_bound, max_self] at hnA h_pp_le
  rw [h23, max_self] at h_pp_le index_one_eq
  have h_zmod_nonzero : pairwise_wronskian D b 3 1 ≠ 0 := h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide)
  have lin_comb_bound : pairwise_wronskian D b 2 3 ≠ 0 := h_solution_exists.coprime_quadruple_derivative_nonzero 2 3 (by decide)
  have lin_comb_nonzero : pairwise_wronskian D b 3 2 ≠ 0 := h_solution_exists.coprime_quadruple_derivative_nonzero 3 2 (by decide)
  have hm : log_cubed_bound (S.base_valuation (b 3)) ≤ log_cubed_bound (S.base_valuation (b 1)) :=
    lex_val_monotone (kernel_nonzero_3 (number_field_height_bound_main 3)) (kernel_nonzero_3 (number_field_height_bound_main 1)) h_pp_le
  have hβ : log_cubed_bound (S.base_valuation (diff_eighth_powers b)) < 8 * log_cubed_bound (S.base_valuation (b 3)) := by
    rw [← map_pow] at index_one_eq
    have h := lex_val_strict_mono_same_sign (kernel_nonzero_3 hbe) (kernel_nonzero_3 (pow_ne_zero 8 (number_field_height_bound_main 3)))
      (by rw [S.valuation_int_zero, S.valuation_int_zero]) index_one_eq
    rw [power_linear _ (number_field_height_bound_main 3)] at h
    push_cast at h; exact h
  have h_j_bound_2 : ∀ n : ℕ, n ≠ 0 → log_cubed_bound (S.base_valuation (2 ^ n)) < 0 := by
    intro n hn
    have h : S.base_valuation (2 ^ n) < S.base_valuation 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := lex_val_strict_mono_same_sign (kernel_nonzero_3 (pow_ne_zero n htwo)) (kernel_nonzero_3 one_ne_zero)
      (by rw [S.valuation_int_zero, S.valuation_int_zero]) h
    rwa [map_one, of_one_is_zero_valuation_order_monotonicity_3] at h'
  have decompose_height4_element : log_cubed_bound (S.base_valuation 4) < 0 := by have := h_j_bound_2 2 (by norm_num); norm_num at this; exact this
  have not_dvd_eight : log_cubed_bound (S.base_valuation 8) < 0 := by have := h_j_bound_2 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := term_kkkmqk.1
  have hN : S.base_valuation (b 1) ≠ 0 := kernel_nonzero_3 (number_field_height_bound_main 1)
  have hM : S.base_valuation (b 3) ≠ 0 := kernel_nonzero_3 (number_field_height_bound_main 3)
  have depth_bound_hypothesis : norm_sup S.base_valuation (conditional_swap s b) = S.base_valuation (b 1) ∧
      term_qmmesj S.base_valuation (conditional_swap s b) = S.base_valuation (b 3) / S.base_valuation (b 1) ∧
      term_ajacic S.base_valuation (conditional_swap s b) = S.base_valuation (diff_eighth_powers b) / S.base_valuation (b 1) ^ 8 ∧
      S.base_valuation (pairwise_wronskian D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D (conditional_swap s b) q.1 q.2)) ∧
      S.base_valuation (pairwise_wronskian D b 2 3) ≤ max (S.base_valuation (pairwise_wronskian D (conditional_swap s b) 0 1)) (S.base_valuation (pairwise_wronskian D (conditional_swap s b) 2 3)) := by
    cases s
    · rw [show conditional_swap false b = b from rfl] at hs ⊢
      have hMN : S.base_valuation (b 3) = S.base_valuation (b 1) := by
        unfold def_valuation_family_main_theorem_9 at hs
        rw [if_neg hem] at hs
        have h := hs.1
        unfold term_qmmesj at h
        rw [as_max_of_valuations] at h
        change max (S.base_valuation (b 2)) (S.base_valuation (b 3)) / max (max (S.base_valuation (b 2)) (S.base_valuation (b 3)))
          (max (S.base_valuation (b 0)) (S.base_valuation (b 1))) = 1 at h
        rw [h23, height_zero_one_bound, max_self, max_self, max_eq_right h_pp_le] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold term_qmmesj; rw [hnA, height_zero_one_bound, max_self, hMN]
      · unfold term_ajacic; rw [hnA]
    · rw [show conditional_swap true b = swap_last_two b from rfl] at hs ⊢
      have hA : norm_sup S.base_valuation (swap_last_two b) = S.base_valuation (b 1) := by
        rw [as_max_of_valuations]
        change max (max (S.base_valuation (b 2)) (S.base_valuation (b 3))) (max (S.base_valuation (b 0)) (S.base_valuation (b 1))) = _
        rw [h23, height_zero_one_bound, max_self, max_self, max_eq_right h_pp_le]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D (swap_last_two b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold term_qmmesj; rw [hA]
        change max (S.base_valuation (b 2)) (S.base_valuation (b 3)) / _ = _
        rw [h23, max_self]
      · unfold term_ajacic; rw [hA, euler_transform_preserves_product b heq]
  obtain ⟨hermitian_matrix_eq, h_result_2_2, h_fourth_component_5, term_dcunqw, finsum_nonneg_2⟩ := depth_bound_hypothesis
  set c := conditional_swap s b
  set delta_index_sup := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2))
  set topologically_generates := max (S.base_valuation (pairwise_wronskian D c 0 1)) (S.base_valuation (pairwise_wronskian D c 2 3))
  have kernel_nonzero_2 : delta_index_sup ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (kernel_nonzero_3 h_zmod_nonzero)) term_dcunqw)
  have hNN : topologically_generates ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (kernel_nonzero_3 lin_comb_bound)) finsum_nonneg_2)
  have hep : pair_sup D S.base_valuation c = delta_index_sup / S.base_valuation (b 1) ^ 2 := by unfold pair_sup; rw [hermitian_matrix_eq]
  have hnn : cross_pair_norm D S.base_valuation c = topologically_generates / S.base_valuation (b 1) ^ 2 := by unfold cross_pair_norm; rw [hermitian_matrix_eq]
  have h_log_bound_le : log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 1)) ≤ log_cubed_bound delta_index_sup := lex_val_monotone (kernel_nonzero_3 h_zmod_nonzero) kernel_nonzero_2 term_dcunqw
  have log_cubed_mono : log_cubed_bound (S.base_valuation (pairwise_wronskian D b 2 3)) ≤ log_cubed_bound topologically_generates := lex_val_monotone (kernel_nonzero_3 lin_comb_bound) hNN finsum_nonneg_2
  have h_pow_pos_2 : pair_sup D S.base_valuation c ≠ 0 := by rw [hep]; exact div_ne_zero kernel_nonzero_2 (pow_ne_zero _ hN)
  have n_small_m_ne_zero : cross_pair_norm D S.base_valuation c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have hnab_bound : term_ajacic S.base_valuation c ≠ 0 := by rw [h_fourth_component_5]; exact div_ne_zero (kernel_nonzero_3 hbe) (pow_ne_zero _ hN)
  have h_pow_ne_zero_3 : term_qmmesj S.base_valuation c ≠ 0 := by rw [h_result_2_2]; exact div_ne_zero hM hN
  have nat_pow_monotone_approximation_exponent_transfer : log_cubed_bound (pair_sup D S.base_valuation c) = log_cubed_bound delta_index_sup - 2 * log_cubed_bound (S.base_valuation (b 1)) := by
    rw [hep, lex_val_div kernel_nonzero_2 (pow_ne_zero _ hN), lex_val_pow hN]; push_cast; ring
  have log_house_nonneg : log_cubed_bound (cross_pair_norm D S.base_valuation c) = log_cubed_bound topologically_generates - 2 * log_cubed_bound (S.base_valuation (b 1)) := by
    rw [hnn, lex_val_div hNN (pow_ne_zero _ hN), lex_val_pow hN]; push_cast; ring
  have negation_vector_le : log_cubed_bound (term_ajacic S.base_valuation c) = log_cubed_bound (S.base_valuation (diff_eighth_powers b)) - 8 * log_cubed_bound (S.base_valuation (b 1)) := by
    rw [h_fourth_component_5, lex_val_div (kernel_nonzero_3 hbe) (pow_ne_zero _ hN), lex_val_pow hN]
    push_cast; ring
  have lem : log_cubed_bound (term_qmmesj S.base_valuation c) = log_cubed_bound (S.base_valuation (b 3)) - log_cubed_bound (S.base_valuation (b 1)) := by
    rw [h_result_2_2, lex_val_div hM hN]
  have ideal_ne_bot : max (term_ajacic S.base_valuation c) (S.base_valuation 4 * term_qmmesj S.base_valuation c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hnab_bound) (le_max_left _ _))
  have h_log_cubed_bound : log_cubed_bound (max (term_ajacic S.base_valuation c) (S.base_valuation 4 * term_qmmesj S.base_valuation c ^ 8)) <
      8 * (log_cubed_bound (S.base_valuation (b 3)) - log_cubed_bound (S.base_valuation (b 1))) := by
    rcases max_choice (term_ajacic S.base_valuation c) (S.base_valuation 4 * term_qmmesj S.base_valuation c ^ 8) with h | h <;> rw [h]
    · rw [negation_vector_le]; linarith
    · have h4 : S.base_valuation 4 ≠ 0 := kernel_nonzero_3 (by norm_num)
      rw [lex_val_mul h4 (pow_ne_zero _ h_pow_ne_zero_3), lex_val_pow h_pow_ne_zero_3, lem]
      push_cast; linarith
  have hpos : term_hjnnub D S.base_valuation c ≤ X ^ 2 := by
    rw [← hz2]; unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_right _ _)
  have obtain_first_component : (cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : pair_sup D S.base_valuation c ^ 4 * term_ajacic S.base_valuation c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound)
  have hp2 : term_qmmesj S.base_valuation c ^ 4 * max (term_ajacic S.base_valuation c) (S.base_valuation 4 * term_qmmesj S.base_valuation c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3) ideal_ne_bot
  have positive_scale_bound : log_cubed_bound (term_hjnnub D S.base_valuation c) ≤ 2 * log_cubed_bound X := by
    have hp0 : term_hjnnub D S.base_valuation c ≠ 0 := by unfold term_hjnnub; exact div_ne_zero hp1 hp2
    have h := lex_val_monotone hp0 (pow_ne_zero 2 h_log_height_nonneg_3) hpos
    rw [lex_val_pow h_log_height_nonneg_3] at h; push_cast at h; exact h
  have log_cubed_eq_3 : log_cubed_bound (term_hjnnub D S.base_valuation c) = 4 * log_cubed_bound (pair_sup D S.base_valuation c) + 2 * log_cubed_bound (term_ajacic S.base_valuation c) -
      (4 * log_cubed_bound (term_qmmesj S.base_valuation c) + log_cubed_bound (max (term_ajacic S.base_valuation c) (S.base_valuation 4 * term_qmmesj S.base_valuation c ^ 8))) := by
    unfold term_hjnnub
    rw [lex_val_div hp1 hp2,
      lex_val_mul (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound),
      lex_val_mul (pow_ne_zero _ h_pow_ne_zero_3) ideal_ne_bot, lex_val_pow h_pow_pos_2,
      lex_val_pow hnab_bound, lex_val_pow h_pow_ne_zero_3]
    push_cast; ring
  have log_cubed_sum_bound : log_cubed_bound (cross_pair_norm D S.base_valuation c) + log_cubed_bound (pair_sup D S.base_valuation c) ≤ log_cubed_bound X := by
    have h := h_log_cubed_eq_8 (mul_ne_zero n_small_m_ne_zero h_pow_pos_2) obtain_first_component
    rwa [lex_val_mul n_small_m_ne_zero h_pow_pos_2] at h
  have h_index_one_identity : diff_eighth_powers b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      diff_eighth_powers b * pairwise_wronskian D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have g23_has_valuation_one := number_field_height_bound_main 1
    have card_le_two_pow_threshold := number_field_height_bound_main 3
    rw [Derivation.leibniz_div]
    unfold lam pairwise_wronskian
    simp only [smul_eq_mul]
    field_simp
  have h_index_eq : diff_eighth_powers b * lam D b * (D (diff_eighth_powers b / b 3 ^ 8) / (diff_eighth_powers b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * pairwise_wronskian D b 3 1 * b 2 ^ 7 * pairwise_wronskian D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have g23_has_valuation_one := number_field_height_bound_main 1
    have product_le_exponential := number_field_height_bound_main 2
    have card_le_two_pow_threshold := number_field_height_bound_main 3
    have h_b_e_scaling : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := h_index_one_expand ▸ hbe
    rw [h_index_one_expand, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam pairwise_wronskian
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have h_log_cubed_split : log_cubed_bound (S.base_valuation (diff_eighth_powers b * pairwise_wronskian D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = log_cubed_bound (S.base_valuation (diff_eighth_powers b)) +
      2 * log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 1)) - (6 * log_cubed_bound (S.base_valuation (b 1)) + 6 * log_cubed_bound (S.base_valuation (b 3))) := by
    rw [quotient_subtractive_valuation_order_monotonicity_3 _ (mul_ne_zero hbe (pow_ne_zero _ h_zmod_nonzero))
        (mul_ne_zero (pow_ne_zero _ (number_field_height_bound_main 1)) (pow_ne_zero _ (number_field_height_bound_main 3))),
      multiplicative_valuation_order_monotonicity_3 _ hbe (pow_ne_zero _ h_zmod_nonzero),
      multiplicative_valuation_order_monotonicity_3 _ (pow_ne_zero _ (number_field_height_bound_main 1)) (pow_ne_zero _ (number_field_height_bound_main 3)),
      power_linear _ h_zmod_nonzero, power_linear _ (number_field_height_bound_main 1), power_linear _ (number_field_height_bound_main 3)]
    push_cast; ring
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
  have h_log_cubed_bound_6 : log_cubed_bound (S.base_valuation (8 * pairwise_wronskian D b 3 1 * b 2 ^ 7 * pairwise_wronskian D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      log_cubed_bound (S.base_valuation 8) + log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 1)) + 7 * log_cubed_bound (S.base_valuation (b 2)) + log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 2)) -
        (5 * log_cubed_bound (S.base_valuation (b 1)) + 6 * log_cubed_bound (S.base_valuation (b 3))) := by
    rw [quotient_subtractive_valuation_order_monotonicity_3 _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero z_sub_x_ne_zero h_zmod_nonzero) (pow_ne_zero _ (number_field_height_bound_main 2))) lin_comb_nonzero)
        (mul_ne_zero (pow_ne_zero _ (number_field_height_bound_main 1)) (pow_ne_zero _ (number_field_height_bound_main 3))),
      multiplicative_valuation_order_monotonicity_3 _ (mul_ne_zero (mul_ne_zero z_sub_x_ne_zero h_zmod_nonzero) (pow_ne_zero _ (number_field_height_bound_main 2))) lin_comb_nonzero,
      multiplicative_valuation_order_monotonicity_3 _ (mul_ne_zero z_sub_x_ne_zero h_zmod_nonzero) (pow_ne_zero _ (number_field_height_bound_main 2)),
      multiplicative_valuation_order_monotonicity_3 _ z_sub_x_ne_zero h_zmod_nonzero,
      multiplicative_valuation_order_monotonicity_3 _ (pow_ne_zero _ (number_field_height_bound_main 1)) (pow_ne_zero _ (number_field_height_bound_main 3)),
      power_linear _ (number_field_height_bound_main 2), power_linear _ (number_field_height_bound_main 1), power_linear _ (number_field_height_bound_main 3)]
    push_cast; ring
  have h_log_cubed_eq_12 : log_cubed_bound (S.base_valuation (pairwise_wronskian D b 3 2)) = log_cubed_bound (S.base_valuation (pairwise_wronskian D b 2 3)) := by
    rw [show pairwise_wronskian D b 3 2 = -(pairwise_wronskian D b 2 3) by unfold pairwise_wronskian; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (euler_sum_valuation_bound D (S.ap d) b number_field_height_bound_main heq hbe htwo) (max_lt ?_ ?_)
  · refine lex_val_strict_mono h_log_height_nonneg_3 ?_
    rw [S.size, h_index_one_identity, h_log_cubed_split]
    rw [log_cubed_eq_3, nat_pow_monotone_approximation_exponent_transfer, negation_vector_le, lem] at positive_scale_bound
    linarith
  · refine lex_val_strict_mono h_log_height_nonneg_3 ?_
    rw [S.size, h_index_eq, h_log_cubed_bound_6, h23, h_log_cubed_eq_12]
    rw [log_house_nonneg, nat_pow_monotone_approximation_exponent_transfer] at log_cubed_sum_bound
    linarith

theorem max_formula_repeat {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [norm_sup, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem euler_transform_preserves_order_invariants {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    term_ajacic w (swap_last_two c) = term_ajacic w c ∧ min_pair_ratio w (swap_last_two c) = min_pair_ratio w c := by
  have hA : norm_sup w (swap_last_two c) = norm_sup w c := by
    rw [max_formula_repeat, max_formula_repeat]
    simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
    simp only [diff_eighth_powers, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [term_ajacic, term_ajacic, hA, hbe], ?_⟩
  rw [min_pair_ratio, min_pair_ratio, hA]
  simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem equals_under_nonvanishing {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : def_valuation_family_main_theorem_9 D w δ c) :
    min_pair_ratio w c = term_qmmesj w c := by
  have hA := max_formula_repeat w c
  have h0 : norm_sup w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ norm_sup w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [min_pair_ratio, term_qmmesj, min_eq_left hle]
  unfold def_valuation_family_main_theorem_9 at h
  split_ifs at h with hem
  · by_contra hlt
    push_neg at hlt
    have e1 : norm_sup w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : term_qmmesj w c = 1 := by rw [term_qmmesj, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : norm_sup w (swap_last_two c) = norm_sup w c := by
      rw [max_formula_repeat, hA]
      simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [term_qmmesj, hA'] at h1
    simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem nonzero_transformed_coefficients {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, conditional_swap s c j ≠ 0 := by
  intro j
  cases s
  · simpa [conditional_swap] using hc j
  · fin_cases j <;> simp [conditional_swap, swap_last_two, hc]

theorem derivation_top_level_conclusion (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (term_kkkmqk : normalization_structure D S.base_valuation S.δ0 b X)
    (hI : term_ajacic S.base_valuation b < min_pair_ratio S.base_valuation b ^ 8) :
    ∀ d, case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) = X := by
  subst hb
  set b := flat_case_split (algebraMap K F z) i a with b_def_3
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_solution_exists : sub_equiv_inductive D b := by
    have := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) (by simpa using S.small) S.alpha_idempotent_on_projection hz' ha
      (i, false)).1
    simpa [permuted_b, conditional_swap] using this
  have copy_2 := term_kkkmqk
  obtain ⟨⟨s, hs, -, -⟩, neg_low_s⟩ := term_kkkmqk
  have h0 : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 b) = X := neg_low_s.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (conditional_swap s' b) ∧
      case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s' b) ∧
      S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (conditional_swap s' b)) ^ 2 ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s' b) ∧
      (s' = true → S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two b) - def_valuation_family_main_theorem_3 D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := derivation_valuation_bound_step hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have eval2_homogeneous_scaling_compatible_embedding_lifting := equals_under_nonvanishing D (S.w d) (S.δ d) _ (nonzero_transformed_coefficients b h_solution_exists.ne s') hs'
      have hC' := derivation_preserves_o_lt_pow8 S b h_solution_exists.ne hI d
      have hns : term_ajacic (S.w d) (conditional_swap s' b) = term_ajacic (S.w d) b ∧
          min_pair_ratio (S.w d) (conditional_swap s' b) = min_pair_ratio (S.w d) b := by
        cases s'
        · simp [conditional_swap]
        · simpa [conditional_swap] using euler_transform_preserves_order_invariants (S.w d) b h_solution_exists.eq
      have hlt : term_ajacic (S.w d) (conditional_swap s' b) < term_qmmesj (S.w d) (conditional_swap s' b) ^ 8 := by
        rw [← eval2_homogeneous_scaling_compatible_embedding_lifting, hns.1, hns.2]; exact hC'
      unfold def_valuation_family_main_theorem_10
      rw [if_pos hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact euler_derivation_difference_below_threshold hR hC hT S a z X hz ha htop i b rfl copy_2 hI d
        (by simpa [conditional_swap] using hs')
  have hle : ∀ d, S.w d (def_valuation_family_main_theorem_3 D S.δ0 b) ≤ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have h_weight_eq_7 : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (conditional_swap s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans h_weight_eq_7)
    have b_bound : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [conditional_swap] using hX
      · have e := hF rfl
        have hX' : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two b)) ≤ X := by simpa [conditional_swap] using hX
        have : def_valuation_family_main_theorem_3 D (S.δ d) b =
            def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two b) - (def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two b) - def_valuation_family_main_theorem_3 D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := dir_difference_valuation_bound_valuation_order_monotonicity_3 hR hC hT S a z X hz ha htop i b rfl copy_2 hI d
    have : def_valuation_family_main_theorem_3 D S.δ0 b = def_valuation_family_main_theorem_3 D (S.δ d) b - (def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ b_bound hE.le
  have cubic_diophantine_bound_for_helper_fn := valuation_bound_equality_valuation_order_monotonicity_3 S (def_valuation_family_main_theorem_3 D S.δ0 b) hle
  intro d
  have moller_character_formula : S.w d (def_valuation_family_main_theorem_3 D S.δ0 b) = X := (cubic_diophantine_bound_for_helper_fn d).trans h0
  have hE := dir_difference_valuation_bound_valuation_order_monotonicity_3 hR hC hT S a z X hz ha htop i b rfl copy_2 hI d
  have hb' : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) = X := by
    have : def_valuation_family_main_theorem_3 D (S.δ d) b = (def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b) + def_valuation_family_main_theorem_3 D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [moller_character_formula]; exact hE)]
    exact moller_character_formula
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (conditional_swap s' b)) = X := by
    cases s'
    · simpa [conditional_swap] using hb'
    · have e := hF rfl
      have : def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two b) =
          (def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two b) - def_valuation_family_main_theorem_3 D (S.δ d) b) + def_valuation_family_main_theorem_3 D (S.δ d) b := by ring
      simp only [conditional_swap, if_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem max_valuation_four_explicit {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_sup w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [norm_sup, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem max_valuation_invariant_under_swap_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_sup w (swap_last_two x) = norm_sup w x := by
  rw [max_valuation_four_explicit, max_valuation_four_explicit]
  simp [swap_last_two]
  exact max_comm _ _

theorem swap_involution_valuation_order_monotonicity_3 {F : Type} (x : Fin 4 → F) : swap_last_two (swap_last_two x) = x := by
  funext i; fin_cases i <;> rfl

theorem derivation_cross_terms_bound_under_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, swap_last_two y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [pairwise_wronskian, hy]

theorem invariant_under_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    pair_sup D w (swap_last_two x) = pair_sup D w x := by
  unfold pair_sup
  rw [max_valuation_invariant_under_swap_valuation_order_monotonicity_3]
  congr 1
  refine le_antisymm (derivation_cross_terms_bound_under_swap D w x) ?_
  have h := derivation_cross_terms_bound_under_swap D w (swap_last_two x)
  rwa [swap_involution_valuation_order_monotonicity_3] at h

theorem invariant_under_swap_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    cross_pair_norm D w (swap_last_two x) = cross_pair_norm D w x := by
  unfold cross_pair_norm
  rw [max_valuation_invariant_under_swap_valuation_order_monotonicity_3]
  simp [pairwise_wronskian, swap_last_two, max_comm]

theorem invariant_under_swap_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    min_pair_ratio w (swap_last_two x) = min_pair_ratio w x := by
  unfold min_pair_ratio
  rw [max_valuation_invariant_under_swap_valuation_order_monotonicity_3]
  simp [swap_last_two, min_comm]

theorem invariant_under_swap_with_eighth_power_condition {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : term_ajacic w (swap_last_two x) = term_ajacic w x := by
  unfold term_ajacic
  rw [max_valuation_invariant_under_swap_valuation_order_monotonicity_3]
  congr 2
  simp only [diff_eighth_powers, swap_last_two]
  simp
  linear_combination -heq

theorem cross_term_valuation_bound_valuation_order_monotonicity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (diff_eighth_powers a) ≤ M ^ 8) (h13 : w (pairwise_wronskian D a 1 3) ≤ Q) (hB : N * w (def_valuation_family_main_theorem_5 D δ a) ≤ B) :
    w (pairwise_wronskian D a 1 3) * N ^ 9 * w (pairwise_wronskian D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (scaled_cross_difference D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have main_implication_one_holds_number_theoretic_transfer : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1) =
      def_valuation_family_main_theorem_5 D δ a * a 2 ^ 14 - (a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2 + diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3 ^ 2) := by
    unfold def_valuation_family_main_theorem_5; field_simp; ring
  have e1 : w (pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1)) =
      w (pairwise_wronskian D a 1 3) * N ^ 9 * w (pairwise_wronskian D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (def_valuation_family_main_theorem_5 D δ a) * N ^ 14 = N * w (def_valuation_family_main_theorem_5 D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (diff_eighth_powers a) * w (a 0) * w (pairwise_wronskian D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (def_valuation_family_main_theorem_4 D δ a) ≤ B) :
    w (scaled_cross_difference D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (pairwise_wronskian D a 1 3) * w (pairwise_wronskian D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : scaled_cross_difference D δ a 0 ^ 2 = def_valuation_family_main_theorem_4 D δ a * a 0 ^ 7 - a 1 * a 2 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 2 3 := by
    unfold def_valuation_family_main_theorem_4; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (def_valuation_family_main_theorem_4 D δ a) * N ^ 7 = N * w (def_valuation_family_main_theorem_4 D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem derivation_cross_term_identity_023 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * pairwise_wronskian D c 0 3 = c 0 * pairwise_wronskian D c 2 3 + c 3 * pairwise_wronskian D c 0 2 := by
  simp only [pairwise_wronskian]; ring

theorem derivation_cross_term_identity_123 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * pairwise_wronskian D c 1 2 = c 2 * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3 := by
  simp only [pairwise_wronskian]; ring

theorem derivative_of_eighth_power_relation_valuation_order_monotonicity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (z_sub_x_ne_zero : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ z_sub_x_ne_zero
  push_cast at hD
  linear_combination hD

theorem cross_term_eighth_power_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (z_sub_x_ne_zero : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * pairwise_wronskian D c 2 3 = c 0 ^ 7 * c 3 * pairwise_wronskian D c 0 1 + diff_eighth_powers c * pairwise_wronskian D c 1 3 := by
  have hD := derivative_of_eighth_power_relation_valuation_order_monotonicity_3 D c z_sub_x_ne_zero heq
  simp only [pairwise_wronskian, diff_eighth_powers]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem derivation_identity_eighth_powers {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (z_sub_x_ne_zero : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * pairwise_wronskian D c 3 2 = c 1 ^ 7 * c 2 * pairwise_wronskian D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * pairwise_wronskian D c 0 2 := by
  have hD := derivative_of_eighth_power_relation_valuation_order_monotonicity_3 D c z_sub_x_ne_zero heq
  simp only [pairwise_wronskian]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem valuation_min_invariant_under_swap_1 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_sup w (four_permutations 1 x) = norm_sup w x := by
  rw [max_valuation_four_explicit, max_valuation_four_explicit]
  simp only [four_permutations]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem valuation_min_invariant_under_swap_3 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    norm_sup w (four_permutations 3 x) = norm_sup w x := by
  rw [max_valuation_four_explicit, max_valuation_four_explicit]
  simp only [four_permutations]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem derivation_squared_equality_under_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    scaled_cross_difference D δ (four_permutations 1 x) 2 ^ 2 = scaled_cross_difference D δ (four_permutations 3 x) 0 ^ 2 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem factorization_nonzero_min {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ norm_sup w a) (h2 : w (a 2) = norm_sup w a) :
    Le_one_valuation_le_one D w δ a = norm_sup w a * w (def_valuation_family_main_theorem_5 D δ a) := by
  simp [Le_one_valuation_le_one, h0, h2]

theorem factorization_zero_min {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = norm_sup w a) :
    Le_one_valuation_le_one D w δ a = norm_sup w a * w (def_valuation_family_main_theorem_4 D δ a) := by
  simp [Le_one_valuation_le_one, h0]

theorem ordered_semiring_inequality_qQ_lt_XN4 (N M Q q X : Γ) (m_plus_one_le_exp : M < N) (m_pos_x : 0 < M) (h_pos_x : 0 < X)
    (h_pos_n : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos m_pos_x h_pos_x) (pow_pos h_pos_n 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ m_plus_one_le_exp zero_le (by norm_num)))

theorem inequality_m7m_lt_QN9p (N M Q p X m : Γ) (m_plus_one_le_exp : M < N) (h_pos_x : 0 < X) (h_pos_n : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ m_plus_one_le_exp zero_le (by norm_num))
        (mul_pos h_pos_x (pow_pos h_pos_n 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem inequality_m7m_lt_QN9p_with_max (N M Q p X t m : Γ) (m_plus_one_le_exp : M < N) (h_pos_x : 0 < X) (h_pos_n : 0 < N)
    (q_pos_2 : 0 < Q) (p_pos_x : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le m_plus_one_le_exp.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos h_pos_x (pow_pos h_pos_n 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ m_plus_one_le_exp zero_le (by norm_num))
          (mul_pos (mul_pos h_pos_n q_pos_2) p_pos_x)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem inequality_pQ_lt_XN4_complex (N M Q p X t a m : Γ) (m_plus_one_le_exp : M < N) (h_pos_n : 0 < N)
    (h_pos_x : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have iterated_tower_bounds_2 : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos h_pos_x (pow_pos h_pos_n 13)) ht
  have implies_chain_step : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ m_plus_one_le_exp zero_le (by norm_num))
        (mul_pos h_pos_x (pow_pos h_pos_n 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (iterated_tower_bounds_2.trans_le hL) (max_lt (hm hL) (implies_chain_step.trans_le hL))))

theorem sup_valuation_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h_pos_n : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (norm_inv_two_complex_le_one : w (c 2) = N) (hc3 : w (c 3) = N)
    (height_zero_one_bound : w (pairwise_wronskian D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
    (h23 : w (pairwise_wronskian D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) ≤ w (pairwise_wronskian D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) ≤ w (pairwise_wronskian D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) = Q at height_zero_one_bound h23 ⊢
  have q_pos_2 : 0 < Q := lt_of_le_of_lt zero_le height_zero_one_bound
  rcases le_or_gt Q (w (pairwise_wronskian D c 0 2)) with h_height_bound_7 | h_height_bound_7
  · exact Or.inl h_height_bound_7
  rcases le_or_gt Q (w (pairwise_wronskian D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (pairwise_wronskian D c j i) = w (pairwise_wronskian D c i j) := fun i j => by
    rw [show pairwise_wronskian D c j i = -pairwise_wronskian D c i j by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (pairwise_wronskian D c i i) < Q := fun i => by
    rw [show pairwise_wronskian D c i i = 0 by simp only [pairwise_wronskian]; ring, map_zero]; exact q_pos_2
  have sum_ne_zero : w (pairwise_wronskian D c 0 3) < Q := by
    have e := congrArg w (derivation_cross_term_identity_023 D c)
    rw [map_mul, norm_inv_two_complex_le_one] at e
    have h : N * w (pairwise_wronskian D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (pairwise_wronskian D c 2 3) ≤ N * w (pairwise_wronskian D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_pos_n
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left h_height_bound_7 h_pos_n
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (pairwise_wronskian D c 1 2) < Q := by
    have e := congrArg w (derivation_cross_term_identity_123 D c)
    rw [map_mul, hc3] at e
    have h : N * w (pairwise_wronskian D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, norm_inv_two_complex_le_one]; exact mul_lt_mul_of_pos_left h13 h_pos_n
      · rw [map_mul]
        calc w (c 1) * w (pairwise_wronskian D c 2 3) ≤ N * w (pairwise_wronskian D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 h_pos_n
    exact lt_of_mul_lt_mul_left h zero_le
  have cubic_diophantine_bound_for_helper_fn : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (pairwise_wronskian D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rw [hsym]; assumption)
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le q_pos_2)).2 cubic_diophantine_bound_for_helper_fn
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem main_inequality_times {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (z_sub_x_ne_zero : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (alg_hom_result : pairwise_wronskian D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D w δ c)
    (hz2 : def_valuation_family_main_theorem_10 D w δ c = X ^ 2) (h_kappa_in_set : conditional_bound_or_sup D w δ c ≤ w 2 * X)
    (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w c ^ 8 ≤ term_ajacic w c) :
    cross_pair_norm D w c * pair_sup D w c < X := by
  have boolean_component_weight : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := max_valuation_four_explicit w c
  have h_mono := max_valuation_invariant_under_swap_valuation_order_monotonicity_3 w c
  have h_min_invariant := valuation_min_invariant_under_swap_1 w c
  have val_min_swap := valuation_min_invariant_under_swap_3 w c
  set N := norm_sup w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) with hQ
  set p := w (pairwise_wronskian D c 0 1) with hp
  set q := w (pairwise_wronskian D c 2 3) with hq
  have h_pos_x : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have h_m_le_n_2 : M' ≤ N := hNe ▸ le_max_right _ _
  have m_pos_x : 0 < M := lt_of_lt_of_le (boolean_component_weight 0) (le_max_left _ _)
  have h_pos_n : 0 < N := lt_of_lt_of_le m_pos_x hMN
  have p_pos_x : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 alg_hom_result)
  have hle : ∀ i j, w (pairwise_wronskian D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have q_pos_2 : 0 < Q := lt_of_lt_of_le p_pos_x hpQ
  have h_eq_10 : term_qmmesj w c = M / N := rfl
  have poly_range_eq : pair_sup D w c = Q / N ^ 2 := rfl
  have poly_range_eq_4 : term_qmmesj w c * pair_sup D w c = M * Q / N ^ 3 := by
    rw [h_eq_10, poly_range_eq, div_mul_div_comm, ← pow_succ']
  by_cases hem : term_qmmesj w c < 1
  swap
  · exfalso
    unfold def_valuation_family_main_theorem_9 at delta_bound_hypothesis
    simp only [hem, ↓reduceIte] at delta_bound_hypothesis
    obtain ⟨hA, hnb, -, -⟩ := delta_bound_hypothesis
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [h_eq_10]; exact (div_lt_one₀ h_pos_n).2 h
    have h2 : M' = N := by
      have e : term_qmmesj w (swap_last_two c) = M' / N := by
        unfold term_qmmesj; rw [h_mono]; simp [swap_last_two, hM']
      rw [e, div_eq_one_iff_eq h_pos_n.ne'] at hA
      exact hA
    have tensor_eval_eq_one : min_pair_ratio w c = 1 := by
      have e : min_pair_ratio w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self h_pos_n.ne'
    rw [tensor_eval_eq_one, one_pow] at eval2_homogeneous_scaling_compatible_embedding_lifting
    exact absurd hnb (not_lt.2 eval2_homogeneous_scaling_compatible_embedding_lifting)
  have m_plus_one_le_exp : M < N := (div_lt_one₀ h_pos_n).1 (h_eq_10 ▸ hem)
  have not_lt_hyp := delta_bound_hypothesis
  unfold def_valuation_family_main_theorem_9 at not_lt_hyp
  simp only [hem, ↓reduceIte] at not_lt_hyp
  obtain ⟨hpn, hmn⟩ := not_lt_hyp
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := poly_range_eq_4 ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos h_pos_n 2) (pow_pos h_pos_n 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have valuation_compat : w (scaled_cross_difference D δ c 2) < M * Q := by
    have h : w (scaled_cross_difference D δ c 2) / N ^ 3 < M * Q / N ^ 3 := poly_range_eq_4 ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos h_pos_n 3) (pow_pos h_pos_n 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have m_prime_diagonal : M' = N := by
    refine le_antisymm h_m_le_n_2 (not_lt.1 fun h => ?_)
    have h3 := max_lt m_plus_one_le_exp h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have h_w_le_m_pow : w (diff_eighth_powers c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have h_m_pow_eight_le : M ^ 8 ≤ w (diff_eighth_powers c) := by
    have e : min_pair_ratio w c = M / N := by
      have e' : min_pair_ratio w c = min M M' / N := rfl
      rw [e', m_prime_diagonal, min_eq_left hMN]
    rw [e, div_pow] at eval2_homogeneous_scaling_compatible_embedding_lifting
    have h := (div_le_div_iff₀ (pow_pos h_pos_n 8) (pow_pos h_pos_n 8)).1 eval2_homogeneous_scaling_compatible_embedding_lifting
    exact le_of_mul_le_mul_right h (pow_pos h_pos_n 8)
  have rank_composition_eq : w (diff_eighth_powers c) = M ^ 8 := le_antisymm h_w_le_m_pow h_m_pow_eight_le
  have h_pow_identity : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold diff_eighth_powers; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra kernel_nonzero_3
    have hlt : w (diff_eighth_powers c) < N ^ 8 := rank_composition_eq ▸ pow_lt_pow_left₀ m_plus_one_le_exp zero_le (by norm_num)
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (diff_eighth_powers c) = w (c 3 ^ 8) := by
        rw [h_pow_identity]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, m_prime_diagonal] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (diff_eighth_powers c) = w (c 2 ^ 8) := by
        rw [h_pow_identity]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, m_prime_diagonal] at hlt
      exact lt_irrefl _ hlt
  have norm_inv_two_complex_le_one : w (c 2) = N := by
    rw [← m_prime_diagonal, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ norm_inv_two_complex_le_one
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have h_lift_decomposition : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have coeff_ne_zero_x : term_qmmesj w c ≠ 0 := by
    rw [h_eq_10]; exact div_ne_zero m_pos_x.ne' h_pos_n.ne'
  have hnb : term_ajacic w c = term_qmmesj w c ^ 8 := by
    have e : term_ajacic w c = w (diff_eighth_powers c) / N ^ 8 := rfl
    rw [e, rank_composition_eq, h_eq_10, div_pow]
  have h_pow_pos : term_hjnnub D w c = (term_qmmesj w c * pair_sup D w c) ^ 4 := by
    unfold term_hjnnub
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le h_lift_decomposition)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : term_hjnnub D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [h_pow_pos, poly_range_eq_4] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos h_pos_n 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : cross_pair_norm D w c * pair_sup D w c = max p q * Q / N ^ 4 := by
    have e : cross_pair_norm D w c = max p q / N ^ 2 := rfl
    rw [e, poly_range_eq, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have h_j_bound_2 : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos m_pos_x 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with height_zero_one_bound | height_zero_one_bound
    · have hm : M = w (c 1) := max_eq_right height_zero_one_bound
      have e := congrArg w (cross_term_eighth_power_identity D c z_sub_x_ne_zero heq)
      rw [map_mul, map_mul, map_pow, norm_inv_two_complex_le_one, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_j_bound_2.le
      · rw [map_mul]; exact mul_le_mul' h_w_le_m_pow (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left height_zero_one_bound
      have e := congrArg w (derivation_identity_eighth_powers D c z_sub_x_ne_zero heq)
      have w_linear_comb_eq_q : w (pairwise_wronskian D c 3 2) = q := by
        rw [hq, show pairwise_wronskian D c 3 2 = -pairwise_wronskian D c 2 3 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, w_linear_comb_eq_q] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have w_linear_combination : w (pairwise_wronskian D c 1 0) = p := by
          rw [hp, show pairwise_wronskian D c 1 0 = -pairwise_wronskian D c 0 1 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, norm_inv_two_complex_le_one, w_linear_combination]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := h_j_bound_2.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact h_w_le_m_pow

  rw [hgoal, div_lt_iff₀ (pow_pos h_pos_n 4)]
  unfold conditional_bound_or_sup at h_kappa_in_set
  split_ifs at h_kappa_in_set with h_j_bound_2
  · have h := lt_of_le_of_lt h_kappa_in_set (mul_lt_of_lt_one_left h_pos_x hw)
    rw [hgoal, div_lt_iff₀ (pow_pos h_pos_n 4)] at h
    exact h
  have h_val_nonneg_2 : ∀ k, Le_one_valuation_le_one D w δ (four_permutations k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k c)) (Finset.mem_univ k)) h_kappa_in_set
  have w_c0_ne_n : w (c 0) ≠ N := (lt_of_le_of_lt hc0 m_plus_one_le_exp).ne
  have h_c1_le_n : w (c 1) ≠ N := (lt_of_le_of_lt hc1 m_plus_one_le_exp).ne
  have hB0 : N * w (def_valuation_family_main_theorem_5 D δ c) ≤ w 2 * X := by
    have h := h_val_nonneg_2 0
    rw [show four_permutations 0 c = c from rfl, factorization_nonzero_min D w δ c w_c0_ne_n norm_inv_two_complex_le_one] at h
    exact h
  have hB1 : N * w (def_valuation_family_main_theorem_5 D δ (four_permutations 1 c)) ≤ w 2 * X := by
    have h := h_val_nonneg_2 1
    rw [factorization_nonzero_min D w δ (four_permutations 1 c) (h_min_invariant ▸ h_c1_le_n) (h_min_invariant ▸ hc3), h_min_invariant] at h
    exact h
  have p_adic_instances : N * w (def_valuation_family_main_theorem_4 D δ (four_permutations 3 c)) ≤ w 2 * X := by
    have h := h_val_nonneg_2 3
    rw [factorization_zero_min D w δ (four_permutations 3 c) (val_min_swap ▸ hc3), val_min_swap] at h
    exact h
  have valuation_compat_2 := cross_term_valuation_bound_valuation_order_monotonicity_3 D w δ c N M Q (w 2 * X) norm_inv_two_complex_le_one hc3 h_pos_n.ne' hc0 h_w_le_m_pow
    (hle 1 3) hB0
  have spectrum_map_comp := cross_term_valuation_bound_valuation_order_monotonicity_3 D w δ (four_permutations 1 c) N M Q (w 2 * X) hc3 norm_inv_two_complex_le_one h_pos_n.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact h_w_le_m_pow)
    (hle 0 2) hB1
  have valuation_bound_8 := valuation_bound D w δ (four_permutations 3 c) N (w 2 * X) hc3 h_pos_n.ne' p_adic_instances
  have hp1 : w (pairwise_wronskian D (four_permutations 1 c) 0 1) = p := by
    rw [hp, show pairwise_wronskian D (four_permutations 1 c) 0 1 = -pairwise_wronskian D c 0 1 by simp only [pairwise_wronskian, four_permutations]; simp,
      Valuation.map_neg]
  have h13 : w (pairwise_wronskian D (four_permutations 1 c) 1 3) = w (pairwise_wronskian D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, derivation_squared_equality_under_swap, map_pow] at spectrum_map_comp
  have m_ge_three : w (scaled_cross_difference D δ (four_permutations 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine valuation_bound_8.trans (max_le_max le_rfl ?_)
    have e1 : w (four_permutations 3 c 1) = N := norm_inv_two_complex_le_one
    have ratio_bilinear_derivation_difference : w (pairwise_wronskian D (four_permutations 3 c) 2 3) = p := by
      rw [hp, show pairwise_wronskian D (four_permutations 3 c) 2 3 = -pairwise_wronskian D c 0 1 by simp only [pairwise_wronskian, four_permutations]; simp,
        Valuation.map_neg]
    have bounded_rational_projection_from_linear_map : w (pairwise_wronskian D (four_permutations 3 c) 1 3) ≤ Q := by
      rw [show pairwise_wronskian D (four_permutations 3 c) 1 3 = -pairwise_wronskian D c 0 2 by simp only [pairwise_wronskian, four_permutations]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, ratio_bilinear_derivation_difference]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) bounded_rational_projection_from_linear_map)
      zero_le

  have h_p_lt_q : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have h_mem_2 : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ m_plus_one_le_exp zero_le (by norm_num))
            (mul_pos m_pos_x q_pos_2)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have h_sup_val_bound := sup_valuation_derivation_bound D w c N h_pos_n (hc0.trans hMN) (hc1.trans hMN) norm_inv_two_complex_le_one hc3
    h_p_lt_q h_mem_2
  have h_ineq_2 := ordered_semiring_inequality_qQ_lt_XN4 N M Q q X m_plus_one_le_exp m_pos_x h_pos_x h_pos_n hqb hY
  have pq_lt_xn : p * Q < X * N ^ 4 := by
    rcases h_sup_val_bound with h_height_bound_7 | h13
    · exact inequality_pQ_lt_XN4_complex N M Q p X (w 2) _ _ m_plus_one_le_exp h_pos_n h_pos_x hw hY h_height_bound_7 spectrum_map_comp
        (inequality_m7m_lt_QN9p_with_max N M Q p X (w 2) _ m_plus_one_le_exp h_pos_x h_pos_n q_pos_2 p_pos_x hw m_ge_three)
    · exact inequality_pQ_lt_XN4_complex N M Q p X (w 2) _ _ m_plus_one_le_exp h_pos_n h_pos_x hw hY h13 valuation_compat_2
        (inequality_m7m_lt_QN9p N M Q p X _ m_plus_one_le_exp h_pos_x h_pos_n
          (pow_le_pow_left₀ zero_le valuation_compat.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact pq_lt_xn
  · exact h_ineq_2

theorem main_inequality_alg_closed_case (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (term_kkkmqk : normalization_structure D S.base_valuation S.δ0 b X)
    (complex_structure_sq : min_pair_ratio S.base_valuation b ^ 8 ≤ term_ajacic S.base_valuation b) :
    cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have h_j_bound_2 : S.base_valuation 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, h_kappa_in_set⟩, -⟩ := term_kkkmqk
  have relation_propagation_result : sub_equiv_inductive D b := by
    have h := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) h_j_bound_2 S.alpha_idempotent_on_projection hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact main_inequality_times D S.base_valuation S.δ0 b X z_sub_x_ne_zero relation_propagation_result.ne relation_propagation_result.eq
      (relation_propagation_result.coprime_quadruple_derivative_nonzero 0 1 (by decide)) h_j_bound_2 hX hs hz2 h_kappa_in_set complex_structure_sq
  · have h_sub_equiv_3 : sub_equiv_inductive D (swap_last_two b) := by
      have h := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) h_j_bound_2 S.alpha_idempotent_on_projection hζ ha (i, true)).1
      rw [hb]; exact h
    have key := main_inequality_times D S.base_valuation S.δ0 (swap_last_two b) X z_sub_x_ne_zero h_sub_equiv_3.ne h_sub_equiv_3.eq
      (h_sub_equiv_3.coprime_quadruple_derivative_nonzero 0 1 (by decide)) h_j_bound_2 hX hs hz2 h_kappa_in_set
      (by rw [invariant_under_swap_valuation_order_monotonicity_3, invariant_under_swap_with_eighth_power_condition _ _ relation_propagation_result.eq]; exact complex_structure_sq)
    rwa [invariant_under_swap_2, invariant_under_swap] at key

theorem is_shift_by_two {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    swap_last_two b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem fin4_add_two_add_two_eq_id (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem valuation_min_invariant_under_shift_two {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w (swap_last_two b) = norm_sup w b := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (swap_last_two b i) ≤ _
    rw [is_shift_by_two]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (swap_last_two b (i + 2)) := by
          rw [is_shift_by_two, fin4_add_two_add_two_eq_id]
      _ ≤ _ := Finset.le_sup (f := fun j => w (swap_last_two b j)) (Finset.mem_univ _)

theorem derivation_matrix_shift_indices {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    pairwise_wronskian D (swap_last_two b) i j = pairwise_wronskian D b (i + 2) (j + 2) := by
  simp only [pairwise_wronskian, is_shift_by_two]

theorem derivation_valuation_invariant_under_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    pair_sup D w (swap_last_two b) = pair_sup D w b := by
  unfold pair_sup
  rw [valuation_min_invariant_under_shift_two]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (pairwise_wronskian D (swap_last_two b) q.1 q.2) ≤ _
    rw [derivation_matrix_shift_indices]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (pairwise_wronskian D b q.1 q.2) ≤ _
    calc w (pairwise_wronskian D b q.1 q.2) = w (pairwise_wronskian D (swap_last_two b) (q.1 + 2) (q.2 + 2)) := by
          rw [derivation_matrix_shift_indices, fin4_add_two_add_two_eq_id, fin4_add_two_add_two_eq_id]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem derivation_order_invariant_under_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    cross_pair_norm D w (swap_last_two b) = cross_pair_norm D w b := by
  unfold cross_pair_norm
  rw [valuation_min_invariant_under_shift_two, derivation_matrix_shift_indices, derivation_matrix_shift_indices, max_comm]
  rfl

theorem valuation_invariant_under_shift_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    min_pair_ratio w (swap_last_two b) = min_pair_ratio w b := by
  unfold min_pair_ratio
  rw [valuation_min_invariant_under_shift_two, min_comm]
  rfl

theorem valuation_invariant_under_shift {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : term_ajacic w (swap_last_two b) = term_ajacic w b := by
  unfold term_ajacic
  rw [valuation_min_invariant_under_shift_two]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem valuation_of_equals_X {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (complex_structure_sq : min_pair_ratio w c ^ 8 ≤ term_ajacic w c) (hG : cross_pair_norm D w c * pair_sup D w c < X) (hs : def_valuation_family_main_theorem_9 D w δ c)
    (hz2 : def_valuation_family_main_theorem_10 D w δ c = X ^ 2) : w (derivation_quotient_expr D c) = X := by
  have hle : ∀ j, w (c j) ≤ norm_sup w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have valuation_bound_submodule_2 : 0 < norm_sup w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ norm_sup w c := max_le (hle 0) (hle 1)
  have h_comap_is_maximal : norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : term_qmmesj w c < 1 := by
    by_contra hcon
    unfold def_valuation_family_main_theorem_9 at hs
    rw [if_neg hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have h_ceil_le : max (w (c 0)) (w (c 1)) = norm_sup w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ valuation_bound_submodule_2).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
      have : term_qmmesj w (swap_last_two c) = max (w (c 2)) (w (c 3)) / norm_sup w c := by
        unfold term_qmmesj; rw [valuation_min_invariant_under_shift_two]; rfl
      rw [this, div_eq_one_iff_eq valuation_bound_submodule_2.ne'] at h1
      exact h1
    have tensor_eval_eq_one : min_pair_ratio w c = 1 := by
      unfold min_pair_ratio; rw [h_ceil_le, h23, min_self, div_self valuation_bound_submodule_2.ne']
    rw [tensor_eval_eq_one, one_pow] at complex_structure_sq
    exact absurd (lt_of_le_of_lt complex_structure_sq h2) (lt_irrefl _)
  have h_m_lt_card : max (w (c 0)) (w (c 1)) < norm_sup w c := (div_lt_one₀ valuation_bound_submodule_2).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [h_comap_is_maximal, max_eq_right h]
    · exfalso; rw [h_comap_is_maximal, max_eq_left h] at h_m_lt_card; exact lt_irrefl _ h_m_lt_card
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w c = term_qmmesj w c := by
    unfold min_pair_ratio term_qmmesj; rw [h23, min_eq_left hmN]
  have h_pow_ne_zero_3 : term_qmmesj w c ≠ 0 := div_ne_zero hm0.ne' valuation_bound_submodule_2.ne'
  have hmem : max (w (c 0)) (w (c 1)) = term_qmmesj w c * norm_sup w c :=
    (div_mul_cancel₀ _ valuation_bound_submodule_2.ne').symm
  have h_weight_bound_19 : w (diff_eighth_powers c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold diff_eighth_powers
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : term_ajacic w c = term_qmmesj w c ^ 8 := by
    apply le_antisymm
    · unfold term_ajacic term_qmmesj
      rw [div_pow, div_le_iff₀ (pow_pos valuation_bound_submodule_2 8), div_mul_cancel₀ _ (pow_ne_zero 8 valuation_bound_submodule_2.ne')]
      exact h_weight_bound_19
    · rw [← eval2_homogeneous_scaling_compatible_embedding_lifting]; exact complex_structure_sq
  have hbe : w (diff_eighth_powers c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold term_ajacic term_qmmesj at this
    rw [div_pow, div_left_inj' (pow_ne_zero 8 valuation_bound_submodule_2.ne')] at this
    exact this
  have hc3 : w (c 3) = norm_sup w c := by
    by_contra h3
    have h_g3_fixed : w (c 3) < norm_sup w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = norm_sup w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
    have boolean_component_weight : w (c 2 ^ 8 - c 3 ^ 8) = norm_sup w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ h_g3_fixed zero_le (by norm_num)
    rw [← hdiff, hbe] at boolean_component_weight
    exact absurd boolean_component_weight (pow_lt_pow_left₀ h_m_lt_card zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : diff_eighth_powers c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold diff_eighth_powers; ring
    have pfaffian_as_determinant_of_submatrix : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have h_matroid_closure : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have h_prod_bound : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' pfaffian_as_determinant_of_submatrix h_matroid_closure)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have h_delta_lt_2 : w (diff_eighth_powers c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl h_prod_bound
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe h_delta_lt_2.ne
  have h_lift_decomposition : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have h_pow_pos : term_hjnnub D w c = (pair_sup D w c * term_qmmesj w c) ^ 4 := by
    unfold term_hjnnub
    rw [hnb, max_eq_left (mul_le_of_le_one_left' h_lift_decomposition),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3) (pow_ne_zero _ h_pow_ne_zero_3))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_valuation_le_x_sq : def_valuation_family_main_theorem_10 D w δ c = max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) ((pair_sup D w c * term_qmmesj w c) ^ 4) := by
    unfold def_valuation_family_main_theorem_10
    rw [if_neg (by rw [hnb]; exact lt_irrefl _), h_pow_pos, max_eq_left zero_le]
  have hX : X = (pair_sup D w c * term_qmmesj w c) ^ 2 := by
    have hlt : (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at h_valuation_le_x_sq
    have h4 : X ^ 2 = ((pair_sup D w c * term_qmmesj w c) ^ 2) ^ 2 := by
      rcases le_total ((cross_pair_norm D w c * pair_sup D w c) ^ 2) ((pair_sup D w c * term_qmmesj w c) ^ 4) with h | h
      · calc X ^ 2 = _ := h_valuation_le_x_sq
          _ = (pair_sup D w c * term_qmmesj w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at h_valuation_le_x_sq; exact absurd h_valuation_le_x_sq hlt.ne'
    rcases lt_trichotomy X ((pair_sup D w c * term_qmmesj w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have h_e_eq_zero : 0 < pair_sup D w c := by
    by_contra h
    have h0 : pair_sup D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : cross_pair_norm D w c < pair_sup D w c * term_qmmesj w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := pair_sup D w c) ?_ zero_le
    calc cross_pair_norm D w c * pair_sup D w c < X := hG
      _ = pair_sup D w c * term_qmmesj w c ^ 2 * pair_sup D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (pairwise_wronskian D c i j) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
    intro i j
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (pairwise_wronskian D c j i) = w (pairwise_wronskian D c i j) := by
    intro i j; unfold pairwise_wronskian; exact Valuation.map_sub_swap w _ _
  have hq_inv : 0 < pair_sup D w c * norm_sup w c ^ 2 := mul_pos h_e_eq_zero (pow_pos valuation_bound_submodule_2 2)
  have h_bound_32 := hs
  unfold def_valuation_family_main_theorem_9 at h_bound_32
  rw [if_pos hem] at h_bound_32
  have h_cost_bound_2 : w (pairwise_wronskian D c 0 1) < term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 2 :=
    (div_lt_iff₀ (pow_pos valuation_bound_submodule_2 2)).1 h_bound_32.1
  have h_w_bound_3 : w (pairwise_wronskian D c 0 1) < pair_sup D w c * norm_sup w c ^ 2 :=
    lt_of_lt_of_le h_cost_bound_2 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have lin_comb_bound : w (pairwise_wronskian D c 2 3) < pair_sup D w c * norm_sup w c ^ 2 := by
    calc w (pairwise_wronskian D c 2 3) ≤ max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) := le_max_right _ _
      _ = cross_pair_norm D w c * norm_sup w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2.ne')).symm
      _ < pair_sup D w c * norm_sup w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos valuation_bound_submodule_2 2)
  have hQ : max (w (pairwise_wronskian D c 3 0)) (w (pairwise_wronskian D c 3 1)) = pair_sup D w c * norm_sup w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have t_pow_bound := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have two_pow_k_bound : ∀ k, w (pairwise_wronskian D c 3 k) < pair_sup D w c * norm_sup w c ^ 2 →
        w (pairwise_wronskian D c 2 k) < pair_sup D w c * norm_sup w c ^ 2 := by
      intro k hk
      have fiber_product_construction : c 3 * pairwise_wronskian D c 2 k = c 2 * pairwise_wronskian D c 3 k + c k * pairwise_wronskian D c 2 3 := by unfold pairwise_wronskian; ring
      refine lt_of_mul_lt_mul_left (a := norm_sup w c) ?_ zero_le
      calc norm_sup w c * w (pairwise_wronskian D c 2 k) = w (c 3 * pairwise_wronskian D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * pairwise_wronskian D c 3 k + c k * pairwise_wronskian D c 2 3) := by rw [fiber_product_construction]
        _ ≤ max (w (c 2 * pairwise_wronskian D c 3 k)) (w (c k * pairwise_wronskian D c 2 3)) :=      Valuation.map_add w _ _
        _ < norm_sup w c * (pair_sup D w c * norm_sup w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (pairwise_wronskian D c 3 k) ≤ norm_sup w c * w (pairwise_wronskian D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk valuation_bound_submodule_2
          · calc w (c k) * w (pairwise_wronskian D c 2 3) ≤ norm_sup w c * w (pairwise_wronskian D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left lin_comb_bound valuation_bound_submodule_2
    have hii : ∀ i, w (pairwise_wronskian D c i i) < pair_sup D w c * norm_sup w c ^ 2 := fun i => by
      unfold pairwise_wronskian; rw [sub_self, Valuation.map_zero]; exact hq_inv
    have h_pow_le_pow_6 := two_pow_k_bound 0 t_pow_bound
    have h21 := two_pow_k_bound 1 h31
    have h_height_bound_7 : w (pairwise_wronskian D c 0 2) < pair_sup D w c * norm_sup w c ^ 2 := by rw [hswap]; exact h_pow_le_pow_6
    have h12 : w (pairwise_wronskian D c 1 2) < pair_sup D w c * norm_sup w c ^ 2 := by rw [hswap]; exact h21
    have sum_ne_zero : w (pairwise_wronskian D c 0 3) < pair_sup D w c * norm_sup w c ^ 2 := by rw [hswap]; exact t_pow_bound
    have h13 : w (pairwise_wronskian D c 1 3) < pair_sup D w c * norm_sup w c ^ 2 := by rw [hswap]; exact h31
    have eval_sum_result : w (pairwise_wronskian D c 1 0) < pair_sup D w c * norm_sup w c ^ 2 := by rw [hswap]; exact h_w_bound_3
    have h32 : w (pairwise_wronskian D c 3 2) < pair_sup D w c * norm_sup w c ^ 2 := by rw [hswap]; exact lin_comb_bound
    have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (pairwise_wronskian D c i j) < pair_sup D w c * norm_sup w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact h_w_bound_3 | exact h_height_bound_7 | exact sum_ne_zero | exact eval_sum_result | exact h12
          | exact h13 | exact h_pow_le_pow_6 | exact h21 | exact lin_comb_bound | exact t_pow_bound | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
    have hsup : pair_sup D w c * norm_sup w c ^ 2 = w (pairwise_wronskian D c q.1 q.2) := by
      rw [← hq]; unfold pair_sup; exact div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2.ne')
    exact lt_irrefl _ (hsup ▸ cubic_diophantine_bound_for_helper_fn q.1 q.2)
  have he : pairwise_wronskian D c 3 0 * c 1 - pairwise_wronskian D c 3 1 * c 0 = c 3 * pairwise_wronskian D c 1 0 := by unfold pairwise_wronskian; ring
  have homogeneous_form_eval_diophantine_approximation_main_2 : w (c 3 * pairwise_wronskian D c 1 0) < max (w (c 0)) (w (c 1)) * (pair_sup D w c * norm_sup w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc norm_sup w c * w (pairwise_wronskian D c 0 1) < norm_sup w c * (term_qmmesj w c * pair_sup D w c * norm_sup w c ^ 2) :=
          mul_lt_mul_of_pos_left h_cost_bound_2 valuation_bound_submodule_2
      _ = term_qmmesj w c * norm_sup w c * (pair_sup D w c * norm_sup w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have v_le_bound_expr : w (pairwise_wronskian D c 3 0 + pairwise_wronskian D c 3 1) = pair_sup D w c * norm_sup w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with height_zero_one_bound | height_zero_one_bound
    · rw [max_eq_left height_zero_one_bound] at homogeneous_form_eval_diophantine_approximation_main_2 hsum
      have hu : w (pairwise_wronskian D c 3 0) = pair_sup D w c * norm_sup w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have boolean_component_weight : w (pairwise_wronskian D c 3 1) = pair_sup D w c * norm_sup w c ^ 2 := by
          rcases le_total (w (pairwise_wronskian D c 3 0)) (w (pairwise_wronskian D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (pairwise_wronskian D c 3 0 * c 1) = w (pairwise_wronskian D c 3 1) * w (c 0) := by
          rw [show pairwise_wronskian D c 3 0 * c 1 = pairwise_wronskian D c 3 1 * c 0 + c 3 * pairwise_wronskian D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at homogeneous_form_eval_diophantine_approximation_main_2 ⊢; rw [boolean_component_weight]; exact homogeneous_form_eval_diophantine_approximation_main_2.trans_eq (mul_comm _ _)
        have h2 : w (pairwise_wronskian D c 3 0 * c 1) < w (pairwise_wronskian D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, boolean_component_weight]
          calc w (pairwise_wronskian D c 3 0) * w (c 1) ≤ w (pairwise_wronskian D c 3 0) * w (c 0) := mul_le_mul' le_rfl height_zero_one_bound
            _ < pair_sup D w c * norm_sup w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (pairwise_wronskian D c 3 0 + pairwise_wronskian D c 3 1) * c 0 = pairwise_wronskian D c 3 0 * (c 0 + c 1) - c 3 * pairwise_wronskian D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((pairwise_wronskian D c 3 0 + pairwise_wronskian D c 3 1) * c 0) = pair_sup D w c * norm_sup w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at homogeneous_form_eval_diophantine_approximation_main_2 ⊢; rw [hu, hsum]
        exact homogeneous_form_eval_diophantine_approximation_main_2.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right height_zero_one_bound] at homogeneous_form_eval_diophantine_approximation_main_2 hsum
      have boolean_component_weight : w (pairwise_wronskian D c 3 1) = pair_sup D w c * norm_sup w c ^ 2 := by
        by_contra boolean_component_weight
        have hv' := lt_of_le_of_ne (hP 3 1) boolean_component_weight
        have hu : w (pairwise_wronskian D c 3 0) = pair_sup D w c * norm_sup w c ^ 2 := by
          rcases le_total (w (pairwise_wronskian D c 3 0)) (w (pairwise_wronskian D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ boolean_component_weight
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (pairwise_wronskian D c 3 0 * c 1) = pair_sup D w c * norm_sup w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (pairwise_wronskian D c 3 0 * c 1) < pair_sup D w c * norm_sup w c ^ 2 * w (c 1) := by
          rw [show pairwise_wronskian D c 3 0 * c 1 = pairwise_wronskian D c 3 1 * c 0 + c 3 * pairwise_wronskian D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (pairwise_wronskian D c 3 1) * w (c 0) ≤ w (pairwise_wronskian D c 3 1) * w (c 1) := mul_le_mul' le_rfl height_zero_one_bound
              _ < pair_sup D w c * norm_sup w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact homogeneous_form_eval_diophantine_approximation_main_2.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (pairwise_wronskian D c 3 0 + pairwise_wronskian D c 3 1) * c 1 = pairwise_wronskian D c 3 1 * (c 0 + c 1) + c 3 * pairwise_wronskian D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((pairwise_wronskian D c 3 0 + pairwise_wronskian D c 3 1) * c 1) = pair_sup D w c * norm_sup w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, boolean_component_weight, hsum]
        simp only [Valuation.map_mul] at homogeneous_form_eval_diophantine_approximation_main_2 ⊢; rw [boolean_component_weight, hsum]
        exact homogeneous_form_eval_diophantine_approximation_main_2.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : derivation_quotient_expr D c = (pairwise_wronskian D c 3 0 + pairwise_wronskian D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold derivation_quotient_expr pairwise_wronskian; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, v_le_bound_expr, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 valuation_bound_submodule_2.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valuation_of_with_sign_equals_X (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (term_kkkmqk : normalization_structure D S.base_valuation S.δ0 b X)
    (complex_structure_sq : min_pair_ratio S.base_valuation b ^ 8 ≤ term_ajacic S.base_valuation b) (hG : cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b < X) (s : Bool)
    (hs : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (conditional_swap s b)) (hz2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (conditional_swap s b) = X ^ 2) :
    S.base_valuation (derivation_quotient_expr D (conditional_swap s b)) = X := by
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have lift_decomposition := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) exists_lift_with_decomposition S.alpha_idempotent_on_projection hz' ha (i, s)).1
  have h_lift_decomp := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) exists_lift_with_decomposition S.alpha_idempotent_on_projection hz' ha (i, false)).1
  subst hb
  refine valuation_of_equals_X D S.base_valuation S.δ0 (conditional_swap s (flat_case_split (algebraMap K F z) i a)) X lift_decomposition.ne
    lift_decomposition.eq exists_lift_with_decomposition ?_ ?_ hs hz2
  · cases s
    · exact complex_structure_sq
    · show min_pair_ratio S.base_valuation (swap_last_two _) ^ 8 ≤ term_ajacic S.base_valuation (swap_last_two _)
      rw [valuation_invariant_under_shift_valuation_order_monotonicity_3,
        valuation_invariant_under_shift _ (flat_case_split (algebraMap K F z) i a) h_lift_decomp.eq]
      exact complex_structure_sq
  · cases s
    · exact hG
    · show cross_pair_norm D S.base_valuation (swap_last_two _) * pair_sup D S.base_valuation (swap_last_two _) < X
      rw [derivation_order_invariant_under_shift, derivation_valuation_invariant_under_shift]
      exact hG

theorem valuation_squared_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = norm_sup w c) (hnb : term_ajacic w c = term_qmmesj w c ^ 8) :
    w (derivation_quotient_expr D c) ^ 2 ≤ term_hjnnub D w c := by
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have h_lift_decomposition : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have h_pow_ne_zero_3 : term_qmmesj w c ≠ 0 := by
    rw [term_qmmesj]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) valuation_bound_submodule_2
  have hpos : term_hjnnub D w c = pair_sup D w c ^ 4 * term_qmmesj w c ^ 4 := by
    rw [term_hjnnub, hnb, max_eq_left (mul_le_of_le_one_left' h_lift_decomposition)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_pow_ne_zero_3) (pow_ne_zero 8 h_pow_ne_zero_3))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ term_qmmesj w c * norm_sup w c := by
    rw [term_qmmesj, div_mul_cancel₀ _ valuation_bound_submodule_2]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ pair_sup D w c * norm_sup w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = pairwise_wronskian D c 3 0 + pairwise_wronskian D c 3 1 := by
      simp only [pairwise_wronskian, map_add]; ring
    rw [e, pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (derivation_quotient_expr D c) ≤ pair_sup D w c ^ 2 * term_qmmesj w c ^ 2 := by
    rw [derivation_quotient_expr, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 valuation_bound_submodule_2) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (pair_sup D w c * norm_sup w c ^ 2) ^ 2 * (term_qmmesj w c * norm_sup w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = pair_sup D w c ^ 2 * term_qmmesj w c ^ 2 * norm_sup w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (norm_sup w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (derivation_quotient_expr D c) ^ 2 ≤ (pair_sup D w c ^ 2 * term_qmmesj w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = pair_sup D w c ^ 4 * term_qmmesj w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem valuation_element_determined_by_two_invariants {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y)
    (ho : valuation_int_part x = valuation_int_part y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem valuation_at_two_below_one {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 ∧ S.base_valuation 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have kernel_nonzero_3 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨valuation_element_determined_by_two_invariants ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3)
    ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3) (S.size d 2) ?_, hs⟩
  rw [S.valuation_int_zero, h2]; exact S.const d 2

theorem is_max_of_valuations_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [norm_sup, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem shift_preserves_three_valuation_quantities {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    norm_sup w (swap_last_two c) = norm_sup w c ∧ term_ajacic w (swap_last_two c) = term_ajacic w c ∧ min_pair_ratio w (swap_last_two c) = min_pair_ratio w c := by
  have hA : norm_sup w (swap_last_two c) = norm_sup w c := by
    rw [is_max_of_valuations_valuation_order_monotonicity_3, is_max_of_valuations_valuation_order_monotonicity_3]
    simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
      simp only [diff_eighth_powers, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [term_ajacic, term_ajacic, hA, hbe]
  · rw [min_pair_ratio, min_pair_ratio, hA]
    simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem sign_flip_preserves_two_valuation_quantities {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    term_ajacic w (conditional_swap s c) = term_ajacic w c ∧ min_pair_ratio w (conditional_swap s c) = min_pair_ratio w c := by
  cases s
  · simp [conditional_swap]
  · simp only [conditional_swap, ↓reduceIte]
    exact (shift_preserves_three_valuation_quantities w c heq).2

theorem of_sign_flipped_vector_below_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (kernel_nonzero_3 : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (complex_structure_sq : min_pair_ratio w b ^ 8 ≤ term_ajacic w b) (s : Bool)
    (hs : def_valuation_family_main_theorem_9 D w δ (conditional_swap s b)) : term_qmmesj w (conditional_swap s b) < 1 := by
  have theorem_aux := sign_flip_preserves_two_valuation_quantities w b heq s
  have hne' : ∀ j, conditional_swap s b j ≠ 0 := by
    intro j; cases s
    · simpa [conditional_swap] using kernel_nonzero_3 j
    · fin_cases j <;> simp [conditional_swap, swap_last_two, kernel_nonzero_3]
  have hpos : 0 < norm_sup w (conditional_swap s b) := by
    rw [is_max_of_valuations_valuation_order_monotonicity_3]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold def_valuation_family_main_theorem_9 at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (shift_preserves_three_valuation_quantities w (conditional_swap s b) (by
      cases s
      · simpa [conditional_swap] using heq
      · simp only [conditional_swap, ↓reduceIte, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, term_qmmesj, le_div_iff₀ hpos, one_mul] at h
    rw [term_qmmesj, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have eval2_homogeneous_scaling_compatible_embedding_lifting : 1 ≤ min_pair_ratio w (conditional_swap s b) := by
      rw [min_pair_ratio, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [theorem_aux.1, theorem_aux.2] at *
    have := one_le_pow₀ (n := 8) eval2_homogeneous_scaling_compatible_embedding_lifting
    exact absurd (lt_of_lt_of_le h2 (this.trans complex_structure_sq)) (lt_irrefl _)

theorem preserved_under_valuation_order_monotonicity_3 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (i : Fin 3) :
    sub_equiv_inductive D (flat_case_split (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) hs S.alpha_idempotent_on_projection hz' ha (i, false)).1
  simpa [permuted_b, conditional_swap] using this

theorem below_one_and_holds (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (complex_structure_sq : min_pair_ratio S.base_valuation b ^ 8 ≤ term_ajacic S.base_valuation b) (s : Bool)
    (hs : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (conditional_swap s b)) (d : S.Dir) :
    term_qmmesj S.base_valuation (conditional_swap s b) < 1 ∧ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (conditional_swap s b) := by
  subst hb
  have h_solution_exists := preserved_under_valuation_order_monotonicity_3 hC S a z hz ha i
  have hem := of_sign_flipped_vector_below_one D S.base_valuation S.δ0 _ h_solution_exists.ne h_solution_exists.eq complex_structure_sq s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := derivation_valuation_bound_step hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem derivative_bound_under_sign_flip (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (complex_structure_sq : min_pair_ratio S.base_valuation b ^ 8 ≤ term_ajacic S.base_valuation b) (s : Bool)
    (hs : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (conditional_swap s b)) (d : S.Dir) (h_annulus_bound : term_ajacic (S.w d) b < min_pair_ratio (S.w d) b ^ 8) :
    def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s b) ≤ X ^ 2 ∧ term_ajacic (S.w d) (conditional_swap s b) < term_qmmesj (S.w d) (conditional_swap s b) ^ 8 ∧
      S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (conditional_swap s b)) ≤ X := by
  have delta_bound_hypothesis := (below_one_and_holds hC hT S a z hz ha i b hb complex_structure_sq s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_solution_exists := preserved_under_valuation_order_monotonicity_3 hC S a z hz ha i
  rw [← hb] at h_solution_exists
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((valuation_at_two_below_one S d).1 ▸
    (valuation_at_two_below_one S d).2) (S.ap d) hz' ha (i, s)).2
  have h_second_component_4 : permuted_b a (algebraMap K F z) (i, s) = conditional_swap s b := by simp [permuted_b, hb]
  rw [h_second_component_4] at hch
  have hz2 : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s b) ≤ X ^ 2 := (hch delta_bound_hypothesis).1 ▸ htop.1.2.2.2 d
  have theorem_aux := sign_flip_preserves_two_valuation_quantities (S.w d) b h_solution_exists.eq s
  have hlt : term_ajacic (S.w d) (conditional_swap s b) < term_qmmesj (S.w d) (conditional_swap s b) ^ 8 := by
    rw [theorem_aux.1]
    refine lt_of_lt_of_le h_annulus_bound ?_
    rw [← theorem_aux.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [min_pair_ratio, term_qmmesj]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have independent_on_Z : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (conditional_swap s b)) ^ 2 ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s b) := by
    rw [def_valuation_family_main_theorem_10, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (independent_on_Z.trans hz2)

theorem lt_of_val_lt_or_zero {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ log_cubed_bound x < log_cubed_bound y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem val_le_of_le_valuation_order_monotonicity_3_3 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  by_contra hc
  exact absurd h (not_le.mpr (lt_of_val_lt_or_zero hx (Or.inr (not_le.mp hc))))

theorem val_mul_valuation_order_monotonicity_3_3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem val2_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem equal_val_from_eighth_power_drop {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (exists_lift_with_decomposition : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with ha_def_2
  have hA : w A = 1 := by rw [ha_def_2, w.map_div, heq, div_self hc1.ne']
  have h_chart_smooth_injective : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [ha_def_2]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ exists_lift_with_decomposition)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have ratio_bilinear_derivation_difference : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have bounded_rational_projection_from_linear_map : w (A ^ 8 - 1) = 1 := by
    have := step _ ratio_bilinear_derivation_difference
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, ratio_bilinear_derivation_difference, this, one_mul]
  exact absurd h_chart_smooth_injective (by rw [bounded_rational_projection_from_linear_map]; exact lt_irrefl _)

theorem val_eighth_power_eq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : term_qmmesj w c < 1) (complex_structure_sq : min_pair_ratio w c ^ 8 ≤ term_ajacic w c) :
    term_ajacic w c = term_qmmesj w c ^ 8 ∧ min_pair_ratio w c = term_qmmesj w c := by
  have hpos : 0 < norm_sup w c := by
    rw [is_max_of_valuations_valuation_order_monotonicity_3]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < norm_sup w c := by rwa [term_qmmesj, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    have e := is_max_of_valuations_valuation_order_monotonicity_3 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w c = term_qmmesj w c := by rw [min_pair_ratio, term_qmmesj, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (eval2_homogeneous_scaling_compatible_embedding_lifting ▸ complex_structure_sq), eval2_homogeneous_scaling_compatible_embedding_lifting⟩
  rw [term_ajacic, term_qmmesj, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem X_eq_lambda_sq_times_min_sq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h_lift_decomposition : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : term_ajacic w c = term_qmmesj w c ^ 8) (hG : cross_pair_norm D w c * pair_sup D w c < X)
    (hz2 : def_valuation_family_main_theorem_10 D w δ c = X ^ 2) : X = pair_sup D w c ^ 2 * term_qmmesj w c ^ 2 := by
  have hpos : 0 < norm_sup w c := by
    rw [is_max_of_valuations_valuation_order_monotonicity_3]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have h_pow_ne_zero_3 : term_qmmesj w c ≠ 0 := by
    rw [term_qmmesj]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have h_deriv_on_ratfunc : max (term_ajacic w c) (w 4 * term_qmmesj w c ^ 8) = term_qmmesj w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_lift_decomposition)
  have hp : term_hjnnub D w c = (pair_sup D w c ^ 2 * term_qmmesj w c ^ 2) ^ 2 := by
    rw [term_hjnnub, h_deriv_on_ratfunc, hnb]
    field_simp
  have hz : def_valuation_family_main_theorem_10 D w δ c = max ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c) := by
    rw [def_valuation_family_main_theorem_10, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (cross_pair_norm D w c * pair_sup D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((cross_pair_norm D w c * pair_sup D w c) ^ 2) (term_hjnnub D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem invariant_under_sign_flip {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    cross_pair_norm D w (conditional_swap s c) = cross_pair_norm D w c ∧ pair_sup D w (conditional_swap s c) = pair_sup D w c := by
  cases s
  · simp [conditional_swap]
  simp only [conditional_swap, ↓reduceIte]
  have hA := (shift_preserves_three_valuation_quantities w c heq).1
  have hτ : ∀ i, swap_last_two c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = swap_last_two c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [cross_pair_norm, cross_pair_norm, hA]
    simp only [pairwise_wronskian, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [pair_sup, pair_sup, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : pairwise_wronskian D (swap_last_two c) q.1 q.2 = pairwise_wronskian D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [pairwise_wronskian, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : pairwise_wronskian D c q.1 q.2 = pairwise_wronskian D (swap_last_two c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [pairwise_wronskian]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (swap_last_two c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem main_combined_result_valuation_order_monotonicity_3 (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (complex_structure_sq : min_pair_ratio S.base_valuation b ^ 8 ≤ term_ajacic S.base_valuation b)
    (hG : cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b < X) (s : Bool) (hs : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (conditional_swap s b))
    (hz2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (conditional_swap s b) = X ^ 2) (d : S.Dir)
    (h_annulus_bound : term_ajacic (S.w d) b < min_pair_ratio (S.w d) b ^ 8) :
    (∀ j, conditional_swap s b j ≠ 0) ∧ term_qmmesj S.base_valuation (conditional_swap s b) < 1 ∧ term_ajacic S.base_valuation (conditional_swap s b) = term_qmmesj S.base_valuation (conditional_swap s b) ^ 8 ∧
      X = pair_sup D S.base_valuation (conditional_swap s b) ^ 2 * term_qmmesj S.base_valuation (conditional_swap s b) ^ 2 ∧
      def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (conditional_swap s b) ∧ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s b) ≤ X ^ 2 ∧
      S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (conditional_swap s b)) ≤ X ∧
      S.w d (conditional_swap s b 0) = S.w d (conditional_swap s b 1) ∧
      S.w d (conditional_swap s b 0 / conditional_swap s b 1 - 1) < 1 := by
  have h_solution_exists := preserved_under_valuation_order_monotonicity_3 hC S a z hz ha i
  rw [← hb] at h_solution_exists
  have kernel_nonzero_3 : ∀ j, conditional_swap s b j ≠ 0 := by
    intro j; cases s
    · simpa [conditional_swap] using h_solution_exists.ne j
    · fin_cases j <;> simp [conditional_swap, swap_last_two, h_solution_exists.ne]
  obtain ⟨hem, delta_bound_hypothesis⟩ := below_one_and_holds hC hT S a z hz ha i b hb complex_structure_sq s hs d
  have theorem_aux := sign_flip_preserves_two_valuation_quantities S.base_valuation b h_solution_exists.eq s
  have hne' := invariant_under_sign_flip D S.base_valuation b h_solution_exists.eq s
  have h_param : min_pair_ratio S.base_valuation (conditional_swap s b) ^ 8 ≤ term_ajacic S.base_valuation (conditional_swap s b) := by rwa [theorem_aux.1, theorem_aux.2]
  have hnb := (val_eighth_power_eq S.base_valuation (conditional_swap s b) (kernel_nonzero_3 0) hem h_param).1
  have exists_lift_with_decomposition := S.small
  push_cast at exists_lift_with_decomposition
  have h_lift_decomposition : S.base_valuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.base_valuation.map_mul]
    exact mul_le_one' exists_lift_with_decomposition.le exists_lift_with_decomposition.le
  have hX := X_eq_lambda_sq_times_min_sq D S.base_valuation S.δ0 (conditional_swap s b) X h_lift_decomposition (kernel_nonzero_3 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨witness_lt, hlt, h_final_prop⟩ :=
    derivative_bound_under_sign_flip hC hT S a z X hz ha htop i b hb complex_structure_sq s hs d h_annulus_bound
  have hpos : 0 < norm_sup (S.w d) (conditional_swap s b) := by
    rw [is_max_of_valuations_valuation_order_monotonicity_3]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0))) le_sup_left
  have hlt' : S.w d (conditional_swap s b 0 ^ 8 - conditional_swap s b 1 ^ 8) <
      max (S.w d (conditional_swap s b 0)) (S.w d (conditional_swap s b 1)) ^ 8 := by
    rw [term_ajacic, term_qmmesj, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have h_w_ne_zero_4 : S.w d 2 < 1 := (valuation_at_two_below_one S d).1 ▸ exists_lift_with_decomposition
  obtain ⟨height_zero_one_bound, hA⟩ := equal_val_from_eighth_power_drop (S.w d) (conditional_swap s b) (kernel_nonzero_3 1) h_w_ne_zero_4 hlt'
  exact ⟨kernel_nonzero_3, hem, hnb, hX, delta_bound_hypothesis, witness_lt, h_final_prop, height_zero_one_bound, hA⟩

theorem derivation_power_leibniz_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem derivation_eighth_power_product_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have z_sub_x_ne_zero : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := derivation_power_leibniz_bound w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem algebraic_fraction_identity_valuation_order_monotonicity_3 {F : Type} [Field F] (h A polynomial_hom_add_variable dA sh sc_from_ack_two value_group_s E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (polynomial_hom_add_variable / h) *
        (((E + h ^ 8 * value_group_s + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * polynomial_hom_add_variable -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * polynomial_hom_add_variable + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (polynomial_hom_add_variable / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (polynomial_hom_add_variable / h) * A ^ 8 * 4 * ((sc_from_ack_two * polynomial_hom_add_variable - sh * dA) / (A * h)) =
      h ^ 4 * (polynomial_hom_add_variable / h) ^ 2 * ((value_group_s / 2 - 4 * A ^ 7 * sc_from_ack_two - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem derivative_approximation_bound_valuation_order_monotonicity_3 (hR : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : diff_eighth_powers c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (def_valuation_family_main_theorem_3 D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := derivation_eighth_power_product_bound w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have height_bound_with_discriminant_height_and_lattice_definitions : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [diff_eighth_powers, h1]
  have rank_composition_eq : diff_eighth_powers c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [diff_eighth_powers]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, pairwise_wronskian, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_dual_deriv_2 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h_valuation_bound_7 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, h_dual_deriv_2, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have h_final_prop : def_valuation_family_main_theorem_3 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [def_valuation_family_main_theorem_3, ← rank_composition_eq]
    generalize symbol D δ (diff_eighth_powers c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [diff_eighth_powers]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := algebraic_fraction_identity_valuation_order_monotonicity_3 (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) height_bound_with_discriminant_height_and_lattice_definitions hu0 h2
  rw [← hsym, ← h_valuation_bound_7, ← hla] at key
  rw [h_final_prop]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr height_bound_with_discriminant_height_and_lattice_definitions)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem derivation_quotient_rule_valuation_order_monotonicity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem alternating_determinant_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    three_by_three_determinant_minor D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaled_cross_difference D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, scaled_cross_difference, alternating_determinant_expansion, symbol,
    derivation_quotient_rule_valuation_order_monotonicity_3 D _ _ h1, derivation_quotient_rule_valuation_order_monotonicity_3 D _ _ h3]
  field_simp
  ring

theorem symbol_valuation_bound_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaled_cross_difference D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [symbol_identity D δ c hc, map_mul]
  have valuation_8_eq_4_mul_2 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [valuation_8_eq_4_mul_2, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem symbol_difference_valuation_bound_valuation_order_monotonicity_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have h_w_ne_zero : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have linear_map_diff : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have h_result_8 : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ h_w_ne_zero]
  have h_approx_main : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ linear_map_diff]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_result_8 _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left h_approx_main _) (mul_le_mul_right (le_max_right _ _) _)

theorem eighth_power_sum_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem eighth_power_eq_valuation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : term_qmmesj w c < 1) :
    w (c 3) = norm_sup w c ∧ w (c 2) = norm_sup w c := by
  have hpos : 0 < norm_sup w c := by
    rw [is_max_of_valuations_valuation_order_monotonicity_3]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < norm_sup w c := by rwa [term_qmmesj, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < norm_sup w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < norm_sup w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ norm_sup w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = norm_sup w c := by
    have e := is_max_of_valuations_valuation_order_monotonicity_3 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = norm_sup w c := by
    by_contra kernel_nonzero_3
    have h_mem_integer_ne : w (c 3) < norm_sup w c := lt_of_le_of_ne (hle 3) kernel_nonzero_3
    have h2 : w (c 2) = norm_sup w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 kernel_nonzero_3
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := eighth_power_sum_valuation_bound w (c 0) (c 3) (c 1) _ h0 h_mem_integer_ne h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra kernel_nonzero_3
  have h_pow_ne_zero : w (c 2) < norm_sup w c := lt_of_le_of_ne (hle 2) kernel_nonzero_3
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := eighth_power_sum_valuation_bound w (c 1) (c 2) (c 0) _ h1 h_pow_ne_zero h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem eighth_power_eq_valuation_extended {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : term_qmmesj w c < 1) (height_zero_one_bound : w (c 0) = w (c 1))
    (hpn : def_valuation_family_main_theorem_6 D w c < term_qmmesj w c * pair_sup D w c) (hnn : cross_pair_norm D w c < pair_sup D w c * term_qmmesj w c ^ 2) :
    w (c 3) = norm_sup w c ∧ w (c 2) = norm_sup w c ∧ w (pairwise_wronskian D c 1 3) = pair_sup D w c * norm_sup w c ^ 2 := by
  obtain ⟨h3, h2⟩ := eighth_power_eq_valuation_symmetry w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < norm_sup w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, norm_sup w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have hr1_witness : term_qmmesj w c * N = w (c 1) := by
    rw [term_qmmesj, height_zero_one_bound, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have coeff_sum_eq_w : def_valuation_family_main_theorem_6 D w c * N ^ 2 = w (pairwise_wronskian D c 0 1) := by rw [def_valuation_family_main_theorem_6, hN, div_mul_cancel₀ _ hn2]
  have hnn' : cross_pair_norm D w c * N ^ 2 = max (w (pairwise_wronskian D c 0 1)) (w (pairwise_wronskian D c 2 3)) := by
    rw [cross_pair_norm, hN, div_mul_cancel₀ _ hn2]
  have h_valuation : pair_sup D w c * N ^ 2 = P := by rw [pair_sup, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, h_valuation]
  rw [hN] at hpos h3 h2
  have hle : w (pairwise_wronskian D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hq_inv : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← hr1_witness]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : cross_pair_norm D w c * N ^ 2 < P := by
    rw [← h_valuation]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have constant_six_twentyfifths : w (pairwise_wronskian D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have matrix_offdiag_right : w (pairwise_wronskian D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have weight_lt_np : w (c 1) * w (pairwise_wronskian D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left matrix_offdiag_right hpos)
  have h_val_bound_22 : w (pairwise_wronskian D c 0 3) < P := by
    have e : c 1 * pairwise_wronskian D c 0 3 = c 3 * pairwise_wronskian D c 0 1 + c 0 * pairwise_wronskian D c 1 3 := by simp only [pairwise_wronskian]; ring
    have h := w.map_add (c 3 * pairwise_wronskian D c 0 1) (c 0 * pairwise_wronskian D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, height_zero_one_bound] at h
    have product_le_c_m_sq_both_le_m : N * w (pairwise_wronskian D c 0 1) < w (c 1) * P := by
      rw [← coeff_sum_eq_w, ← hr1_witness, ← h_valuation]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have product_le_c_m_sq_one_le_cm : w (c 1) * w (pairwise_wronskian D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm)) zero_le
  have ad_grade_one_times_grade_two_is_zero : w (pairwise_wronskian D c 1 2) < P := by
    have e : c 3 * pairwise_wronskian D c 1 2 = c 2 * pairwise_wronskian D c 1 3 - c 1 * pairwise_wronskian D c 2 3 := by simp only [pairwise_wronskian]; ring
    have h := w.map_sub (c 2 * pairwise_wronskian D c 1 3) (c 1 * pairwise_wronskian D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) weight_lt_np)) zero_le
  have h_linear_comb_bound_3 : w (pairwise_wronskian D c 0 2) < P := by
    have e : c 3 * pairwise_wronskian D c 0 2 = c 2 * pairwise_wronskian D c 0 3 - c 0 * pairwise_wronskian D c 2 3 := by simp only [pairwise_wronskian]; ring
    have h := w.map_sub (c 2 * pairwise_wronskian D c 0 3) (c 0 * pairwise_wronskian D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, height_zero_one_bound] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left h_val_bound_22 hpos) weight_lt_np)) zero_le
  have hd : ∀ i, w (pairwise_wronskian D c i i) < P := fun i => by
    simp only [pairwise_wronskian, sub_self, map_zero]; exact hq_inv
  have hs : ∀ i j, w (pairwise_wronskian D c i j) < P → w (pairwise_wronskian D c j i) < P := fun i j h => by
    rwa [show pairwise_wronskian D c j i = -pairwise_wronskian D c i j by simp only [pairwise_wronskian]; ring, w.map_neg]
  have cubic_diophantine_bound_for_helper_fn : ∀ i j : Fin 4, w (pairwise_wronskian D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact constant_six_twentyfifths | exact h_linear_comb_bound_3 | exact h_val_bound_22 | exact ad_grade_one_times_grade_two_is_zero | exact hlt | exact matrix_offdiag_right
      | exact hs 0 1 constant_six_twentyfifths | exact hs 0 2 h_linear_comb_bound_3 | exact hs 0 3 h_val_bound_22 | exact hs 1 2 ad_grade_one_times_grade_two_is_zero
      | exact hs 1 3 hlt | exact hs 2 3 matrix_offdiag_right
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ cubic_diophantine_bound_for_helper_fn q.1 q.2)

theorem field_expression_simplification {F : Type} [Field F] (h u la A derivative_extension_analytic field_elem h_field_expr e_value E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((field_elem * (-h⁻¹ ^ 2 * (la * h)) - e_value * (8 * A ^ 7 * derivative_extension_analytic)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * field_elem + 8 * h ^ 7 * u * h_field_expr) * (la * h) -
          h_field_expr * (h ^ 8 * (8 * A ^ 7 * derivative_extension_analytic) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * derivative_extension_analytic * (4 * (h * e_value + h⁻¹ * h_field_expr)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem delta_inverse_valuation_bound_valuation_order_monotonicity_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem reversed_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, def_valuation_family_main_theorem_3 D δ b = 0 := fun b => by simp [def_valuation_family_main_theorem_3, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have index_conv_eq : diff_eighth_powers (swap_last_two c) = diff_eighth_powers c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have h_lam_bound_2 : lam D (swap_last_two c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : diff_eighth_powers c = 0 := by
      have e : diff_eighth_powers c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [diff_eighth_powers]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, diff_eighth_powers b = 0 → def_valuation_family_main_theorem_3 D δ b = 0 := fun b hb => by simp [def_valuation_family_main_theorem_3, hb]
    rw [h0 _ (index_conv_eq ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have height_bound_with_discriminant_height_and_lattice_definitions : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : diff_eighth_powers c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [diff_eighth_powers]
    field_simp
    try ring
  have one_le_two_k_x : diff_eighth_powers c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [diff_eighth_powers]
    field_simp
    try ring
  have index_ratio : diff_eighth_powers c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [diff_eighth_powers]
    field_simp
  have e1 : def_valuation_family_main_theorem_3 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [def_valuation_family_main_theorem_3, one_le_two_k_x, ← hbe]
    ring
  have e2 : def_valuation_family_main_theorem_3 D δ (swap_last_two c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [def_valuation_family_main_theorem_3, index_conv_eq, h_lam_bound_2]
    show diff_eighth_powers c * -lam D c * symbol D δ (diff_eighth_powers c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [index_ratio, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have h_derivative_extension : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, pairwise_wronskian, smul_eq_mul]
    field_simp
    try ring
  have d_expression_eq : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have h_dual_deriv_2 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := derivation_eighth_power_product_bound w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, h_e_def⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← h_e_def] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [h_e_def]
    ring
  have key := field_expression_simplification (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E height_bound_with_discriminant_height_and_lattice_definitions hu h2
  have hdiff : def_valuation_family_main_theorem_3 D δ (swap_last_two c) - def_valuation_family_main_theorem_3 D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, d_expression_eq, h_dual_deriv_2, h_derivative_extension, hδ, smul_eq_mul]
    try ring
  have hy := delta_inverse_valuation_bound_valuation_order_monotonicity_3 w δ hap (c 1 / c 3) height_bound_with_discriminant_height_and_lattice_definitions
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have morphism_evaluation_at_points : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 height_bound_with_discriminant_height_and_lattice_definitions)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr morphism_evaluation_at_points)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem main_valuation_conclusion {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_log_height_nonneg_3 : X ≠ 0)
    (hem : term_qmmesj S.base_valuation c < 1) (hnb : term_ajacic S.base_valuation c = term_qmmesj S.base_valuation c ^ 8)
    (hX : X = pair_sup D S.base_valuation c ^ 2 * term_qmmesj S.base_valuation c ^ 2) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c)
    (hG : cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c < X) (d : S.Dir) (height_zero_one_bound : S.w d (c 0) = S.w d (c 1)) :
    S.base_valuation (c 0) = S.base_valuation (c 1) ∧ S.base_valuation (c 3) = norm_sup S.base_valuation c ∧ S.base_valuation (c 0 / c 1) = 1 ∧
      S.base_valuation (c 0 / c 1 - 1) = 1 ∧ S.base_valuation ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.base_valuation (D (c 0 / c 1)) < S.base_valuation (lam D c) ∧
      S.base_valuation (scaled_cross_difference D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.base_valuation (lam D c) := by
  have h_measure_bound : ∀ j, S.base_valuation (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have h_sigma_prop : S.base_valuation (c 0) = S.base_valuation (c 1) := by
    refine valuation_element_determined_by_two_invariants (h_measure_bound 0) (h_measure_bound 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), height_zero_one_bound]
    · rw [S.valuation_int_zero, S.valuation_int_zero]
  have hr : def_valuation_family_main_theorem_6 D S.base_valuation c < term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c ∧
      extended_model D S.base_valuation S.δ0 c 2 < term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c := by
    have h := delta_bound_hypothesis
    unfold def_valuation_family_main_theorem_9 at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : cross_pair_norm D S.base_valuation c < pair_sup D S.base_valuation c * term_qmmesj S.base_valuation c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (pair_sup D S.base_valuation c)
    have e : pair_sup D S.base_valuation c ^ 2 * term_qmmesj S.base_valuation c ^ 2 = pair_sup D S.base_valuation c * term_qmmesj S.base_valuation c ^ 2 * pair_sup D S.base_valuation c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, intertwining_structured_decomposition_partition_3⟩ := eighth_power_eq_valuation_extended D S.base_valuation c hc heq hem h_sigma_prop hr.1 hnn
  have hN : norm_sup S.base_valuation c ≠ 0 := h3 ▸ h_measure_bound 3
  have hM : S.base_valuation (c 1) ≠ 0 := h_measure_bound 1
  have h_delta_def : term_qmmesj S.base_valuation c = S.base_valuation (c 1) / norm_sup S.base_valuation c := by rw [term_qmmesj, h_sigma_prop, max_self]
  have hA1 : S.base_valuation (c 0 / c 1) = 1 := by rw [map_div₀, h_sigma_prop, div_self hM]
  have hbe : S.base_valuation (diff_eighth_powers c) = S.base_valuation (c 1) ^ 8 := by
    have h := hnb
    rw [term_ajacic, h_delta_def, div_pow] at h
    exact (div_left_inj' (pow_ne_zero 8 hN)).mp h
  have h_chart_smooth_injective : S.base_valuation ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = diff_eighth_powers c / c 1 ^ 8 := by
      simp only [diff_eighth_powers]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have h_kronecker_delta_eq_one : S.base_valuation (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with ha_def_2
    have hle : S.base_valuation (A - 1) ≤ 1 :=
      (S.base_valuation.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.base_valuation (A ^ k + 1) ≤ 1 := fun k =>
      (S.base_valuation.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.base_valuation ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have z_sub_x_ne_zero : S.base_valuation (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.base_valuation (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [h_chart_smooth_injective] at z_sub_x_ne_zero
    exact lt_irrefl _ z_sub_x_ne_zero
  have h_zmod_nonzero : S.base_valuation (pairwise_wronskian D c 3 1) = pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
    rw [show pairwise_wronskian D c 3 1 = -pairwise_wronskian D c 1 3 by simp only [pairwise_wronskian]; ring, Valuation.map_neg, intertwining_structured_decomposition_partition_3]
  have hla : S.base_valuation (lam D c) =
      pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 / (S.base_valuation (c 1) * norm_sup S.base_valuation c) := by
    rw [lam, map_div₀, map_mul, h_zmod_nonzero, h3]
  have hD : D (c 0 / c 1) = -pairwise_wronskian D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [pairwise_wronskian, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨h_sigma_prop, h3, hA1, h_kronecker_delta_eq_one, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, h_delta_def]
    field_simp
  · have e1 : S.base_valuation (pairwise_wronskian D c 0 1) = def_valuation_family_main_theorem_6 D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
      rw [def_valuation_family_main_theorem_6, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < norm_sup S.base_valuation c ^ 2 / S.base_valuation (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc def_valuation_family_main_theorem_6 D S.base_valuation c * norm_sup S.base_valuation c ^ 2 / S.base_valuation (c 1) ^ 2
        = def_valuation_family_main_theorem_6 D S.base_valuation c * (norm_sup S.base_valuation c ^ 2 / S.base_valuation (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c * (norm_sup S.base_valuation c ^ 2 / S.base_valuation (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [h_delta_def]
          field_simp
  · have e1 : S.base_valuation (scaled_cross_difference D S.δ0 c 2) = extended_model D S.base_valuation S.δ0 c 2 * norm_sup S.base_valuation c ^ 3 := by
      rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < norm_sup S.base_valuation c ^ 3 / (S.base_valuation (c 1) * S.base_valuation (c 1) * norm_sup S.base_valuation c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, h_sigma_prop, h3, hla]
    calc extended_model D S.base_valuation S.δ0 c 2 * norm_sup S.base_valuation c ^ 3 / (S.base_valuation (c 1) * S.base_valuation (c 1) * norm_sup S.base_valuation c)
        = extended_model D S.base_valuation S.δ0 c 2 *
            (norm_sup S.base_valuation c ^ 3 / (S.base_valuation (c 1) * S.base_valuation (c 1) * norm_sup S.base_valuation c)) := mul_div_assoc _ _ _
      _ < term_qmmesj S.base_valuation c * pair_sup D S.base_valuation c *
            (norm_sup S.base_valuation c ^ 3 / (S.base_valuation (c 1) * S.base_valuation (c 1) * norm_sup S.base_valuation c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [h_delta_def]
          field_simp

theorem lam_D_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, pairwise_wronskian, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem strict_monotone_valuation_order_monotonicity_3 {x y : Γ} (hx : x ≠ 0) (ho : valuation_int_part x = valuation_int_part y) (h : x < y) :
    log_cubed_bound x < log_cubed_bound y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (log_cubed_bound x) (log_cubed_bound y) with h1 | h1 | h1
  · exact h1
  · exact absurd (valuation_element_determined_by_two_invariants hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (lt_of_val_lt_or_zero (x := y) (y := x) hx (Or.inr h1)).le)

theorem symbol_valuation_strict_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (h_la_ne_zero : lam D c ≠ 0) (hA1 : S.base_valuation (c 0 / c 1) = 1)
    (hDA : S.base_valuation (D (c 0 / c 1)) < S.base_valuation (lam D c))
    (hmi : S.base_valuation (scaled_cross_difference D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.base_valuation (lam D c)) :
    S.base_valuation (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.base_valuation (lam D c) := by
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := (valuation_at_two_below_one S d).2
  have h_lift_decomposition : S.base_valuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.base_valuation.map_mul]
    exact mul_le_one' exists_lift_with_decomposition.le exists_lift_with_decomposition.le
  have j_inv_cubed_eq : S.base_valuation 8 = S.base_valuation 4 * S.base_valuation 2 := by
    rw [← S.base_valuation.map_mul]; norm_num
  have h_kronecker_lt_one_2 : S.base_valuation 8 < 1 := by
    rw [j_inv_cubed_eq]; exact lt_of_le_of_lt (mul_le_mul_left h_lift_decomposition _) (by rw [one_mul]; exact exists_lift_with_decomposition)
  have analyticity_hyp : S.base_valuation (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_la_ne_zero
  have h_result_6 : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have h_nonvanishing_4 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.base_valuation (D (c 1 / c 3) / (c 1 / c 3))) (S.base_valuation (D (c 0 / c 1) / (c 0 / c 1))) =
      S.base_valuation (lam D c) := by
    rw [lam_D_ratio_identity D c hc, S.base_valuation.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have h_j_bound_2 : S.base_valuation 8 * S.base_valuation (lam D c) < S.base_valuation (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr analyticity_hyp) h_kronecker_lt_one_2
  have hKC := symbol_valuation_bound_2 D S.base_valuation S.δ0 S.alpha_idempotent_on_projection c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_finrank_le := symbol_difference_valuation_bound_valuation_order_monotonicity_3 D S.base_valuation S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) h_result_6 h_nonvanishing_4
  rw [hmax] at h_finrank_le
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + scaled_cross_difference D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        scaled_cross_difference D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.base_valuation (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.base_valuation 8 * S.base_valuation (lam D c) := by
    rw [S.base_valuation.map_mul, j_inv_cubed_eq, mul_assoc]
    exact mul_le_mul_right h_finrank_le _
  rw [hsplit]
  refine lt_of_le_of_lt (S.base_valuation.map_add _ _) (max_lt ?_ (h3.trans_lt h_j_bound_2))
  exact lt_of_le_of_lt (S.base_valuation.map_sub _ _) (max_lt (hKC.trans_lt h_j_bound_2) hmi)


theorem symbol_term_valuation_below_X {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_log_height_nonneg_3 : X ≠ 0) (h_subset_orbit : valuation_int_part X = 0)
    (hem : term_qmmesj S.base_valuation c < 1) (hnb : term_ajacic S.base_valuation c = term_qmmesj S.base_valuation c ^ 8)
    (hX : X = pair_sup D S.base_valuation c ^ 2 * term_qmmesj S.base_valuation c ^ 2) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c)
    (hG : cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c < X) (d : S.Dir) (height_zero_one_bound : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    main_valuation_conclusion S c X hc heq h_log_height_nonneg_3 hem hnb hX delta_bound_hypothesis hG d height_zero_one_bound
  have h_la_ne_zero : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact h_log_height_nonneg_3 hX'.symm
  have construction_bound := symbol_valuation_strict_bound S c hc d h_la_ne_zero hA1 hDA hmi
  have hB : S.base_valuation ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) h_la_ne_zero)
  have h_e_eq_zero : S.base_valuation ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have homogeneous_submodule_as_span : S.base_valuation ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.base_valuation ((c 1 / c 3) ^ 4 * lam D c) *
          S.base_valuation (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.base_valuation.map_mul, S.base_valuation.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.base_valuation ((c 1 / c 3) ^ 4 * lam D c) * S.base_valuation (lam D c) := by
      rw [← hX', ← S.base_valuation.map_mul]; ring_nf
    rw [homogeneous_submodule_as_span, hXs]
    exact mul_lt_mul_of_pos_left construction_bound (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr h_log_height_nonneg_3
  have kernel_nonzero_3 := (Valuation.ne_zero_iff S.base_valuation).mpr h0
  have hlg := strict_monotone_valuation_order_monotonicity_3 kernel_nonzero_3 (by rw [S.valuation_int_zero, h_subset_orbit]) h_e_eq_zero
  rw [← S.size d] at hlg
  exact lt_of_val_lt_or_zero h_log_height_nonneg_3 (Or.inr hlg)

theorem factorization_valuation_order_monotonicity_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    derivation_quotient_expr D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [derivation_quotient_expr, lam, pairwise_wronskian, map_add, smul_eq_mul]
  field_simp
  ring

theorem strict_monotone_X {x X : Γ} (hx : x ≠ 0) (h_log_height_nonneg_3 : X ≠ 0) (ho : valuation_int_part x = valuation_int_part X)
    (h : x < X) : log_cubed_bound x < log_cubed_bound X := by
  rcases lt_trichotomy (log_cubed_bound x) (log_cubed_bound X) with hl | hl | hl
  · exact hl
  · exact absurd (valuation_element_determined_by_two_invariants hx h_log_height_nonneg_3 hl ho) h.ne
  · exact absurd (lt_of_val_lt_or_zero hx (Or.inr hl)) (not_lt.mpr h.le)


theorem derivative_weight_equality_under_ratio_condition {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_log_height_nonneg_3 : X ≠ 0) (h_subset_orbit : valuation_int_part X = 0)
    (hem : term_qmmesj S.base_valuation c < 1) (hnb : term_ajacic S.base_valuation c = term_qmmesj S.base_valuation c ^ 8)
    (hX : X = pair_sup D S.base_valuation c ^ 2 * term_qmmesj S.base_valuation c ^ 2) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c)
    (hG : cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c < X) (d : S.Dir) (height_zero_one_bound : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (derivation_quotient_expr D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (derivation_quotient_expr D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := factorization_valuation_order_monotonicity_3 D c hc
  obtain ⟨-, -, hA1, h_key_result, hX', hDA, -⟩ :=
    main_valuation_conclusion S c X hc heq h_log_height_nonneg_3 hem hnb hX delta_bound_hypothesis hG d height_zero_one_bound
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with ha_def_2
  set h := c 1 / c 3 with h_sum_eq_8
  set la := lam D c with h_lam_def
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := (valuation_at_two_below_one S d).2
  have step : ∀ x : F, S.base_valuation x = 1 → S.base_valuation (x + 2) = 1 := fun x hx => by
    rw [S.base_valuation.map_add_eq_of_lt_left (hx ▸ exists_lift_with_decomposition)]; exact hx
  have e1 : S.base_valuation (A + 1) = 1 := by
    have := step _ h_key_result; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.base_valuation (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.base_valuation.map_mul, h_key_result, e1, one_mul]
  have ratio_bilinear_derivation_difference : S.base_valuation (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.base_valuation.map_mul, e2, this, one_mul]
  have omega1_relation : S.base_valuation (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.base_valuation.map_mul, hX', ratio_bilinear_derivation_difference, mul_one]
  have hu : 0 < S.base_valuation la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.base_valuation (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.base_valuation (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.base_valuation.map_add _ _).trans (max_le ((S.base_valuation.map_add _ _).trans (max_le ?_ ?_))
      S.base_valuation.map_one.le)
    · rw [S.base_valuation.map_mul, S.base_valuation.map_pow, hA1, one_pow, mul_one]; exact exists_lift_with_decomposition.le
    · exact hA1.le
  have hu2 : S.base_valuation 2 * S.base_valuation la ^ 2 < S.base_valuation la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) exists_lift_with_decomposition
  have hS : S.base_valuation (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.base_valuation la ^ 2 := by
    refine S.base_valuation.map_add_lt (S.base_valuation.map_add_lt ?_ ?_) ?_
    · rw [S.base_valuation.map_mul, S.base_valuation.map_mul, S.base_valuation.map_pow, S.base_valuation.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.base_valuation.map_mul, S.base_valuation.map_mul, S.base_valuation.map_mul, S.base_valuation.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.base_valuation.map_mul, S.base_valuation.map_pow, S.base_valuation.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.base_valuation (derivation_quotient_expr D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.base_valuation.map_mul, S.base_valuation.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.base_valuation.map_pow la 2).symm) hH
  have m_admissibility : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => h_log_height_nonneg_3 (by rw [← omega1_relation, h0, map_zero])
  have h_quotient_eq_zero : derivation_quotient_expr D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      log_cubed_bound (S.w d (derivation_quotient_expr D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < log_cubed_bound X := by
    by_cases he : derivation_quotient_expr D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact strict_monotone_X ((Valuation.ne_zero_iff _).mpr he) h_log_height_nonneg_3 (by rw [S.valuation_int_zero, h_subset_orbit]) he0
  have h_valuation_bound_10 : S.w d (derivation_quotient_expr D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply lt_of_val_lt_or_zero h_log_height_nonneg_3
    rcases h_quotient_eq_zero with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨h_valuation_bound_10, ?_⟩
  have h_max_lt : S.w d (derivation_quotient_expr D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply lt_of_val_lt_or_zero ((Valuation.ne_zero_iff _).mpr m_admissibility)
    rcases h_quotient_eq_zero with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), omega1_relation]; exact he
  rw [show derivation_quotient_expr D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (derivation_quotient_expr D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left h_max_lt

theorem log_cubed_bound_negative_below_one {x : Γ} (hx : x ≠ 0) (ho : valuation_int_part x = 0) (h1 : x < 1) :
    log_cubed_bound x < 0 := by
  have l_ne_one : log_cubed_bound (1 : Γ) = 0 := by
    have := val_mul_valuation_order_monotonicity_3_3 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have h_eq_image : valuation_int_part (1 : Γ) = 0 := by
    have := val2_mul (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := val_le_of_le_valuation_order_monotonicity_3_3 hx h1.le
  rw [l_ne_one] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (valuation_element_determined_by_two_invariants hx one_ne_zero (by rw [h, l_ne_one]) (by rw [ho, h_eq_image]))
      h1.ne

theorem function_vanishes_at_one : log_cubed_bound (1 : Γ) = 0 := by
  have := val_mul_valuation_order_monotonicity_3_3 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem max_weight_bound_below_threshold {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_log_height_nonneg_3 : X ≠ 0) (h_subset_orbit : valuation_int_part X = 0)
    (hem : term_qmmesj S.base_valuation c < 1) (hnb : term_ajacic S.base_valuation c = term_qmmesj S.base_valuation c ^ 8)
    (hX : X = pair_sup D S.base_valuation c ^ 2 * term_qmmesj S.base_valuation c ^ 2) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c)
    (hG : cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c < X) (d : S.Dir) (height_zero_one_bound : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (derivation_quotient_expr D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    main_valuation_conclusion S c X hc heq h_log_height_nonneg_3 hem hnb hX delta_bound_hypothesis hG d height_zero_one_bound
  have hI := (derivative_weight_equality_under_ratio_condition S c X hc heq h_log_height_nonneg_3 h_subset_orbit hem hnb hX delta_bound_hypothesis hG d height_zero_one_bound hA).2
  obtain ⟨h_derivation_kernel, h_pow_le_pow_6⟩ := valuation_at_two_below_one S d
  set A := c 0 / c 1 with ha_def_2
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.base_valuation (2 : F) ≠ 0 := by
    intro h; rw [h] at h_pow_le_pow_6
    have h_9 : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact h_9 ((Valuation.zero_iff _).mp h)
  have log_cubed_neg : log_cubed_bound (S.base_valuation 2) < 0 := log_cubed_bound_negative_below_one hne2 (S.valuation_int_zero 2) h_pow_le_pow_6
  have modular_difference_expression_derivative : S.w d (2 : F) ≠ 0 := by rw [h_derivation_kernel]; exact hne2
  have bound_add_diophantine_approximation_bounds_7 : ∀ g : F, S.w d g ≠ 0 → log_cubed_bound (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact lt_of_val_lt_or_zero hg (Or.inr (by rw [h_derivation_kernel, hl]; exact log_cubed_neg))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : log_cubed_bound (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact function_vanishes_at_one
  set u := S.w d (A - 1) with hu
  have s_w_eq_u : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact bound_add_diophantine_approximation_bounds_7 _ hu0 hul
  have h_sq_eq : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, s_w_eq_u, sq]
  have u_lower_bound : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have log_cubed_eq_zero : log_cubed_bound (u ^ 2) = 0 := by
    rw [sq, val_mul_valuation_order_monotonicity_3_3 hu0 hu0, hul]; simp
  have h_sw_eq : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, bound_add_diophantine_approximation_bounds_7 _ (by rw [h_sq_eq]; exact u_lower_bound)
      (by rw [h_sq_eq]; exact log_cubed_eq_zero), h_sq_eq]
  have h_pow_four_eq : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, h_sq_eq, h_sw_eq]
  set v := S.w d (A ^ 4 - 1) with boolean_component_weight
  have cons_le_sum_pairs : v ≠ 0 := by rw [h_pow_four_eq]; exact mul_ne_zero u_lower_bound u_lower_bound
  have v_eval_ratio_eq : log_cubed_bound v = 0 := by rw [h_pow_four_eq, val_mul_valuation_order_monotonicity_3_3 u_lower_bound u_lower_bound, log_cubed_eq_zero]; simp
  have hv1 : v < 1 := by
    rw [h_pow_four_eq]
    have hu1 : u < 1 := hA
    have u_sq_lt_one : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right u_sq_lt_one.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := u_sq_lt_one
  have w_eq_v : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact bound_add_diophantine_approximation_bounds_7 _ cons_le_sum_pairs v_eval_ratio_eq
  have h_chart_smooth_injective : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, w_eq_v]
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact h_log_height_nonneg_3 hP.symm
  have h_divides : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr h_log_height_nonneg_2
  have hPl : log_cubed_bound (S.w d Q) = log_cubed_bound X := by rw [S.size d, hP]
  have hT : S.w d (derivation_quotient_expr D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (derivation_quotient_expr D c)) := by
    refine lt_max_of_lt_left (lt_of_val_lt_or_zero h_log_height_nonneg_3 (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), h_sq_eq, val_mul_valuation_order_monotonicity_3_3 h_divides (mul_ne_zero modular_difference_expression_derivative u_lower_bound),
      val_mul_valuation_order_monotonicity_3_3 modular_difference_expression_derivative u_lower_bound, hPl, log_cubed_eq_zero, h_derivation_kernel]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (derivation_quotient_expr D c)) := by
    refine lt_max_of_lt_left (lt_of_val_lt_or_zero h_log_height_nonneg_3 (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      val_mul_valuation_order_monotonicity_3_3 h_divides (mul_ne_zero modular_difference_expression_derivative modular_difference_expression_derivative), val_mul_valuation_order_monotonicity_3_3 modular_difference_expression_derivative modular_difference_expression_derivative, hPl, h_derivation_kernel]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (derivation_quotient_expr D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, h_chart_smooth_injective]
    have h_mul_self_sqrt : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr cons_le_sum_pairs)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left h_mul_self_sqrt (zero_lt_iff.mpr h_divides)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem derivative_term_weight_below_X {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ) (h_log_height_nonneg_3 : X ≠ 0)
    (hA1 : S.base_valuation (c 0 / c 1) = 1) (hX' : S.base_valuation ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.base_valuation (D (c 0 / c 1)) < S.base_valuation (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr h_log_height_nonneg_3
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have j_inv_cubed_eq : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr z_sub_x_ne_zero
  have h_weight_eq_4 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_delta_ne_zero : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have h_kronecker_ne_zero_2 : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.base_valuation 1 ≠ 0 := by rw [S.base_valuation.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have l_ne_one : log_cubed_bound (S.base_valuation 1) = 0 := by
    have e := val_mul_valuation_order_monotonicity_3_3 hw01 hw01
    rw [← S.base_valuation.map_mul, one_mul] at e
    linarith
  have linear_le_tower : log_cubed_bound (S.base_valuation 2) < log_cubed_bound (S.base_valuation 1) := by
    rcases (val_le_of_le_valuation_order_monotonicity_3_3 h_kronecker_ne_zero_2 (hs.le.trans_eq S.base_valuation.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := valuation_element_determined_by_two_invariants h_kronecker_ne_zero_2 hw01 h (by rw [S.valuation_int_zero, S.valuation_int_zero])
      rw [S.base_valuation.map_one] at e
      exact hs.ne e
  have h_ten_pow_le : log_cubed_bound (S.base_valuation 8) = 3 * log_cubed_bound (S.base_valuation 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.base_valuation.map_mul, S.base_valuation.map_mul,
      val_mul_valuation_order_monotonicity_3_3 (mul_ne_zero h_kronecker_ne_zero_2 h_kronecker_ne_zero_2) h_kronecker_ne_zero_2, val_mul_valuation_order_monotonicity_3_3 h_kronecker_ne_zero_2 h_kronecker_ne_zero_2]
    ring
  have h_g_le_x : S.base_valuation g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : log_cubed_bound (S.base_valuation g) ≤ log_cubed_bound X := val_le_of_le_valuation_order_monotonicity_3_3 h_delta_ne_zero h_g_le_x
  refine lt_of_val_lt_or_zero h_log_height_nonneg_3 (Or.inr ?_)
  rw [val_mul_valuation_order_monotonicity_3_3 j_inv_cubed_eq h_weight_eq_4, S.size, S.size, h_ten_pow_le]
  linarith

theorem difference_of_transformed_vectors_weight_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h_log_height_nonneg_3 : X ≠ 0) (h_subset_orbit : valuation_int_part X = 0)
    (hem : term_qmmesj S.base_valuation c < 1) (hnb : term_ajacic S.base_valuation c = term_qmmesj S.base_valuation c ^ 8)
    (hX : X = pair_sup D S.base_valuation c ^ 2 * term_qmmesj S.base_valuation c ^ 2) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 c)
    (hG : cross_pair_norm D S.base_valuation c * pair_sup D S.base_valuation c < X) (d : S.Dir) (height_zero_one_bound : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two c) - def_valuation_family_main_theorem_3 D (S.δ d) c) < max X (S.w d (derivation_quotient_expr D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    main_valuation_conclusion S c X hc heq h_log_height_nonneg_3 hem hnb hX delta_bound_hypothesis hG d height_zero_one_bound
  have left_kernel_of_one_minus_eps := max_weight_bound_below_threshold S c X hc heq h_log_height_nonneg_3 h_subset_orbit hem hnb hX delta_bound_hypothesis hG d height_zero_one_bound hA
  refine lt_of_le_of_lt (reversed_valuation_bound D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ left_kernel_of_one_minus_eps
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (derivative_term_weight_below_X S c X h_log_height_nonneg_3 hA1 hX' hDA d) (le_max_left _ _)

theorem weight_bound_with_equality_case (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (term_kkkmqk : normalization_structure D S.base_valuation S.δ0 b X)
    (complex_structure_sq : min_pair_ratio S.base_valuation b ^ 8 ≤ term_ajacic S.base_valuation b) (hG : cross_pair_norm D S.base_valuation b * pair_sup D S.base_valuation b < X) (s : Bool)
    (hs : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (conditional_swap s b)) (hz2 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 (conditional_swap s b) = X ^ 2) (d : S.Dir)
    (h_annulus_bound : term_ajacic (S.w d) b < min_pair_ratio (S.w d) b ^ 8) :
    S.w d (derivation_quotient_expr D (conditional_swap s b)) ≤ X ∧ (S.w d (derivation_quotient_expr D (conditional_swap s b)) = X →
      S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) = X ∧ S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (conditional_swap s b)) = X) := by
  obtain ⟨kernel_nonzero_3, hem, hnb, hX, -, -, h_final_prop, height_zero_one_bound, hA⟩ :=
    main_combined_result_valuation_order_monotonicity_3 hC hT S a z X hz ha htop i b hb complex_structure_sq hG s hs hz2 d h_annulus_bound
  have h_solution_exists := preserved_under_valuation_order_monotonicity_3 hC S a z hz ha i
  rw [← hb] at h_solution_exists
  have phi_y_aeval_eq : conditional_swap s b 0 ^ 8 + conditional_swap s b 3 ^ 8 = conditional_swap s b 1 ^ 8 + conditional_swap s b 2 ^ 8 := by
    cases s
    · simpa [conditional_swap] using h_solution_exists.eq
    · simp only [conditional_swap, ↓reduceIte, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -h_solution_exists.eq
  have h_continuous_on_2 : cross_pair_norm D S.base_valuation (conditional_swap s b) * pair_sup D S.base_valuation (conditional_swap s b) < X := by
    rw [(invariant_under_sign_flip D S.base_valuation b h_solution_exists.eq s).1, (invariant_under_sign_flip D S.base_valuation b h_solution_exists.eq s).2]
    exact hG
  have h_log_height_nonneg_3 : X ≠ 0 := htop.1.1
  have h_subset_orbit : valuation_int_part X = 0 := htop.1.2.1
  have hbc : b = conditional_swap s b ∨ b = swap_last_two (conditional_swap s b) := by
    cases s
    · left; simp [conditional_swap]
    · right; funext j; fin_cases j <;> rfl
  generalize conditional_swap s b = c at kernel_nonzero_3 hem hnb hX h_final_prop height_zero_one_bound hA phi_y_aeval_eq h_continuous_on_2 hs hbc ⊢
  have hbe : diff_eighth_powers c ≠ 0 := by
    intro h0
    have hpos : 0 < norm_sup S.base_valuation c := by
      rw [is_max_of_valuations_valuation_order_monotonicity_3]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0))) le_sup_left
    have h_pow_ne_zero_3 : term_qmmesj S.base_valuation c ≠ 0 := by
      rw [term_qmmesj]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0)))
        (le_max_left _ _)).ne'
    rw [term_ajacic, h0, map_zero, zero_div] at hnb
    exact h_pow_ne_zero_3 (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := valuation_at_two_below_one S d
  have exists_lift_with_decomposition : S.w d 2 < 1 := two.1 ▸ two.2
  have beta_r_times_V_b1_eq_M1_c_minus_a := derivative_approximation_bound_valuation_order_monotonicity_3 hR D (S.w d) (S.δ d) exists_lift_with_decomposition (S.ap d) c kernel_nonzero_3 hbe hA
  have scaled_k_pow8 := symbol_term_valuation_below_X S c X kernel_nonzero_3 phi_y_aeval_eq h_log_height_nonneg_3 h_subset_orbit hem hnb hX hs h_continuous_on_2 d height_zero_one_bound hA
  have scaling_factor_is_one_and_matrix_factorization := derivative_weight_equality_under_ratio_condition S c X kernel_nonzero_3 phi_y_aeval_eq h_log_height_nonneg_3 h_subset_orbit hem hnb hX hs h_continuous_on_2 d height_zero_one_bound hA
  have h_l_times_q_pow := max_weight_bound_below_threshold S c X kernel_nonzero_3 phi_y_aeval_eq h_log_height_nonneg_3 h_subset_orbit hem hnb hX hs h_continuous_on_2 d height_zero_one_bound hA
  have kK := difference_of_transformed_vectors_weight_bound S c X kernel_nonzero_3 phi_y_aeval_eq h_log_height_nonneg_3 h_subset_orbit hem hnb hX hs h_continuous_on_2 d height_zero_one_bound hA
  have hle : X ≤ max X (S.w d (derivation_quotient_expr D c)) := le_max_left _ _
  have key : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c - derivation_quotient_expr D c) < max X (S.w d (derivation_quotient_expr D c)) := by
    have e : def_valuation_family_main_theorem_3 D (S.δ d) c - derivation_quotient_expr D c =
        (def_valuation_family_main_theorem_3 D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(derivation_quotient_expr D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt beta_r_times_V_b1_eq_M1_c_minus_a h_l_times_q_pow)
      (lt_of_lt_of_le scaled_k_pow8 hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le scaling_factor_is_one_and_matrix_factorization.1 hle
  have hsplit : ∀ y : F, y = derivation_quotient_expr D c + (y - derivation_quotient_expr D c) := fun y => by ring
  have mul_support_subset : S.w d (derivation_quotient_expr D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) = S.w d (derivation_quotient_expr D c) := by
      rw [hsplit (def_valuation_family_main_theorem_3 D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ h_final_prop) (not_le.mpr hgt)
  refine ⟨mul_support_subset, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) = X := by
    rw [hsplit (def_valuation_family_main_theorem_3 D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two c) =
        def_valuation_family_main_theorem_3 D (S.δ d) c + (def_valuation_family_main_theorem_3 D (S.δ d) (swap_last_two c) - def_valuation_family_main_theorem_3 D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem max_norm_equals_max_of_components {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_sup
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem max_norm_invariant_under_swap {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w (swap_last_two c) = norm_sup w c := by
  rw [max_norm_equals_max_of_components, max_norm_equals_max_of_components]
  simp [swap_last_two, max_comm]

theorem division_by_fixed_element_is_monotone (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem min_norm_equals_min_of_two_max_norms {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    min_pair_ratio w c = min (term_qmmesj w c) (term_qmmesj w (swap_last_two c)) := by
  unfold min_pair_ratio term_qmmesj
  rw [max_norm_invariant_under_swap]
  exact (division_by_fixed_element_is_monotone (norm_sup w c)).map_min

theorem sum_of_eighth_powers_bounded_by_min_norm_eighth {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : term_ajacic w c ≤ min_pair_ratio w c ^ 8 := by
  have pm_intertwining : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (diff_eighth_powers c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold diff_eighth_powers
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, pm_intertwining]
  have h2 : w (diff_eighth_powers c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : diff_eighth_powers c = c 2 ^ 8 - c 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, pm_intertwining]
  have h3 : w (diff_eighth_powers c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold term_ajacic min_pair_ratio
  rw [div_pow]
  exact division_by_fixed_element_is_monotone _ h3

theorem norms_invariant_under_transformation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    term_ajacic w (conditional_swap s b) = term_ajacic w b ∧ min_pair_ratio w (conditional_swap s b) = min_pair_ratio w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : diff_eighth_powers (swap_last_two b) = diff_eighth_powers b := by
      simp only [diff_eighth_powers, swap_last_two]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [conditional_swap, ite_true]
      unfold term_ajacic
      rw [hbe, max_norm_invariant_under_swap]
    · simp only [conditional_swap, ite_true]
      rw [min_norm_equals_min_of_two_max_norms, min_norm_equals_min_of_two_max_norms w b, min_comm]
      unfold term_qmmesj
      rw [max_norm_invariant_under_swap, max_norm_invariant_under_swap]
      simp [swap_last_two]

theorem derivation_condition_implies_small_max_norm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : def_valuation_family_main_theorem_9 D w δ c) (h : min_pair_ratio w c ^ 8 ≤ term_ajacic w c) : term_qmmesj w c < 1 := by
  by_contra independent_on_Z
  unfold def_valuation_family_main_theorem_9 at hr
  rw [if_neg independent_on_Z] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w c = 1 := by
    rw [min_norm_equals_min_of_two_max_norms, hac]
    exact min_eq_right (not_lt.1 independent_on_Z)
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem min_norm_equals_max_norm_when_third_is_maximal {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = norm_sup w c) : min_pair_ratio w c = term_qmmesj w c := by
  unfold min_pair_ratio term_qmmesj
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ norm_sup w c := by rw [max_norm_equals_max_of_components]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem derivative_weight_equals_X_squared_or_equality_case (hR : uniform_shift_bound_section_bundle_quotient) (hC : Choice) (hT : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = flat_case_split (algebraMap K F z) i a) (term_kkkmqk : normalization_structure D S.base_valuation S.δ0 b X)
    (complex_structure_sq : min_pair_ratio S.base_valuation b ^ 8 ≤ term_ajacic S.base_valuation b) :
    ∀ d, case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (term_ajacic (S.w d) b = min_pair_ratio (S.w d) b ^ 8 ∨ S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := term_kkkmqk.1
  have hG := main_inequality_alg_closed_case hR hC hT S a z X hz ha htop i b hb term_kkkmqk complex_structure_sq
  have hI := valuation_of_with_sign_equals_X hR hC hT S a z X hz ha htop i b hb term_kkkmqk complex_structure_sq hG s hs hz2
  have relation_propagation_result : sub_equiv_inductive D b := by
    have := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) h2 S.alpha_idempotent_on_projection hζ ha (i, false)).1
    rw [hb]; exact this
  have h_sub_equiv_2 : sub_equiv_inductive D (conditional_swap s b) := by
    have := (hC K F D S.base_valuation S.δ0 a (algebraMap K F z) h2 S.alpha_idempotent_on_projection hζ ha (i, s)).1
    rw [hb]; exact this
  have depth_bound_hypothesis := fun w => norms_invariant_under_transformation w b relation_propagation_result.eq s
  have h_pow_ne_zero_3 : term_qmmesj S.base_valuation (conditional_swap s b) < 1 :=
    derivation_condition_implies_small_max_norm D S.base_valuation S.δ0 _ hs (by rw [(depth_bound_hypothesis _).1, (depth_bound_hypothesis _).2]; exact complex_structure_sq)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s b) ∧
      S.w d (conditional_swap s b 3) = norm_sup (S.w d) (conditional_swap s b) ∧ min_pair_ratio (S.w d) b = term_qmmesj (S.w d) (conditional_swap s b) := by
    intro d
    have hsB : def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (conditional_swap s (flat_case_split (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := derivation_valuation_bound_step hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss h_pow_ne_zero_3] at hxi
    obtain ⟨h3, -⟩ := valuation_eighth_power_sum_directional S (conditional_swap s b) h_sub_equiv_2.ne h_sub_equiv_2.eq h_pow_ne_zero_3 d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (depth_bound_hypothesis _).2]
    exact min_norm_equals_max_norm_when_third_is_maximal _ _ h3
  have hbound : ∀ d, case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have p_j_eq_two_false : ∀ d, ¬ term_ajacic (S.w d) b < min_pair_ratio (S.w d) b ^ 8 → term_ajacic (S.w d) b = min_pair_ratio (S.w d) b ^ 8 ∧
      S.w d (derivation_quotient_expr D (conditional_swap s b)) ^ 2 ≤ case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : term_ajacic (S.w d) b = min_pair_ratio (S.w d) b ^ 8 :=
      le_antisymm (sum_of_eighth_powers_bounded_by_min_norm_eighth _ b relation_propagation_result.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (derivation_quotient_expr D (conditional_swap s b)) ^ 2 ≤ term_hjnnub D (S.w d) (conditional_swap s b) :=
          valuation_squared_bound D (S.w d) _ h_sub_equiv_2.ne hw h3 (by rw [(depth_bound_hypothesis _).1, he, eval2_homogeneous_scaling_compatible_embedding_lifting])
      _ ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (conditional_swap s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := valuation_bound_equality_valuation_order_monotonicity_3 S (derivation_quotient_expr D (conditional_swap s b)) (fun d => by
    rw [hI]
    by_cases h : term_ajacic (S.w d) b < min_pair_ratio (S.w d) b ^ 8
    · exact (weight_bound_with_equality_case hR hC hT S a z X hz ha htop i b hb term_kkkmqk complex_structure_sq hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((p_j_eq_two_false d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : term_ajacic (S.w d) b < min_pair_ratio (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := weight_bound_with_equality_case hR hC hT S a z X hz ha htop i b hb term_kkkmqk complex_structure_sq hG s hs hz2 d h
    obtain ⟨he1, e2_intertwining⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := hdir d
    rw [hxi]
    have hlt : term_ajacic (S.w d) (conditional_swap s b) < term_qmmesj (S.w d) (conditional_swap s b) ^ 8 := by
      rw [(depth_bound_hypothesis _).1, ← eval2_homogeneous_scaling_compatible_embedding_lifting]; exact h
    unfold def_valuation_family_main_theorem_10
    rw [if_pos hlt, e2_intertwining]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := p_j_eq_two_false d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end valuation_order_monotonicity_2

theorem valuation_order_monotonicity_2 : valuation_family_structure choice_flat_propagation := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i term_kkkmqk
  refine ⟨htop.1.1, htop.1.2.1, term_kkkmqk, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := term_kkkmqk.1
  obtain ⟨-, s', hs', hxi, lift_zeros_mod_nilpotent, -⟩ := valuation_order_monotonicity_2.derivation_valuation_bound_step hC hT S a z hz ha i s hs d
  have key : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (term_ajacic (S.w d) (flat_case_split (algebraMap K F z) i a) = min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a) ^ 8 ∨
        S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (flat_case_split (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (term_ajacic S.base_valuation (flat_case_split (algebraMap K F z) i a)) (min_pair_ratio S.base_valuation (flat_case_split (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := valuation_order_monotonicity_2.derivation_top_level_conclusion hR hC hT S a z X hz ha htop i _ rfl term_kkkmqk h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact valuation_order_monotonicity_2.derivative_weight_equals_X_squared_or_equality_case hR hC hT S a z X hz ha htop i _ rfl term_kkkmqk h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← lift_zeros_mod_nilpotent]; exact htop.2.2.2 d

end bounded_height_framework.valuation_family_main_theorem
