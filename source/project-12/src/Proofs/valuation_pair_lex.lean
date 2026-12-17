import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace valuation_bound_for_eta

def lambda_squared_times_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def symbol_over_lambda {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def val_8th_degree_term {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (pairwise_wronskian D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  lambda_squared_times_ratio D a * (symbol_over_lambda D δ a ^ 2 + symbol_over_lambda D δ a) + val_8th_degree_term D a / 2

theorem lex_first_component_of_multiplicative (a : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [log_cubed_bound]

theorem lex_second_component_of_multiplicative (a : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [valuation_int_part]

theorem valuation_pair_injective_valuation_pair_lex_order (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y) (ho : valuation_int_part x = valuation_int_part y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [lex_first_component_of_multiplicative, lex_first_component_of_multiplicative] at hl
  rw [lex_second_component_of_multiplicative, lex_second_component_of_multiplicative, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem valuation_mul_additive_valuation_pair_lex_order (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, lex_first_component_of_multiplicative, lex_first_component_of_multiplicative, lex_first_component_of_multiplicative, lex_second_component_of_multiplicative, lex_second_component_of_multiplicative,
    lex_second_component_of_multiplicative, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem order_characterization_via_valuations (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, lex_first_component_of_multiplicative, lex_first_component_of_multiplicative, lex_second_component_of_multiplicative, lex_second_component_of_multiplicative, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem main_valuation_theorem_valuation_pair_lex_order (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x))) ∧
    (∀ d g (Y : Γ), valuation_int_part Y = 0 → (S.base_valuation g < Y → S.w d g < Y) ∧ (Y < S.base_valuation g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.base_valuation g) →
      ∃ c : K, S.base_valuation (algebraMap K F c) = S.base_valuation g ∧ S.base_valuation (g - algebraMap K F c) < S.base_valuation g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.base_valuation (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.base_valuation 2 * max (S.base_valuation (D g / g)) (S.base_valuation (D h / h)) := by
  refine ⟨valuation_mul_additive_valuation_pair_lex_order, order_characterization_via_valuations, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.valuation_int_zero g
    by_cases log_height_nonneg_2 : Y = 0
    · subst log_height_nonneg_2
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [order_characterization_via_valuations _ _ h0 log_height_nonneg_2, ho, hY] at h
      rw [order_characterization_via_valuations _ _ hd log_height_nonneg_2, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [order_characterization_via_valuations _ _ log_height_nonneg_2 h0, ho, hY] at h
      rw [order_characterization_via_valuations _ _ log_height_nonneg_2 hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h_c0_ne_zero_2 : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have mul_nonneg_result_2 : ∀ d, S.w d (algebraMap K F c0) = S.base_valuation g := by
      intro d
      refine valuation_pair_injective_valuation_pair_lex_order _ _ ((Valuation.ne_zero_iff _).2 h_c0_ne_zero_2) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.valuation_int_zero]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, mul_nonneg_result_2]
      calc S.w d g / S.base_valuation g ≤ S.base_valuation g / S.base_valuation g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.base_valuation (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have kronecker_delta_eq_one_6 : S.base_valuation (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, kronecker_delta_eq_one_6, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.base_valuation g * S.base_valuation (g / algebraMap K F c0 - algebraMap K F c1) < S.base_valuation g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.base_valuation g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.base_valuation ((2 : ℕ) : F) = S.base_valuation 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have build_step_result : ∀ x : F, x ≠ 0 → S.base_valuation ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.base_valuation 2 := by
      intro x hx
      have hx0 : S.base_valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.base_valuation (S.δ d x - S.δ0 x - φ * D x) * (S.base_valuation x)⁻¹ ≤ S.base_valuation 2 * S.base_valuation x * (S.base_valuation x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.base_valuation 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (build_step_result g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (build_step_result h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem valuation_div_subtractive
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y ∧ valuation_int_part (x / y) = valuation_int_part x - valuation_int_part y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem valuation_one_is_zero_valuation_pair_lex_order
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y) :
    log_cubed_bound 1 = 0 ∧ valuation_int_part 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem valuation_pow_linear_valuation_pair_lex_order
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x ∧ valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simpa using valuation_one_is_zero_valuation_pair_lex_order hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem first_lt_implies_order_lt
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem order_le_implies_first_le
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  by_contra h'
  exact absurd h (not_le.2 (first_lt_implies_order_lt hlt hy hx (not_le.mp h')))

theorem equal_second_implies_first_strict
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (specialized_chart_implication : valuation_int_part x = valuation_int_part y) (h : x < y) : log_cubed_bound x < log_cubed_bound y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem valuation_pair_injective_from_order
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y) (ho : valuation_int_part x = valuation_int_part y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem valuation_max_commututes
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (max x y) = max (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (order_le_implies_first_le hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (order_le_implies_first_le hlt hy hx h)]

theorem secondary_component_max_zero {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem fin4_sup_as_nested_max_valuation_pair_lex_order (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem four_tuple_valuation_decomposition {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : term_qmmesj v a < 1) : min_pair_ratio v a = term_qmmesj v a ∧ term_qmmesj v (swap_last_two a) = 1 := by
  have cons_le_sum_pairs : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : norm_sup v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    fin4_sup_as_nested_max_valuation_pair_lex_order fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (cons_le_sum_pairs 2) (cons_le_sum_pairs 3)
  have h_valuation_bound_10 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : norm_sup v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have height_zero_one_bound : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (cons_le_sum_pairs 0) (cons_le_sum_pairs 1)
    have h1 : term_qmmesj v a = 1 := by unfold term_qmmesj; rw [he]; exact div_self height_zero_one_bound
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold min_pair_ratio term_qmmesj; rw [min_eq_left (le_of_lt h_valuation_bound_10)]
  · have h_descent_approx : norm_sup v (swap_last_two a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      fin4_sup_as_nested_max_valuation_pair_lex_order fun i => v (swap_last_two a i)
    unfold term_qmmesj
    rw [h_descent_approx, max_eq_left (le_of_lt h_valuation_bound_10)]
    exact div_self h23

theorem valuation_resultant_valuation_bounds
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    {F : Type} [Field F] (v base_valuation : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : diff_eighth_powers a ≠ 0) (M N : ℝ) (hM : M = max (log_cubed_bound (base_valuation (a 0))) (log_cubed_bound (base_valuation (a 1))))
    (hN : N = max M (max (log_cubed_bound (base_valuation (a 2))) (log_cubed_bound (base_valuation (a 3)))))
    (boolean_component_weight : ∀ g, log_cubed_bound (v g) = log_cubed_bound (base_valuation g)) :
    norm_sup v a ≠ 0 ∧ log_cubed_bound (norm_sup v a) = N ∧ term_qmmesj v a ≠ 0 ∧ log_cubed_bound (term_qmmesj v a) = M - N ∧ term_ajacic v a ≠ 0 ∧
      log_cubed_bound (term_ajacic v a) = log_cubed_bound (base_valuation (diff_eighth_powers a)) - 8 * N := by
  have cons_le_sum_pairs : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have height_zero_one_bound := hm _ _ (cons_le_sum_pairs 0) (cons_le_sum_pairs 1)
  have h23 := hm _ _ (cons_le_sum_pairs 2) (cons_le_sum_pairs 3)
  have hnA : norm_sup v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    fin4_sup_as_nested_max_valuation_pair_lex_order fun i => v (a i)
  have quadratic_form_real_part_nonnegativity : norm_sup v a ≠ 0 := by rw [hnA]; exact hm _ _ height_zero_one_bound h23
  have w_bound : log_cubed_bound (max (v (a 0)) (v (a 1))) = M := by
    rw [valuation_max_commututes hlt (cons_le_sum_pairs 0) (cons_le_sum_pairs 1), boolean_component_weight, boolean_component_weight, hM]
  have h_mem_cast : log_cubed_bound (norm_sup v a) = N := by
    rw [hnA, valuation_max_commututes hlt height_zero_one_bound h23, w_bound, valuation_max_commututes hlt (cons_le_sum_pairs 2) (cons_le_sum_pairs 3), boolean_component_weight, boolean_component_weight, hN]
  have corollary_Q : v (diff_eighth_powers a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : norm_sup v a ^ 8 ≠ 0 := pow_ne_zero 8 quadratic_form_real_part_nonnegativity
  refine ⟨quadratic_form_real_part_nonnegativity, h_mem_cast, div_ne_zero height_zero_one_bound quadratic_form_real_part_nonnegativity, ?_, div_ne_zero corollary_Q hp0, ?_⟩
  · unfold term_qmmesj; rw [(valuation_div_subtractive hmul height_zero_one_bound quadratic_form_real_part_nonnegativity).1, w_bound, h_mem_cast]
  · unfold term_ajacic; rw [(valuation_div_subtractive hmul corollary_Q hp0).1, boolean_component_weight, (valuation_pow_linear_valuation_pair_lex_order hmul quadratic_form_real_part_nonnegativity 8).1, h_mem_cast]; norm_num

theorem secondary_component_discriminant_zero
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : diff_eighth_powers a ≠ 0) (h0 : ∀ g, valuation_int_part (v g) = 0) : valuation_int_part (term_qmmesj v a) = 0 ∧ valuation_int_part (term_ajacic v a) = 0 := by
  have cons_le_sum_pairs : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have height_zero_one_bound := hm _ _ (cons_le_sum_pairs 0) (cons_le_sum_pairs 1)
  have hnA : norm_sup v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    fin4_sup_as_nested_max_valuation_pair_lex_order fun i => v (a i)
  have quadratic_form_real_part_nonnegativity : norm_sup v a ≠ 0 := by rw [hnA]; exact hm _ _ height_zero_one_bound (hm _ _ (cons_le_sum_pairs 2) (cons_le_sum_pairs 3))
  have corollary_Q : v (diff_eighth_powers a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have valuation_int_part_max_zero : valuation_int_part (max (v (a 0)) (v (a 1))) = 0 := secondary_component_max_zero (h0 _) (h0 _)
  have h_valuation_positive : valuation_int_part (norm_sup v a) = 0 := by
    rw [hnA]; exact secondary_component_max_zero valuation_int_part_max_zero (secondary_component_max_zero (h0 _) (h0 _))
  constructor
  · unfold term_qmmesj; rw [(valuation_div_subtractive hmul height_zero_one_bound quadratic_form_real_part_nonnegativity).2, valuation_int_part_max_zero, h_valuation_positive]; rfl
  · unfold term_ajacic
    rw [(valuation_div_subtractive hmul corollary_Q (pow_ne_zero 8 quadratic_form_real_part_nonnegativity)).2, h0, (valuation_pow_linear_valuation_pair_lex_order hmul quadratic_form_real_part_nonnegativity 8).2, h_valuation_positive]; rfl

theorem derivation_valuation_bounds_valuation_pair_lex_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : term_qmmesj v a < 1) (hf : normalization_structure D v δ a X) (hnb : term_ajacic v a ≠ min_pair_ratio v a ^ 8) :
    def_valuation_family_main_theorem_9 D v δ a ∧ def_valuation_family_main_theorem_10 D v δ a = X ^ 2 ∧ conditional_bound_or_sup D v δ a ≤ v 2 * X ∧ v (def_valuation_family_main_theorem_3 D δ a) = X := by
  obtain ⟨⟨s, hr, hz, h_z_eq_neg_sum⟩, neg_low_s⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : conditional_swap true a = swap_last_two a := by simp [conditional_swap]
    have hnot : ¬ term_qmmesj v (swap_last_two a) < 1 := by rw [(four_tuple_valuation_decomposition v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [def_valuation_family_main_theorem_9, hnot, ↓reduceIte] at hr
    have h_idempotent_3 : swap_last_two (swap_last_two a) = a := by funext i; fin_cases i <;> rfl
    rw [h_idempotent_3] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : conditional_swap false a = a := by simp [conditional_swap]
    rw [hs] at hr hz h_z_eq_neg_sum
    exact ⟨hr, hz, h_z_eq_neg_sum, neg_low_s.resolve_left hnb⟩


theorem derivation_sequence_valuation_properties (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_solution_exists : sub_equiv_inductive D a) (homogeneous_lift_valuation_coefficient_matrix_encoding : Flat S a X) (hst : valuation_level_and_approximation S a L) (hem : term_qmmesj S.base_valuation a < 1)
    (quadratic_form_real_part_nonnegativity : ¬ witt_congruence_pair S.base_valuation a) (hn : witt_congruence_pair (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ term_qmmesj (S.w d) a < 1 ∧ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) a ∧
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) a = X ^ 2 ∧ conditional_bound_or_sup D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (def_valuation_family_main_theorem_3 D (S.δ d) a) = X) ∧
    S.base_valuation (a 0) = S.base_valuation (a 1) ∧ term_ajacic S.base_valuation a = S.base_valuation 4 * term_qmmesj S.base_valuation a ^ 8 ∧ def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 a ∧
      def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 a = X ^ 2 ∧ conditional_bound_or_sup D S.base_valuation S.δ0 a ≤ S.base_valuation 2 * X ∧ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := h_solution_exists.ne
  have hbe : diff_eighth_powers a ≠ 0 := sub_ne_zero.mpr h_solution_exists.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (log_cubed_bound (S.base_valuation (a 0))) (log_cubed_bound (S.base_valuation (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (log_cubed_bound (S.base_valuation (a 2))) (log_cubed_bound (S.base_valuation (a 3)))) := ⟨_, rfl⟩
  have log_height_upper_bound_height_bounds_and_monotonicity := fun (v : Valuation F Γ) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = log_cubed_bound (S.base_valuation g)) =>
    valuation_resultant_valuation_bounds hmul hlt v S.base_valuation a ha hbe M N hM hN boolean_component_weight
  obtain ⟨-, -, he0, h_height_bound_9, corollary_Q, h_l_ne_zero⟩ := log_height_upper_bound_height_bounds_and_monotonicity S.base_valuation fun _ => rfl
  obtain ⟨h_map_injective, h_approximation_4⟩ := secondary_component_discriminant_zero hmul S.base_valuation a ha hbe S.valuation_int_zero
  have house_one_le_one_house_function_and_theta_polynomials := valuation_one_is_zero_valuation_pair_lex_order hmul
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have exists_lift_with_decomposition : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : log_cubed_bound (S.base_valuation 2) < 0 := by
    have h := equal_second_implies_first_strict hlt exists_lift_with_decomposition one_ne_zero (by rw [S.valuation_int_zero, house_one_le_one_house_function_and_theta_polynomials.2]) aeval_homogeneous_scaling_span_integrality_transcendence
    rwa [house_one_le_one_house_function_and_theta_polynomials.1] at h
  have analytic_coord_subalg : log_cubed_bound (S.base_valuation 4) < 0 := by
    have blocks_eq : (4 : F) = 2 * 2 := by norm_num
    rw [blocks_eq, map_mul, (hmul _ _ exists_lift_with_decomposition exists_lift_with_decomposition).1]; linarith
  have hMN : M - N < 0 := by
    have h := equal_second_implies_first_strict hlt he0 one_ne_zero (by rw [h_map_injective, house_one_le_one_house_function_and_theta_polynomials.2]) hem
    rwa [h_height_bound_9, house_one_le_one_house_function_and_theta_polynomials.1] at h
  have h_def_lt_one : ∀ d, term_qmmesj (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := log_height_upper_bound_height_bounds_and_monotonicity (S.w d) (S.size d)
    exact first_lt_implies_order_lt hlt he one_ne_zero (by rw [hle, house_one_le_one_house_function_and_theta_polynomials.1]; exact hMN)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v : Valuation F Γ, (∀ g, log_cubed_bound (v g) = log_cubed_bound (S.base_valuation g)) → term_qmmesj v a < 1 →
      v 4 * min_pair_ratio v a ^ 8 ≠ 0 ∧ log_cubed_bound (v 4 * min_pair_ratio v a ^ 8) = log_cubed_bound (S.base_valuation 4) + 8 * (M - N) := by
    intro v boolean_component_weight h
    obtain ⟨-, -, he, hle, -, -⟩ := log_height_upper_bound_height_bounds_and_monotonicity v boolean_component_weight
    have h_bound_40 : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(four_tuple_valuation_decomposition v a ha h).1]
    refine ⟨mul_ne_zero h_bound_40 (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ h_bound_40 (pow_ne_zero 8 he)).1, (valuation_pow_linear_valuation_pair_lex_order hmul he 8).1, hle, boolean_component_weight]; norm_num
  have v_le_bound_expr : log_cubed_bound (S.base_valuation (diff_eighth_powers a)) - 8 * N = log_cubed_bound (S.base_valuation 4) + 8 * (M - N) := by
    obtain ⟨zero_character_bounded_denominator, h_log_pos_3⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure S.base_valuation (fun _ => rfl) hem
    obtain ⟨h_fourth_component_2, h_log_le_d⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (S.w d0) (S.size d0) (h_def_lt_one d0)
    obtain ⟨-, -, -, -, h_boundary, h_log_height_bound_3⟩ := log_height_upper_bound_height_bounds_and_monotonicity (S.w d0) (S.size d0)
    have h_nonneg_cast : ¬ term_ajacic S.base_valuation a < S.base_valuation 4 * min_pair_ratio S.base_valuation a ^ 8 := quadratic_form_real_part_nonnegativity
    have hn' : term_ajacic (S.w d0) a < S.w d0 4 * min_pair_ratio (S.w d0) a ^ 8 := hn
    have choice_I2_lower_bound := order_le_implies_first_le hlt zero_character_bounded_denominator corollary_Q (not_lt.mp h_nonneg_cast)
    have choice_alpha_exponential_bound := order_le_implies_first_le hlt h_boundary h_fourth_component_2 (le_of_lt hn')
    rw [h_log_pos_3, h_l_ne_zero] at choice_I2_lower_bound
    rw [h_log_le_d, h_log_height_bound_3] at choice_alpha_exponential_bound
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, log_cubed_bound (v g) = log_cubed_bound (S.base_valuation g)) → term_qmmesj v a < 1 →
      term_ajacic v a ≠ min_pair_ratio v a ^ 8 := by
    intro v boolean_component_weight h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := log_height_upper_bound_height_bounds_and_monotonicity v boolean_component_weight
    rw [(four_tuple_valuation_decomposition v a ha h).1] at heq
    have hl := congrArg log_cubed_bound heq
    rw [hlb, (valuation_pow_linear_valuation_pair_lex_order hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := derivation_valuation_bounds_valuation_pair_lex_order D S.base_valuation S.δ0 a X ha hem homogeneous_lift_valuation_coefficient_matrix_encoding.2.2.1 (hnb S.base_valuation (fun _ => rfl) hem)
  have counting_eq_scaled_pow : term_ajacic S.base_valuation a = S.base_valuation 4 * term_qmmesj S.base_valuation a ^ 8 := by
    obtain ⟨zero_character_bounded_denominator, h_log_pos_3⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure S.base_valuation (fun _ => rfl) hem
    rw [(four_tuple_valuation_decomposition S.base_valuation a ha hem).1] at zero_character_bounded_denominator h_log_pos_3
    refine valuation_pair_injective_from_order hlt corollary_Q zero_character_bounded_denominator (by rw [h_l_ne_zero, h_log_pos_3]; linarith) ?_
    rw [h_approximation_4, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.valuation_int_zero,
      (valuation_pow_linear_valuation_pair_lex_order hmul he0 8).2, h_map_injective]
    simp
  have height_zero_one_bound : S.base_valuation (a 0) = S.base_valuation (a 1) := by
    have hx0 : S.base_valuation (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.base_valuation (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (valuation_pow_linear_valuation_pair_lex_order hmul hx0 8).1
    have p1 := (valuation_pow_linear_valuation_pair_lex_order hmul hx1 8).1
    by_contra kernel_nonzero_3
    rcases lt_or_gt_of_ne kernel_nonzero_3 with hl | hl
    · have hlg := equal_second_implies_first_strict hlt hx0 hx1 (by rw [S.valuation_int_zero, S.valuation_int_zero]) hl
      have z_sub_x_ne_zero : S.base_valuation (a 0 ^ 8) < S.base_valuation (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact first_lt_implies_order_lt hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.base_valuation (diff_eighth_powers a) = S.base_valuation (a 1 ^ 8) := S.base_valuation.map_sub_eq_of_lt_right z_sub_x_ne_zero
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at v_le_bound_expr
      push_cast at v_le_bound_expr
      linarith
    · have hlg := equal_second_implies_first_strict hlt hx1 hx0 (by rw [S.valuation_int_zero, S.valuation_int_zero]) hl
      have z_sub_x_ne_zero : S.base_valuation (a 1 ^ 8) < S.base_valuation (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact first_lt_implies_order_lt hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.base_valuation (diff_eighth_powers a) = S.base_valuation (a 0 ^ 8) := S.base_valuation.map_sub_eq_of_lt_left z_sub_x_ne_zero
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at v_le_bound_expr
      push_cast at v_le_bound_expr
      linarith
  refine ⟨fun d => ?_, height_zero_one_bound, counting_eq_scaled_pow, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have modular_difference_expression_derivative : S.w d 2 < 1 := first_lt_implies_order_lt hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, house_one_le_one_house_function_and_theta_polynomials.1]; exact hL2)
  obtain ⟨r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := derivation_valuation_bounds_valuation_pair_lex_order D (S.w d) (S.δ d) a X ha (h_def_lt_one d) (homogeneous_lift_valuation_coefficient_matrix_encoding.2.2.2 d)
    (hnb _ (S.size d) (h_def_lt_one d))
  exact ⟨modular_difference_expression_derivative, h_def_lt_one d, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩

theorem primary_component_monotone {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem both_components_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem both_components_injective {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y) (ho : valuation_int_part x = valuation_int_part y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem both_components_division {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y ∧ valuation_int_part (x / y) = valuation_int_part x - valuation_int_part y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := both_components_multiplicative hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem both_components_power {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    log_cubed_bound (x ^ n) = n * log_cubed_bound x ∧ valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero =>
    have h := both_components_multiplicative (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (both_components_multiplicative (pow_ne_zero n hx) hx).1,
      (both_components_multiplicative (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem secondary_component_product_zero {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(both_components_multiplicative h0 h1).2, hx, hy, add_zero]

theorem secondary_component_quotient_zero {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, valuation_int_part]
  rw [(both_components_division h0 h1).2, hx, hy, sub_zero]

theorem secondary_component_power_zero {x : Γ} (hx : valuation_int_part x = 0) (n : ℕ) : valuation_int_part (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (both_components_multiplicative h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact secondary_component_product_zero ih hx

theorem sup_preserves_zero_and_primary_component {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, log_cubed_bound (f i) = log_cubed_bound (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ log_cubed_bound (s.sup f) = log_cubed_bound (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, h_gj_eq_zero⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := h_gj_eq_zero ▸ Finset.le_sup hi
  rw [hfi, h_gj_eq_zero]
  by_cases h0 : f i = 0
  · have h_filter_cond : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have ring_emb_ne_zero : g j = 0 := (hz j).mp h_filter_cond
    simp [h0, ring_emb_ne_zero]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have ring_emb_ne_zero : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have h_filter_cond : f j ≠ 0 := fun h => ring_emb_ne_zero ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h ring_emb_ne_zero⟩, ?_⟩
    have h1 := primary_component_monotone h_filter_cond hb
    have h2 := primary_component_monotone hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem equiv_respects_max {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ log_cubed_bound (max x y) = log_cubed_bound (max x' y') := by
  have h := sup_preserves_zero_and_primary_component Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem equiv_respects_mul {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ log_cubed_bound (x * y) = log_cubed_bound (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(both_components_multiplicative h0 h1).1, (both_components_multiplicative k_nonneg h_coeff_eq_9).1, hx.2, hy.2]

theorem equiv_respects_pow {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ log_cubed_bound (x ^ n) = log_cubed_bound (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using equiv_respects_mul ih hx

theorem equiv_respects_div {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ log_cubed_bound (x / y) = log_cubed_bound (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(both_components_division h0 h1).1, (both_components_division k_nonneg h_coeff_eq_9).1, hx.2, hy.2]

theorem flat_element_formula (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_solution_exists : sub_equiv_inductive D a) (homogeneous_lift_valuation_coefficient_matrix_encoding : Flat S a X) (hst : valuation_level_and_approximation S a L) (hem : term_qmmesj S.base_valuation a < 1)
    (quadratic_form_real_part_nonnegativity : ¬ witt_congruence_pair S.base_valuation a) (hn : witt_congruence_pair (S.w d0) a)
    (hb : def_valuation_family_main_theorem_10 D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (term_qmmesj (S.w d0) a * pair_sup D (S.w d0) a) ^ 2) ^ 2) :
    X = S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, norm_nonneg_z, -, -⟩ := derivation_sequence_valuation_properties K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn
  obtain ⟨-, -, -, h_extra_28, -, -⟩ := hdir d0
  obtain ⟨hX, h_subset_orbit, -⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.base_valuation g = 0) ∧ log_cubed_bound (S.w d0 g) = log_cubed_bound (S.base_valuation g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have h_sup_zero_primary := sup_preserves_zero_and_primary_component Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.base_valuation (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have h_intro_var_21 : (term_qmmesj (S.w d0) a = 0 ↔ term_qmmesj S.base_valuation a = 0) ∧ log_cubed_bound (term_qmmesj (S.w d0) a) = log_cubed_bound (term_qmmesj S.base_valuation a) :=
    equiv_respects_div (equiv_respects_max (hw _) (hw _)) h_sup_zero_primary
  have h_mem_4 : (pair_sup D (S.w d0) a = 0 ↔ pair_sup D S.base_valuation a = 0) ∧ log_cubed_bound (pair_sup D (S.w d0) a) = log_cubed_bound (pair_sup D S.base_valuation a) :=
    equiv_respects_div (sup_preserves_zero_and_primary_component Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (equiv_respects_pow h_sup_zero_primary 2)
  have h_intro_var_15 := equiv_respects_mul (hw 2) (equiv_respects_pow (equiv_respects_mul h_intro_var_21 h_mem_4) 2)
  have ha0 : S.base_valuation (a 0) ≠ 0 := by simpa using h_solution_exists.ne 0
  have hnA : norm_sup S.base_valuation a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)))
  have hM : max (S.base_valuation (a 0)) (S.base_valuation (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have h_pow_ne_zero_3 : term_qmmesj S.base_valuation a ≠ 0 := div_ne_zero hM hnA
  have intertwining_structured_decomposition_partition_3 : S.base_valuation (pairwise_wronskian D a 0 1) ≠ 0 := by simpa using h_solution_exists.coprime_quadruple_derivative_nonzero 0 1 (by decide)
  have h_pow_pos_2 : pair_sup D S.base_valuation a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr intertwining_structured_decomposition_partition_3) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.base_valuation (diff_eighth_powers a) ≠ 0 := by
    simpa [diff_eighth_powers, sub_eq_zero] using h_solution_exists.off.1
  have hnab_bound : term_ajacic S.base_valuation a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.base_valuation 2 ≠ 0 := by simp
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation a = term_qmmesj S.base_valuation a := by
    have hlt : max (S.base_valuation (a 0)) (S.base_valuation (a 1)) < norm_sup S.base_valuation a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold min_pair_ratio term_qmmesj
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hi' : norm_sup S.base_valuation a = S.base_valuation (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = pair_sup D S.base_valuation a / term_qmmesj S.base_valuation a := by
    rw [← hst.1]; unfold transition_coefficient_ratio; rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
  have l_pos : L ≠ 0 := hL ▸ div_ne_zero h_pow_pos_2 h_pow_ne_zero_3
  have h4 : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have h_lift_mem_span : log_cubed_bound L = log_cubed_bound (pair_sup D S.base_valuation a) - log_cubed_bound (term_qmmesj S.base_valuation a) := hL ▸ (both_components_division h_pow_pos_2 h_pow_ne_zero_3).1
  have h_log_cubed_eq : log_cubed_bound (term_ajacic S.base_valuation a) = 2 * log_cubed_bound (S.base_valuation 2) + 8 * log_cubed_bound (term_qmmesj S.base_valuation a) := by
    rw [hnb, h4, (both_components_multiplicative (mul_ne_zero h2 h2) (pow_ne_zero _ h_pow_ne_zero_3)).1,
      (both_components_multiplicative h2 h2).1, (both_components_power h_pow_ne_zero_3 8).1]
    push_cast; ring
  have hpos : term_hjnnub D S.base_valuation a ≤ X ^ 2 := by
    rw [← norm_nonneg_z]; unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_right _ _)
  have h_lam_pos : log_cubed_bound (term_hjnnub D S.base_valuation a) = 4 * log_cubed_bound (pair_sup D S.base_valuation a) + log_cubed_bound (term_ajacic S.base_valuation a) -
      4 * log_cubed_bound (term_qmmesj S.base_valuation a) := by
    unfold term_hjnnub
    rw [← hnb, max_self,
      (both_components_division (mul_ne_zero (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound))
        (mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3) hnab_bound)).1,
      (both_components_multiplicative (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound)).1,
      (both_components_multiplicative (pow_ne_zero _ h_pow_ne_zero_3) hnab_bound).1, (both_components_power h_pow_pos_2 4).1,
      (both_components_power hnab_bound 2).1, (both_components_power h_pow_ne_zero_3 4).1]
    push_cast; ring
  have h_pos_def : term_hjnnub D S.base_valuation a ≠ 0 := by
    unfold term_hjnnub
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h_pow_pos_2) (pow_ne_zero _ hnab_bound))
      (mul_ne_zero (pow_ne_zero _ h_pow_ne_zero_3) hnab_bound)
  have hlo := primary_component_monotone h_pos_def hpos
  rw [(both_components_power hX 2).1, h_lam_pos, h_log_cubed_eq] at hlo
  have bound_monotone_exponent := hb
  rw [h_extra_28] at bound_monotone_exponent
  have h_w_nonneg : S.w d0 2 * (term_qmmesj (S.w d0) a * pair_sup D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at bound_monotone_exponent
    exact pow_ne_zero 2 hX (le_antisymm bound_monotone_exponent zero_le)
  have hhi := primary_component_monotone (pow_ne_zero _ hX) bound_monotone_exponent
  rw [(both_components_power hX 2).1, (both_components_power h_w_nonneg 2).1, h_intro_var_15.2,
    (both_components_multiplicative h2 (pow_ne_zero _ (mul_ne_zero h_pow_ne_zero_3 h_pow_pos_2))).1,
    (both_components_power (mul_ne_zero h_pow_ne_zero_3 h_pow_pos_2) 2).1, (both_components_multiplicative h_pow_ne_zero_3 h_pow_pos_2).1] at hhi
  have val_part_zero_2 : ∀ {ι : Type} (f : ι → F) (s : Finset ι), valuation_int_part (s.sup fun i => S.base_valuation (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, valuation_int_part]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.base_valuation (f i))
    rw [hi]; exact S.valuation_int_zero _
  have h_valuation_int_zero : valuation_int_part (term_qmmesj S.base_valuation a) = 0 := by
    unfold term_qmmesj
    refine secondary_component_quotient_zero ?_ (val_part_zero_2 a Finset.univ)
    rcases max_choice (S.base_valuation (a 0)) (S.base_valuation (a 1)) with h | h <;> rw [h] <;> exact S.valuation_int_zero _
  have h_val_int_zero_2 : valuation_int_part (pair_sup D S.base_valuation a) = 0 := by
    unfold pair_sup
    exact secondary_component_quotient_zero (val_part_zero_2 (fun q : Fin 4 × Fin 4 => pairwise_wronskian D a q.1 q.2) Finset.univ)
      (secondary_component_power_zero (val_part_zero_2 a Finset.univ) 2)
  have h_degree_bound_19 : valuation_int_part L = 0 := hL ▸ secondary_component_quotient_zero h_val_int_zero_2 h_valuation_int_zero
  have log_height_nonneg_2 : S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ h_pow_ne_zero_3)) (pow_ne_zero _ l_pos)
  have h_extra_bound : log_cubed_bound (S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2) =
      log_cubed_bound (S.base_valuation 2) + 4 * log_cubed_bound (term_qmmesj S.base_valuation a) + 2 * log_cubed_bound L := by
    rw [(both_components_multiplicative (mul_ne_zero h2 (pow_ne_zero _ h_pow_ne_zero_3)) (pow_ne_zero _ l_pos)).1,
      (both_components_multiplicative h2 (pow_ne_zero _ h_pow_ne_zero_3)).1, (both_components_power h_pow_ne_zero_3 4).1,
      (both_components_power l_pos 2).1]
    push_cast; ring
  have h_def_k_minus_card : valuation_int_part (S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2) = 0 :=
    secondary_component_product_zero (secondary_component_product_zero (S.valuation_int_zero 2) (secondary_component_power_zero h_valuation_int_zero 4)) (secondary_component_power_zero h_degree_bound_19 2)
  refine both_components_injective hX log_height_nonneg_2 ?_ (by rw [h_subset_orbit, h_def_k_minus_card])
  rw [h_extra_bound, h_lift_mem_span]
  push_cast at hlo hhi
  linarith

theorem valuation_relations_for_flat_tuple (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (h_solution_exists : sub_equiv_inductive D a)
    (hem : term_qmmesj w a < 1) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D w δ a) (hb : term_ajacic w a < w 2 * term_qmmesj w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = norm_sup w a ∧ w (a 3) = norm_sup w a ∧ w (lam D a) * term_qmmesj w a = pair_sup D w a ∧
      w (pairwise_wronskian D a 2 3) ≤ max (term_qmmesj w a ^ 6 * w (pairwise_wronskian D a 0 1)) (term_ajacic w a * w (lam D a) * norm_sup w a ^ 2) := by
  unfold def_valuation_family_main_theorem_9 at delta_bound_hypothesis
  simp only [hem, ↓reduceIte] at delta_bound_hypothesis
  have h_radical_ge_one := delta_bound_hypothesis.1
  clear delta_bound_hypothesis
  unfold term_qmmesj term_ajacic at hb ⊢
  unfold term_qmmesj at hem
  unfold def_valuation_family_main_theorem_6 term_qmmesj pair_sup at h_radical_ge_one
  unfold pair_sup
  set N := norm_sup w a with card_def_x
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) with ht_def
  have kernel_nonzero_3 := h_solution_exists.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (kernel_nonzero_3 i)
  have h_pos_n : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have valuation_bound_submodule_2 : N ≠ 0 := h_pos_n.ne'
  have h_deriv_on_ratfunc : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ h_pos_n).1 hem
  have hb' : w (diff_eighth_powers a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos h_pos_n 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (diff_eighth_powers a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have height_zero_one_bound : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (diff_eighth_powers a) = w (a 1) ^ 8 := by
        unfold diff_eighth_powers
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (diff_eighth_powers a) = w (a 0) ^ 8 := by
        unfold diff_eighth_powers
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [height_zero_one_bound, max_self]
  rw [hM] at hb' hB h_deriv_on_ratfunc h_radical_ge_one ⊢
  have heq : diff_eighth_powers a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold diff_eighth_powers
    linear_combination h_solution_exists.eq
  have hBN : w (diff_eighth_powers a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ h_deriv_on_ratfunc zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at h_deriv_on_ratfunc
      exact absurd h_deriv_on_ratfunc (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← height_zero_one_bound] at h_deriv_on_ratfunc
      exact absurd h_deriv_on_ratfunc (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (diff_eighth_powers a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (diff_eighth_powers a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have h_9 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_9
  have moller_character_formula := congrArg D h_solution_exists.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at moller_character_formula
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination moller_character_formula
  have hI : a 1 * a 2 ^ 7 * pairwise_wronskian D a 2 3 = a 3 * a 0 ^ 7 * pairwise_wronskian D a 0 1 - diff_eighth_powers a * pairwise_wronskian D a 3 1 := by
    unfold pairwise_wronskian diff_eighth_powers
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * h_solution_exists.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos h_pos_n 7)
  have hw : w (pairwise_wronskian D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (pairwise_wronskian D a 0 1)) (w (diff_eighth_powers a) * w (pairwise_wronskian D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * pairwise_wronskian D a 0 1) (diff_eighth_powers a * pairwise_wronskian D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← height_zero_one_bound] at h
    rw [mul_comm]
    exact h
  have is_homogeneous : w (lam D a) = w (pairwise_wronskian D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← height_zero_one_bound, h23.2]
  have h_n_pos : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (pairwise_wronskian D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (pairwise_wronskian D a 0 1))
      (w (diff_eighth_powers a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have teichmuller_lift_zero_teichmuller_lift_aggregation : (w (a 0) / N) ^ 6 * w (pairwise_wronskian D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (pairwise_wronskian D a 0 1) := by
      field_simp
    have mv_polynomial_split_var_equiv : w (diff_eighth_powers a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (diff_eighth_powers a) * w (pairwise_wronskian D a 3 1) := by
      rw [is_homogeneous]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, teichmuller_lift_zero_teichmuller_lift_aggregation]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, mv_polynomial_split_var_equiv]
      exact h
  have h_lc_zmod_bound : w (pairwise_wronskian D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have perm_valuation_pair : w (pairwise_wronskian D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right h_radical_ge_one (pow_pos h_pos_n 3)
    have e1 : w (pairwise_wronskian D a 0 1) / N ^ 2 * N ^ 3 = w (pairwise_wronskian D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have h_t_filter_eq : w (pairwise_wronskian D a 3 1) = T := by
    refine le_antisymm h_lc_zmod_bound ?_
    by_contra hlt
    rw [not_le] at hlt
    have h_t_pos_2 : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (pairwise_wronskian D a j i) = w (pairwise_wronskian D a i j) := by
      intro i j
      rw [show pairwise_wronskian D a j i = -pairwise_wronskian D a i j by unfold pairwise_wronskian; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (pairwise_wronskian D a i i) = 0 := by
      intro i
      rw [show pairwise_wronskian D a i i = 0 by unfold pairwise_wronskian; ring, map_zero]
    have h_quadratic_identity : w (pairwise_wronskian D a 0 1) < T := by
      have h : w (pairwise_wronskian D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le perm_valuation_pair ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right h_pos_n).1 h
    have iterate_bound_2 : w (pairwise_wronskian D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have h_power_ineq : w (pairwise_wronskian D a 2 3) < T := by
      have extension_defect : N * w (a 0) ^ 7 * w (pairwise_wronskian D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (pairwise_wronskian D a 0 1) = w (a 0) ^ 7 * (w (pairwise_wronskian D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left perm_valuation_pair (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (pairwise_wronskian D a 3 1) := (Valuation.pos_iff w).2 (h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide))
      have threshold_bound_indexing_construction : w (diff_eighth_powers a) * w (pairwise_wronskian D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB h_lc_zmod_bound h31 zero_le
      have h : w (pairwise_wronskian D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le extension_defect hUc) (lt_of_lt_of_le threshold_bound_indexing_construction hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have iterated_growth_bound : w (pairwise_wronskian D a 1 2) < T := by
      have rel : pairwise_wronskian D a 1 2 * a 3 = -(pairwise_wronskian D a 2 3 * a 1) - pairwise_wronskian D a 3 1 * a 2 := by
        unfold pairwise_wronskian
        ring
      have h : w (pairwise_wronskian D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← height_zero_one_bound]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_power_ineq (hle 0) zero_le h_pos_n
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt h_pos_n
      exact (mul_lt_mul_iff_of_pos_right h_pos_n).1 h
    have quadratic_relation_eq : w (pairwise_wronskian D a 0 2) < T := by
      have rel : pairwise_wronskian D a 0 2 * a 1 = pairwise_wronskian D a 0 1 * a 2 + pairwise_wronskian D a 1 2 * a 0 := by
        unfold pairwise_wronskian
        ring
      have h : w (pairwise_wronskian D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← height_zero_one_bound] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact perm_valuation_pair
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right iterated_growth_bound (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have term_tjhvdf : w (pairwise_wronskian D a 0 3) < T := by
      have rel : pairwise_wronskian D a 0 3 * a 1 = pairwise_wronskian D a 0 1 * a 3 + pairwise_wronskian D a 1 3 * a 0 := by
        unfold pairwise_wronskian
        ring
      have h : w (pairwise_wronskian D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← height_zero_one_bound] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact perm_valuation_pair
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right iterate_bound_2 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have cubic_diophantine_bound_for_helper_fn : ∀ q : Fin 4 × Fin 4, w (pairwise_wronskian D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact h_quadratic_identity | exact quadratic_relation_eq | exact term_tjhvdf | exact iterated_growth_bound | exact iterate_bound_2 | exact h_power_ineq | exact hlt
        | (rw [hanti]; first | exact h_quadratic_identity | exact quadratic_relation_eq | exact term_tjhvdf | exact iterated_growth_bound | exact h_power_ineq)
        | (rw [hdiag]; exact h_t_pos_2)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => cubic_diophantine_bound_for_helper_fn q)
    exact lt_irrefl T h
  refine ⟨height_zero_one_bound, h23.1, h23.2, ?_, h5⟩
  rw [is_homogeneous, h_t_filter_eq]
  field_simp

theorem ordered_semiring_inequality_chain (t em pair_sup def_valuation_family_main_theorem_6 extended_model nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (h_pow_ne_zero_3 : em ≠ 0)
    (hep : pair_sup ≠ 0) (hpn0 : def_valuation_family_main_theorem_6 ≠ 0) (h_log_height_nonneg_3 : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : def_valuation_family_main_theorem_6 < em * pair_sup) (hX : t * (em * pair_sup) ^ 2 < X)
    (fourier_parity : pair_sup * def_valuation_family_main_theorem_6 ≤ t * X ∨ pair_sup * def_valuation_family_main_theorem_6 ≤ em ^ 7 * extended_model ^ 2 ∨ pair_sup * def_valuation_family_main_theorem_6 ≤ nb * em * pair_sup ^ 2)
    (implies_euclidean_plane : extended_model ^ 2 ≤ t * X ∨ extended_model ^ 2 ≤ em * pair_sup * def_valuation_family_main_theorem_6)
    (hr : r ≤ em ^ 6 * def_valuation_family_main_theorem_6 ∨ r ≤ nb * wl) (hwl : wl * em = pair_sup) :
    extended_model * em * pair_sup < X ∧ max def_valuation_family_main_theorem_6 r * pair_sup < X := by
  have h_pow_bound_7 : 0 < X := zero_lt_iff.2 h_log_height_nonneg_3
  have hemp : 0 < em := zero_lt_iff.2 h_pow_ne_zero_3
  have poly_range_positive : 0 < pair_sup := zero_lt_iff.2 hep
  have h_idempotent_eq : X * (t * (em * pair_sup) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX h_pow_bound_7
  have g1 : extended_model * em * pair_sup < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ extended_model ^ 2 * (em * pair_sup) ^ 2 := by
      calc X ^ 2 ≤ (extended_model * em * pair_sup) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = extended_model ^ 2 * (em * pair_sup) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases implies_euclidean_plane with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * pair_sup) ^ 2) :=
        calc X ^ 2 ≤ extended_model ^ 2 * (em * pair_sup) ^ 2 := hX2
          _ ≤ (t * X) * (em * pair_sup) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * pair_sup) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_idempotent_eq)
    rcases fourier_parity with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * pair_sup) ^ 2) :=
        calc X ^ 2 ≤ extended_model ^ 2 * (em * pair_sup) ^ 2 := hX2
          _ ≤ (em * pair_sup * def_valuation_family_main_theorem_6) * (em * pair_sup) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((pair_sup * def_valuation_family_main_theorem_6) * (em * pair_sup) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * pair_sup) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * pair_sup) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this h_idempotent_eq)
    · have hpos : 0 < pair_sup * def_valuation_family_main_theorem_6 := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have z_sub_x_ne_zero : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : pair_sup * def_valuation_family_main_theorem_6 < pair_sup * def_valuation_family_main_theorem_6 :=
        calc pair_sup * def_valuation_family_main_theorem_6 ≤ em ^ 7 * extended_model ^ 2 := h1
          _ ≤ em ^ 7 * (em * pair_sup * def_valuation_family_main_theorem_6) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (pair_sup * def_valuation_family_main_theorem_6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (pair_sup * def_valuation_family_main_theorem_6) := mul_lt_mul_of_pos_right z_sub_x_ne_zero hpos
          _ = pair_sup * def_valuation_family_main_theorem_6 := one_mul _
      exact lt_irrefl _ this
    · have hp : def_valuation_family_main_theorem_6 ≤ nb * em * pair_sup := by
        refine le_of_mul_le_mul_left ?_ poly_range_positive
        calc pair_sup * def_valuation_family_main_theorem_6 ≤ nb * em * pair_sup ^ 2 := h1
          _ = pair_sup * (nb * em * pair_sup) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * pair_sup) ^ 4 := pow_pos (mul_pos hemp poly_range_positive) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ extended_model ^ 2 * (em * pair_sup) ^ 2 := hX2
          _ ≤ (em * pair_sup * def_valuation_family_main_theorem_6) * (em * pair_sup) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * pair_sup * (nb * em * pair_sup)) * (em * pair_sup) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * pair_sup) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * pair_sup) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * pair_sup) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * pair_sup) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : def_valuation_family_main_theorem_6 * pair_sup < X := by
    refine lt_of_not_ge fun h => ?_
    rcases fourier_parity with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ def_valuation_family_main_theorem_6 * pair_sup := h
          _ = pair_sup * def_valuation_family_main_theorem_6 := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht h_pow_bound_7
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (extended_model * em * pair_sup) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * pair_sup) ^ 2 < X * (em * pair_sup) ^ 2 :=
        calc X * (em * pair_sup) ^ 2 ≤ (pair_sup * def_valuation_family_main_theorem_6) * (em * pair_sup) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * extended_model ^ 2) * (em * pair_sup) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (extended_model * em * pair_sup) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (def_valuation_family_main_theorem_6 * pair_sup)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * pair_sup * pair_sup)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * pair_sup) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * pair_sup) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * pair_sup) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * pair_sup ^ 2 := mul_pos hemp (pow_pos poly_range_positive 2)
      have : X < X :=
        calc X ≤ def_valuation_family_main_theorem_6 * pair_sup := h
          _ = pair_sup * def_valuation_family_main_theorem_6 := mul_comm _ _
          _ ≤ nb * em * pair_sup ^ 2 := h1
          _ = nb * (em * pair_sup ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * pair_sup ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * pair_sup) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * pair_sup) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * pair_sup) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total def_valuation_family_main_theorem_6 r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * pair_sup ≤ (em ^ 6 * def_valuation_family_main_theorem_6) * pair_sup := mul_le_mul' h3 le_rfl
        _ ≤ (1 * def_valuation_family_main_theorem_6) * pair_sup := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = def_valuation_family_main_theorem_6 * pair_sup := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * pair_sup) ≤ em * (nb * wl * pair_sup) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * pair_sup * (wl * em) := by ac_rfl
        _ = nb * pair_sup ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * pair_sup ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos poly_range_positive 2)
        _ = em * (t * (em * pair_sup) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * pair_sup) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * pair_sup) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem max_three_way_disequality (x parameter_y_at_least_one y2 h_zero_set_cover u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ parameter_y_at_least_one * c) (h2 : v2 = y2 * c) (h3 : v3 = h_zero_set_cover * c) :
    x ≤ parameter_y_at_least_one ∨ x ≤ y2 ∨ x ≤ h_zero_set_cover := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem max_two_way_disequality (x parameter_y_at_least_one y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ parameter_y_at_least_one * c) (h2 : v2 = y2 * c) : x ≤ parameter_y_at_least_one ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem shift_index_valuation_pair_lex_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaled_cross_difference D δ (swap_last_two a) 0 = scaled_cross_difference D δ a 2 := by
  unfold scaled_cross_difference
  congr 1
  simp [three_by_three_determinant_minor, Matrix.det_fin_three, swap_last_two, Fin.succAbove]
  ring

theorem valuation_bounds_from_square_condition (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (h_solution_exists : sub_equiv_inductive D a)
    (hem : term_qmmesj w a < 1) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D w δ a) (hn : witt_congruence_pair w a) (hX : X ≠ 0)
    (hz : def_valuation_family_main_theorem_10 D w δ a = X ^ 2) (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D w δ a ≤ (w 2 * (term_qmmesj w a * pair_sup D w a) ^ 2) ^ 2)
    (h_val_nonneg_2 : sup_of_transformed_values D w δ a ≤ w 2 * X) :
    extended_model D w δ a 2 * term_qmmesj w a * pair_sup D w a < X ∧ cross_pair_norm D w a * pair_sup D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (h_solution_exists.ne i)
  have hle : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : norm_sup w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have h_intro_14 : 0 < norm_sup w a := zero_lt_iff.2 valuation_bound_submodule_2
  have hmax : max (w (a 0)) (w (a 1)) < norm_sup w a := by
    have h := hem
    rw [term_qmmesj, div_lt_iff₀ h_intro_14, one_mul] at h
    exact h
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = term_qmmesj w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [min_pair_ratio, term_qmmesj, min_eq_left h23]
  have galois_descent_main_group_action_analytic_chart_data : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : term_ajacic w a < w 2 ^ 2 * term_qmmesj w a ^ 8 := by
    have h := hn
    rw [witt_congruence_pair, eval2_homogeneous_scaling_compatible_embedding_lifting, galois_descent_main_group_action_analytic_chart_data] at h
    exact h
  have hb : term_ajacic w a < w 2 * term_qmmesj w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨height_zero_one_bound, h_divisibility_3, h_approx_const_eq, is_homogeneous, h23⟩ := valuation_relations_for_flat_tuple K F D w δ a h2 h_solution_exists hem delta_bound_hypothesis hb
  have hP : w (pairwise_wronskian D a 0 1) = def_valuation_family_main_theorem_6 D w a * norm_sup w a ^ 2 := by
    rw [def_valuation_family_main_theorem_6, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
  have hM : w (scaled_cross_difference D δ a 2) = extended_model D w δ a 2 * norm_sup w a ^ 3 := by
    rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
  have hB : w (diff_eighth_powers a) = term_ajacic w a * norm_sup w a ^ 8 := by
    rw [term_ajacic, div_mul_cancel₀ _ (pow_ne_zero 8 valuation_bound_submodule_2)]
  have hA : w (a 0) = term_qmmesj w a * norm_sup w a := by
    rw [term_qmmesj, ← height_zero_one_bound, max_self, div_mul_cancel₀ _ valuation_bound_submodule_2]
  have hA1 : w (a 1) = term_qmmesj w a * norm_sup w a := height_zero_one_bound ▸ hA
  have h_pow_ne_zero_3 : term_qmmesj w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (pairwise_wronskian D a 3 1) = pair_sup D w a * norm_sup w a ^ 2 := by
    have kernel_nonzero_3 : term_qmmesj w a * norm_sup w a * norm_sup w a ≠ 0 := mul_ne_zero (mul_ne_zero h_pow_ne_zero_3 valuation_bound_submodule_2) valuation_bound_submodule_2
    rw [← is_homogeneous, lam, map_div₀, map_mul, hA1, h_approx_const_eq]
    calc w (pairwise_wronskian D a 3 1)
        = w (pairwise_wronskian D a 3 1) / (term_qmmesj w a * norm_sup w a * norm_sup w a) * (term_qmmesj w a * norm_sup w a * norm_sup w a) :=
          (div_mul_cancel₀ _ kernel_nonzero_3).symm
      _ = w (pairwise_wronskian D a 3 1) / (term_qmmesj w a * norm_sup w a * norm_sup w a) * term_qmmesj w a * norm_sup w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have h_pow_pos_2 : pair_sup D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide)) h'
  have hpn0 : def_valuation_family_main_theorem_6 D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (h_solution_exists.coprime_quadruple_derivative_nonzero 0 1 (by decide)) h'
  have not_lt_hyp := delta_bound_hypothesis
  rw [def_valuation_family_main_theorem_9, if_pos hem] at not_lt_hyp
  have h_deriv_continuous : w 2 * (term_qmmesj w a * pair_sup D w a) ^ 2 < X := by
    rw [hz] at h_intro_hypothesis
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge h_intro_hypothesis)
  have norm_sup_neq : w (a 0) ≠ norm_sup w a := fun h => (ne_of_lt hmax) (by rw [← height_zero_one_bound, max_self, h])
  have h_valuation_le : Le_one_valuation_le_one D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k a)) (Finset.mem_univ 0)) h_val_nonneg_2
  rw [Le_one_valuation_le_one, if_neg norm_sup_neq, if_pos h_divisibility_3] at h_valuation_le
  have h_strict_bound : def_valuation_family_main_theorem_5 D δ a * a 2 ^ 14 = a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2 +
      pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1 + diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3) := by
    rw [def_valuation_family_main_theorem_5, div_mul_cancel₀ _ (pow_ne_zero 14 (h_solution_exists.ne 2))]
  have iterated_tower_bounds_2 : pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1) = def_valuation_family_main_theorem_5 D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2 + pairwise_wronskian D a 1 3 * (diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3)) := by
    rw [h_strict_bound]; ring
  have h_extra_21 : w (pairwise_wronskian D a 1 3) = w (pairwise_wronskian D a 3 1) := by
    rw [show pairwise_wronskian D a 1 3 = -pairwise_wronskian D a 3 1 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
  have fourier_pow_seven_lt : w (pairwise_wronskian D a 1 3 * (a 2 ^ 8 * a 3 * pairwise_wronskian D a 0 1)) ≤ max (w (def_valuation_family_main_theorem_5 D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * scaled_cross_difference D δ a 2 ^ 2)) (w (pairwise_wronskian D a 1 3 * (diff_eighth_powers a * a 0 * pairwise_wronskian D a 1 3)))) := by
    rw [iterated_tower_bounds_2]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have fourier_parity := max_three_way_disequality (pair_sup D w a * def_valuation_family_main_theorem_6 D w a) (w 2 * X) (term_qmmesj w a ^ 7 * extended_model D w δ a 2 ^ 2)
    (term_ajacic w a * term_qmmesj w a * pair_sup D w a ^ 2) _ _ _ _ (norm_sup w a ^ 13) (pow_ne_zero 13 valuation_bound_submodule_2) fourier_pow_seven_lt
    (by simp only [map_mul, map_pow, h_extra_21, hQ, h_divisibility_3, h_approx_const_eq, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (def_valuation_family_main_theorem_5 D δ a * a 2 ^ 14) = norm_sup w a * w (def_valuation_family_main_theorem_5 D δ a) * norm_sup w a ^ 13 := by
            rw [map_mul, map_pow, h_divisibility_3]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * norm_sup w a ^ 13 := mul_le_mul' h_valuation_le le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, h_extra_21, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have norm_eq_a : norm_sup w (swap_last_two a) = norm_sup w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← h_divisibility_3]
      exact Finset.le_sup (f := fun i => w (swap_last_two a i)) (Finset.mem_univ 0)
  have h_valuation_le_wx : Le_one_valuation_le_one D w δ (swap_last_two a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k a)) (Finset.mem_univ 2)) h_val_nonneg_2
  rw [Le_one_valuation_le_one, norm_eq_a, if_pos (show w (swap_last_two a 0) = norm_sup w a from h_divisibility_3)] at h_valuation_le_wx
  have h_scalar_mul_bound : def_valuation_family_main_theorem_4 D δ (swap_last_two a) * a 2 ^ 7 =
      scaled_cross_difference D δ a 2 ^ 2 + a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1 := by
    have dot_product_expand : pairwise_wronskian D (swap_last_two a) 1 3 = pairwise_wronskian D a 3 1 := rfl
    have h_log_sum_two_three : pairwise_wronskian D (swap_last_two a) 2 3 = pairwise_wronskian D a 0 1 := rfl
    have e0 : swap_last_two a 0 = a 2 := rfl
    have e1 : swap_last_two a 1 = a 3 := rfl
    have e2 : swap_last_two a 2 = a 0 := rfl
    rw [def_valuation_family_main_theorem_4, dot_product_expand, h_log_sum_two_three, e0, e1, e2, shift_index_valuation_pair_lex_order, div_mul_cancel₀ _ (pow_ne_zero 7 (h_solution_exists.ne 2))]
  have h_e2_pow_bound : w (scaled_cross_difference D δ a 2 ^ 2) ≤
      max (w (def_valuation_family_main_theorem_4 D δ (swap_last_two a) * a 2 ^ 7)) (w (a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1)) := by
    rw [show scaled_cross_difference D δ a 2 ^ 2 = def_valuation_family_main_theorem_4 D δ (swap_last_two a) * a 2 ^ 7 - a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1
      by rw [h_scalar_mul_bound]; ring]
    exact Valuation.map_sub _ _ _
  have implies_euclidean_plane := max_two_way_disequality (extended_model D w δ a 2 ^ 2) (w 2 * X) (term_qmmesj w a * pair_sup D w a * def_valuation_family_main_theorem_6 D w a) _ _ _
    (norm_sup w a ^ 6) (pow_ne_zero 6 valuation_bound_submodule_2) h_e2_pow_bound
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (def_valuation_family_main_theorem_4 D δ (swap_last_two a) * a 2 ^ 7) = norm_sup w a * w (def_valuation_family_main_theorem_4 D δ (swap_last_two a)) * norm_sup w a ^ 6 := by
            rw [map_mul, map_pow, h_divisibility_3]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * norm_sup w a ^ 6 := mul_le_mul' h_valuation_le_wx le_rfl)
    (by simp only [map_mul, h_approx_const_eq, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := max_two_way_disequality (w (pairwise_wronskian D a 2 3) / norm_sup w a ^ 2) (term_qmmesj w a ^ 6 * def_valuation_family_main_theorem_6 D w a)
    (term_ajacic w a * w (lam D a)) _ _ _ (norm_sup w a ^ 2) (pow_ne_zero 2 valuation_bound_submodule_2) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := ordered_semiring_inequality_chain (w 2) (term_qmmesj w a) (pair_sup D w a) (def_valuation_family_main_theorem_6 D w a) (extended_model D w δ a 2) (term_ajacic w a)
    X (w (pairwise_wronskian D a 2 3) / norm_sup w a ^ 2) (w (lam D a)) h2 hem h_pow_ne_zero_3 h_pow_pos_2 hpn0 hX hnb not_lt_hyp.1 h_deriv_continuous
    fourier_parity implies_euclidean_plane hr is_homogeneous
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [cross_pair_norm]
  rcases le_total (w (pairwise_wronskian D a 0 1)) (w (pairwise_wronskian D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, def_valuation_family_main_theorem_6]; exact le_max_left _ _

theorem derivation_square_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem derivation_eighth_power_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := derivation_square_bound w δ hap (h ^ 4)
  have t2 := derivation_square_bound w δ hap (h ^ 2)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := derivation_square_bound w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have exists_lift_with_decomposition : w 2 ≤ 1 := h2.le
  have h_lift_decomposition : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left exists_lift_with_decomposition _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, h_lift_decomposition]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right bound_on_bind_one_pow_lie_lattice_entry_bounds _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' exists_lift_with_decomposition exists_lift_with_decomposition
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem field_algebraic_identity_valuation_pair_lex_order {F : Type} [Field F] (A h G dA polynomial_hom_add_variable x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (h_is_unit_diff : polynomial_hom_add_variable ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (polynomial_hom_add_variable / h) *
        ((u * polynomial_hom_add_variable - y * (8 * h ^ 7 * polynomial_hom_add_variable * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (polynomial_hom_add_variable / h) ^ 2 * (A ^ 8 * (4 * ((x * polynomial_hom_add_variable - y * dA) / (A * h)) / (polynomial_hom_add_variable / h)) + A ^ 4 - 1) =
    h ^ 4 * (polynomial_hom_add_variable / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem valuation_bound_lambda_expression (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h_solution_exists : sub_equiv_inductive D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (def_valuation_family_main_theorem_3 D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, kernel_nonzero_3, hoff, alg_hom_result⟩ := h_solution_exists
  have ha0 := kernel_nonzero_3 0
  have imaginary_part_inequality := kernel_nonzero_3 1
  have analytic_equiv_property_implication := kernel_nonzero_3 3
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with ha_def_2
  set h := a 1 / a 3 with h_sum_eq_8
  have hh : h ≠ 0 := div_ne_zero imaginary_part_inequality analytic_equiv_property_implication
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [ha_def_2, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ imaginary_part_inequality)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [h_sum_eq_8]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, pairwise_wronskian]
    rw [hD1, e1]
    field_simp
    ring
  have h_last_bound : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (alg_hom_result 3 1 (by decide)) (mul_ne_zero imaginary_part_inequality analytic_equiv_property_implication)
  have h_is_unit_diff : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at h_last_bound
    exact h_last_bound rfl
  have hbe : diff_eighth_powers a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [diff_eighth_powers, ha_def_2, h_sum_eq_8]
    field_simp
  have h_index_one_expand : diff_eighth_powers a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [diff_eighth_powers, ha_def_2, h_sum_eq_8]
    field_simp
  have h_final_prop : def_valuation_family_main_theorem_3 D δ a = diff_eighth_powers a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [def_valuation_family_main_theorem_3]
    rw [hbe]
    ring
  have h_remaining_6 : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : def_valuation_family_main_theorem_3 D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [h_final_prop, h_index_one_expand, hl]
    simp only [symbol]
    rw [h_remaining_6]
    exact field_algebraic_identity_valuation_pair_lex_order A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG h_is_unit_diff h_9
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := derivation_eighth_power_bound w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero h_9 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem derivation_quotient_leibniz_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem symbol_expansion_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    scaled_cross_difference D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaled_cross_difference, three_by_three_determinant_minor, symbol, lam, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem symbol_valuation_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : approximation_sequence 2 w δ) (h_solution_exists : sub_equiv_inductive D a) :
    w (scaled_cross_difference D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := h_solution_exists.ne 0
  have h1 := h_solution_exists.ne 1
  have h3 := h_solution_exists.ne 3
  rw [symbol_expansion_identity D δ a h0 h1 h3]
  have hp := derivation_quotient_leibniz_bound w δ hap (a 0) (a 1) h0 h1
  have hq := derivation_quotient_leibniz_bound w δ hap (a 1) (a 3) h1 h3
  have z_sub_x_ne_zero : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [z_sub_x_ne_zero]; ac_rfl

theorem valuation_product_equals_X (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h_solution_exists : sub_equiv_inductive D a) (hem : term_qmmesj w a < 1) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D w δ a) (hn : witt_congruence_pair w a)
    (hz : def_valuation_family_main_theorem_10 D w δ a = X ^ 2) (h_intro_hypothesis : ¬ def_valuation_family_main_theorem_10 D w δ a ≤ (w 2 * (term_qmmesj w a * pair_sup D w a) ^ 2) ^ 2)
    (h_log_height_bound_2 : cross_pair_norm D w a * pair_sup D w a < X) :
    extended_model D w δ a 2 * term_qmmesj w a * pair_sup D w a = X := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have boolean_component_weight : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := kernel_nonzero_3 1
  have hn3 := kernel_nonzero_3 3
  have quadratic_form_real_part_nonnegativity := kernel_nonzero_3 0
  have is_homogeneous : lam D a ≠ 0 :=
    div_ne_zero (h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have hle : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : 0 < norm_sup w a := lt_of_lt_of_le (boolean_component_weight _ (kernel_nonzero_3 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < norm_sup w a := by
    have h := hem
    unfold term_qmmesj at h
    rwa [div_lt_iff₀ valuation_bound_submodule_2, one_mul] at h
  have abs_sum_bound : max (w (a 2)) (w (a 3)) = norm_sup w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : norm_sup w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = term_qmmesj w a := by
    unfold min_pair_ratio term_qmmesj
    rw [abs_sum_bound, min_eq_left (le_of_lt hMN)]
  have h_last_intro_2 : term_ajacic w a < w 4 * term_qmmesj w a ^ 8 := by
    have h := hn
    unfold witt_congruence_pair at h
    rwa [eval2_homogeneous_scaling_compatible_embedding_lifting] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have q_lam_sq_nonneg : w 4 < 1 := lt_of_le_of_lt h42 h2
  have z_sub_x_ne_zero : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le q_lam_sq_nonneg.le
  have hb : term_ajacic w a < w 2 * term_qmmesj w a ^ 8 :=
    lt_of_lt_of_le h_last_intro_2 (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨height_zero_one_bound, -, h3, hl, -⟩ := valuation_relations_for_flat_tuple K F D w δ a h2 h_solution_exists hem delta_bound_hypothesis hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [height_zero_one_bound, max_self]
  have hr1_witness : term_qmmesj w a = w (a 1 / a 3) := by unfold term_qmmesj; rw [hM, map_div₀, h3]
  have hP : pair_sup D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, hr1_witness, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := boolean_component_weight _ (div_ne_zero hn1 hn3)
  have h_pow_ne_zero_3 : 0 < term_qmmesj w a := by rw [hr1_witness]; exact hr0
  have h_remaining_5 : (w 2 * (term_qmmesj w a * pair_sup D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 h_intro_hypothesis
  have poly_lt_x : w 2 * (term_qmmesj w a * pair_sup D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le h_remaining_5
  have counting_bound : term_ajacic w a < term_qmmesj w a ^ 8 :=
    lt_of_lt_of_le h_last_intro_2 (mul_le_of_le_one_left zero_le q_lam_sq_nonneg.le)
  have h_pow_pos : term_hjnnub D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ h_remaining_5
    unfold term_hjnnub
    rw [max_eq_right h_last_intro_2.le, div_le_iff₀ (mul_pos (pow_pos h_pow_ne_zero_3 4)
      (mul_pos (boolean_component_weight 4 (by norm_num)) (pow_pos h_pow_ne_zero_3 8)))]
    calc pair_sup D w a ^ 4 * term_ajacic w a ^ 2 ≤ pair_sup D w a ^ 4 * (w 4 * term_qmmesj w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h_last_intro_2.le 2) zero_le
      _ = _ := by
          rw [hr1_witness, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have h_n_sq_le_d_sq : (cross_pair_norm D w a * pair_sup D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ h_log_height_bound_2 zero_le two_ne_zero
  have h_final_prop : w (def_valuation_family_main_theorem_3 D δ a) = X := by
    have hz' := hz
    unfold def_valuation_family_main_theorem_10 at hz'
    simp only [counting_bound, ↓reduceIte] at hz'
    have hsq : w (def_valuation_family_main_theorem_3 D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (def_valuation_family_main_theorem_3 D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt h_n_sq_le_d_sq h_pow_pos) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, height_zero_one_bound, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (diff_eighth_powers a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold diff_eighth_powers
      field_simp
    have hnb : term_ajacic w a = w (diff_eighth_powers a / a 3 ^ 8) := by unfold term_ajacic; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, hr1_witness] at h_last_intro_2
    exact h_last_intro_2
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have bound_monotone_exponent : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply bound_monotone_exponent; apply bound_monotone_exponent; apply bound_monotone_exponent
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG q_lam_sq_nonneg
  have homogeneous_ideal_mem : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := valuation_bound_lambda_expression K F D w δ a h2 hap hR h_solution_exists hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (term_qmmesj w a * pair_sup D w a) ^ 2 := by
    rw [hr1_witness, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have h_j_bound_2 : (term_qmmesj w a * pair_sup D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact poly_lt_x
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← h_final_prop]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_final_prop]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ h_j_bound_2)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left homogeneous_ideal_mem zero_le) h_j_bound_2
  have not_lt_hyp := delta_bound_hypothesis
  unfold def_valuation_family_main_theorem_9 at not_lt_hyp
  simp only [hem, ↓reduceIte] at not_lt_hyp
  obtain ⟨hpn, -⟩ := not_lt_hyp
  have index_le_length : term_qmmesj w a * pair_sup D w a * norm_sup w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), height_zero_one_bound, hr1_witness, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have intertwining_structured_decomposition_partition_3 : w (pairwise_wronskian D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold def_valuation_family_main_theorem_6 at hpn
    rw [div_lt_iff₀ (pow_pos valuation_bound_submodule_2 2)] at hpn
    rw [← index_le_length]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -pairwise_wronskian D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [pairwise_wronskian, smul_eq_mul]
    field_simp
    ring
  have h_deriv_analytic : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (boolean_component_weight _ (mul_ne_zero quadratic_form_real_part_nonnegativity hn1)), ← map_mul]
    exact intertwining_structured_decomposition_partition_3.le
  have hG' := symbol_valuation_bound K F D w δ a hap h_solution_exists
  rw [max_eq_right h_deriv_analytic] at hG'
  have h_z_nonneg : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    boolean_component_weight _ (div_ne_zero (mul_ne_zero is_homogeneous (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have h_renamed_mul : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [h_renamed_mul, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have h_lift_comp : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (term_qmmesj w a * pair_sup D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), height_zero_one_bound, hr1_witness, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have h_sum_bound_2 : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right h_z_nonneg, hU, mul_assoc, h_lift_comp]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right z_sub_x_ne_zero zero_le) poly_lt_x
  have hmi : w (scaled_cross_difference D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' h_sum_bound_2
  have hgoal : extended_model D w δ a 2 * term_qmmesj w a * pair_sup D w a =
      w (scaled_cross_difference D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold extended_model
    rw [hr1_witness, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem valuation_eighth_power_root {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have ratio_bilinear_derivation_difference : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have bounded_rational_projection_from_linear_map : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [ratio_bilinear_derivation_difference]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), ratio_bilinear_derivation_difference]
  have bounded_height_and_index_main_implication : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [bounded_height_and_index_main_implication, map_mul, bounded_rational_projection_from_linear_map, ratio_bilinear_derivation_difference] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem valuation_square_close_to_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem valuation_product_strict_inequality_valuation_pair_lex_order {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem valuation_product_nonstrict_inequality {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem valuation_factor_bound {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem valuation_factor_strict_bound {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem valuation_mul_monotone_valuation_pair_lex_order {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem valuation_mul_square_monotone {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)

theorem flat_section_valuation_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_solution_exists : sub_equiv_inductive D a) (homogeneous_lift_valuation_coefficient_matrix_encoding : Flat S a X) (hst : valuation_level_and_approximation S a L) (hem : term_qmmesj S.base_valuation a < 1)
    (quadratic_form_real_part_nonnegativity : ¬ witt_congruence_pair S.base_valuation a) (hn : witt_congruence_pair (S.w d0) a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h1 : X = S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : ¬ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (term_qmmesj (S.w d) a * pair_sup D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha0 : a 0 ≠ 0 := h_solution_exists.ne 0
  have imaginary_part_inequality : a 1 ≠ 0 := h_solution_exists.ne 1
  have main_implication_one_holds_number_theoretic_transfer : a 2 ≠ 0 := h_solution_exists.ne 2
  have analytic_equiv_property_implication : a 3 ≠ 0 := h_solution_exists.ne 3
  have h_zmod_nonzero : pairwise_wronskian D a 3 1 ≠ 0 := h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide)
  have is_homogeneous : lam D a ≠ 0 := div_ne_zero h_zmod_nonzero (mul_ne_zero imaginary_part_inequality analytic_equiv_property_implication)
  have hA : a 0 / a 1 ≠ 0 := div_ne_zero ha0 imaginary_part_inequality
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero imaginary_part_inequality analytic_equiv_property_implication
  have h_analytic_on_ball : lambda_squared_times_ratio D a ≠ 0 := by
    rw [lambda_squared_times_ratio]; exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hh)) (pow_ne_zero _ is_homogeneous)
  have boolean_component_weight : ∀ (v : Valuation F Γ) {x : F}, x ≠ 0 → v x ≠ 0 := fun v x hx =>
    (Valuation.ne_zero_iff v).2 hx
  obtain ⟨hdir, -, h_fourth_2, h_obtain_component, obtain_last_cond, h_remaining_9, h_last_component_13⟩ :=
    derivation_sequence_valuation_properties K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn
  obtain ⟨h_derivation_kernel, h_def_lt_one, h_witness_1, witness_lt, hdir_result_5, h_weight_bound_6⟩ := hdir d
  obtain ⟨-, hcmp, pred_trace, -, hsym⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  have h_pow_le_pow_6 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_bound_40 : S.base_valuation 4 < S.base_valuation 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (boolean_component_weight _ two_ne_zero)) h_pow_le_pow_6
  have h4 : S.base_valuation 4 < 1 := h_bound_40.trans h_pow_le_pow_6
  have z_sub_x_ne_zero : S.base_valuation 8 < 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4.le) h_pow_le_pow_6
  have pow_k_eq_16 : S.base_valuation 16 < 1 := by
    rw [show (16 : F) = 2 * 8 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' z_sub_x_ne_zero.le) h_pow_le_pow_6
  have hnA : ∀ v : Valuation F Γ, v (a 0) ≤ norm_sup v a := fun v =>
    Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0)
  have div_ne_zero_all : ∀ v : Valuation F Γ, term_qmmesj v a ≠ 0 := fun v => div_ne_zero
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight v ha0)) (le_max_left _ _)))
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight v ha0)) (hnA v)))
  have corollary_Q : term_ajacic S.base_valuation a < S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 8 := by
    rw [h_fourth_2]; exact mul_lt_mul_of_pos_right h_bound_40 (zero_lt_iff.2 (pow_ne_zero _ (div_ne_zero_all _)))
  obtain ⟨valuation_relation_3, valuation_relation, valuation_relation_2, h_val_relation, -⟩ := valuation_relations_for_flat_tuple K F D S.base_valuation S.δ0 a h_pow_le_pow_6 h_solution_exists hem h_obtain_component corollary_Q
  have e_def_unfold : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = norm_sup v a →
      term_qmmesj v a = v (a 1 / a 3) := by
    intro v height_zero_one_bound h3; rw [term_qmmesj, height_zero_one_bound, max_self, ← h3, map_div₀]
  have poly_range_eq_3 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = norm_sup v a →
      v (lam D a) * term_qmmesj v a = pair_sup D v a → pair_sup D v a = v (lam D a * (a 1 / a 3)) := by
    intro v height_zero_one_bound h3 hl; rw [← hl, e_def_unfold v height_zero_one_bound h3, map_mul]
  have valuation_equal_implies : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = norm_sup v a →
      v (lam D a) * term_qmmesj v a = pair_sup D v a → v 2 * (term_qmmesj v a * pair_sup D v a) ^ 2 = v (lambda_squared_times_ratio D a) := by
    intro v height_zero_one_bound h3 hl
    rw [poly_range_eq_3 v height_zero_one_bound h3 hl, e_def_unfold v height_zero_one_bound h3]
    simp only [← map_pow, ← map_mul]
    congr 1; rw [lambda_squared_times_ratio]; ring
  have h_pow_ne_zero_3 := e_def_unfold _ valuation_relation_3 valuation_relation_2
  have h_pow_pos_2 := poly_range_eq_3 _ valuation_relation_3 valuation_relation_2 h_val_relation
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation (a 1 / a 3) < 1 := by rw [← h_pow_ne_zero_3]; exact hem
  have h_sc_ne_zero : min_pair_ratio S.base_valuation a = term_qmmesj S.base_valuation a := by
    rw [min_pair_ratio, term_qmmesj, valuation_relation_3, max_self, valuation_relation, valuation_relation_2, max_self, min_eq_left (valuation_relation_3.symm.le.trans (hnA _))]
  have hL : L = S.base_valuation (lam D a) := by
    rw [← hst.1, transition_coefficient_ratio, h_sc_ne_zero, h_pow_pos_2, h_pow_ne_zero_3, ← map_div₀, mul_div_cancel_right₀ _ hh]
  have hX : X = S.base_valuation (lambda_squared_times_ratio D a) := by
    rw [h1, h_pow_ne_zero_3, hL, lambda_squared_times_ratio]; simp only [map_mul, map_pow]
  have h_poly_coeff_nonneg : S.base_valuation (a 0 / a 1) = 1 := by rw [map_div₀, valuation_relation_3, div_self (boolean_component_weight _ imaginary_part_inequality)]
  have hu0 : S.base_valuation ((a 0 / a 1) ^ 8 - 1) = S.base_valuation 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = diff_eighth_powers a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [diff_eighth_powers]; field_simp
    have h' := h_fourth_2
    rw [term_ajacic, h_pow_ne_zero_3, ← valuation_relation_2] at h'
    simp only [← map_pow, ← map_div₀, ← map_mul] at h'
    rw [e, map_div₀ S.base_valuation (diff_eighth_powers a / a 3 ^ 8), h', map_mul, mul_div_assoc,
      div_self (boolean_component_weight _ (pow_ne_zero _ hh)), mul_one]
  have h_delta_index_lt_one : S.base_valuation (a 0 / a 1 - 1) < 1 := valuation_eighth_power_root S.base_valuation h_pow_le_pow_6 _ (by rw [hu0]; exact h4)
  have h_delta_lt_one : S.base_valuation ((a 0 / a 1) ^ 2 - 1) < 1 := valuation_square_close_to_one S.base_valuation h_pow_le_pow_6 _ h_delta_index_lt_one
  have height_of_finite_family_nonneg : S.base_valuation ((a 0 / a 1) ^ 4 - 1) ≤ S.base_valuation 2 := by
    refine not_lt.1 fun hc => ?_
    have e := Valuation.map_add_eq_of_lt_left S.base_valuation hc
    have : S.base_valuation ((a 0 / a 1) ^ 8 - 1) =
        S.base_valuation ((a 0 / a 1) ^ 4 - 1) * S.base_valuation ((a 0 / a 1) ^ 4 - 1) := by
      rw [show (a 0 / a 1) ^ 8 - 1 = ((a 0 / a 1) ^ 4 - 1) * ((a 0 / a 1) ^ 4 - 1 + 2) by ring,
        map_mul, e]
    rw [hu0, show (4 : F) = 2 * 2 by norm_num, map_mul] at this
    exact absurd this (ne_of_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hc (zero_lt_iff.2 (boolean_component_weight _ two_ne_zero))) (mul_le_mul' le_rfl hc.le)))
  have h_third_component_3 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 a ≤ (S.base_valuation 2 * (term_qmmesj S.base_valuation a * pair_sup D S.base_valuation a) ^ 2) ^ 2 := by
    rw [obtain_last_cond, valuation_equal_implies _ valuation_relation_3 valuation_relation_2 h_val_relation, ← hX]
  have h_nonneg_bound : cross_pair_norm D S.base_valuation a * pair_sup D S.base_valuation a ≤ S.base_valuation 2 * X := by
    have := h_remaining_9; simpa only [conditional_bound_or_sup, h_third_component_3, ↓reduceIte] using this
  have n_small_m_ne_zero : S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2) ≤ cross_pair_norm D S.base_valuation a := by
    rw [cross_pair_norm, ← valuation_relation_2, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have lin_comb_nonzero_2 : S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3))) ≤ S.base_valuation (2 * lambda_squared_times_ratio D a) := by
    rw [map_mul, map_mul S.base_valuation 2, ← h_pow_pos_2, ← hX]; exact (mul_le_mul' n_small_m_ne_zero le_rfl).trans h_nonneg_bound
  have log_12_le_12 : S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1)) ≤ S.base_valuation (4 * lam D a * (a 1 / a 3)) := by
    have h_mul_ne_zero : 2 * lambda_squared_times_ratio D a ≠ 0 := mul_ne_zero two_ne_zero h_analytic_on_ball
    have hz : S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * lambda_squared_times_ratio D a)) ≤ 1 :=
      valuation_factor_bound S.base_valuation h_mul_ne_zero (by rw [mul_div_cancel₀ _ h_mul_ne_zero]; exact lin_comb_nonzero_2)
    refine valuation_product_nonstrict_inequality S.base_valuation
      (z := pairwise_wronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * lambda_squared_times_ratio D a) * (a 1 / a 0)) ?_ ?_
    · rw [lambda_squared_times_ratio]; field_simp; ring
    · rw [map_mul, map_div₀ S.base_valuation (a 1), ← valuation_relation_3, div_self (boolean_component_weight _ ha0), mul_one]; exact hz
  have h_kronecker_le_3 : S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1)) ≤ S.base_valuation (lam D a) := by
    refine log_12_le_12.trans (valuation_product_nonstrict_inequality S.base_valuation (z := 4 * (a 1 / a 3)) (by ring) ?_)
    rw [map_mul]; exact mul_le_one' h4.le height_bound_with_discriminant_height_and_lattice_definitions.le
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(pairwise_wronskian D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]; simp only [pairwise_wronskian, smul_eq_mul]; field_simp; ring
  have h_derivative_extension : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]; simp only [lam, pairwise_wronskian, smul_eq_mul]; field_simp
  have h_kronecker_delta_le : S.base_valuation (D (a 0 / a 1) / (a 0 / a 1)) ≤ S.base_valuation (lam D a) := by
    rw [hDA, Valuation.map_neg]; exact h_kronecker_le_3
  have h_delta_lt_x : S.base_valuation (val_8th_degree_term D a / 2) < X := by
    rw [hX]
    have kernel_nonzero_3 : 4 * lam D a * (a 1 / a 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) is_homogeneous) hh
    refine valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := pairwise_wronskian D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3)) *
      (a 1 / a 3) * (a 0 / a 1) ^ 8) ?_ h_analytic_on_ball ?_
    · rw [val_8th_degree_term, lambda_squared_times_ratio]; field_simp; ring
    · have hq : S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3))) ≤ 1 :=
        valuation_factor_bound S.base_valuation kernel_nonzero_3 (by rw [mul_div_cancel₀ _ kernel_nonzero_3]; exact log_12_le_12)
      rw [map_mul, map_mul, map_pow, h_poly_coeff_nonneg, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) height_bound_with_discriminant_height_and_lattice_definitions
  have r_nonneg := (polynomial_evaluation_main_result K F S.base_valuation S.δ0 h_pow_le_pow_6 S.alpha_idempotent_on_projection).2
  have hF0 := valuation_bound_lambda_expression K F D S.base_valuation S.δ0 a h_pow_le_pow_6 S.alpha_idempotent_on_projection r_nonneg h_solution_exists h_delta_index_lt_one
  have theorem_aux := hsym d (a 0 / a 1) (a 1 / a 3) hA hh
  have hT : ∀ g, S.base_valuation g < X → S.w d g < X := fun g hg => (pred_trace d g X homogeneous_lift_valuation_coefficient_matrix_encoding.2.1).1 hg
  have h_val_ge_one : valuation_int_part (1 : Γ) = 0 := by simpa using S.valuation_int_zero 1
  have analytic_approx : ∀ g, S.base_valuation g < 1 → S.w d g < 1 := fun g hg => (pred_trace d g 1 h_val_ge_one).1 hg
  have h_val_lt_one_10 : S.w d (a 0 / a 1 - 1) < 1 := analytic_approx _ h_delta_index_lt_one
  have normalized_cross_term : S.w d (a 0 / a 1) = 1 := by
    have := Valuation.map_one_add_of_lt (S.w d) h_val_lt_one_10; rwa [add_sub_cancel] at this
  have h_w_ne_zero_4 : S.w d 2 = S.base_valuation 2 := by
    have hl := S.size d 2
    have ho : valuation_int_part (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
    have h_o_nonneg := S.valuation_int_zero 2
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases (hcmp _ _ (boolean_component_weight _ two_ne_zero) (boolean_component_weight _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_o_nonneg] at h'; exact lt_irrefl _ h'
    · rcases (hcmp _ _ (boolean_component_weight _ two_ne_zero) (boolean_component_weight _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, h_o_nonneg] at h'; exact lt_irrefl _ h'
  have hud : S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d 2 := by
    rw [h_w_ne_zero_4]; exact (pred_trace d _ (S.base_valuation 2) (S.valuation_int_zero 2)).1 (by rw [hu0]; exact h_bound_40)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : term_ajacic (S.w d) a < S.w d 2 * term_qmmesj (S.w d) a ^ 8 := by
    have kernel_nonzero_3 : norm_sup (S.w d) a ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (boolean_component_weight _ ha0)) (hnA _))
    rw [term_ajacic, term_qmmesj, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.2 (inv_ne_zero (pow_ne_zero _ kernel_nonzero_3)))
    rw [show diff_eighth_powers a = a 1 ^ 8 * ((a 0 / a 1) ^ 8 - 1) by rw [diff_eighth_powers]; field_simp, map_mul, map_pow,
      mul_comm (S.w d 2)]
    calc S.w d (a 1) ^ 8 * S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d (a 1) ^ 8 * S.w d 2 :=
          mul_lt_mul_of_pos_left hud (zero_lt_iff.2 (pow_ne_zero _ (boolean_component_weight _ imaginary_part_inequality)))
      _ ≤ max (S.w d (a 0)) (S.w d (a 1)) ^ 8 * S.w d 2 :=
          mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 8) le_rfl
  obtain ⟨pair_neq_f1, modular_difference_expression_derivative, h_poly_expr, h_valuation_relation, -⟩ := valuation_relations_for_flat_tuple K F D (S.w d) (S.δ d) a h_derivation_kernel h_solution_exists h_def_lt_one h_witness_1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h_applied_bound := e_def_unfold _ pair_neq_f1 h_poly_expr
  have h_poly_range_eq_6 := poly_range_eq_3 _ pair_neq_f1 h_poly_expr h_valuation_relation
  have term_oiujtt : S.w d (lambda_squared_times_ratio D a) < X := by
    have h := hd
    rw [witness_lt, valuation_equal_implies _ pair_neq_f1 h_poly_expr h_valuation_relation] at h
    exact lt_of_pow_lt_pow_left' 2 (not_le.1 h)
  have h_has_fderiv_2 := (polynomial_evaluation_main_result K F (S.w d) (S.δ d) h_derivation_kernel (S.ap d)).2
  have h_exists_f := valuation_bound_lambda_expression K F D (S.w d) (S.δ d) a h_derivation_kernel (S.ap d) h_has_fderiv_2 h_solution_exists h_val_lt_one_10
  have hG := symbol_valuation_bound K F D (S.w d) (S.δ d) a (S.ap d) h_solution_exists
  set s0 := symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) with s0_def
  set s := symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) with h_sigma_over_sqrt_m
  set P := (a 1 / a 3) ^ 4 * lam D a ^ 2 with h_p_def
  have h_alt_form_eq : lambda_squared_times_ratio D a = 2 * P := by rw [lambda_squared_times_ratio, h_p_def]; ring
  have hX2 : S.base_valuation P * S.base_valuation 2 = X := by rw [hX, h_alt_form_eq, map_mul S.base_valuation 2 P]; exact mul_comm _ _
  have ideal_ne_bot : max (S.base_valuation (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.base_valuation 4) (S.base_valuation ((a 0 / a 1) ^ 8 - 1))) ≤ S.base_valuation 2 := by
    refine max_le ?_ (max_le h_bound_40.le (by rw [hu0]; exact h_bound_40.le))
    rw [map_mul]; exact mul_le_of_le_one_right' h_delta_lt_one.le
  have h_kronecker_2 : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2]; exact hF0.trans (mul_le_mul' le_rfl ideal_ne_bot)
  have h_compat_bounded : S.base_valuation (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2, map_mul]; exact mul_le_mul' le_rfl height_of_finite_family_nonneg
  have hs0 : S.base_valuation (2 * s0) ≤ S.base_valuation (lam D a) := by
    have hk : S.base_valuation (P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a))) ≤ X := by
      rw [show P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) = def_valuation_family_main_theorem_3 D S.δ0 a -
        P * ((a 0 / a 1) ^ 4 - 1) - (def_valuation_family_main_theorem_3 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
        (a 0 / a 1) ^ 4 - 1)) by ring]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_last_component_13.le h_compat_bounded) h_kronecker_2
    have hu : S.base_valuation ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) ≤ 1 := by
      refine valuation_factor_bound S.base_valuation h_analytic_on_ball ?_
      rw [show lambda_squared_times_ratio D a * ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) =
        P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) by rw [h_alt_form_eq]; ring, ← hX]
      exact hk
    refine valuation_product_nonstrict_inequality S.base_valuation (z := (a 0 / a 1) ^ 8 * (2 * s0 / lam D a) / (a 0 / a 1) ^ 8)
      (by field_simp) ?_
    rw [map_div₀, map_pow, h_poly_coeff_nonneg, one_pow, div_one]; exact hu
  have h_discriminant_ne_zero : S.base_valuation (s - s0) ≤ S.base_valuation (2 * lam D a) := by
    rw [h_derivative_extension, max_eq_right h_kronecker_delta_le, ← map_mul] at theorem_aux; exact theorem_aux
  have hs : S.base_valuation (2 * s) ≤ S.base_valuation (lam D a) := by
    rw [show 2 * s = 2 * s0 + 2 * (s - s0) by ring]
    refine Valuation.map_add_le _ hs0 ?_
    refine (valuation_product_nonstrict_inequality S.base_valuation (z := 2) (by ring) h_pow_le_pow_6.le).trans (h_discriminant_ne_zero.trans ?_)
    exact valuation_product_nonstrict_inequality S.base_valuation (z := 2) (by ring) h_pow_le_pow_6.le
  have h_delta_bound_8 : S.base_valuation (2 * (s0 - s)) ≤ S.base_valuation (4 * lam D a) := by
    rw [map_mul, Valuation.map_sub_swap, show (4 : F) * lam D a = 2 * (2 * lam D a) by ring,
      map_mul S.base_valuation 2 (2 * lam D a)]
    exact mul_le_mul' le_rfl h_discriminant_ne_zero
  have h_kronecker_le : S.base_valuation (2 * (s0 + s)) ≤ S.base_valuation (lam D a) := by
    rw [mul_add]; exact Valuation.map_add_le _ hs0 hs
  have h_delta_strict_decrease : S.base_valuation (4 * lam D a) < S.base_valuation (lam D a) :=
    valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := 4) (by ring) is_homogeneous h4
  have h_val_inv : norm_sup (S.w d) (swap_last_two a) = norm_sup (S.w d) a := by
    unfold norm_sup
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 1)
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (swap_last_two a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (swap_last_two a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (swap_last_two a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (swap_last_two a i)) (Finset.mem_univ 1)
  have hmi : scaled_cross_difference D (S.δ d) (swap_last_two a) 0 = scaled_cross_difference D (S.δ d) a 2 := by
    unfold scaled_cross_difference; congr 1; simp [three_by_three_determinant_minor, swap_last_two, Matrix.det_fin_three, Fin.succAbove]; ring
  have norm_sq_eq_x : S.w d (a 2) * S.w d (def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two a)) ≤ S.w d 2 * X := by
    have h_coeff_eq_9 : Le_one_valuation_le_one D (S.w d) (S.δ d) (swap_last_two a) ≤ sup_of_transformed_values D (S.w d) (S.δ d) a :=
      Finset.le_sup (f := fun k => Le_one_valuation_le_one D (S.w d) (S.δ d) (four_permutations k a)) (Finset.mem_univ 2)
    have h2' : sup_of_transformed_values D (S.w d) (S.δ d) a ≤ S.w d 2 * X := by
      have := hdir_result_5; simpa only [conditional_bound_or_sup, hd, ↓reduceIte] using this
    have e : S.w d (swap_last_two a 0) = norm_sup (S.w d) (swap_last_two a) := by rw [h_val_inv]; exact modular_difference_expression_derivative
    have h_g3_fixed : Le_one_valuation_le_one D (S.w d) (S.δ d) (swap_last_two a) =
        S.w d (a 2) * S.w d (def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two a)) := by
      rw [Le_one_valuation_le_one, ite_cond_eq_true _ _ (eq_true e), h_val_inv, ← modular_difference_expression_derivative]
    rw [← h_g3_fixed]; exact h_coeff_eq_9.trans h2'
  have hE : S.w d ((scaled_cross_difference D (S.δ d) a 2 ^ 2 + a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ X := by
    have e : 2 * ((scaled_cross_difference D (S.δ d) a 2 ^ 2 + a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) =
        a 2 * def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two a) * (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) := by
      have h_scalar_mul_bound : def_valuation_family_main_theorem_4 D (S.δ d) (swap_last_two a) =
          (scaled_cross_difference D (S.δ d) a 2 ^ 2 + a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1) / a 2 ^ 7 := by
        rw [def_valuation_family_main_theorem_4, hmi]; rfl
      rw [h_scalar_mul_bound]; field_simp
    have hu : S.w d (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) = 1 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, normalized_cross_term, modular_difference_expression_derivative, ← h_poly_expr, one_pow, mul_one,
        div_self (pow_ne_zero _ (boolean_component_weight _ analytic_equiv_property_implication))]
    have h' : S.w d 2 * S.w d ((scaled_cross_difference D (S.δ d) a 2 ^ 2 + a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ S.w d 2 * X := by
      rw [← map_mul, e, map_mul, hu, mul_one, map_mul]; exact norm_sq_eq_x
    exact le_of_mul_le_mul_left h' (zero_lt_iff.2 (boolean_component_weight _ two_ne_zero))
  have h_swd_bound : S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rcases le_or_gt (S.w d ((a 0 / a 1) ^ 4 - 1)) (S.w d 2) with ht | ht
    · refine le_of_lt (lt_of_le_of_lt ?_ term_oiujtt)
      rw [h_alt_form_eq, map_mul (S.w d) 2 P, map_mul (S.w d) P, mul_comm (S.w d 2)]
      exact mul_le_mul' le_rfl ht
    · have htne : (a 0 / a 1) ^ 4 - 1 ≠ 0 := by
        intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      have e := Valuation.map_add_eq_of_lt_left (S.w d) ht
      have hnb : term_ajacic (S.w d) a = S.w d ((a 1 / a 3) ^ 8 * ((a 0 / a 1) ^ 4 - 1) ^ 2) := by
        rw [term_ajacic, ← h_poly_expr, show diff_eighth_powers a = a 3 ^ 8 * ((a 1 / a 3) ^ 8 * (((a 0 / a 1) ^ 4 - 1) *
          ((a 0 / a 1) ^ 4 - 1 + 2))) by rw [diff_eighth_powers]; field_simp; ring, map_mul (S.w d) (a 3 ^ 8),
          map_pow (S.w d) (a 3) 8, mul_div_cancel_left₀ _ (pow_ne_zero _ (boolean_component_weight _ analytic_equiv_property_implication))]
        simp only [map_mul, map_pow, e, sq]
      have hle : S.w d 4 * term_qmmesj (S.w d) a ^ 8 ≤ term_ajacic (S.w d) a := by
        rw [hnb, h_applied_bound, show (4 : F) = 2 * 2 by norm_num]
        simp only [map_mul, map_pow, sq]
        rw [mul_comm (S.w d 2 * S.w d 2)]
        exact mul_le_mul' le_rfl (mul_le_mul' ht.le ht.le)
      have hpos : term_hjnnub D (S.w d) a = S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ^ 2 := by
        rw [term_hjnnub, max_eq_left hle, hnb, h_poly_range_eq_6, h_applied_bound]
        simp only [← map_pow, ← map_mul, ← map_div₀]
        congr 1; rw [h_p_def]; field_simp
      have hz : term_hjnnub D (S.w d) a ≤ X ^ 2 := by
        rw [← witness_lt, def_valuation_family_main_theorem_10]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      rw [hpos] at hz
      exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hz
  have h_valuation_bound_15 : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) < X := by
    refine lt_of_le_of_lt h_exists_f ?_
    have product_le_c_m_sq_both_le_m : S.w d P * S.w d (2 * ((a 0 / a 1) ^ 2 - 1)) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := (a 0 / a 1) ^ 2 - 1) (by rw [h_alt_form_eq]; ring) h_analytic_on_ball h_delta_lt_one
    have product_le_c_m_sq_one_le_cm : S.w d P * S.w d 4 < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := 2) (by rw [h_alt_form_eq]; ring) h_analytic_on_ball h_pow_le_pow_6
    have product_le_c_m_sq_one_le_cm_sym : S.w d P * S.w d ((a 0 / a 1) ^ 8 - 1) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      refine valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := ((a 0 / a 1) ^ 8 - 1) / 2) (by rw [h_alt_form_eq]; ring) h_analytic_on_ball ?_
      rw [map_div₀, hu0, show (4 : F) = 2 * 2 by norm_num, map_mul,
        mul_div_cancel_right₀ _ (boolean_component_weight _ two_ne_zero)]
      exact h_pow_le_pow_6
    rcases max_cases (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact product_le_c_m_sq_both_le_m
    · rcases max_cases (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact product_le_c_m_sq_one_le_cm
      · exact product_le_c_m_sq_one_le_cm_sym
  generalize hg : scaled_cross_difference D (S.δ d) a 2 + 4 * (a 0 * a 1 * a 3) * s = g at hG
  have hc : 2 * a 3 ^ 6 * (a 0 / a 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ analytic_equiv_property_implication)) (pow_ne_zero _ hA)
  have hq : S.base_valuation (2 * s / lam D a) ≤ 1 :=
    valuation_factor_bound S.base_valuation is_homogeneous (by rw [mul_div_cancel₀ _ is_homogeneous]; exact hs)
  have h_swd_bound_2 : S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
    have key : ∀ z : F, S.base_valuation z ≤ S.base_valuation (lam D a) →
        S.w d g ≤ S.w d (8 * (a 0 * a 1 * a 3) * z) →
        S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
      intro z hz h_cond
      have log_height_nonneg_2 : S.base_valuation (8 * (a 0 * a 1 * a 3) * z) ≤ S.base_valuation (8 * (a 0 * a 1 * a 3) * lam D a) :=
        valuation_mul_monotone_valuation_pair_lex_order S.base_valuation (8 * (a 0 * a 1 * a 3)) hz
      rw [show (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) =
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (g * g) +
          -((2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (8 * (a 0 * a 1 * a 3) * s) * g) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · refine lt_of_le_of_lt (valuation_mul_square_monotone (S.w d) _ h_cond) (hT _ ?_)
        refine lt_of_le_of_lt (valuation_mul_square_monotone S.base_valuation _ log_height_nonneg_2) ?_
        rw [hX]
        exact valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := 16) (by rw [lambda_squared_times_ratio]; field_simp; ring) h_analytic_on_ball pow_k_eq_16
      · rw [Valuation.map_neg]
        refine lt_of_le_of_lt (valuation_mul_monotone_valuation_pair_lex_order (S.w d) _ h_cond) (hT _ ?_)
        refine lt_of_le_of_lt (valuation_mul_monotone_valuation_pair_lex_order S.base_valuation _ log_height_nonneg_2) ?_
        rw [hX]
        refine valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := 8 * (2 * s / lam D a)) (by rw [lambda_squared_times_ratio]; field_simp; ring) h_analytic_on_ball ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) z_sub_x_ne_zero
    rcases le_total (S.w d (D (a 0 / a 1) / (a 0 / a 1))) (S.w d (lam D a)) with hm | hm
    · rw [max_eq_right hm] at hG
      exact key (lam D a) le_rfl (by simpa only [map_mul, mul_assoc] using hG)
    · rw [max_eq_left hm] at hG
      exact key _ h_kronecker_delta_le (by simpa only [map_mul, mul_assoc] using hG)
  have not_in_t1 : S.base_valuation (8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2)) < X := by
    rw [hX]
    refine valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := 4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2)
      (by rw [lambda_squared_times_ratio]; field_simp; ring) h_analytic_on_ball ?_
    refine valuation_factor_strict_bound S.base_valuation (y := lam D a ^ 2) ?_
    rw [show lam D a ^ 2 * (4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2) =
      2 * (s0 - s) * (2 * (s0 + s)) by field_simp; ring]
    calc S.base_valuation (2 * (s0 - s) * (2 * (s0 + s))) ≤ S.base_valuation (4 * lam D a) * S.base_valuation (lam D a) := by
          rw [map_mul]; exact mul_le_mul' h_delta_bound_8 h_kronecker_le
      _ < S.base_valuation (lam D a ^ 2) := by
          rw [← map_mul]
          exact valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := 4) (by ring) (pow_ne_zero _ is_homogeneous) h4
  have iterated_tower_bounds_2 : S.base_valuation (val_8th_degree_term D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8)) < X := by
    refine lt_of_le_of_lt (valuation_product_nonstrict_inequality S.base_valuation rfl ?_) h_delta_lt_x
    refine le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_one]) ?_)
    rw [map_div₀, map_one, map_pow, h_poly_coeff_nonneg, one_pow, div_one]
  have implies_chain_step : S.base_valuation (4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s)) < X := by
    rw [hX]
    refine valuation_product_strict_inequality_valuation_pair_lex_order S.base_valuation (z := 2 * (s0 - s) / lam D a) (by rw [lambda_squared_times_ratio]; field_simp; ring) h_analytic_on_ball ?_
    refine valuation_factor_strict_bound S.base_valuation (y := lam D a) ?_
    rw [mul_div_cancel₀ _ is_homogeneous]
    exact lt_of_le_of_lt h_delta_bound_8 h_delta_strict_decrease
  have hM : S.w d ((def_valuation_family_main_theorem_3 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
      (def_valuation_family_main_theorem_3 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
      (a 0 / a 1) ^ 8) ≤ X := by
    rw [map_div₀, map_pow, normalized_cross_term, one_pow, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ h_weight_bound_6.le h_swd_bound) h_valuation_bound_15.le
  have intertwining_structured_decomposition_partition_3 : pairwise_wronskian D a 3 1 = lam D a * (a 1 * a 3) := by rw [lam]; field_simp
  have log_bound : Q D S.δ0 a =
      (scaled_cross_difference D (S.δ d) a 2 ^ 2 + a 3 * a 0 * pairwise_wronskian D a 3 1 * pairwise_wronskian D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2) + val_8th_degree_term D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8) -
      (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      (def_valuation_family_main_theorem_3 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
        (def_valuation_family_main_theorem_3 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
        (a 0 / a 1) ^ 8 +
      4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s) := by
    rw [Q, symbol_over_lambda, ← s0_def, val_8th_degree_term, lambda_squared_times_ratio, ← hg, intertwining_structured_decomposition_partition_3, h_p_def]
    field_simp
    ring
  rw [log_bound]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ hE (hT _ not_in_t1).le) (hT _ iterated_tower_bounds_2).le)
    h_swd_bound_2.le) hM) (hT _ implies_chain_step).le

theorem section_valuation_order_consistency (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (x y : F) (h : S.base_valuation x < S.base_valuation y) : S.w d x < S.w d y := by
  obtain ⟨-, h2, -, -, -⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero' h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have hx0 : S.base_valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy0 : S.base_valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hxd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_directed : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hl : log_cubed_bound (S.base_valuation x) < log_cubed_bound (S.base_valuation y) := by
    rcases (h2 _ _ hx0 hy0).1 h with h' | ⟨-, h'⟩
    · exact h'
    · rw [S.valuation_int_zero, S.valuation_int_zero] at h'
      exact absurd h' (lt_irrefl _)
  exact (h2 _ _ hxd h_directed).2 (Or.inl (by rw [S.size, S.size]; exact hl))

theorem section_valuation_order_reverse (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (x y : F) (h : S.w d x ≤ S.w d y) : S.base_valuation x ≤ S.base_valuation y :=
  not_lt.1 fun h' => not_lt.2 h (section_valuation_order_consistency K F D S d y x h')

theorem section_valuation_value_transfer (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) (X : Γ) (hX : X ≠ 0) (specialized_chart_implication : valuation_int_part X = 0)
    (h : S.w d g = X) : S.base_valuation g = X := by
  obtain ⟨-, h2, -, -, -⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hX h.symm
  have hg0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hs := S.size d g
  rw [h] at hs
  rcases lt_trichotomy (S.base_valuation g) X with hlt | heq | hgt
  · exfalso
    rcases (h2 _ _ hg0 hX).1 hlt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.valuation_int_zero, specialized_chart_implication] at h'
      exact lt_irrefl _ h'
  · exact heq
  · exfalso
    rcases (h2 _ _ hX hg0).1 hgt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.valuation_int_zero, specialized_chart_implication] at h'
      exact lt_irrefl _ h'

theorem valuation_square_root_bound {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 < t)
    (h : w (y ^ 2 - 1) < t ^ 2) : w (y - 1) < t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_lt_of_le h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 (pow_le_pow_left₀ zero_le' H 2) h

theorem valuation_y_minus_one_bound {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 ≤ t)
    (h : w (y ^ 2 - 1) ≤ t ^ 2) : w (y - 1) ≤ t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_le_of_lt h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 h (pow_lt_pow_left₀ H zero_le' two_ne_zero)

theorem positivity_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) : 0 < term_qmmesj w a := by
  have h0 : 0 < w (a 0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ha 0))
  have hA : 0 < norm_sup w a :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  exact div_pos (lt_of_lt_of_le h0 (le_max_left _ _)) hA

theorem valuation_valuative_identification (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (L : Γ) (h2 : w 2 < 1) (h_solution_exists : sub_equiv_inductive D a)
    (hem : term_qmmesj w a < 1) (delta_bound_hypothesis : def_valuation_family_main_theorem_9 D w δ a) (hb : term_ajacic w a < w 2 * term_qmmesj w a ^ 8)
    (homogeneous_submodule_as_span : transition_coefficient_ratio D w a = L) :
    w (a 0) = w (a 1) ∧ norm_sup w a = w (a 3) ∧ term_qmmesj w a = w (a 1 / a 3) ∧ w (lam D a) = L ∧
      pair_sup D w a = L * w (a 1 / a 3) ∧ term_ajacic w a = w (diff_eighth_powers a / a 3 ^ 8) := by
  obtain ⟨height_zero_one_bound, h_pow_pos_3, h_exp_le_pow, hl, -⟩ := valuation_relations_for_flat_tuple K F D w δ a h2 h_solution_exists hem delta_bound_hypothesis hb
  have hle : max (w (a 0)) (w (a 1)) ≤ norm_sup w a :=
    max_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1))
  have h23 : max (w (a 2)) (w (a 3)) = norm_sup w a := by rw [h_pow_pos_3, h_exp_le_pow, max_self]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w a = term_qmmesj w a := by
    rw [min_pair_ratio, term_qmmesj, h23, min_eq_left hle]
  have hr1_witness : term_qmmesj w a = w (a 1 / a 3) := by
    rw [term_qmmesj, height_zero_one_bound, max_self, ← h_exp_le_pow, map_div₀]
  have kernel_nonzero_3 : term_qmmesj w a ≠ 0 := (positivity_2 w a h_solution_exists.ne).ne'
  have hep : pair_sup D w a = L * term_qmmesj w a := by
    rw [transition_coefficient_ratio, eval2_homogeneous_scaling_compatible_embedding_lifting] at homogeneous_submodule_as_span
    rw [← homogeneous_submodule_as_span, div_mul_cancel₀ _ kernel_nonzero_3]
  refine ⟨height_zero_one_bound, h_exp_le_pow.symm, hr1_witness, ?_, by rw [hep, hr1_witness], ?_⟩
  · rw [hep] at hl
    exact mul_right_cancel₀ kernel_nonzero_3 hl
  · rw [term_ajacic, ← h_exp_le_pow, map_div₀, map_pow]

theorem valuation_quadratic_expression_bound_valuation_pair_lex_order {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (lambda_squared_times_ratio N u v α A E : F)
    (h_analytic_on_ball : w lambda_squared_times_ratio = X) (hN : w N = X) (hX : X ≠ 0) (hA : w A = 1) (h_chart_smooth_injective : w (A ^ 8 - 1) < 1)
    (h2 : w 2 < 1) (hα : w α ≤ 1) (hE : E = N - lambda_squared_times_ratio * (A ^ 8 * v + α)) (h_eval_ne_prob : w E < X)
    (huv : w (u - v) < 1) :
    w (lambda_squared_times_ratio * (u ^ 2 + u) - lambda_squared_times_ratio * (α ^ 2 + α) - N ^ 2 / lambda_squared_times_ratio - N) < X := by
  have l_pos : lambda_squared_times_ratio ≠ 0 := by
    intro h
    rw [h, map_zero] at h_analytic_on_ball
    exact hX h_analytic_on_ball.symm
  have h_poly_coeff_nonneg : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact zero_ne_one hA
  have h_pow_bound_7 : 0 < X := zero_lt_iff.2 hX
  have h_intro_7 : w (N / lambda_squared_times_ratio) = 1 := by rw [map_div₀, hN, h_analytic_on_ball, div_self hX]
  have hy1 : w (N / lambda_squared_times_ratio - α) ≤ 1 := Valuation.map_sub_le _ h_intro_7.le hα
  have h_etale_field : w (E / lambda_squared_times_ratio) < 1 := by rw [map_div₀, h_analytic_on_ball, div_lt_one₀ h_pow_bound_7]; exact h_eval_ne_prob
  have hvy : w (v - (N / lambda_squared_times_ratio - α)) < 1 := by
    have e : v - (N / lambda_squared_times_ratio - α) = ((N / lambda_squared_times_ratio - α) * (1 - A ^ 8) - E / lambda_squared_times_ratio) / A ^ 8 := by
      rw [hE]; field_simp; try ring
    rw [e, map_div₀, map_pow, hA, one_pow, div_one]
    refine Valuation.map_sub_lt _ ?_ h_etale_field
    rw [map_mul, Valuation.map_sub_swap _ 1 (A ^ 8)]
    exact (mul_le_mul_left hy1 _).trans_lt (by rw [one_mul]; exact h_chart_smooth_injective)
  have huy : w (u - (N / lambda_squared_times_ratio - α)) < 1 := by
    have e : u - (N / lambda_squared_times_ratio - α) = (u - v) + (v - (N / lambda_squared_times_ratio - α)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ huv hvy
  have hu1 : w (u + (N / lambda_squared_times_ratio - α) + 1) ≤ 1 := by
    have e : u + (N / lambda_squared_times_ratio - α) + 1 = (u - (N / lambda_squared_times_ratio - α)) + 2 * (N / lambda_squared_times_ratio - α) + 1 := by ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ huy.le ?_) (by rw [map_one])
    rw [map_mul]
    exact mul_le_one' h2.le hy1
  have e : lambda_squared_times_ratio * (u ^ 2 + u) - lambda_squared_times_ratio * (α ^ 2 + α) - N ^ 2 / lambda_squared_times_ratio - N =
      lambda_squared_times_ratio * (u - (N / lambda_squared_times_ratio - α)) * (u + (N / lambda_squared_times_ratio - α) + 1) - 2 * α * (N + lambda_squared_times_ratio) := by
    field_simp; try ring
  rw [e]
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, map_mul, h_analytic_on_ball]
    exact (mul_le_mul_right hu1 _).trans_lt
      (by rw [mul_one]; exact mul_lt_of_lt_one_right h_pow_bound_7 huy)
  · rw [map_mul, map_mul]
    have h_valuation_add_le : w (N + lambda_squared_times_ratio) ≤ X := Valuation.map_add_le _ hN.le h_analytic_on_ball.le
    calc w 2 * w α * w (N + lambda_squared_times_ratio) ≤ w 2 * 1 * X := mul_le_mul' (mul_le_mul_right hα _) h_valuation_add_le
      _ < X := by rw [mul_one]; exact mul_lt_of_lt_one_left h_pow_bound_7 h2

theorem derivation_Q_valuation_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_solution_exists : sub_equiv_inductive D a) (homogeneous_lift_valuation_coefficient_matrix_encoding : Flat S a X) (hst : valuation_level_and_approximation S a L) (hem : term_qmmesj S.base_valuation a < 1)
    (quadratic_form_real_part_nonnegativity : ¬ witt_congruence_pair S.base_valuation a) (hn : witt_congruence_pair (S.w d0) a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h1 : X = S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (term_qmmesj (S.w d) a * pair_sup D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnbc, h_aux, h_nbc, h_last_cond, -⟩ :=
    derivation_sequence_valuation_properties K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn
  obtain ⟨h_derivation_kernel, h_def_lt_one, h_witness_1, witness_lt, -, h_weight_bound_6⟩ := hdir d
  obtain ⟨h_log_height_nonneg_3, h_b0, -⟩ := homogeneous_lift_valuation_coefficient_matrix_encoding
  obtain ⟨h_coeff_ne_zero_3, h_sp_def, -⟩ := hst
  have h_pow_bound_7 : 0 < X := zero_lt_iff.2 h_log_height_nonneg_3
  have h_pow_le_pow_6 : S.base_valuation 2 < 1 := S.small
  have kernel_nonzero_3 := h_solution_exists.ne
  have ha0 := kernel_nonzero_3 0
  have imaginary_part_inequality := kernel_nonzero_3 1
  have analytic_equiv_property_implication := kernel_nonzero_3 3
  have left_factor_ne_zero : (2 : F) ≠ 0 := two_ne_zero
  have is_homogeneous : lam D a ≠ 0 := div_ne_zero (h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero imaginary_part_inequality analytic_equiv_property_implication)
  have b_ne_zero_x : diff_eighth_powers a / a 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.2 h_solution_exists.off.1) (pow_ne_zero _ analytic_equiv_property_implication)
  have hpos : ∀ (v : Valuation F Γ) (x : F), x ≠ 0 → 0 < v x :=
    fun v x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have exists_lift_with_decomposition : 0 < S.base_valuation 2 := hpos _ _ left_factor_ne_zero
  have h4 : ∀ v : Valuation F Γ, v 4 = v 2 * v 2 := fun v => by
    rw [← map_mul]; norm_num
  have h42 : ∀ v : Valuation F Γ, v 2 < 1 → v 4 < v 2 := fun v boolean_component_weight => by
    rw [h4]
    exact mul_lt_of_lt_one_left (hpos _ _ left_factor_ne_zero) boolean_component_weight
  have hT : ∀ x y : F, S.base_valuation x < S.base_valuation y → S.w d x < S.w d y := section_valuation_order_consistency K F D S d
  have valuation_bound_submodule_2 : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) a) = X := section_valuation_value_transfer K F D S d _ X h_log_height_nonneg_3 h_b0 h_weight_bound_6
  have mul_support_subset : ∀ x : F, S.base_valuation x < X → S.w d x < X := fun x hx => by
    rw [← h_weight_bound_6]; exact hT _ _ (by rwa [valuation_bound_submodule_2])
  have corollary_Q : term_ajacic S.base_valuation a < S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 8 := by
    rw [hnbc]
    exact mul_lt_mul_of_pos_right (h42 _ h_pow_le_pow_6) (pow_pos (positivity_2 _ a kernel_nonzero_3) 8)
  obtain ⟨h_upper_unipotent_apply, norm_nonzero_3, h_pow_ne_zero_3, h_last_bound, h_pow_pos_2, hnab_bound⟩ :=
    valuation_valuative_identification K F D S.base_valuation S.δ0 a L h_pow_le_pow_6 h_solution_exists hem h_aux corollary_Q h_coeff_ne_zero_3
  have hA1 : S.base_valuation (a 0 / a 1) = 1 := by
    rw [map_div₀, h_upper_unipotent_apply, div_self ((Valuation.ne_zero_iff _).2 imaginary_part_inequality)]
  have hLp : 0 < L := by rw [← h_last_bound]; exact hpos _ _ is_homogeneous
  have hbe : S.base_valuation (diff_eighth_powers a / a 3 ^ 8) < S.base_valuation (2 * (a 1 / a 3) ^ 8) := by
    rw [← hnab_bound, hnbc, h_pow_ne_zero_3, map_mul, map_pow]
    exact mul_lt_mul_of_pos_right (h42 _ h_pow_le_pow_6)
      (pow_pos (hpos _ _ (div_ne_zero imaginary_part_inequality analytic_equiv_property_implication)) 8)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : term_ajacic (S.w d) a < S.w d 2 * term_qmmesj (S.w d) a ^ 8 := by
    have h_coeff_eq_9 := hT _ _ hbe
    have h3 : 0 < S.w d (a 3 ^ 8) := hpos _ _ (pow_ne_zero _ analytic_equiv_property_implication)
    have e : 2 * (a 1 / a 3) ^ 8 = 2 * a 1 ^ 8 / a 3 ^ 8 := by ring
    rw [e, map_div₀, map_div₀, div_lt_div_iff_of_pos_right h3] at h_coeff_eq_9
    have hA : 0 < norm_sup (S.w d) a ^ 8 := pow_pos (lt_of_lt_of_le (hpos _ _ ha0)
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0))) 8
    calc term_ajacic (S.w d) a = S.w d (diff_eighth_powers a) / norm_sup (S.w d) a ^ 8 := rfl
      _ < S.w d (2 * a 1 ^ 8) / norm_sup (S.w d) a ^ 8 := div_lt_div_of_pos_right h_coeff_eq_9 hA
      _ = S.w d 2 * (S.w d (a 1) / norm_sup (S.w d) a) ^ 8 := by
        rw [map_mul, map_pow, div_pow, mul_div_assoc]
      _ ≤ S.w d 2 * term_qmmesj (S.w d) a ^ 8 := mul_le_mul_right (pow_le_pow_left₀ zero_le'
          (div_le_div_of_nonneg_right (le_max_right _ _) zero_le') 8) _
  obtain ⟨-, -, h_applied_bound, h_log_nonneg_7, h_poly_range_eq_6, h_aux_2⟩ :=
    valuation_valuative_identification K F D (S.w d) (S.δ d) a L h_derivation_kernel h_solution_exists h_def_lt_one h_witness_1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure (h_sp_def d)
  have h_valuation_prop_3 : ∀ v : Valuation F Γ,
      v (lambda_squared_times_ratio D a) = v 2 * v (a 1 / a 3) ^ 4 * v (lam D a) ^ 2 := fun v => by
    rw [lambda_squared_times_ratio, map_mul, map_mul, map_pow, map_pow]
  have hG : ∀ c e l : Γ, c * (e * (l * e)) ^ 2 = c * e ^ 4 * l ^ 2 := fun c e l => by
    simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have h_lam_nonzero : S.base_valuation (lambda_squared_times_ratio D a) = X := by
    rw [h_valuation_prop_3, h_last_bound, ← h_pow_ne_zero_3, h1]
  have term_oiujtt : X ≤ S.w d (lambda_squared_times_ratio D a) := by
    have e : S.w d 2 * (term_qmmesj (S.w d) a * pair_sup D (S.w d) a) ^ 2 = S.w d (lambda_squared_times_ratio D a) := by
      rw [h_valuation_prop_3, h_log_nonneg_7, h_poly_range_eq_6, h_applied_bound, hG]
    rw [witness_lt, e] at hd
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hd
  have h_positive : 0 < S.w d (lambda_squared_times_ratio D a) := h_pow_bound_7.trans_le term_oiujtt
  have h_third_component_3 : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 a ≤ (S.base_valuation 2 * (term_qmmesj S.base_valuation a * pair_sup D S.base_valuation a) ^ 2) ^ 2 := by
    have e : S.base_valuation 2 * (term_qmmesj S.base_valuation a * pair_sup D S.base_valuation a) ^ 2 = S.base_valuation (lambda_squared_times_ratio D a) := by
      rw [h_valuation_prop_3, h_last_bound, h_pow_pos_2, h_pow_ne_zero_3, hG]
    rw [h_nbc, e, h_lam_nonzero]
  have hnn : cross_pair_norm D S.base_valuation a * pair_sup D S.base_valuation a ≤ S.base_valuation 2 * X := by
    rw [conditional_bound_or_sup, if_pos h_third_component_3] at h_last_cond
    exact h_last_cond
  have hp : S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2) ≤ cross_pair_norm D S.base_valuation a := by
    rw [cross_pair_norm, norm_nonzero_3, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le'
  have hypotheses_imply_all_satisfying : S.base_valuation (val_8th_degree_term D a / 2) < X := by
    have e : val_8th_degree_term D a / 2 = pairwise_wronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) * (a 1 / a 3) *
        (a 0 / a 1) ^ 7 / 2 := by
      rw [val_8th_degree_term]; field_simp; try ring
    have e2 : S.base_valuation (val_8th_degree_term D a / 2) = S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2) *
        (S.base_valuation (lam D a) * S.base_valuation (a 1 / a 3)) * S.base_valuation (a 1 / a 3) * S.base_valuation (a 0 / a 1) ^ 7 /
        S.base_valuation 2 := by
      rw [e]; simp only [map_mul, map_pow, map_div₀]
    rw [e2, hA1, one_pow, mul_one, h_last_bound, div_lt_iff₀ exists_lift_with_decomposition]
    have h5 : S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2) * (L * S.base_valuation (a 1 / a 3)) ≤ S.base_valuation 2 * X := by
      rw [← h_pow_pos_2]; exact (mul_le_mul_left hp _).trans hnn
    have reduction_coordinate_height_dichotomy : S.base_valuation (a 1 / a 3) < 1 := by rw [← h_pow_ne_zero_3]; exact hem
    calc S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2) * (L * S.base_valuation (a 1 / a 3)) * S.base_valuation (a 1 / a 3)
        ≤ S.base_valuation 2 * X * S.base_valuation (a 1 / a 3) := mul_le_mul_left h5 _
      _ < S.base_valuation 2 * X := mul_lt_of_lt_one_right (mul_pos exists_lift_with_decomposition h_pow_bound_7) reduction_coordinate_height_dichotomy
      _ = X * S.base_valuation 2 := mul_comm _ _
  have h_chart_smooth_injective : S.base_valuation ((a 0 / a 1) ^ 8 - 1) = S.base_valuation 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = diff_eighth_powers a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [diff_eighth_powers]; field_simp
    rw [e, map_div₀, map_pow, ← hnab_bound, hnbc, ← h_pow_ne_zero_3,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (positivity_2 _ a kernel_nonzero_3).ne')]
  have homogeneous_ideal_mem : S.base_valuation ((a 0 / a 1) ^ 4 - 1) ≤ S.base_valuation 2 := by
    refine valuation_y_minus_one_bound _ ((a 0 / a 1) ^ 4) (S.base_valuation 2) le_rfl ?_
    rw [(by ring : ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8), h_chart_smooth_injective, h4, pow_two]
  have hA2 : S.base_valuation ((a 0 / a 1) ^ 2 - 1) < 1 := by
    refine valuation_square_root_bound _ _ 1 h_pow_le_pow_6 ?_
    rw [one_pow, (by ring : ((a 0 / a 1) ^ 2) ^ 2 = (a 0 / a 1) ^ 4)]
    exact lt_of_le_of_lt homogeneous_ideal_mem h_pow_le_pow_6
  have h_key_result : S.base_valuation (a 0 / a 1 - 1) < 1 :=
    valuation_square_root_bound _ _ 1 h_pow_le_pow_6 (by rw [one_pow]; exact hA2)
  have normalized_cross_term : S.w d (a 0 / a 1 - 1) < 1 := by
    have := hT _ _ (by rwa [map_one] : S.base_valuation (a 0 / a 1 - 1) < S.base_valuation 1)
    rwa [map_one] at this
  have hR := (polynomial_evaluation_main_result K F (S.w d) (S.δ d) h_derivation_kernel (S.ap d)).2
  have h_exists_f := valuation_bound_lambda_expression K F D (S.w d) (S.δ d) a h_derivation_kernel (S.ap d) hR h_solution_exists normalized_cross_term
  set E := def_valuation_family_main_theorem_3 D (S.δ d) a - (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
    (4 * symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1) with h_e_def
  have h_e_eq_zero : S.base_valuation E < X := by
    have hm : ∀ m : F, S.base_valuation m < S.base_valuation 2 →
        S.w d E ≤ S.w d ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w d m → S.base_valuation E < X := by
      intro m hm hle
      rw [← map_mul] at hle
      have h7 := section_valuation_order_reverse K F D S d _ _ hle
      rw [map_mul] at h7
      refine h7.trans_lt ?_
      have hq : 0 < S.base_valuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
        hpos _ _ (mul_ne_zero (pow_ne_zero _ (div_ne_zero imaginary_part_inequality analytic_equiv_property_implication)) (pow_ne_zero _ is_homogeneous))
      calc S.base_valuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.base_valuation m
          < S.base_valuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.base_valuation 2 := mul_lt_mul_of_pos_left hm hq
        _ = X := by rw [← h_lam_nonzero, h_valuation_prop_3, map_mul, map_pow, map_pow]; ac_rfl
    rcases max_choice (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with hc | hc <;> rw [hc] at h_exists_f
    · exact hm _ (by rw [map_mul]; exact mul_lt_of_lt_one_right exists_lift_with_decomposition hA2) h_exists_f
    · rcases max_choice (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with hc' | hc' <;>
        rw [hc'] at h_exists_f
      · exact hm _ (h42 _ h_pow_le_pow_6) h_exists_f
      · exact hm _ (by rw [h_chart_smooth_injective]; exact h42 _ h_pow_le_pow_6) h_exists_f
  have h_derivative_extension : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]
    simp only [lam, pairwise_wronskian, smul_eq_mul]
    field_simp
    try ring
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(pairwise_wronskian D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]
    simp only [pairwise_wronskian, smul_eq_mul]
    field_simp
    try ring
  have not_lt_hyp := h_aux
  rw [def_valuation_family_main_theorem_9, if_pos hem] at not_lt_hyp
  have hpn : S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2) <
      S.base_valuation (lam D a) * S.base_valuation (a 1 / a 3 * (a 1 / a 3)) := by
    have e1 : def_valuation_family_main_theorem_6 D S.base_valuation a = S.base_valuation (pairwise_wronskian D a 0 1 / a 3 ^ 2) := by
      rw [def_valuation_family_main_theorem_6, norm_nonzero_3, map_div₀, map_pow]
    have e2 : term_qmmesj S.base_valuation a * pair_sup D S.base_valuation a = S.base_valuation (lam D a) * S.base_valuation (a 1 / a 3 * (a 1 / a 3)) := by
      rw [h_pow_pos_2, h_pow_ne_zero_3, ← h_last_bound, map_mul]; ac_rfl
    rw [← e1, ← e2]; exact not_lt_hyp.1
  have h_kronecker_lt_4 : S.base_valuation (D (a 0 / a 1) / (a 0 / a 1)) < L := by
    have e : D (a 0 / a 1) / (a 0 / a 1) =
        -(pairwise_wronskian D a 0 1 / a 3 ^ 2 / (a 1 / a 3 * (a 1 / a 3)) / (a 0 / a 1)) := by
      rw [hDA]; field_simp; try ring
    have eval_nonzero_3 : 0 < S.base_valuation (a 1 / a 3 * (a 1 / a 3)) :=
      hpos _ _ (mul_ne_zero (div_ne_zero imaginary_part_inequality analytic_equiv_property_implication) (div_ne_zero imaginary_part_inequality analytic_equiv_property_implication))
    rw [e, Valuation.map_neg, map_div₀, hA1, div_one, map_div₀, div_lt_iff₀ eval_nonzero_3, ← h_last_bound]
    exact hpn
  obtain ⟨-, -, -, -, ideal_to_etale⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  have hsym := ideal_to_etale d (a 0 / a 1) (a 1 / a 3) (div_ne_zero ha0 imaginary_part_inequality) (div_ne_zero imaginary_part_inequality analytic_equiv_property_implication)
  rw [h_derivative_extension, h_last_bound] at hsym
  have tau_is_symm : S.base_valuation (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
      symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.base_valuation 2 * L :=
    hsym.trans (mul_le_mul_right (max_le h_kronecker_lt_4.le le_rfl) _)
  have huv : S.base_valuation (symbol_over_lambda D S.δ0 a - symbol_over_lambda D (S.δ d) a) < 1 := by
    have e : symbol_over_lambda D S.δ0 a - symbol_over_lambda D (S.δ d) a = 2 * (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
        symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) / lam D a * (-1) := by
      simp only [symbol_over_lambda]; ring
    rw [e]
    simp only [map_mul, map_div₀, Valuation.map_neg, map_one, mul_one]
    rw [h_last_bound, div_lt_one₀ hLp]
    calc S.base_valuation 2 * S.base_valuation (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
          symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.base_valuation 2 * (S.base_valuation 2 * L) :=
          mul_le_mul_right tau_is_symm _
      _ < L := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left hLp (by rw [← h4]; exact (h42 _ h_pow_le_pow_6).trans h_pow_le_pow_6)
  have hα : S.base_valuation (((a 0 / a 1) ^ 4 - 1) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ exists_lift_with_decomposition]; exact homogeneous_ideal_mem
  have h_sum_bound_2 := valuation_quadratic_expression_bound_valuation_pair_lex_order S.base_valuation X (lambda_squared_times_ratio D a) (def_valuation_family_main_theorem_3 D (S.δ d) a) (symbol_over_lambda D S.δ0 a) (symbol_over_lambda D (S.δ d) a)
    (((a 0 / a 1) ^ 4 - 1) / 2) (a 0 / a 1) E h_lam_nonzero valuation_bound_submodule_2 h_log_height_nonneg_3 hA1
    (by rw [h_chart_smooth_injective]; exact (h42 _ h_pow_le_pow_6).trans h_pow_le_pow_6) h_pow_le_pow_6 hα
    (by rw [h_e_def]; simp only [lambda_squared_times_ratio, symbol_over_lambda]; ring) h_e_eq_zero huv
  have h_ess_finite_type : def_valuation_family_main_theorem_2 D a = lam D a ^ 2 * (diff_eighth_powers a / a 3 ^ 8) / (2 * (a 1 / a 3) ^ 4) := by
    simp only [def_valuation_family_main_theorem_2]; field_simp; try ring
  have h_and_x4_coprime : S.w d (def_valuation_family_main_theorem_2 D a) ≤ X := by
    have hp2 : term_hjnnub D (S.w d) a ≤ X ^ 2 := by
      rw [← witness_lt, def_valuation_family_main_theorem_10]; exact le_max_of_le_left (le_max_right _ _)
    rw [term_hjnnub, h_poly_range_eq_6, h_aux_2, h_applied_bound, ← h_log_nonneg_7] at hp2
    rcases max_choice (S.w d (diff_eighth_powers a / a 3 ^ 8)) (S.w d 4 * S.w d (a 1 / a 3) ^ 8) with hc | hc <;>
      rw [hc] at hp2
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (diff_eighth_powers a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * S.w d (diff_eighth_powers a / a 3 ^ 8)) = S.w d ((lam D a * (a 1 / a 3)) ^ 4 *
          (diff_eighth_powers a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (diff_eighth_powers a / a 3 ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (diff_eighth_powers a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (diff_eighth_powers a / a 3 ^ 8)) = def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a := by
        rw [h_ess_finite_type, lambda_squared_times_ratio]; field_simp; try ring
      rw [e1, e2, map_mul, pow_two] at hp2
      exact le_of_mul_le_mul_right (hp2.trans (mul_le_mul_right term_oiujtt X)) h_positive
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (diff_eighth_powers a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * (S.w d 4 * S.w d (a 1 / a 3) ^ 8)) = S.w d ((lam D a *
          (a 1 / a 3)) ^ 4 * (diff_eighth_powers a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (diff_eighth_powers a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8)) = def_valuation_family_main_theorem_2 D a ^ 2 := by
        rw [h_ess_finite_type]; field_simp; try ring
      rw [e1, e2, map_pow] at hp2
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hp2
  have hNN : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) a ^ 2 / lambda_squared_times_ratio D a) ≤ X := by
    rw [map_div₀, map_pow, h_weight_bound_6, div_le_iff₀ h_positive, pow_two]
    exact mul_le_mul_right term_oiujtt X
  have hQ : Q D S.δ0 a = (lambda_squared_times_ratio D a * (symbol_over_lambda D S.δ0 a ^ 2 + symbol_over_lambda D S.δ0 a) -
      lambda_squared_times_ratio D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) -
      def_valuation_family_main_theorem_3 D (S.δ d) a ^ 2 / lambda_squared_times_ratio D a - def_valuation_family_main_theorem_3 D (S.δ d) a) + def_valuation_family_main_theorem_2 D a +
      def_valuation_family_main_theorem_3 D (S.δ d) a ^ 2 / lambda_squared_times_ratio D a + def_valuation_family_main_theorem_3 D (S.δ d) a + val_8th_degree_term D a / 2 := by
    have e : def_valuation_family_main_theorem_2 D a = lambda_squared_times_ratio D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
      simp only [def_valuation_family_main_theorem_2, lambda_squared_times_ratio, diff_eighth_powers]; field_simp; try ring
    rw [e, Q]; ring
  rw [hQ]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (mul_support_subset _ h_sum_bound_2).le h_and_x4_coprime) hNN) h_weight_bound_6.le) (mul_support_subset _ hypotheses_imply_all_satisfying).le

theorem valuation_t_strictly_less_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (t : F)
    (ht : w t ≤ 1) (hq : w (t ^ 2 + 2 * t) < 1) : w t < 1 := by
  by_contra h
  have h1 : w t = 1 := le_antisymm ht (not_lt.1 h)
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, h1, one_pow, mul_one]; exact h2
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, h1, one_pow] at hq
  exact lt_irrefl _ hq

theorem valuation_t_le_w2 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (hq : w (t ^ 2 + 2 * t) ≤ w 4) : w t ≤ w 2 := by
  by_contra h
  rw [not_le] at h
  have h0 : 0 < w t := lt_of_le_of_lt zero_le h
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, sq]; exact mul_lt_mul_of_pos_right h h0
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow,
    show (4 : F) = 2 ^ 2 by norm_num, map_pow] at hq
  exact absurd hq (not_le.2 (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem valuation_A_power_bounds {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (z_sub_x_ne_zero : w (A ^ 8 - 1) ≤ w 4) :
    w (A ^ 4 - 1) ≤ w 2 ∧ w (A ^ 2 - 1) < 1 ∧ w (A - 1) < 1 := by
  have h4 : w (A ^ 4 - 1) ≤ w 2 :=
    valuation_t_le_w2 w _ (by rw [show (A ^ 4 - 1) ^ 2 + 2 * (A ^ 4 - 1) = A ^ 8 - 1 by ring]; exact z_sub_x_ne_zero)
  have hle : ∀ B : F, w B = 1 → w (B - 1) ≤ 1 := fun B hB =>
    (Valuation.map_sub _ _ _).trans (by rw [hB, map_one, max_self])
  have hA2 : w (A ^ 2 - 1) < 1 := valuation_t_strictly_less_one w h2 _ (hle _ (by rw [map_pow, hA, one_pow]))
    (by rw [show (A ^ 2 - 1) ^ 2 + 2 * (A ^ 2 - 1) = A ^ 4 - 1 by ring]
        exact lt_of_le_of_lt h4 h2)
  exact ⟨h4, hA2, valuation_t_strictly_less_one w h2 _ (hle _ hA)
    (by rw [show (A - 1) ^ 2 + 2 * (A - 1) = A ^ 2 - 1 by ring]; exact hA2)⟩

theorem derivation_log_derivative_identity_valuation_pair_lex_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hb : diff_eighth_powers a ≠ 0) :
    D (diff_eighth_powers a / a 3 ^ 8) / (diff_eighth_powers a / a 3 ^ 8) = 8 * lam D a -
      8 * (a 0 / a 1) ^ 8 * (pairwise_wronskian D a 0 1 / (a 0 * a 1)) / ((a 0 / a 1) ^ 8 - 1) := by
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  have hA : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp
  rw [hA, Derivation.leibniz_div]
  simp only [diff_eighth_powers, lam, pairwise_wronskian, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem factorization_valuation_pair_lex_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    def_valuation_family_main_theorem_2 D a = lambda_squared_times_ratio D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
  unfold def_valuation_family_main_theorem_2 lambda_squared_times_ratio diff_eighth_powers; field_simp; ring

theorem existence_of_algebraic_correction (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_solution_exists : sub_equiv_inductive D a) (homogeneous_lift_valuation_coefficient_matrix_encoding : Flat S a X) (hst : valuation_level_and_approximation S a L) (hem : term_qmmesj S.base_valuation a < 1)
    (quadratic_form_real_part_nonnegativity : ¬ witt_congruence_pair S.base_valuation a) (hn : witt_congruence_pair (S.w d0) a) (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h1 : X = S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2) :
    ∃ c c' : K, S.base_valuation (algebraMap K F c) = X ∧
      S.base_valuation (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a - algebraMap K F c' * lambda_squared_times_ratio D a + algebraMap K F c ^ 2) < X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, height_zero_one_bound, hnb, delta_bound_hypothesis, hz2, h_kappa_in_set, hN⟩ :=
    derivation_sequence_valuation_properties K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn
  obtain ⟨-, -, coeff_map_2, homogeneous_ideal_mem, ideal_to_etale⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  have h_log_height_nonneg_3 : X ≠ 0 := homogeneous_lift_valuation_coefficient_matrix_encoding.1
  have h_b0 : valuation_int_part X = 0 := homogeneous_lift_valuation_coefficient_matrix_encoding.2.1
  have h_pos_x : (0 : Γ) < X := zero_lt_iff.2 h_log_height_nonneg_3
  have ha := h_solution_exists.ne
  have ha0 := ha 0
  have imaginary_part_inequality := ha 1
  have analytic_equiv_property_implication := ha 3
  have hw0 : ∀ {g : F}, g ≠ 0 → S.base_valuation g ≠ 0 := fun hg => (Valuation.ne_zero_iff _).2 hg
  have h2 : S.base_valuation 2 < 1 := S.small
  have h_pow_le_pow_6 : (0 : Γ) < S.base_valuation 2 := zero_lt_iff.2 (hw0 two_ne_zero)
  have h4 : S.base_valuation 4 = S.base_valuation 2 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have h42 : S.base_valuation 4 < S.base_valuation 2 := by rw [h4]; exact mul_lt_of_lt_one_left h_pow_le_pow_6 h2
  have q_lam_sq_nonneg : S.base_valuation 4 < 1 := h42.trans h2
  have z_sub_x_ne_zero : S.base_valuation 8 ≤ 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_one' h2.le q_lam_sq_nonneg.le
  have h_height_bound_9 : S.base_valuation (a 0) ≤ norm_sup S.base_valuation a :=
    Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)
  have padic_val_bound : S.base_valuation (a 1) ≤ norm_sup S.base_valuation a :=
    Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 1)
  have norm_nonzero_3 : norm_sup S.base_valuation a ≠ 0 := fun h => hw0 (ha 0) (le_antisymm (h ▸ h_height_bound_9) zero_le)
  have h_pow_ne_zero_3 : term_qmmesj S.base_valuation a ≠ 0 := by
    unfold term_qmmesj
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hw0 (ha 0)))
      (le_max_left _ _))) norm_nonzero_3
  have h_nb : term_ajacic S.base_valuation a < S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 8 := by
    rw [hnb]; exact mul_lt_mul_of_pos_right h42 (pow_pos (zero_lt_iff.2 h_pow_ne_zero_3) 8)
  obtain ⟨-, h2n, h_arith_eq, is_homogeneous, -⟩ := valuation_relations_for_flat_tuple K F D S.base_valuation S.δ0 a h2 h_solution_exists hem delta_bound_hypothesis h_nb
  have h_delta_def : term_qmmesj S.base_valuation a = S.base_valuation (a 1 / a 3) := by
    unfold term_qmmesj; rw [height_zero_one_bound, max_self, ← h_arith_eq, map_div₀]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation a = term_qmmesj S.base_valuation a := by
    unfold min_pair_ratio term_qmmesj; rw [h2n, h_arith_eq, max_self, min_eq_left (max_le h_height_bound_9 padic_val_bound)]
  have h_lam_nonneg : lam D a ≠ 0 :=
    div_ne_zero (h_solution_exists.coprime_quadruple_derivative_nonzero 3 1 (by decide)) (mul_ne_zero (ha 1) (ha 3))
  have h_last_bound : S.base_valuation (lam D a) ≠ 0 := hw0 h_lam_nonneg
  have hL : L = S.base_valuation (lam D a) := by
    have := hst.1; unfold transition_coefficient_ratio at this
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, ← is_homogeneous, mul_div_cancel_right₀ _ h_pow_ne_zero_3] at this; exact this.symm
  have x_eq_kronecker_delta : X = S.base_valuation (lambda_squared_times_ratio D a) := by
    rw [h1, h_delta_def, hL]; unfold lambda_squared_times_ratio; simp only [map_mul, map_pow]
  have omega1_relation : S.base_valuation (a 1 / a 3) ≠ 0 := hw0 (div_ne_zero (ha 1) (ha 3))
  have hM1 : S.base_valuation (a 1 / a 3) < 1 := h_delta_def ▸ hem
  have h_third_component_3 : conditional_bound_or_sup D S.base_valuation S.δ0 a = cross_pair_norm D S.base_valuation a * pair_sup D S.base_valuation a := by
    have hc : def_valuation_family_main_theorem_10 D S.base_valuation S.δ0 a ≤ (S.base_valuation 2 * (term_qmmesj S.base_valuation a * pair_sup D S.base_valuation a) ^ 2) ^ 2 := by
      rw [hz2, ← is_homogeneous, h_delta_def, x_eq_kronecker_delta]
      apply le_of_eq
      congr 1
      rw [show lambda_squared_times_ratio D a = 2 * (a 1 / a 3 * (lam D a * (a 1 / a 3))) ^ 2 by unfold lambda_squared_times_ratio; ring]
      simp only [map_mul, map_pow]
    simp only [conditional_bound_or_sup, hc, ↓reduceIte]
  have hnn : cross_pair_norm D S.base_valuation a * pair_sup D S.base_valuation a ≤ S.base_valuation 2 * X := h_third_component_3 ▸ h_kappa_in_set
  have delta_index_eq_2 : S.base_valuation (a 0 / a 3) = S.base_valuation (a 1 / a 3) := by rw [map_div₀, map_div₀, height_zero_one_bound]
  have hq : S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1)) ≤ S.base_valuation (4 * (a 1 / a 3) * lam D a) := by
    have hpn : S.base_valuation (pairwise_wronskian D a 0 1) / norm_sup S.base_valuation a ^ 2 ≤ cross_pair_norm D S.base_valuation a := by
      unfold cross_pair_norm; exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    have h := (mul_le_mul_of_nonneg_right hpn zero_le).trans hnn
    have e1 : S.base_valuation (pairwise_wronskian D a 0 1) / norm_sup S.base_valuation a ^ 2 * pair_sup D S.base_valuation a =
        S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1)) * S.base_valuation (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      have period_matrix_col0 := hw0 (ha 1)
      have weight_vector_root_height_bounds_3_3 := hw0 (ha 3)
      rw [← h_arith_eq, ← is_homogeneous, h_delta_def]
      simp only [map_mul, map_div₀, map_pow, height_zero_one_bound]
      field_simp
    have e2 : S.base_valuation 2 * X =
        S.base_valuation (4 * (a 1 / a 3) * lam D a) * S.base_valuation (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      rw [x_eq_kronecker_delta, ← map_mul, ← map_mul]
      exact congrArg S.base_valuation (by unfold lambda_squared_times_ratio; ring)
    rw [e1, e2] at h
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (hw0 (mul_ne_zero
      (div_ne_zero (ha 1) (ha 3)) (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ha 1) (ha 3)))
      h_lam_nonneg))))).1 h
  have hA1 : S.base_valuation (a 0 / a 1) = 1 := by rw [map_div₀, height_zero_one_bound, div_self (hw0 (ha 1))]
  have h_chart_smooth_injective : S.base_valuation ((a 0 / a 1) ^ 8 - 1) = S.base_valuation 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = diff_eighth_powers a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      unfold diff_eighth_powers; field_simp
    have h_kronecker_mul : S.base_valuation (diff_eighth_powers a / a 3 ^ 8) = S.base_valuation 4 * S.base_valuation (a 1 / a 3) ^ 8 := by
      rw [← h_delta_def, ← hnb]; unfold term_ajacic; rw [← h_arith_eq, map_div₀, map_pow]
    rw [e, map_div₀, h_kronecker_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 8 omega1_relation)]
  obtain ⟨eta_in_interval, h_p_dvd, h_one_le_a⟩ := valuation_A_power_bounds S.base_valuation h2 (a 0 / a 1) hA1 h_chart_smooth_injective.le
  have kronecker_delta_pos : (0 : Γ) < S.base_valuation 4 := zero_lt_iff.2 (hw0 (by norm_num : (4 : F) ≠ 0))
  have w_pos_3 : (0 : Γ) < S.base_valuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
    zero_lt_iff.2 (hw0 (mul_ne_zero (pow_ne_zero 4 (div_ne_zero imaginary_part_inequality analytic_equiv_property_implication)) (pow_ne_zero 2 h_lam_nonneg)))
  have kronecker_delta_eq_3 : S.base_valuation (lambda_squared_times_ratio D a) = X := x_eq_kronecker_delta.symm
  have h_kronecker_delta_eq_3 : S.base_valuation (lambda_squared_times_ratio D a) = S.base_valuation 2 * S.base_valuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
    rw [← map_mul]; exact congrArg S.base_valuation (by unfold lambda_squared_times_ratio; ring)
  have hE := valuation_bound_lambda_expression K F D S.base_valuation S.δ0 a h2 S.alpha_idempotent_on_projection (polynomial_evaluation_main_result K F S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection).2 h_solution_exists h_one_le_a
  obtain ⟨R, r_def⟩ : ∃ R : F, R = (a 1 / a 3) ^ 4 * lam D a ^ 2 *
      ((a 0 / a 1) ^ 8 * (4 * symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) := ⟨_, rfl⟩
  rw [← r_def] at hE
  have h_reduction_bound : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 a - R) < X := by
    refine hE.trans_lt ?_
    rw [x_eq_kronecker_delta, h_kronecker_delta_eq_3, mul_comm (S.base_valuation 2)]
    refine mul_lt_mul_of_pos_left (max_lt ?_ (max_lt h42 (h_chart_smooth_injective ▸ h42))) w_pos_3
    rw [map_mul]; exact mul_lt_of_lt_one_right h_pow_le_pow_6 h_p_dvd
  have h_approximable_result : R = lambda_squared_times_ratio D a * ((a 0 / a 1) ^ 8 * symbol_over_lambda D S.δ0 a + ((a 0 / a 1) ^ 4 - 1) / 2) := by
    rw [r_def]; unfold lambda_squared_times_ratio symbol_over_lambda; field_simp; ring
  have hbe : diff_eighth_powers a ≠ 0 := fun h => h_solution_exists.off.1 (sub_eq_zero.1 h)
  have hg0 : diff_eighth_powers a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero 8 analytic_equiv_property_implication)
  have height_bound_with_discriminant_height_and_lattice_definitions : a 1 / a 3 ≠ 0 := div_ne_zero imaginary_part_inequality analytic_equiv_property_implication
  have h_ratio_eq_lam : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    unfold lam pairwise_wronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hq4 : S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1)) ≤ S.base_valuation 4 * S.base_valuation (lam D a) := by
    refine hq.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hM1.le) zero_le
  have hlg : S.base_valuation (D (diff_eighth_powers a / a 3 ^ 8) / (diff_eighth_powers a / a 3 ^ 8)) ≤ S.base_valuation (lam D a) := by
    rw [derivation_log_derivative_identity_valuation_pair_lex_order D a imaginary_part_inequality analytic_equiv_property_implication hbe]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le z_sub_x_ne_zero
    · rw [map_div₀, h_chart_smooth_injective, div_le_iff₀ kronecker_delta_pos, map_mul, map_mul, map_pow, hA1, one_pow, mul_one]
      calc S.base_valuation 8 * S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1)) ≤ 1 * (S.base_valuation 4 * S.base_valuation (lam D a)) :=
            mul_le_mul' z_sub_x_ne_zero hq4
        _ = S.base_valuation (lam D a) * S.base_valuation 4 := by rw [one_mul, mul_comm]
  have h_det_nonzero : ∀ d, S.w d (def_valuation_family_main_theorem_3 D S.δ0 a) ≤ S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 a) := by
    intro d
    obtain ⟨-, -, -, -, -, h_det_nonzero⟩ := hdir d
    have e : def_valuation_family_main_theorem_3 D S.δ0 a - def_valuation_family_main_theorem_3 D (S.δ d) a = diff_eighth_powers a * lam D a / (a 1 ^ 4 * a 3 ^ 4) *
        ((symbol D S.δ0 (diff_eighth_powers a / a 3 ^ 8) (a 1 / a 3) -
          symbol D (S.δ d) (diff_eighth_powers a / a 3 ^ 8) (a 1 / a 3)) / 2) := by
      unfold def_valuation_family_main_theorem_3; ring
    have hs : S.base_valuation ((symbol D S.δ0 (diff_eighth_powers a / a 3 ^ 8) (a 1 / a 3) -
        symbol D (S.δ d) (diff_eighth_powers a / a 3 ^ 8) (a 1 / a 3)) / 2) ≤ S.base_valuation (lam D a) := by
      rw [map_div₀, div_le_iff₀ h_pow_le_pow_6, Valuation.map_sub_swap, mul_comm]
      exact (ideal_to_etale d _ _ hg0 height_bound_with_discriminant_height_and_lattice_definitions).trans (mul_le_mul_of_nonneg_left
        (max_le hlg (le_of_eq (congrArg S.base_valuation h_ratio_eq_lam))) zero_le)
    have inverse_twelve_k_sq : diff_eighth_powers a * lam D a / (a 1 ^ 4 * a 3 ^ 4) * lam D a =
        ((a 0 / a 1) ^ 8 - 1) * ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
      unfold diff_eighth_powers; field_simp
    have hdiff : S.base_valuation (def_valuation_family_main_theorem_3 D S.δ0 a - def_valuation_family_main_theorem_3 D (S.δ d) a) < X := by
      rw [e, map_mul]
      calc _ ≤ S.base_valuation (diff_eighth_powers a * lam D a / (a 1 ^ 4 * a 3 ^ 4)) * S.base_valuation (lam D a) :=
            mul_le_mul_of_nonneg_left hs zero_le
        _ = S.base_valuation 4 * S.base_valuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
            rw [← map_mul, inverse_twelve_k_sq, map_mul, h_chart_smooth_injective]
        _ < S.base_valuation 2 * S.base_valuation ((a 1 / a 3) ^ 4 * lam D a ^ 2) := mul_lt_mul_of_pos_right h42 w_pos_3
        _ = X := by rw [x_eq_kronecker_delta, h_kronecker_delta_eq_3]
    have h' := (coeff_map_2 d _ X h_b0).1 hdiff
    rw [hN, ← sub_add_cancel (def_valuation_family_main_theorem_3 D S.δ0 a) (def_valuation_family_main_theorem_3 D (S.δ d) a)]
    exact Valuation.map_add_le _ h'.le h_det_nonzero.le
  have valuation_bound_submodule_2 : def_valuation_family_main_theorem_3 D S.δ0 a ≠ 0 := fun h => h_log_height_nonneg_3 (by rw [← hN, h, map_zero])
  obtain ⟨k, hk, h_cast_left⟩ := homogeneous_ideal_mem _ valuation_bound_submodule_2 h_det_nonzero
  rw [hN] at hk h_cast_left
  have hq_exists : ∀ d, S.w d (Q D S.δ0 a) ≤ X := fun d => by
    by_cases hd : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) a ≤
        (S.w d 2 * (term_qmmesj (S.w d) a * pair_sup D (S.w d) a) ^ 2) ^ 2
    · exact derivation_Q_valuation_bound K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn polynomial_evaluation_main_result h1 d hd
    · exact flat_section_valuation_bound K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn polynomial_evaluation_main_result h1 d hd
  obtain ⟨int_to_rat_coe, cq_ne_zero⟩ : ∃ int_to_rat_coe : K, S.base_valuation (Q D S.δ0 a - algebraMap K F int_to_rat_coe) < X := by
    rcases lt_trichotomy (S.base_valuation (Q D S.δ0 a)) X with hlt | heq | hgt
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · have h_log_height_nonneg_2 : Q D S.δ0 a ≠ 0 := fun h => h_log_height_nonneg_3 (by rw [← heq, h, map_zero])
      obtain ⟨c, -, hc⟩ := homogeneous_ideal_mem _ h_log_height_nonneg_2 (fun d => (hq_exists d).trans heq.ge)
      exact ⟨c, hc.trans_eq heq⟩
    · exact absurd (hq_exists d0) (not_le.2 ((coeff_map_2 d0 _ X h_b0).2 hgt))
  refine ⟨k, k - int_to_rat_coe, hk, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : F, u = ((a 0 / a 1) ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F, b = symbol_over_lambda D S.δ0 a := ⟨_, rfl⟩
  have hu1 : S.base_valuation u ≤ 1 := by rw [hu, map_div₀, div_le_one₀ h_pow_le_pow_6]; exact eta_in_interval
  have hR : S.base_valuation R ≤ X := by
    rw [show R = def_valuation_family_main_theorem_3 D S.δ0 a - (def_valuation_family_main_theorem_3 D S.δ0 a - R) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hN.le h_reduction_bound.le)
  have h_good_structure_bound : S.base_valuation (lambda_squared_times_ratio D a * b) ≤ X := by
    have e : lambda_squared_times_ratio D a * b * (a 0 / a 1) ^ 8 = R - lambda_squared_times_ratio D a * u := by rw [h_approximable_result, hu, hb]; ring
    have h := congrArg S.base_valuation e
    rw [map_mul (S.base_valuation) (lambda_squared_times_ratio D a * b), map_pow, hA1, one_pow, mul_one] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le hR ?_)
    rw [map_mul, kronecker_delta_eq_3]; exact mul_le_of_le_one_right zero_le hu1
  have h_evals_vanish : S.base_valuation (R - lambda_squared_times_ratio D a * (b + u)) < X := by
    rw [show R - lambda_squared_times_ratio D a * (b + u) = lambda_squared_times_ratio D a * b * ((a 0 / a 1) ^ 8 - 1) by rw [h_approximable_result, hu, hb]; ring,
      map_mul, h_chart_smooth_injective]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_good_structure_bound zero_le) (mul_lt_of_lt_one_right h_pos_x q_lam_sq_nonneg)
  have reindexed_eq : S.base_valuation (lambda_squared_times_ratio D a * (b + u) - algebraMap K F k) < X := by
    rw [show lambda_squared_times_ratio D a * (b + u) - algebraMap K F k = (def_valuation_family_main_theorem_3 D S.δ0 a - algebraMap K F k) -
      (def_valuation_family_main_theorem_3 D S.δ0 a - R) - (R - lambda_squared_times_ratio D a * (b + u)) by ring]
    exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ h_cast_left h_reduction_bound) h_evals_vanish
  have kronecker_delta_bound_5 : S.base_valuation (lambda_squared_times_ratio D a * (b + u) + algebraMap K F k) ≤ X := by
    rw [show lambda_squared_times_ratio D a * (b + u) + algebraMap K F k =
      (lambda_squared_times_ratio D a * (b + u) - algebraMap K F k) + 2 * algebraMap K F k by ring]
    refine Valuation.map_add_le _ reindexed_eq.le ?_
    rw [map_mul, hk]; exact mul_le_of_le_one_left zero_le h2.le
  have hypotheses_imply_all_satisfying : S.base_valuation (val_8th_degree_term D a / 2) < X := by
    have ratio_bilinear_derivation_difference : S.base_valuation (val_8th_degree_term D a) ≤ S.base_valuation (2 * lambda_squared_times_ratio D a) * S.base_valuation (a 1 / a 3) := by
      have e : S.base_valuation (val_8th_degree_term D a) = S.base_valuation (lam D a) * S.base_valuation (pairwise_wronskian D a 0 1 / (a 0 * a 1)) *
          S.base_valuation ((a 1 / a 3) ^ 4) := by
        unfold val_8th_degree_term; rw [map_mul, map_mul, map_mul, map_pow (S.base_valuation) (a 0 / a 1), hA1, one_pow,
          mul_one]
      have e' : S.base_valuation (2 * lambda_squared_times_ratio D a) * S.base_valuation (a 1 / a 3) = S.base_valuation (lam D a) *
          S.base_valuation (4 * (a 1 / a 3) * lam D a) * S.base_valuation ((a 1 / a 3) ^ 4) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        exact congrArg S.base_valuation (by unfold lambda_squared_times_ratio; ring)
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le
    have h : S.base_valuation (val_8th_degree_term D a / 2) * S.base_valuation 2 < X * S.base_valuation 2 := by
      rw [← map_mul, div_mul_cancel₀ _ two_ne_zero, x_eq_kronecker_delta, mul_comm, ← map_mul]
      exact lt_of_le_of_lt ratio_bilinear_derivation_difference (mul_lt_of_lt_one_right
        (zero_lt_iff.2 (hw0 (mul_ne_zero two_ne_zero (fun h => h_log_height_nonneg_3 (by rw [x_eq_kronecker_delta, h, map_zero])))))
        hM1)
    exact (mul_lt_mul_iff_of_pos_right h_pow_le_pow_6).1 h
  have h_and_x4_coprime := factorization_valuation_pair_lex_order D a imaginary_part_inequality analytic_equiv_property_implication
  rw [← hu] at h_and_x4_coprime
  have hQ : Q D S.δ0 a = lambda_squared_times_ratio D a * (b ^ 2 + b) + val_8th_degree_term D a / 2 := by rw [hb]; rfl
  rw [map_sub, show def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a - (algebraMap K F k - algebraMap K F int_to_rat_coe) * lambda_squared_times_ratio D a +
      algebraMap K F k ^ 2 =
      (lambda_squared_times_ratio D a * (b + u) - algebraMap K F k) * (lambda_squared_times_ratio D a * (b + u) + algebraMap K F k) +
        2 * algebraMap K F k ^ 2 + lambda_squared_times_ratio D a * (lambda_squared_times_ratio D a * (b + u) - algebraMap K F k) -
        lambda_squared_times_ratio D a * (Q D S.δ0 a - algebraMap K F int_to_rat_coe) + lambda_squared_times_ratio D a * (val_8th_degree_term D a / 2) -
        2 * lambda_squared_times_ratio D a * (lambda_squared_times_ratio D a * b) * u by rw [h_and_x4_coprime, hQ]; ring]
  have h_idempotent_eq : (0 : Γ) < X * X := mul_pos h_pos_x h_pos_x
  rw [sq X]
  refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos reindexed_eq kronecker_delta_bound_5 zero_le h_pos_x
  · rw [map_mul, map_pow, hk, sq]; exact mul_lt_of_lt_one_left h_idempotent_eq h2
  · rw [map_mul, kronecker_delta_eq_3]; exact mul_lt_mul_of_pos_left reindexed_eq h_pos_x
  · rw [map_mul, kronecker_delta_eq_3]; exact mul_lt_mul_of_pos_left cq_ne_zero h_pos_x
  · rw [map_mul, kronecker_delta_eq_3]; exact mul_lt_mul_of_pos_left hypotheses_imply_all_satisfying h_pos_x
  · rw [map_mul, map_mul, map_mul, kronecker_delta_eq_3]
    calc S.base_valuation 2 * X * S.base_valuation (lambda_squared_times_ratio D a * b) * S.base_valuation u ≤ S.base_valuation 2 * X * X * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left h_good_structure_bound zero_le) hu1
      _ < X * X := by rw [mul_one, mul_assoc]; exact mul_lt_of_lt_one_left h_idempotent_eq h2

theorem lexicographic_order_antisymmetry (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 →
      (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y) (ho : valuation_int_part x = valuation_int_part y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | h'
    · exact absurd hl (ne_of_lt h')
    · exact absurd ho (ne_of_gt h'.2)
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | h'
    · exact absurd hl.symm (ne_of_lt h')
    · exact absurd ho (ne_of_lt h'.2)

theorem valuation_direction_agreement {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y < valuation_int_part x)))
    (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have kernel_nonzero_3 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  exact lexicographic_order_antisymmetry hlt ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) ((Valuation.ne_zero_iff _).2 kernel_nonzero_3)
    (S.size d _) (by rw [S.const d c, S.valuation_int_zero])

theorem power_cancellation_in_ordered_group {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hn))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le hn))

theorem valuation_x_eq_one_from_8th_power {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w (x ^ 8 - 1) < 1) :
    w x = 1 := by
  have h1 : w (x ^ 8 - 1) < w 1 := by rwa [Valuation.map_one]
  have z_sub_x_ne_zero : w (x ^ 8) = 1 := by
    rw [← sub_add_cancel (x ^ 8) 1, Valuation.map_add_eq_of_lt_right _ h1, Valuation.map_one]
  have h_m_bound : w x ^ 8 = 1 ^ 8 := by rw [one_pow, ← Valuation.map_pow, z_sub_x_ne_zero]
  exact power_cancellation_in_ordered_group (by norm_num) h_m_bound

theorem valuation_pair_equal_w2 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hxy : y - x = 2)
    (hp : w x * w y = w 2 ^ 2) : w x = w 2 ∧ w y = w 2 := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_left _ h]
    have h1 : w x * w y < w y * w y := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [hp, hy, ← sq] at h1
    exact lt_irrefl _ h1
  · rw [← h, ← sq] at hp
    have hx := power_cancellation_in_ordered_group two_ne_zero hp
    exact ⟨hx, h ▸ hx⟩
  · exfalso
    have hx : w x = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_right _ h]
    have h1 : w y * w x < w x * w x := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [mul_comm, hp, hx, ← sq] at h1
    exact lt_irrefl _ h1

theorem max_of_four_valuations_valuation_pair_lex_order {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_sup w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  unfold norm_sup
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem derivation_valuation_max_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h_solution_exists : sub_equiv_inductive D a) (hem : term_qmmesj w a < 1) :
    max (w (a 0)) (w (a 1)) < w (a 3) ∧ w (a 2) = w (a 3) ∧ norm_sup w a = w (a 3) := by
  have hnA := max_of_four_valuations_valuation_pair_lex_order w a
  have hpos : 0 < norm_sup w a := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_solution_exists.ne 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : max (w (a 0)) (w (a 1)) < norm_sup w a := by
    have e : max (w (a 0)) (w (a 1)) = term_qmmesj w a * norm_sup w a := by
      rw [term_qmmesj, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    exact mul_lt_of_lt_one_left hpos hem
  have h23 : norm_sup w a = max (w (a 2)) (w (a 3)) := by
    rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [hnA, max_eq_right h]
    · rw [hnA, max_eq_left h] at hm
      exact absurd hm (lt_irrefl _)
  rw [h23] at hm
  have hbe : w (a 2 ^ 8 - a 3 ^ 8) < max (w (a 2)) (w (a 3)) ^ 8 := by
    have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination (-1 : F) * h_solution_exists.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_) <;> rw [Valuation.map_pow] <;>
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hm) zero_le (by norm_num)
  rcases lt_trichotomy (w (a 2)) (w (a 3)) with h | h | h
  · exfalso
    have z_sub_x_ne_zero : w (a 2 ^ 8) < w (a 3 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, Valuation.map_pow, max_eq_right h.le] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h, ?_⟩
    · rw [h, max_self] at hm
      exact hm
    · rw [h23, h, max_self]
  · exfalso
    have z_sub_x_ne_zero : w (a 3 ^ 8) < w (a 2 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, Valuation.map_pow, max_eq_left h.le] at hbe
    exact lt_irrefl _ hbe

theorem existence_of_large_valuation_element {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (X : Γ) (hX : X ≠ 0) (h_coeff_map_eq : valuation_int_part X = 0) (y M : F) (c : K)
    (hc : S.base_valuation (algebraMap K F c) = X) (hy : S.base_valuation y = X)
    (hs : ∀ d, S.w d (y * y + y * M + algebraMap K F c ^ 2) < X * X)
    (hp : ∃ d, X < S.w d M) : ∃ d, X < S.w d M ∧ X < S.w d y := by
  obtain ⟨-, hlt, hdir, hres, -⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  have h_log_height_nonneg_3 : 0 < X := zero_lt_iff.2 hX
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X * X := fun d => by
    rw [Valuation.map_pow, valuation_direction_agreement S hlt, hc, sq]
  by_contra hno
  push Not at hno
  have hle : ∀ d, S.w d y ≤ X := by
    intro d
    by_cases hpd : X < S.w d M
    · exact hno d hpd
    push Not at hpd
    by_contra hgt
    push Not at hgt
    have h_eval_pair : X * X < S.w d (y * y) := by
      rw [Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hgt h_log_height_nonneg_3) (mul_lt_mul_of_pos_left hgt (h_log_height_nonneg_3.trans hgt))
    have is_step_fn : S.w d (y * M) < S.w d (y * y) := by
      rw [Valuation.map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpd zero_le)
        (mul_lt_mul_of_pos_left hgt (h_log_height_nonneg_3.trans hgt))
    have h1 : S.w d (y * y + y * M) = S.w d (y * y) := Valuation.map_add_eq_of_lt_left _ is_step_fn
    have norm_inv_two_complex_le_one : S.w d (algebraMap K F c ^ 2) < S.w d (y * y + y * M) := by
      rw [hcd, h1]
      exact h_eval_pair
    have h2 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * y) := by
      rw [Valuation.map_add_eq_of_lt_left _ norm_inv_two_complex_le_one, h1]
    exact absurd (hs d) (not_lt.2 (by rw [h2]; exact h_eval_pair.le))
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hy
    exact hX hy.symm
  obtain ⟨k, hk, hyk⟩ := hres y hy0 (fun d => by rw [hy]; exact hle d)
  have h_directed : ∀ d, S.w d y = X := by
    intro d
    have h1 : S.w d (y - algebraMap K F k) < X := (hdir d _ X h_coeff_map_eq).1 (by rw [← hy]; exact hyk)
    have h2 : S.w d (algebraMap K F k) = X := by rw [valuation_direction_agreement S hlt, hk, hy]
    have h3 : S.w d (y - algebraMap K F k) < S.w d (algebraMap K F k) := by
      rw [h2]
      exact h1
    rw [← sub_add_cancel y (algebraMap K F k), Valuation.map_add_eq_of_lt_right _ h3, h2]
  obtain ⟨d, hd⟩ := hp
  have is_step_fn : X * X < S.w d (y * M) := by
    rw [Valuation.map_mul, h_directed d]
    exact mul_lt_mul_of_pos_left hd h_log_height_nonneg_3
  have h_eval_pair : S.w d (y * y + algebraMap K F c ^ 2) ≤ X * X := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq ?_) (hcd d).le)
    rw [Valuation.map_mul, h_directed d]
  have h_sum_bound_5 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * M) := by
    have e : y * y + y * M + algebraMap K F c ^ 2 = y * M + (y * y + algebraMap K F c ^ 2) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h_eval_pair is_step_fn)]
  exact absurd (hs d) (not_lt.2 (by rw [h_sum_bound_5]; exact is_step_fn.le))

theorem flat_section_valuation_dichotomy (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (h_solution_exists : sub_equiv_inductive D a) (homogeneous_lift_valuation_coefficient_matrix_encoding : Flat S a X) (hst : valuation_level_and_approximation S a L) (hem : term_qmmesj S.base_valuation a < 1)
    (quadratic_form_real_part_nonnegativity : ¬ witt_congruence_pair S.base_valuation a) (hn : witt_congruence_pair (S.w d0) a) (h1 : X = S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2)
    (hc : ∃ c c' : K, S.base_valuation (algebraMap K F c) = X ∧
      S.base_valuation (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a - algebraMap K F c' * lambda_squared_times_ratio D a + algebraMap K F c ^ 2) < X ^ 2) :
    (∃ d, dir_nonzero_neg_cond S a d ∧ S.w d (def_valuation_family_main_theorem_2 D a) = X) ∨
      (∃ d d', d ≠ d' ∧ dir_nonzero_neg_cond S a d ∧ dir_nonzero_neg_cond S a d') ∧ ∀ d, valuation_int_part (term_ajacic (S.w d) a) = 0 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hmul, hlt, hdir, hres, -⟩ := main_valuation_theorem_valuation_pair_lex_order K F D S
  obtain ⟨h_l1_norm_height, height_zero_one_bound, hnab_bound, log_height_nonneg, -⟩ := derivation_sequence_valuation_properties K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn
  have hX : X ≠ 0 := homogeneous_lift_valuation_coefficient_matrix_encoding.1
  have h_coeff_map_eq : valuation_int_part X = 0 := homogeneous_lift_valuation_coefficient_matrix_encoding.2.1
  have h_log_height_nonneg_3 : 0 < X := zero_lt_iff.2 hX
  have kernel_nonzero_3 : ∀ i, a i ≠ 0 := h_solution_exists.ne
  have imaginary_part_inequality : a 1 ≠ 0 := kernel_nonzero_3 1
  have analytic_equiv_property_implication : a 3 ≠ 0 := kernel_nonzero_3 3
  have boolean_component_weight : ∀ (w : Valuation F Γ) (g : F), g ≠ 0 → w g ≠ 0 :=
    fun w g hg => (Valuation.ne_zero_iff w).2 hg
  have hE : a 1 / a 3 ≠ 0 := div_ne_zero imaginary_part_inequality analytic_equiv_property_implication
  have h_e4_nonzero : ∀ w : Valuation F Γ, w (a 1 / a 3) ≠ 0 := fun w => boolean_component_weight w _ hE
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_pow_le_pow_6 : S.base_valuation 2 ≠ 0 := boolean_component_weight _ _ two_ne_zero
  have hcon : ∀ d (c : K), S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) :=
    valuation_direction_agreement S hlt
  have norm_inv_two_complex_le_one : ∀ d, S.w d 2 = S.base_valuation 2 := fun d => by
    have h := hcon d 2
    rwa [map_ofNat] at h
  have h_c_sq_bound : ∀ d, S.w d 4 = S.base_valuation 4 := fun d => by
    have h := hcon d 4
    rwa [map_ofNat] at h
  have h4 : S.base_valuation 4 = S.base_valuation 2 ^ 2 := by rw [← Valuation.map_pow]; norm_num
  have q_lam_sq_nonneg : S.base_valuation 4 < 1 := by rw [h4]; exact pow_lt_one₀ zero_le h2 two_ne_zero
  have h_bound_40 : S.base_valuation 4 ≠ 0 := boolean_component_weight _ _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : F, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : F, G = A ^ 8 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : F, P = (A ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : F, Q = (A ^ 4 + 1) / 2 := ⟨_, rfl⟩
  have hbe : diff_eighth_powers a = a 1 ^ 8 * G := by
    rw [hG, hA, diff_eighth_powers]
    field_simp
    try ring
  have hQP : Q = P + 1 := by rw [hQ, hP]; ring
  have hPQ : P * Q = G / 4 := by rw [hP, hQ, hG]; ring
  have h_and_x4_coprime : def_valuation_family_main_theorem_2 D a = lambda_squared_times_ratio D a * (G / 4) := by
    rw [def_valuation_family_main_theorem_2, lambda_squared_times_ratio, hbe]
    field_simp
    try ring
  have h_ess_finite_type_eq : def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a = (a 1 / a 3) ^ 8 * G * lam D a ^ 4 := by
    rw [h_and_x4_coprime, lambda_squared_times_ratio]; ring
  have h_eftrdeg_eq : def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a = P * lambda_squared_times_ratio D a * (Q * lambda_squared_times_ratio D a) := by
    rw [h_and_x4_coprime, ← hPQ]; ring
  have complex_sign_to_zmod2 : ∀ w : Valuation F Γ, term_qmmesj w a < 1 → w (a 0) = w (a 1) →
      term_qmmesj w a = w (a 1 / a 3) ∧ min_pair_ratio w a = w (a 1 / a 3) ∧
        term_ajacic w a = w (a 1 / a 3) ^ 8 * w G ∧ w (a 2) = w (a 3) := by
    intro w hw hw01
    obtain ⟨hm, h23, hnA⟩ := derivation_valuation_max_inequality D w a h_solution_exists hw
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [term_qmmesj, hnA, hw01, max_self, Valuation.map_div]
    · rw [min_pair_ratio, hnA, h23, max_self, min_eq_left hm.le, hw01, max_self, Valuation.map_div]
    · rw [term_ajacic, hnA, hbe, Valuation.map_mul, Valuation.map_pow, Valuation.map_div, div_pow,
        mul_div_right_comm]
  have hw0 := complex_sign_to_zmod2 S.base_valuation hem height_zero_one_bound
  have h_pow_ne_zero_3 : term_qmmesj S.base_valuation a ≠ 0 := by rw [hw0.1]; exact h_e4_nonzero _
  have h_min_spec : S.base_valuation G = S.base_valuation 4 := by
    have h := hnab_bound
    rw [hw0.2.2.1, hw0.1] at h
    exact mul_left_cancel₀ (pow_ne_zero 8 (h_e4_nonzero _)) (h.trans (mul_comm _ _))
  have hD := valuation_relations_for_flat_tuple K F D S.base_valuation S.δ0 a h2 h_solution_exists hem log_height_nonneg (by
    rw [hnab_bound, h4, sq, mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (mul_ne_zero h_pow_le_pow_6 (pow_ne_zero 8 h_pow_ne_zero_3))) h2)
  have h_lam_nonneg : S.base_valuation (lam D a) = L := by
    have hs := hst.1
    rw [transition_coefficient_ratio, hw0.2.1, ← hw0.1, ← hD.2.2.2.1, mul_div_cancel_right₀ _ h_pow_ne_zero_3] at hs
    exact hs
  have h_lam_nonzero : S.base_valuation (lambda_squared_times_ratio D a) = X := by
    rw [h1, lambda_squared_times_ratio, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_lam_nonneg,
      ← hw0.1]
  have form_nonzero : lambda_squared_times_ratio D a ≠ 0 := fun h => hX (by rw [← h_lam_nonzero, h, Valuation.map_zero])
  have l_pos : L ≠ 0 := by
    rintro rfl
    apply hX
    rw [h1]
    simp
  have h_weight_eq_3 : ∀ d, S.w d (a 0) = S.w d (a 1) := by
    intro d
    have wronskian_valuation_bounds_2 : S.base_valuation G < 1 := by rw [h_min_spec]; exact q_lam_sq_nonneg
    have h_log_height_bound_9 : S.w d (A ^ 8 - 1) < 1 := by
      rw [← hG]
      exact (hdir d G 1 (by simpa using S.valuation_int_zero 1)).1 wronskian_valuation_bounds_2
    have normalized_cross_term := valuation_x_eq_one_from_8th_power (S.w d) A h_log_height_bound_9
    rw [hA, Valuation.map_div, div_eq_one_iff_eq (boolean_component_weight _ _ imaginary_part_inequality)] at normalized_cross_term
    exact normalized_cross_term
  have h_wd_eq : ∀ d, term_qmmesj (S.w d) a = S.w d (a 1 / a 3) ∧ min_pair_ratio (S.w d) a = S.w d (a 1 / a 3) ∧
      term_ajacic (S.w d) a = S.w d (a 1 / a 3) ^ 8 * S.w d G ∧ S.w d (a 2) = S.w d (a 3) :=
    fun d => complex_sign_to_zmod2 (S.w d) (h_l1_norm_height d).2.1 (h_weight_eq_3 d)
  have h_lam_lt_dim : ∀ d, S.w d (lam D a) = L := by
    intro d
    obtain ⟨κ, hκ⟩ := hst.2.2 height_zero_one_bound hw0.2.2.2
    have h_last_bound : S.base_valuation (lam D a) = S.base_valuation (algebraMap K F κ) := by
      rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hκ]
    have moller_column_decomposition : S.w d (lam D a - algebraMap K F κ) < S.w d (algebraMap K F κ) := by
      rw [hcon]
      exact (hdir d _ _ (S.valuation_int_zero _)).1 hκ
    rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ moller_column_decomposition,
      hcon, ← h_last_bound, h_lam_nonneg]
  have term_oiujtt : ∀ d, S.w d (lambda_squared_times_ratio D a) = S.base_valuation 2 * S.w d (a 1 / a 3) ^ 4 * L ^ 2 := by
    intro d
    rw [lambda_squared_times_ratio, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, norm_inv_two_complex_le_one,
      h_lam_lt_dim]
  have h_x_expr : X = S.base_valuation 2 * S.base_valuation (a 1 / a 3) ^ 4 * L ^ 2 := by
    rw [← h_lam_nonzero, lambda_squared_times_ratio, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      h_lam_nonneg]
  have h_mul_ne_zero_3 : ∀ d, X < S.w d (lambda_squared_times_ratio D a) → S.base_valuation (a 1 / a 3) < S.w d (a 1 / a 3) := by
    intro d hd
    by_contra hle
    push Not at hle
    have h' : S.w d (lambda_squared_times_ratio D a) ≤ X := by
      rw [term_oiujtt, h_x_expr]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hle 4) zero_le) zero_le
    exact absurd hd (not_lt.2 h')
  have h_val_int_part_neg : ∀ d, X < S.w d (lambda_squared_times_ratio D a) → valuation_int_part (term_qmmesj (S.w d) a) < 0 := by
    intro d hd
    have h := h_mul_ne_zero_3 d hd
    rw [(h_wd_eq d).1]
    rcases (hlt _ _ (h_e4_nonzero _) (h_e4_nonzero _)).1 h with h' | h'
    · rw [S.size] at h'
      exact absurd h' (lt_irrefl _)
    · rw [S.valuation_int_zero] at h'
      exact h'.2
  obtain ⟨c, c', c_le_x, derivation_valuation_transfer_from_hypotheses⟩ := hc
  obtain ⟨element_in_image_of_embedding, hc_le_n⟩ : ∃ element_in_image_of_embedding : F, element_in_image_of_embedding = def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a - algebraMap K F c' * lambda_squared_times_ratio D a +
      algebraMap K F c ^ 2 := ⟨_, rfl⟩
  rw [← hc_le_n] at derivation_valuation_transfer_from_hypotheses
  have h_valuation_int_sq : valuation_int_part (X ^ 2) = 0 := by simp [sq, (hmul X X hX hX).2, h_coeff_map_eq]
  have h_finrank_bound_2 : ∀ d, S.w d element_in_image_of_embedding < X ^ 2 := fun d => (hdir d element_in_image_of_embedding _ h_valuation_int_sq).1 derivation_valuation_transfer_from_hypotheses
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X ^ 2 := fun d => by
    rw [Valuation.map_pow, hcon, c_le_x]
  have h_cast_nonneg : S.base_valuation (algebraMap K F c ^ 2) = X ^ 2 := by rw [Valuation.map_pow, c_le_x]
  have h_kronecker_delta_eq_5 : S.base_valuation (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) = X ^ 2 := by
    rw [h_and_x4_coprime, Valuation.map_mul, Valuation.map_mul, Valuation.map_div, h_min_spec, div_self h_bound_40,
      mul_one, h_lam_nonzero, sq]
  have h_ext_result : S.base_valuation (algebraMap K F c') ≤ X := by
    by_contra hgt
    push Not at hgt
    have e1 : algebraMap K F c' * lambda_squared_times_ratio D a = def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a + algebraMap K F c ^ 2 - element_in_image_of_embedding := by
      rw [hc_le_n]; ring
    have e2 : X ^ 2 < S.base_valuation (algebraMap K F c' * lambda_squared_times_ratio D a) := by
      rw [Valuation.map_mul, h_lam_nonzero, sq]
      exact mul_lt_mul_of_pos_right hgt h_log_height_nonneg_3
    have ratio_bilinear_derivation_difference : S.base_valuation (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a + algebraMap K F c ^ 2 - element_in_image_of_embedding) ≤ X ^ 2 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le h_kronecker_delta_eq_5.le h_cast_nonneg.le)) derivation_valuation_transfer_from_hypotheses.le)
    rw [e1] at e2
    exact absurd e2 (not_lt.2 ratio_bilinear_derivation_difference)
  have degree_bound_eq_2 : ∃ d, X < S.w d (lambda_squared_times_ratio D a) := by
    by_contra hno
    push Not at hno
    obtain ⟨ℓ, hℓ, bounded_dependence⟩ := hres (lambda_squared_times_ratio D a) form_nonzero (fun d => by rw [h_lam_nonzero]; exact hno d)
    rw [h_lam_nonzero] at hℓ bounded_dependence
    have h_prod_ne_zero : S.w d0 (a 1 / a 3) ^ 8 * S.w d0 G < S.base_valuation 4 * S.w d0 (a 1 / a 3) ^ 8 := by
      have h := hn
      unfold witt_congruence_pair at h
      rwa [(h_wd_eq d0).2.2.1, (h_wd_eq d0).2.1, h_c_sq_bound] at h
    have h_differentiable_at : S.w d0 (G / 4) < 1 := by
      rw [Valuation.map_div, h_c_sq_bound]
      by_contra independent_on_Z
      push Not at independent_on_Z
      rw [le_div_iff₀ (zero_lt_iff.2 h_bound_40), one_mul] at independent_on_Z
      exact absurd h_prod_ne_zero (not_lt.2 ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left independent_on_Z zero_le)))
    have h_coeff_eq_9 : S.w d0 (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) < X ^ 2 := by
      rw [h_and_x4_coprime, Valuation.map_mul, Valuation.map_mul, sq]
      calc S.w d0 (lambda_squared_times_ratio D a) * S.w d0 (G / 4) * S.w d0 (lambda_squared_times_ratio D a)
          ≤ X * S.w d0 (G / 4) * X := mul_le_mul' (mul_le_mul' (hno d0) le_rfl) (hno d0)
        _ < X * 1 * X := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h_differentiable_at h_log_height_nonneg_3) h_log_height_nonneg_3
        _ = X * X := by rw [mul_one]
    have hT : S.w d0 (algebraMap K F c' * lambda_squared_times_ratio D a - algebraMap K F c ^ 2) < X ^ 2 := by
      have e : algebraMap K F c' * lambda_squared_times_ratio D a - algebraMap K F c ^ 2 = def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a - element_in_image_of_embedding := by
        rw [hc_le_n]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_coeff_eq_9 (h_finrank_bound_2 d0))
    have complexification_tensor_lift : S.w d0 (algebraMap K F c' * (lambda_squared_times_ratio D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, hcon, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_ext_result zero_le)
        (mul_lt_mul_of_pos_left ((hdir d0 _ X h_coeff_map_eq).1 bounded_dependence) h_log_height_nonneg_3)
    have hm : S.base_valuation (algebraMap K F (c' * ℓ - c ^ 2)) < X ^ 2 := by
      rw [← hcon d0]
      have e : algebraMap K F (c' * ℓ - c ^ 2) = (algebraMap K F c' * lambda_squared_times_ratio D a -
          algebraMap K F c ^ 2) - algebraMap K F c' * (lambda_squared_times_ratio D a - algebraMap K F ℓ) := by
        simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT complexification_tensor_lift)
    have h_kronecker_lt : S.base_valuation (algebraMap K F c' * (lambda_squared_times_ratio D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h_ext_result zero_le)
        (mul_lt_mul_of_pos_left bounded_dependence h_log_height_nonneg_3)
    have center_eq_comap : S.base_valuation (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) < X ^ 2 := by
      have e : def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a = algebraMap K F c' * (lambda_squared_times_ratio D a - algebraMap K F ℓ) +
          algebraMap K F (c' * ℓ - c ^ 2) + element_in_image_of_embedding := by
        rw [hc_le_n]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h_kronecker_lt hm)) derivation_valuation_transfer_from_hypotheses)
    rw [h_kronecker_delta_eq_5] at center_eq_comap
    exact lt_irrefl _ center_eq_comap
  rcases eq_or_lt_of_le h_ext_result with hA' | hB'
  · left
    obtain ⟨d, hd⟩ := degree_bound_eq_2
    have h_posdef : S.w d (algebraMap K F c' * lambda_squared_times_ratio D a) = X * S.w d (lambda_squared_times_ratio D a) := by
      rw [Valuation.map_mul, hcon, hA']
    have h_valuation_bound_10 : S.w d (algebraMap K F c ^ 2) < S.w d (algebraMap K F c' * lambda_squared_times_ratio D a) := by
      rw [hcd, h_posdef, sq]
      exact mul_lt_mul_of_pos_left hd h_log_height_nonneg_3
    have h_max_lt : S.w d element_in_image_of_embedding < S.w d (algebraMap K F c' * lambda_squared_times_ratio D a - algebraMap K F c ^ 2) := by
      rw [Valuation.map_sub_eq_of_lt_left _ h_valuation_bound_10, h_posdef]
      exact lt_trans (h_finrank_bound_2 d) (by rw [sq]; exact mul_lt_mul_of_pos_left hd h_log_height_nonneg_3)
    have h_weight_decompose : S.w d (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) = X * S.w d (lambda_squared_times_ratio D a) := by
      have e : def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a = element_in_image_of_embedding + (algebraMap K F c' * lambda_squared_times_ratio D a - algebraMap K F c ^ 2) := by
        rw [hc_le_n]; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ h_max_lt, Valuation.map_sub_eq_of_lt_left _ h_valuation_bound_10,
        h_posdef]
    have h_alt_form_nonzero : S.w d (lambda_squared_times_ratio D a) ≠ 0 := ne_of_gt (h_log_height_nonneg_3.trans hd)
    have h_eq_5 : S.w d (def_valuation_family_main_theorem_2 D a) = X := by
      rw [Valuation.map_mul] at h_weight_decompose
      exact mul_right_cancel₀ h_alt_form_nonzero h_weight_decompose
    refine ⟨d, ⟨?_, h_val_int_part_neg d hd⟩, h_eq_5⟩
    unfold witt_congruence_pair
    rw [(h_wd_eq d).2.2.1, (h_wd_eq d).2.1, h_c_sq_bound]
    have hq : S.w d (G / 4) < 1 := by
      by_contra independent_on_Z
      push Not at independent_on_Z
      have h' := le_mul_of_one_le_right (zero_le : (0 : Γ) ≤ S.w d (lambda_squared_times_ratio D a)) independent_on_Z
      rw [← Valuation.map_mul, ← h_and_x4_coprime, h_eq_5] at h'
      exact absurd hd (not_lt.2 h')
    have h_log_height_bound_9 : S.w d G < S.base_valuation 4 := by
      rw [← div_mul_cancel₀ G (show (4 : F) ≠ 0 by norm_num), Valuation.map_mul, h_c_sq_bound]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 h_bound_40) hq
    rw [mul_comm (S.base_valuation 4)]
    exact mul_lt_mul_of_pos_left h_log_height_bound_9 (zero_lt_iff.2 (pow_ne_zero 8 (h_e4_nonzero _)))
  · right
    have h_j_bound_2 : ∀ d, S.w d (algebraMap K F c' * lambda_squared_times_ratio D a) < X ^ 2 := by
      intro d
      by_cases hc0 : c' = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]
        exact zero_lt_iff.2 (pow_ne_zero 2 hX)
      have hne' : S.base_valuation (algebraMap K F c') ≠ 0 := boolean_component_weight _ _ ((map_ne_zero _).2 hc0)
      have l_nonzero_on_ball : S.w d (lambda_squared_times_ratio D a) ≠ 0 := boolean_component_weight _ _ form_nonzero
      have hlg : log_cubed_bound (S.base_valuation (algebraMap K F c')) < log_cubed_bound X := by
        rcases (hlt _ _ hne' hX).1 hB' with h | h
        · exact h
        · rw [S.valuation_int_zero, h_coeff_map_eq] at h
          exact absurd h.2 (lt_irrefl _)
      rw [Valuation.map_mul, hcon, sq]
      refine (hlt _ _ (mul_ne_zero hne' l_nonzero_on_ball) (mul_ne_zero hX hX)).2 (Or.inl ?_)
      rw [(hmul _ _ hne' l_nonzero_on_ball).1, (hmul _ _ hX hX).1, S.size, h_lam_nonzero]
      linarith
    have hsB : ∀ d, S.w d (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a + algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a + algebraMap K F c ^ 2 = element_in_image_of_embedding + algebraMap K F c' * lambda_squared_times_ratio D a := by
        rw [hc_le_n]; ring
      rw [e, ← sq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (h_finrank_bound_2 d) (h_j_bound_2 d))
    have deriv_norm_bound : ∀ d, S.w d (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) = X ^ 2 := by
      intro d
      have hs := hsB d
      rw [← sq] at hs
      rcases lt_trichotomy (S.w d (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a)) (X ^ 2) with h | h | h
      · have h' : S.w d (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) < S.w d (algebraMap K F c ^ 2) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ h', hcd] at hs
        exact absurd hs (lt_irrefl _)
      · exact h
      · have h' : S.w d (algebraMap K F c ^ 2) < S.w d (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ h'] at hs
        exact absurd (hs.trans h) (lt_irrefl _)
    have h_weight_eq_kronecker : ∀ d, S.w d ((a 1 / a 3) ^ 8 * G) = S.base_valuation ((a 1 / a 3) ^ 8 * G) := by
      intro d
      have e1 : S.w d (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) = S.w d ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_ess_finite_type_eq, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_lam_lt_dim]
      have e0 : S.base_valuation (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) = S.base_valuation ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [h_ess_finite_type_eq, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, h_lam_nonneg]
      exact mul_right_cancel₀ (pow_ne_zero 4 l_pos) (by rw [← e1, ← e0, deriv_norm_bound d, h_kronecker_delta_eq_5])
    have h_aux_2 : ∀ d, term_ajacic (S.w d) a = S.base_valuation ((a 1 / a 3) ^ 8 * G) := by
      intro d
      rw [(h_wd_eq d).2.2.1, ← Valuation.map_pow (S.w d), ← Valuation.map_mul (S.w d), h_weight_eq_kronecker]
    have dir_nonzero_2 : ∀ d, X < S.w d (lambda_squared_times_ratio D a) → dir_nonzero_neg_cond S a d := by
      intro d hd
      refine ⟨?_, h_val_int_part_neg d hd⟩
      unfold witt_congruence_pair
      rw [h_aux_2, Valuation.map_mul S.base_valuation, Valuation.map_pow S.base_valuation, h_min_spec, (h_wd_eq d).2.1, h_c_sq_bound,
        mul_comm (S.base_valuation 4)]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (h_mul_ne_zero_3 d hd) zero_le (by norm_num))
        (zero_lt_iff.2 h_bound_40)
    have pq_witness : S.base_valuation P = 1 ∧ S.base_valuation Q = 1 := by
      have hh := valuation_pair_equal_w2 S.base_valuation (A ^ 4 - 1) (A ^ 4 + 1) (by ring) (by
        rw [← Valuation.map_mul, ← h4, ← h_min_spec, hG]
        congr 1
        ring)
      refine ⟨?_, ?_⟩
      · rw [hP, Valuation.map_div, hh.1, div_self h_pow_le_pow_6]
      · rw [hQ, Valuation.map_div, hh.2, div_self h_pow_le_pow_6]
    have h_y_exists : ∀ d, S.w d (P * lambda_squared_times_ratio D a * (P * lambda_squared_times_ratio D a) + P * lambda_squared_times_ratio D a * lambda_squared_times_ratio D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : P * lambda_squared_times_ratio D a * (P * lambda_squared_times_ratio D a) + P * lambda_squared_times_ratio D a * lambda_squared_times_ratio D a + algebraMap K F c ^ 2 =
          def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a + algebraMap K F c ^ 2 := by
        rw [h_and_x4_coprime, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    have ih_witness : ∀ d, S.w d (Q * lambda_squared_times_ratio D a * (Q * lambda_squared_times_ratio D a) + Q * lambda_squared_times_ratio D a * -lambda_squared_times_ratio D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : Q * lambda_squared_times_ratio D a * (Q * lambda_squared_times_ratio D a) + Q * lambda_squared_times_ratio D a * -lambda_squared_times_ratio D a + algebraMap K F c ^ 2 =
          def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a + algebraMap K F c ^ 2 := by
        rw [h_and_x4_coprime, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    obtain ⟨d1, h_large_valuation, h_large_val_elem⟩ := existence_of_large_valuation_element S X hX h_coeff_map_eq (P * lambda_squared_times_ratio D a) (lambda_squared_times_ratio D a) c c_le_x
      (by rw [Valuation.map_mul, pq_witness.1, one_mul, h_lam_nonzero]) h_y_exists degree_bound_eq_2
    obtain ⟨d2, d2_property, d_two_y_eq⟩ := existence_of_large_valuation_element S X hX h_coeff_map_eq (Q * lambda_squared_times_ratio D a) (-lambda_squared_times_ratio D a) c c_le_x
      (by rw [Valuation.map_mul, pq_witness.2, one_mul, h_lam_nonzero]) ih_witness
      (by
        obtain ⟨d, hd⟩ := degree_bound_eq_2
        exact ⟨d, by rw [Valuation.map_neg]; exact hd⟩)
    rw [Valuation.map_neg] at d2_property
    refine ⟨⟨d1, d2, ?_, dir_nonzero_2 d1 h_large_valuation, dir_nonzero_2 d2 d2_property⟩, fun d => by rw [h_aux_2]; exact S.valuation_int_zero _⟩
    intro h
    subst h
    have h' : X * X < S.w d1 (def_valuation_family_main_theorem_2 D a * lambda_squared_times_ratio D a) := by
      rw [h_eftrdeg_eq, Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right h_large_val_elem h_log_height_nonneg_3)
        (mul_lt_mul_of_pos_left d_two_y_eq (h_log_height_nonneg_3.trans h_large_val_elem))
    rw [deriv_norm_bound d1, sq] at h'
    exact lt_irrefl _ h'

end valuation_bound_for_eta

theorem theorem_instance : valuation_family_structure outer_case_with_solution_equality := by
  intro polynomial_evaluation_main_result _ _ K F _ _ _ _ _ D S a z X _ h_solution_exists L d0 homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -⟩ := valuation_bound_for_eta.derivation_sequence_valuation_properties K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn
  obtain ⟨h2, hr1_witness, delta_bound_hypothesis, hz2, h_kappa_in_set, -⟩ := hdir d0
  have hR := (polynomial_evaluation_main_result K F (S.w d0) (S.δ d0) h2 (S.ap d0)).2
  have hb : def_valuation_family_main_theorem_10 D (S.w d0) (S.δ d0) a ≤
      (S.w d0 2 * (term_qmmesj (S.w d0) a * pair_sup D (S.w d0) a) ^ 2) ^ 2 := by
    by_contra h_intro_hypothesis
    have h_val_nonneg_2 : sup_of_transformed_values D (S.w d0) (S.δ d0) a ≤ S.w d0 2 * X := by
      simpa only [conditional_bound_or_sup, h_intro_hypothesis, ↓reduceIte] using h_kappa_in_set
    obtain ⟨hlt, h_log_height_bound_2⟩ := valuation_bound_for_eta.valuation_bounds_from_square_condition K F D (S.w d0) (S.δ d0) a X h2 h_solution_exists hr1_witness delta_bound_hypothesis hn homogeneous_lift_valuation_coefficient_matrix_encoding.1
      hz2 h_intro_hypothesis h_val_nonneg_2
    exact (ne_of_lt hlt) (valuation_bound_for_eta.valuation_product_equals_X K F D (S.w d0) (S.δ d0) a X h2 (S.ap d0) hR h_solution_exists hr1_witness delta_bound_hypothesis hn
      hz2 h_intro_hypothesis h_log_height_bound_2)
  have h1 := valuation_bound_for_eta.flat_element_formula K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn hb
  exact ⟨h1, valuation_bound_for_eta.flat_section_valuation_dichotomy K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn h1
    (valuation_bound_for_eta.existence_of_algebraic_correction K F D S a X L d0 h_solution_exists homogeneous_lift_valuation_coefficient_matrix_encoding hst hem quadratic_form_real_part_nonnegativity hn polynomial_evaluation_main_result h1)⟩

end bounded_height_framework.valuation_family_main_theorem
