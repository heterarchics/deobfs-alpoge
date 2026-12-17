import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace nondegenerate_case_main_result

def S_bound (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (log_cubed_bound γ)

def matrix_patch {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (U g : F) : F :=
  δ g - δ U / U * D g / derivative_ratio_valuation_dichotomy_main D U

def approximate_derivation_conditions {F : Type} [Field F] (N : F → ℝ) (δ : F → F) : Prop :=
  (∀ g h, N (δ (g + h) - δ g - δ h) ≤ N 2 * max (N g) (N h)) ∧
  (∀ g h, N (δ (g * h) - g * δ h - h * δ g) ≤ N 2 * (N g * N h)) ∧ N (δ 2 - 2) ≤ N 2 * N 2

def wt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) : ℝ :=
  (S_bound (w (b 0)) * S_bound (w (b 1))) ^ (1 / 4 : ℝ) / S_bound (norm_sup w b) ^ (1 / 2 : ℝ)

def node_ceil_bound (t θ : ℝ) : ℝ := max (max (t * θ ^ (1 / 7 : ℝ)) θ) t

def exponent_selector {F : Type} [Field F] (N : F → ℝ) (b : Fin 4 → F) : F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0

def inductive_step_bounded_approximation_arrays {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ : ℝ) : ℝ :=
  max (t * θ) (max (ω * N (linear_expression D δ b (exponent_selector N b))) (ω' * N (linear_expression D δ (swap_last_two b) (exponent_selector N (swap_last_two b)))))

def approximation_condition_weighted_triple_approximation {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ κ : ℝ) : Prop :=
  lam D b ≠ 0 ∧ ω * N (ratio_over_lam D b) ≤ κ * θ ∧
  ω * N (elliptic_curve_x_map D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ * θ ∧
  (N (b 0) = N (b 1) → N (ratio_over_lam D b) < 1 ∧ N (2 * delta_ratio_over_lam D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω * N (ratio_over_lam D b) ≤ κ * ω')

theorem gamma_decomposition_valuation_exp_and_approximate_derivation {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem log_of_decomposed_gamma (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [log_cubed_bound]

theorem order_of_decomposed_gamma (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [valuation_int_part]

theorem multiplicative_mul_is_add (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem log_mul_eq_add_valuation_exp_and_approximate_derivation {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : log_cubed_bound (γ * η) = log_cubed_bound γ + log_cubed_bound η := by
  obtain ⟨r, n, rfl⟩ := gamma_decomposition_valuation_exp_and_approximate_derivation hγ
  obtain ⟨r', n', rfl⟩ := gamma_decomposition_valuation_exp_and_approximate_derivation hη
  rw [multiplicative_mul_is_add, log_of_decomposed_gamma, log_of_decomposed_gamma, log_of_decomposed_gamma]

theorem val_mul_eq_mul (a b : Γ) : S_bound (a * b) = S_bound a * S_bound b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [S_bound]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [S_bound]
  rw [S_bound, S_bound, S_bound, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, log_mul_eq_add_valuation_exp_and_approximate_derivation ha hb,
    Real.exp_add]

theorem val_one_eq_one_valuation_exp_and_approximate_derivation : S_bound (1 : Γ) = 1 := by
  have h := val_mul_eq_mul 1 1
  rw [one_mul] at h
  have hp : S_bound (1 : Γ) ≠ 0 := by
    rw [S_bound, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)

theorem val_div_eq_div (a b : Γ) : S_bound (a / b) = S_bound a / S_bound b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [S_bound]
  have hi : S_bound b⁻¹ * S_bound b = 1 := by
    rw [← val_mul_eq_mul, inv_mul_cancel₀ hb, val_one_eq_one_valuation_exp_and_approximate_derivation]
  rw [div_eq_mul_inv, val_mul_eq_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]

theorem val_pow_eq_pow (a : Γ) (n : ℕ) : S_bound (a ^ n) = S_bound a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, val_one_eq_one_valuation_exp_and_approximate_derivation]
  | succ n ih => rw [pow_succ, pow_succ, val_mul_eq_mul, ih]

theorem val_nonneg_valuation_exp_and_approximate_derivation (a : Γ) : 0 ≤ S_bound a := by
  unfold S_bound
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem val_eq_zero_iff_x (a : Γ) : S_bound a = 0 ↔ a = 0 := by
  unfold S_bound
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩

theorem log_monotone_valuation_exp_and_approximate_derivation {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : γ ≤ η) : log_cubed_bound γ ≤ log_cubed_bound η := by
  obtain ⟨r, n, rfl⟩ := gamma_decomposition_valuation_exp_and_approximate_derivation hγ
  obtain ⟨r', n', rfl⟩ := gamma_decomposition_valuation_exp_and_approximate_derivation hη
  rw [log_of_decomposed_gamma, log_of_decomposed_gamma]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem val_monotone_valuation_exp_and_approximate_derivation {a b : Γ} (h : a ≤ b) : S_bound a ≤ S_bound b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(val_eq_zero_iff_x 0).2 rfl]
    exact val_nonneg_valuation_exp_and_approximate_derivation b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [S_bound, S_bound, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (log_monotone_valuation_exp_and_approximate_derivation ha hb h)

theorem val_lt_imp_lt {a b : Γ} (h : S_bound a < S_bound b) : a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (val_monotone_valuation_exp_and_approximate_derivation h'))

theorem val_max_eq_max (a b : Γ) : S_bound (max a b) = max (S_bound a) (S_bound b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (val_monotone_valuation_exp_and_approximate_derivation h)]
  · rw [max_eq_left h, max_eq_left (val_monotone_valuation_exp_and_approximate_derivation h)]

theorem log_eq_iff_val_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound a = log_cubed_bound b ↔ S_bound a = S_bound b := by
  rw [S_bound, S_bound, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm

theorem le_of_sign_eq_val_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : valuation_int_part a = valuation_int_part b)
    (hs : S_bound a ≤ S_bound b) : a ≤ b := by
  rw [S_bound, S_bound, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := gamma_decomposition_valuation_exp_and_approximate_derivation ha
  obtain ⟨r', n', rfl⟩ := gamma_decomposition_valuation_exp_and_approximate_derivation hb
  rw [log_of_decomposed_gamma, log_of_decomposed_gamma] at hs
  rw [order_of_decomposed_gamma, order_of_decomposed_gamma] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem exists_val_eq_pos_real (r : ℝ) (hr : 0 < r) : ∃ a : Γ, a ≠ 0 ∧ valuation_int_part a = 0 ∧ S_bound a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [order_of_decomposed_gamma, neg_zero]
  · rw [S_bound, if_neg WithZero.coe_ne_zero, log_of_decomposed_gamma, Real.exp_log hr]

theorem valuation_triangle_ineq_valuation_exp_and_approximate_derivation {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    S_bound (w (g + h)) ≤ max (S_bound (w g)) (S_bound (w h)) := by
  rw [← val_max_eq_max]
  exact val_monotone_valuation_exp_and_approximate_derivation (w.map_add g h)

theorem valuation_to_nonarchimedean_absolute_value (F : Type) [Field F] (w : Valuation F Γ) :
    ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = S_bound (w g) := by
  refine ⟨{ toFun := fun g => S_bound (w g)
            map_mul' := fun g h => by
              show S_bound (w (g * h)) = S_bound (w g) * S_bound (w h)
              rw [w.map_mul, val_mul_eq_mul]
            nonneg' := fun g => val_nonneg_valuation_exp_and_approximate_derivation _
            eq_zero' := fun g => by
              show S_bound (w g) = 0 ↔ g = 0
              rw [val_eq_zero_iff_x, Valuation.zero_iff]
            add_le' := fun g h => by
              show S_bound (w (g + h)) ≤ S_bound (w g) + S_bound (w h)
              exact (valuation_triangle_ineq_valuation_exp_and_approximate_derivation w g h).trans
                (max_le_add_of_nonneg (val_nonneg_valuation_exp_and_approximate_derivation _) (val_nonneg_valuation_exp_and_approximate_derivation _)) },
    fun g h => valuation_triangle_ineq_valuation_exp_and_approximate_derivation w g h, fun g => rfl⟩

theorem valuation_induces_delta_bound (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) : approximate_derivation_conditions (fun g => S_bound (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := val_monotone_valuation_exp_and_approximate_derivation (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [val_mul_eq_mul, val_max_eq_max] at this
  · have := val_monotone_valuation_exp_and_approximate_derivation (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [val_mul_eq_mul, val_mul_eq_mul] at this
  · have := val_monotone_valuation_exp_and_approximate_derivation hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [val_mul_eq_mul] at this

theorem valuation_max_of_four_elements (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    (∃ i, norm_sup w b = w (b i)) ∧ ∀ j, w (b j) ≤ norm_sup w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem derivation_valuation_equality_valuation_exp_and_approximate_derivation (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) : S_bound (S.w d g) = S_bound (S.base_valuation g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [S_bound, S_bound, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]

theorem properties_compilation :
    (∀ a b : Γ, S_bound (a * b) = S_bound a * S_bound b) ∧ (∀ a b : Γ, S_bound (a / b) = S_bound a / S_bound b) ∧
    (∀ (a : Γ) (n : ℕ), S_bound (a ^ n) = S_bound a ^ n) ∧ (∀ a : Γ, 0 ≤ S_bound a) ∧
    (∀ a : Γ, S_bound a = 0 ↔ a = 0) ∧ (∀ a b : Γ, a ≤ b → S_bound a ≤ S_bound b) ∧
    (∀ a b : Γ, S_bound a < S_bound b → a < b) ∧ (∀ a b : Γ, S_bound (max a b) = max (S_bound a) (S_bound b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → (log_cubed_bound a = log_cubed_bound b ↔ S_bound a = S_bound b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → valuation_int_part a = valuation_int_part b → S_bound a ≤ S_bound b → a ≤ b) ∧
    (∀ r : ℝ, 0 < r → ∃ a : Γ, a ≠ 0 ∧ valuation_int_part a = 0 ∧ S_bound a = r) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ),
      ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = S_bound (w g)) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F),
      approximation_sequence 2 w δ → approximate_derivation_conditions (fun g => S_bound (w g)) δ) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F),
      (∃ i, norm_sup w b = w (b i)) ∧ ∀ j, w (b j) ≤ norm_sup w b) ∧
    (∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
      (S : complex_structure_derivation_valuation_complex 2 K F D) d g, S_bound (S.w d g) = S_bound (S.base_valuation g)) := by
  exact ⟨val_mul_eq_mul, val_div_eq_div, val_pow_eq_pow, val_nonneg_valuation_exp_and_approximate_derivation,
    val_eq_zero_iff_x, fun _ _ h => val_monotone_valuation_exp_and_approximate_derivation h, fun _ _ h => val_lt_imp_lt h,
    val_max_eq_max, fun _ _ ha hb => log_eq_iff_val_eq ha hb,
    fun _ _ ha hb ho hs => le_of_sign_eq_val_le ha hb ho hs, exists_val_eq_pos_real,
    fun F _ w => valuation_to_nonarchimedean_absolute_value F w, fun F _ w δ hA => valuation_induces_delta_bound F w δ hA,
    fun F _ w b => valuation_max_of_four_elements F w b, fun K F _ _ _ D S d g => derivation_valuation_equality_valuation_exp_and_approximate_derivation K F D S d g⟩

theorem nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_2 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) : N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)

theorem delta_basic_bounds {F : Type} [Field F] (N : AbsoluteValue F ℝ) (δ : F → F)
    (hδ : approximate_derivation_conditions N δ) : δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e : δ (g + -g) - δ g - δ (-g) = -(δ (-g) + δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h

theorem delta_logarithmic_derivative_bound {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : approximate_derivation_conditions N δ) (U : F) (hU : U ≠ 0) : N (U * δ U⁻¹ + δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e : U * δ U⁻¹ + δ U / U = δ 1 - (δ 1 - U * δ U⁻¹ - U⁻¹ * δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_2 N hN _ _).trans (max_le (delta_basic_bounds N δ hδ).2.1 h)

theorem derivation_inverse_rule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (U : F) (hU : U ≠ 0) : derivative_ratio_valuation_dichotomy_main D U⁻¹ = -derivative_ratio_valuation_dichotomy_main D U := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem expansion_formula_valuation_exp_and_approximate_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    linear_expression D δ b c = δ (ratio_over_lam D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (ratio_over_lam D b) / lam D b +
      c * ratio_over_lam D b * (δ (b 0 / b 1) / (b 0 / b 1) - ratio_over_lam D b * (δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have rep_zero_witness : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam derivative_ratio_valuation_dichotomy_main; field_simp
  have algebra_map_prod : D (b 0 / b 1) = ratio_over_lam D b * lam D b * (b 0 / b 1) := by
    unfold ratio_over_lam derivative_ratio_valuation_dichotomy_main; field_simp
  unfold linear_expression delta_ratio_over_lam delta_symbol_half symbol
  rw [rep_zero_witness, algebra_map_prod]
  field_simp

theorem difference_formula_valuation_exp_and_approximate_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    linear_expression D δ' b c - linear_expression D δ b c =
      (δ' (ratio_over_lam D b) - δ (ratio_over_lam D b) - φ * D (ratio_over_lam D b)) +
      c * ratio_over_lam D b * ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (elliptic_curve_x_map D b c - ratio_over_lam D b) := by
  rw [expansion_formula_valuation_exp_and_approximate_derivation D δ' b c h2 hb hl, expansion_formula_valuation_exp_and_approximate_derivation D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have rep_zero_witness : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam derivative_ratio_valuation_dichotomy_main; field_simp
  have algebra_map_prod : D (b 0 / b 1) = ratio_over_lam D b * lam D b * (b 0 / b 1) := by
    unfold ratio_over_lam derivative_ratio_valuation_dichotomy_main; field_simp
  unfold elliptic_curve_x_map
  rw [rep_zero_witness, algebra_map_prod]
  field_simp
  ring

theorem delta_derivation_comprehensive_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : approximate_derivation_conditions N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g) ∧
    (∀ U g h, N (matrix_patch D δ U (g * h) - g * matrix_patch D δ U h - h * matrix_patch D δ U g) ≤ N 2 * (N g * N h)) ∧
    (∀ U g h, N (matrix_patch D δ U (g + h) - matrix_patch D δ U g - matrix_patch D δ U h) ≤ N 2 * max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → derivative_ratio_valuation_dichotomy_main D U ≠ 0 → matrix_patch D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → derivative_ratio_valuation_dichotomy_main D U ≠ 0 → N (matrix_patch D δ U⁻¹ g - matrix_patch D δ U g) ≤ N 2 * N (D g / derivative_ratio_valuation_dichotomy_main D U)) ∧
    (∀ (δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F), (∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (linear_expression D δ' b c - linear_expression D δ b c) ≤ N 2 * max (N (ratio_over_lam D b)) (N (elliptic_curve_x_map D b c))) ∧
    (∀ b : Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (matrix_patch D δ (b 1 / b 3) (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) + linear_expression D δ (swap_last_two b) 0) ≤
        N 2 * max (N (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b))
          (N (D (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := delta_basic_bounds N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e : matrix_patch D δ U (g * h) - g * matrix_patch D δ U h - h * matrix_patch D δ U g =
        δ (g * h) - g * δ h - h * δ g := by
      unfold matrix_patch; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e : matrix_patch D δ U (g + h) - matrix_patch D δ U g - matrix_patch D δ U h = δ (g + h) - δ g - δ h := by
      unfold matrix_patch; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD : D U ≠ 0 := by intro h; apply hom; unfold derivative_ratio_valuation_dichotomy_main; rw [h, zero_div]
    unfold matrix_patch derivative_ratio_valuation_dichotomy_main
    field_simp
    ring
  · intro U g hU hom
    have e : matrix_patch D δ U⁻¹ g - matrix_patch D δ U g = (U * δ U⁻¹ + δ U / U) * (D g / derivative_ratio_valuation_dichotomy_main D U) := by
      unfold matrix_patch; rw [derivation_inverse_rule D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (delta_logarithmic_derivative_bound N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr : ∀ g, g ≠ 0 → N ((δ' g - δ g - φ * D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have h_divisibility_3 : 0 ≤ N 2 := N.nonneg 2
    by_cases h2 : (2 : F) = 0
    · have hN2 : N 2 = 0 := by rw [h2, map_zero]
      have h_delta_prime_bound : ∀ g, δ' g = δ g + φ * D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have h_growth_bound_5 := hb 3
      have rep_zero_witness : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
        unfold lam derivative_ratio_valuation_dichotomy_main; field_simp
      have e : linear_expression D δ' b c - linear_expression D δ b c = 0 := by
        unfold linear_expression
        simp only [h_delta_prime_bound, h2, mul_zero, zero_mul, add_zero]
        rw [rep_zero_witness]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [difference_formula_valuation_exp_and_approximate_derivation D δ δ' φ b c h2 hb hl]
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (ratio_over_lam D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have morphism_evaluation_at_points := nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_2 N hN (elliptic_curve_x_map D b c) (ratio_over_lam D b)
      refine (nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_2 N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) h_divisibility_3)
      · rw [map_mul, map_mul]
        calc N c * N (ratio_over_lam D b) * N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1 * N (ratio_over_lam D b) * N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2 * N (ratio_over_lam D b) := by ring
          _ ≤ N 2 * max (N (ratio_over_lam D b)) (N (elliptic_curve_x_map D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) h_divisibility_3
      · rw [map_mul]
        calc _ ≤ N 2 * max (N (elliptic_curve_x_map D b c)) (N (ratio_over_lam D b)) := mul_le_mul hC morphism_evaluation_at_points (N.nonneg _) h_divisibility_3
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : swap_last_two b 1 / swap_last_two b 3 = (b 1 / b 3)⁻¹ := by simp [swap_last_two]
    have ha' : swap_last_two b 0 / swap_last_two b 1 = b 2 / b 3 := by simp [swap_last_two]
    have h_norm_pos : lam D (swap_last_two b) = -lam D b := by
      unfold lam; rw [hx', derivation_inverse_rule D _ hx]
    have gamma_inv_in_a : ratio_over_lam D (swap_last_two b) = -(derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) := by
      unfold ratio_over_lam; rw [ha', h_norm_pos, div_neg]
    have e : matrix_patch D δ (b 1 / b 3) (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) + linear_expression D δ (swap_last_two b) 0 =
        (δ (-(derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) + δ (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3) * δ (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold matrix_patch linear_expression
      rw [gamma_inv_in_a, hx', h_norm_pos, map_neg, div_inv_eq_mul, show derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_2 N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (delta_logarithmic_derivative_bound N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)

theorem derivation_quotient_rule_valuation_exp_and_approximate_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hh : h ≠ 0) : D (g / h) = (D g * h - g * D h) / h ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem lam_and_explicit_formulas {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) ∧
    ratio_over_lam D b = (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ∧
    D (ratio_over_lam D b) = (((D (D (b 0)) * b 1 - b 0 * D (D (b 1))) * b 3 +
        (D (b 0) * b 1 - b 0 * D (b 1)) * D (b 3)) * (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) -
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 * (D (b 0) * (D (b 1) * b 3 - b 1 * D (b 3)) +
        b 0 * (D (D (b 1)) * b 3 - b 1 * D (D (b 3))))) /
      (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ^ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl : lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) := by
    unfold lam derivative_ratio_valuation_dichotomy_main
    rw [derivation_quotient_rule_valuation_exp_and_approximate_derivation D _ _ h3]
    field_simp
  have ht : ratio_over_lam D b =
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) := by
    unfold ratio_over_lam
    rw [hl]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [derivation_quotient_rule_valuation_exp_and_approximate_derivation D _ _ h1]
    by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
  · rw [hQ]; simp
  · have hM : b 0 * (D (b 1) * b 3 - b 1 * D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [derivation_quotient_rule_valuation_exp_and_approximate_derivation D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring

theorem swap_and_transform_identities {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) :
    (∑ i, b i = 0 → ratio_over_lam D (swap_last_two b) = (b 0 * ratio_over_lam D b + (b 0 + b 1)) / b 2 ∧
      elliptic_curve_x_map D (swap_last_two b) 1 = -(b 0 / b 2) * elliptic_curve_x_map D b 1) ∧
    (1 + ratio_over_lam D b ≠ 0 → ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = -(ratio_over_lam D b / (1 + ratio_over_lam D b)) ∧
      elliptic_curve_x_map D (b ∘ Equiv.swap (0 : Fin 4) 1) c =
        -(elliptic_curve_x_map D b 1 / (1 + ratio_over_lam D b) ^ 3) + (c - 1) * (ratio_over_lam D b / (1 + ratio_over_lam D b)) ^ 2) ∧
    (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b ≠ 0 →
      ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = ratio_over_lam D b / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ∧
      elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c =
        (elliptic_curve_x_map D b c - ratio_over_lam D b * (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) +
          ratio_over_lam D b * (D (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) / lam D b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) /
          (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ^ 2) ∧
    (b 0 + b 1 ≠ 0 →
      b 1 * sum_ratio_term D δ b / lam D b = -(matrix_patch D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨relative_measure_of_cell_submodule, t0, d0⟩ := lam_and_explicit_formulas D b hb
  have ha : ∀ i, swap_last_two b i ≠ 0 := by
    intro i; fin_cases i <;> simp [swap_last_two, hb]
  obtain ⟨l1, t1, d1⟩ := lam_and_explicit_formulas D (swap_last_two b) ha
  have smooth_num_eq_b2 : swap_last_two b 0 = b 2 := rfl
  have h_smooth_eq_2 : swap_last_two b 1 = b 3 := rfl
  have smooth_eq_rfl : swap_last_two b 3 = b 1 := rfl
  rw [smooth_num_eq_b2, h_smooth_eq_2, smooth_eq_rfl] at t1 d1
  rw [h_smooth_eq_2, smooth_eq_rfl] at l1
  obtain ⟨q, h_fourth_component_2⟩ : ∃ q, q = D (b 1) * b 3 - b 1 * D (b 3) := ⟨_, rfl⟩
  have hqa : D (b 3) * b 1 - b 3 * D (b 1) = -q := by rw [h_fourth_component_2]; ring
  rw [← h_fourth_component_2] at relative_measure_of_cell_submodule t0 d0
  rw [hqa] at l1 t1 d1
  have hq : q ≠ 0 := by
    intro h; apply hl; rw [relative_measure_of_cell_submodule, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd : D (b 0) + D (b 1) + D (b 2) + D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he : D (D (b 0)) + D (D (b 1)) + D (D (b 2)) + D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hs
    have modular_difference_expression_derivative : D (b 2) = -(D (b 0) + D (b 1) + D (b 3)) := by linear_combination hd
    have e2_intertwining : D (D (b 2)) = -(D (D (b 0)) + D (D (b 1)) + D (D (b 3))) := by
      linear_combination he
    unfold elliptic_curve_x_map
    rw [d1, d0, t1, t0, l1, relative_measure_of_cell_submodule]
    constructor
    · field_simp
      rw [h_fourth_component_2, modular_difference_expression_derivative, hx2]
      ring
    · field_simp
      rw [h_fourth_component_2, e2_intertwining, modular_difference_expression_derivative, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨height_2_decomposition, t2, d2⟩ := lam_and_explicit_formulas D (b ∘ Equiv.swap (0 : Fin 4) 1) hs'
    have swap_eq_x : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
    have shifted_gaussian_approximation_result_pade_approximation_main : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
    have property_from_el_implies : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [swap_eq_x, shifted_gaussian_approximation_result_pade_approximation_main, property_from_el_implies] at t2 d2
    rw [shifted_gaussian_approximation_result_pade_approximation_main, property_from_el_implies] at height_2_decomposition
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0) * b 3 - b 0 * D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 height_2_decomposition
    have h_aeval_invariance : 1 + ratio_over_lam D b = b 1 * r / (b 0 * q) := by
      rw [t0]
      field_simp
      rw [hrd, h_fourth_component_2]
      ring
    have hr : r ≠ 0 := by
      intro h; apply h1t; rw [h_aeval_invariance, h, mul_zero, zero_div]
    unfold elliptic_curve_x_map
    rw [h_aeval_invariance, d2, d0, t2, t0, height_2_decomposition, relative_measure_of_cell_submodule]
    constructor
    · field_simp
      subst h_fourth_component_2 hrd
      ring
    · field_simp
      subst h_fourth_component_2 hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨height_2_forces_zero, bound_on_bind_one_pow_lie_lattice_entry_bounds, d3⟩ := lam_and_explicit_formulas D (b ∘ Equiv.swap (2 : Fin 4) 3) hs'
    have swap_eq_x : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have shifted_gaussian_approximation_result_pade_approximation_main : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have property_from_el_implies : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
    rw [swap_eq_x, shifted_gaussian_approximation_result_pade_approximation_main, property_from_el_implies] at bound_on_bind_one_pow_lie_lattice_entry_bounds d3
    rw [shifted_gaussian_approximation_result_pade_approximation_main, property_from_el_implies] at height_2_forces_zero
    obtain ⟨s, theorem_aux⟩ : ∃ s, s = D (b 1) * b 2 - b 1 * D (b 2) := ⟨_, rfl⟩
    rw [← theorem_aux] at bound_on_bind_one_pow_lie_lattice_entry_bounds d3 height_2_forces_zero
    have h_teichmuller_zero : derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b = -ratio_over_lam D (swap_last_two b) := by
      rw [t1, relative_measure_of_cell_submodule]
      unfold derivative_ratio_valuation_dichotomy_main
      rw [derivation_quotient_rule_valuation_exp_and_approximate_derivation D _ _ h3]
      field_simp
    have h1B : 1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b = b 3 * s / (b 2 * q) := by
      rw [h_teichmuller_zero, t1]
      field_simp
      rw [theorem_aux, h_fourth_component_2]
      ring
    have hs0 : s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold elliptic_curve_x_map
    rw [h1B, h_teichmuller_zero, map_neg, d3, d1, d0, bound_on_bind_one_pow_lie_lattice_entry_bounds, t1, t0, height_2_forces_zero, relative_measure_of_cell_submodule]
    constructor
    · field_simp
    · field_simp
      subst h_fourth_component_2 theorem_aux
      ring
  · intro height_zero_one_bound
    have hU : D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam derivative_ratio_valuation_dichotomy_main; rw [h, zero_div]
    unfold sum_ratio_term delta_symbol_half symbol matrix_patch lam derivative_ratio_valuation_dichotomy_main
    field_simp
    ring

theorem nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩

theorem field_identity_with_additive_map {F : Type} [Field F] (m : F → F) (U s v0 v2 ratio_over_lam h_limit_exists Y Y' : F)
    (cons_le_sum_pairs : v0 = s - U) (global_presentation_existence_conjecture_trivial : v2 = -(1 + s)) (hU : m U = 0) (hY : Y = m ratio_over_lam) (h0 : m 0 = 0)
    (hG : v2 * h_limit_exists = v0 * ratio_over_lam + s) :
    U * Y - Y' - (1 + ratio_over_lam + h_limit_exists) * m s - s * (Y + Y') =
      (1 + s) * (m h_limit_exists - Y') +
        h_limit_exists * (m 1 + (m (v2 + (1 + s)) - m v2 - m (1 + s)) + (m (1 + s) - m 1 - m s)) -
        (m (v2 * h_limit_exists) - v2 * m h_limit_exists - h_limit_exists * m v2) - ratio_over_lam * (m (v0 + U) - m v0 - m U) +
        (m (v0 * ratio_over_lam) - v0 * m ratio_over_lam - ratio_over_lam * m v0) + (m (v0 * ratio_over_lam + s) - m (v0 * ratio_over_lam) - m s) := by
  have e1 : m (v2 * h_limit_exists) = m (v0 * ratio_over_lam + s) := by rw [hG]
  have e2 : m (v0 + U) = m s := by rw [cons_le_sum_pairs, sub_add_cancel]
  have ratio_bilinear_derivation_difference : m (v2 + (1 + s)) = 0 := by rw [global_presentation_existence_conjecture_trivial, neg_add_cancel, h0]
  rw [e1, e2, ratio_bilinear_derivation_difference, hU, hY]
  subst cons_le_sum_pairs global_presentation_existence_conjecture_trivial
  ring

theorem nonarchimedean_bound_for_quadruple {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : approximate_derivation_conditions N δ)
    (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0) (hn : ∀ i, N (u i) = N (u 3))
    (hl : lam D u ≠ 0) :
    N (u 1 / u 3 * linear_expression D δ u 0 - linear_expression D δ (swap_last_two u) 0 -
        (1 + ratio_over_lam D u + ratio_over_lam D (swap_last_two u)) * matrix_patch D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (u 0 + u 1) / u 3 * (linear_expression D δ u 0 + linear_expression D δ (swap_last_two u) 0)) ≤
      N 2 * max (max (N (ratio_over_lam D u)) (N (ratio_over_lam D (swap_last_two u))))
        (max (N ((u 0 + u 1) / u 3)) (N (D (ratio_over_lam D (swap_last_two u)) / lam D u))) := by
  obtain ⟨⟨h_delta_nonneg, hδ1, -⟩, hmul, bound_add_diophantine_approximation_bounds_7, u_le_u_sq, hinv, -, -⟩ := delta_derivation_comprehensive_bounds D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := swap_and_transform_identities D δ u 0 hu hl
  have h_scaled_bound_5 : 0 < N (u 3) := N.pos (hu 3)
  have hq : ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self h_scaled_bound_5.ne']
  have hs1 : N ((u 0 + u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one h_scaled_bound_5]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s : N (1 + (u 0 + u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have h_bound_26 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : linear_expression D δ (swap_last_two u) 0 = matrix_patch D δ (u 1 / u 3)⁻¹ (ratio_over_lam D (swap_last_two u)) := by
    have a1 : swap_last_two u 1 = u 3 := rfl
    have a3 : swap_last_two u 3 = u 1 := rfl
    simp only [linear_expression, matrix_patch, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := field_identity_with_additive_map (matrix_patch D δ (u 1 / u 3)) (u 1 / u 3) ((u 0 + u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (ratio_over_lam D u) (ratio_over_lam D (swap_last_two u)) (linear_expression D δ u 0) (linear_expression D δ (swap_last_two u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (u_le_u_sq _ h_bound_26 hl)
    (by simp only [linear_expression, matrix_patch, lam, zero_mul, add_zero])
    (by simp only [matrix_patch, h_delta_nonneg, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (ratio_over_lam D u)) (N (ratio_over_lam D (swap_last_two u))))
    (max (N ((u 0 + u 1) / u 3)) (N (D (ratio_over_lam D (swap_last_two u)) / lam D u))) with hM
  have t0 : 0 ≤ N 2 := N.nonneg 2
  have hA : N (ratio_over_lam D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (ratio_over_lam D (swap_last_two u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS : N ((u 0 + u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have h_d_mul_d_inv : N (D (ratio_over_lam D (swap_last_two u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have omega1_relation : 0 ≤ M := (N.nonneg _).trans hA
  have T1 : N ((1 + (u 0 + u 1) / u 3) *
      (matrix_patch D δ (u 1 / u 3) (ratio_over_lam D (swap_last_two u)) - linear_expression D δ (swap_last_two u) 0)) ≤ N 2 * M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (ratio_over_lam D (swap_last_two u)) h_bound_26 hl
    calc _ ≤ 1 * (N 2 * M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left h_d_mul_d_inv t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1 : N (matrix_patch D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [matrix_patch, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have iterated_tower_bounds : N (ratio_over_lam D (swap_last_two u) * (matrix_patch D δ (u 1 / u 3) 1 +
      (matrix_patch D δ (u 1 / u 3) (u 2 / u 3 + (1 + (u 0 + u 1) / u 3)) -
        matrix_patch D δ (u 1 / u 3) (u 2 / u 3) -
        matrix_patch D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3)) +
      (matrix_patch D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3) - matrix_patch D δ (u 1 / u 3) 1 -
        matrix_patch D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) omega1_relation
    have bounded_height_and_index_main_implication := (bound_add_diophantine_approximation_bounds_7 (u 1 / u 3) (u 2 / u 3) (1 + (u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have nonzero_weight_existence_main_implication_chains_2 := (bound_add_diophantine_approximation_bounds_7 (u 1 / u 3) 1 ((u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation N hN (nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation N hN hm1 bounded_height_and_index_main_implication).1 nonzero_weight_existence_main_implication_chains_2).1
  have approximation_hypotheses_valuation_definitions : N (matrix_patch D δ (u 1 / u 3) (u 2 / u 3 * ratio_over_lam D (swap_last_two u)) -
      u 2 / u 3 * matrix_patch D δ (u 1 / u 3) (ratio_over_lam D (swap_last_two u)) -
      ratio_over_lam D (swap_last_two u) * matrix_patch D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have diophantine_approximation_and_covering : N (ratio_over_lam D u * (matrix_patch D δ (u 1 / u 3) (u 0 / u 3 + u 1 / u 3) -
      matrix_patch D δ (u 1 / u 3) (u 0 / u 3) - matrix_patch D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) omega1_relation
    exact (bound_add_diophantine_approximation_bounds_7 _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5 : N (matrix_patch D δ (u 1 / u 3) (u 0 / u 3 * ratio_over_lam D u) -
      u 0 / u 3 * matrix_patch D δ (u 1 / u 3) (ratio_over_lam D u) - ratio_over_lam D u * matrix_patch D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have valuation_power_ratio : N (matrix_patch D δ (u 1 / u 3) (u 0 / u 3 * ratio_over_lam D u + (u 0 + u 1) / u 3) -
      matrix_patch D δ (u 1 / u 3) (u 0 / u 3 * ratio_over_lam D u) - matrix_patch D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      N 2 * M := by
    refine (bound_add_diophantine_approximation_bounds_7 _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation N hN (nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation N hN (nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation N hN (nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation N hN
    (nonarchimedean_sum_bound_valuation_exp_and_approximate_derivation N hN T1 iterated_tower_bounds).1 approximation_hypotheses_valuation_definitions).2 diophantine_approximation_and_covering).2 T5).1 valuation_power_ratio).1

theorem nonarchimedean_triangle_inequality_add {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B :=
  (hN x y).trans (sup_le hx hy)

theorem nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_3 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_triangle_inequality_add hN hx (by rwa [AbsoluteValue.map_neg])

theorem nonarchimedean_one_plus_t_norm {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {t : F} (ht : N t < 1) : N (1 + t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1 + t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))

theorem derivation_logarithmic_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) (h_derivative_extension : D h ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (delta_symbol_half D δ g h / derivative_ratio_valuation_dichotomy_main D h) = δ g / g - δ h / h * (derivative_ratio_valuation_dichotomy_main D g / derivative_ratio_valuation_dichotomy_main D h) := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
  field_simp

theorem delta_one_bounded_by_two {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : approximate_derivation_conditions N δ) : N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h

theorem delta_neg_plus_delta_bounded {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : approximate_derivation_conditions N δ) (g : F) : N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g) + δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2 * N g := h

theorem delta_multiplicative_approximation {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : approximate_derivation_conditions N δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    N (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ N 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h

theorem delta_inverse_log_derivative_bound {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : approximate_derivation_conditions N δ) {g : F} (hg : g ≠ 0) :
    N (δ g⁻¹ / g⁻¹ + δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e : δ g⁻¹ / g⁻¹ + δ g / g = δ 1 - (δ 1 - g * δ g⁻¹ - g⁻¹ * δ g) := by
    field_simp
    ring
  rw [e]
  exact nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_3 hN (delta_one_bounded_by_two hδ) h

theorem delta_mobius_transform_bound {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : approximate_derivation_conditions N δ) {t : F} (ht : N t < 1) :
    N (δ (-t / (1 + t)) + δ t / (1 + t) ^ 2) ≤ N 2 * N t := by
  have hs := nonarchimedean_one_plus_t_norm hN ht
  have hs0 : (1 + t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi : N (1 + t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have height_of_finite_family_nonneg : 0 ≤ N t := N.nonneg t
  have height_eq_one_when_in_ring : N t ≤ 1 := ht.le
  have weighted_finsupp_sum_def := hδ.2.1 (-t) (1 + t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at weighted_finsupp_sum_def
  have E2 := delta_neg_plus_delta_bounded hδ t
  have lie_adjugation_intertwining := delta_inverse_log_derivative_bound hN hδ hs0
  have weight_decomposition_proximity := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left height_eq_one_when_in_ring, mul_one] at weight_decomposition_proximity
  have valuation_integrality_spectral := delta_one_bounded_by_two hδ
  have key : δ (-t / (1 + t)) + δ t / (1 + t) ^ 2 =
      (δ (-t * (1 + t)⁻¹) - -t * δ (1 + t)⁻¹ - (1 + t)⁻¹ * δ (-t)) +
      (1 + t)⁻¹ * (δ (-t) + δ t) -
      t * (1 + t)⁻¹ * (δ (1 + t)⁻¹ / (1 + t)⁻¹ + δ (1 + t) / (1 + t)) +
      t * (1 + t)⁻¹ ^ 2 * ((δ (1 + t) - δ 1 - δ t) + δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t * (1 + t)⁻¹) = A
    generalize δ (1 + t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1 + t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine nonarchimedean_triangle_inequality_add hN (nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_3 hN (nonarchimedean_triangle_inequality_add hN weighted_finsupp_sum_def ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left lie_adjugation_intertwining height_of_finite_family_nonneg
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (nonarchimedean_triangle_inequality_add hN weight_decomposition_proximity valuation_integrality_spectral) height_of_finite_family_nonneg

theorem swap_quadruple_nonarchimedean_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : approximate_derivation_conditions N δ)
    (b : Fin 4 → F) (c c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (ht : N (ratio_over_lam D b) < 1)
    (hc : N c' ≤ 1) (h2 : 0 < N 2) :
    N (linear_expression D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' +
        (linear_expression D δ b c - 2 * delta_ratio_over_lam D δ b * (D (ratio_over_lam D b) / (lam D b * (1 + ratio_over_lam D b)) + (c + c') * ratio_over_lam D b)) /
          (1 + ratio_over_lam D b) ^ 2) ≤
      N 2 * max (N (ratio_over_lam D b)) (N (elliptic_curve_x_map D (b ∘ Equiv.swap (0 : Fin 4) 1) c')) := by
  have h2' : (2 : F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have corollary_Q := hb 0
  have hb1 := hb 1
  have h_growth_bound_5 := hb 3
  have hs := nonarchimedean_one_plus_t_norm hN ht
  have hs0 : 1 + ratio_over_lam D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have h_sigma_exists : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
  have hσ1 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
  have sigma_cube_fixes : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have ha0 : b 0 / b 1 ≠ 0 := div_ne_zero corollary_Q hb1
  have h_bound_26 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_growth_bound_5
  have hA : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 / (b ∘ Equiv.swap (0 : Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [h_sigma_exists, hσ1, inv_div]
  have hU : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 / (b ∘ Equiv.swap (0 : Fin 4) 1) 3 =
      b 0 / b 1 * (b 1 / b 3) := by
    rw [hσ1, sigma_cube_fixes]
    field_simp
  have h_mul_le_5 : D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have is_homogeneous : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = lam D b * (1 + ratio_over_lam D b) := by
    show derivative_ratio_valuation_dichotomy_main D (_ / _) = derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * (1 + derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / derivative_ratio_valuation_dichotomy_main D (b 1 / b 3))
    rw [hU]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
    rw [is_homogeneous]
    exact mul_ne_zero hl hs0
  have ratio_nonzero : D (b 0 / b 1 * (b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have h_neg_log_growth : derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)⁻¹ = -derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) := by
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA : ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = -ratio_over_lam D b / (1 + ratio_over_lam D b) := by
    show derivative_ratio_valuation_dichotomy_main D (_ / _) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = _
    rw [hA, h_neg_log_growth, is_homogeneous]
    show -derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / (lam D b * (1 + ratio_over_lam D b)) =
      -(derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / lam D b) / (1 + ratio_over_lam D b)
    rw [neg_div, neg_div, div_div]
  have h_kronecker_sq_lt : D (ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) = -D (ratio_over_lam D b) / (1 + ratio_over_lam D b) ^ 2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have alg_hom_integral_eq : 2 * delta_ratio_over_lam D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3) * ratio_over_lam D b :=
    derivation_logarithmic_derivative_identity D δ _ _ ha0 h_bound_26 h_mul_le_5 h2'
  have h_alg_hom_eq : 2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (0 : Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
        ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1) := by
    show 2 * (delta_symbol_half D δ (_ / _) (_ / _) / derivative_ratio_valuation_dichotomy_main D (_ / _)) = _ - _ * (derivative_ratio_valuation_dichotomy_main D (_ / _) / derivative_ratio_valuation_dichotomy_main D (_ / _))
    rw [hA, hU]
    exact derivation_logarithmic_derivative_identity D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 h_bound_26) ratio_nonzero h2'
  have hyc : linear_expression D δ b c = δ (ratio_over_lam D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (ratio_over_lam D b) / lam D b +
      c * ratio_over_lam D b * (2 * delta_ratio_over_lam D δ b) := by
    unfold linear_expression
    ring
  have h_dvd_product : linear_expression D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' =
      δ (ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) -
        δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
          (D (ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) +
      c' * ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1) * (2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (0 : Fin 4) 1)) := by
    unfold linear_expression
    rw [hU]
    ring
  have coeff_complex_height_bound : elliptic_curve_x_map D (b ∘ Equiv.swap (0 : Fin 4) 1) c' = ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      D (ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      c' * ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ^ 2 := rfl
  have hX : D (ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) =
      -D (ratio_over_lam D b) / (1 + ratio_over_lam D b) ^ 2 / (lam D b * (1 + ratio_over_lam D b)) := by rw [h_kronecker_sq_lt, is_homogeneous]
  have e1 := delta_mobius_transform_bound hN hδ ht
  have e2 := delta_multiplicative_approximation hδ ha0 h_bound_26
  have ratio_bilinear_derivation_difference := delta_inverse_log_derivative_bound hN hδ ha0
  rw [h_dvd_product, hyc, h_alg_hom_eq, alg_hom_integral_eq, coeff_complex_height_bound]
  generalize D (ratio_over_lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-ratio_over_lam D b / (1 + ratio_over_lam D b)) = x_calc_value at e1 ⊢
  generalize δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at ratio_bilinear_derivation_difference ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 ratio_bilinear_derivation_difference ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (ratio_over_lam D b) = dt at e1 ⊢
  generalize D (ratio_over_lam D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize ratio_over_lam D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have height_of_finite_family_nonneg : 0 ≤ N t := N.nonneg t
  have hc0 : 0 ≤ N c' := N.nonneg c'
  have hT : N (-t / (1 + t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key : -t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2 -
      (-t / (1 + t)) - c' * (-t / (1 + t)) ^ 2 = -d / (1 + t) ^ 2 / (l * (1 + t)) := by ring
  have h_witness_32 : N (-d / (1 + t) ^ 2 / (l * (1 + t))) ≤
      max (N t)
        (N (-t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2)) := by
    conv_lhs => rw [← key]
    refine nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_3 hN (nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_3 hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ height_of_finite_family_nonneg ht.le : N t ^ 2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) height_of_finite_family_nonneg]
  calc _ = N ((x_calc_value + dt / (1 + t) ^ 2) - (P - α - β) * (-d / (1 + t) ^ 2 / (l * (1 + t))) +
        c' * (-t / (1 + t)) * ((Q + α) - (P - α - β) * (-t / (1 + t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine nonarchimedean_triangle_inequality_add hN (nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_3 hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 h_witness_32 (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3 : N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ N 2 := by
          refine nonarchimedean_triangle_inequality_sub_valuation_exp_and_approximate_derivation_3 hN ratio_bilinear_derivation_difference ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t * N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ 1 * N t * N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc height_of_finite_family_nonneg) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2

theorem nonarchimedean_sub_le_max {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x y : F) : N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h

theorem one_minus_s_norm_and_delta_bound {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : approximate_derivation_conditions N δ) (s : F) (hs : N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) ≤ N 2 := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, -⟩ := hδ
  have h1 : N (1 : F) = 1 := N.map_one
  have hr : N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0 : (1 - s : F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have moller_character_formula : δ 0 = 0 := by
    have := bound_add_diophantine_approximation_bounds_7 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have moller_column_decomposition : N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg : N (δ (-s) + δ s) ≤ N 2 := by
    have := bound_add_diophantine_approximation_bounds_7 s (-s)
    rw [add_neg_cancel, moller_character_formula, N.map_neg, max_self] at this
    have e : δ (-s) + δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub : N (δ (1 - s) + δ s) ≤ N 2 := by
    have := bound_add_diophantine_approximation_bounds_7 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e : δ (1 - s) + δ s = (δ (1 - s) - δ 1 - δ (-s)) + δ 1 + (δ (-s) + δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this moller_column_decomposition)) hneg)
  have rho_cont_diff : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ hr0
  have h_ratio_bound_3 := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, rho_cont_diff, hr, mul_one, mul_one] at h_ratio_bound_3
  have e : δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s = (1 - s)⁻¹ * (δ 1 -
      (δ 1 - (1 - s)⁻¹ * δ (1 - s) - (1 - s) * δ (1 - s)⁻¹) - (1 - s)⁻¹ * (δ (1 - s) + δ s)) := by
    linear_combination (-δ (1 - s)⁻¹) * hρr
  rw [e, N.map_mul, rho_cont_diff, one_mul]
  refine (nonarchimedean_sub_le_max N hN _ _).trans (max_le ((nonarchimedean_sub_le_max N hN _ _).trans
    (max_le moller_column_decomposition h_ratio_bound_3)) ?_)
  rw [N.map_mul, rho_cont_diff, one_mul]; exact hsub

theorem delta_quotient_approximation_bound_valuation_exp_and_approximate_derivation {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : approximate_derivation_conditions N δ) (T s : F) (hs : N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2) ≤ N 2 * N T := by
  obtain ⟨hr, hρ⟩ := one_minus_s_norm_and_delta_bound N hN δ hδ s hs
  have rho_cont_diff : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [rho_cont_diff, mul_one] at hm
  have e : δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2 =
      (δ (T * (1 - s)⁻¹) - T * δ (1 - s)⁻¹ - (1 - s)⁻¹ * δ T) +
        T * (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)

theorem quadruple_delta_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (c : F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    linear_expression D δ u c = δ (ratio_over_lam D u) - δ (u 1 / u 3) / (u 1 / u 3) * (elliptic_curve_x_map D u c - ratio_over_lam D u) +
      c * ratio_over_lam D u * (δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL : D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have h_mul_le_5 : D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj : c * ratio_over_lam D u * 2 * delta_ratio_over_lam D δ u = c * ratio_over_lam D u * (δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3) * (c * ratio_over_lam D u ^ 2) := by
    simp only [delta_ratio_over_lam, delta_symbol_half, symbol, ratio_over_lam, lam, derivative_ratio_valuation_dichotomy_main]
    field_simp
  simp only [linear_expression, elliptic_curve_x_map]
  rw [hj]
  ring

theorem swap_indices_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : approximate_derivation_conditions N δ)
    (b : Fin 4 → F) (c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0)
    (ht : N (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) < 1) (hc : N c' ≤ 1) (h2 : (2 : F) ≠ 0) :
    N (linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' - linear_expression D δ b c' / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) -
        ratio_over_lam D b * matrix_patch D δ (b 1 / b 3) (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) /
          (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ^ 2 -
        matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      N 2 * max (N (ratio_over_lam D b)) (N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have etale_lifting_3 := hb 2; have p_adic_instances := hb 3
  have s0 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have main_theorem_chain_2_main_implication_chains : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := one_minus_s_norm_and_delta_bound N hN δ hδ _ ht
  have hr0 : (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨iterated_tower_bounds_2, hZ2⟩ := (swap_and_transform_identities D δ b c' hb hl).2.2.1 hr0
  have hbs : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have hu_prop : b 1 / b 3 = b 1 / b 2 * (b 2 / b 3) := by field_simp
  have h_lambda_eq_one : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) := by
    have h_mul_le_5 : D (b 1 / b 3) = b 1 / b 2 * D (b 2 / b 3) + b 2 / b 3 * D (b 1 / b 2) := by
      rw [hu_prop, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b * (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) = lam D b - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) by
      field_simp]
    simp only [lam, derivative_ratio_valuation_dichotomy_main, s1, main_theorem_chain_2_main_implication_chains]
    rw [h_mul_le_5, hu_prop]
    field_simp
    ring
  have h_large_prime : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by
    rw [h_lambda_eq_one]; exact mul_ne_zero hl hr0
  have quadruple_delta_decomp := quadruple_delta_decomposition D δ _ c' hbs h_large_prime h2
  rw [s0, s1, main_theorem_chain_2_main_implication_chains] at quadruple_delta_decomp
  have hyc := quadruple_delta_decomposition D δ b c' hb hl h2
  have hε : N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have threshold_bound_indexing_construction : b 1 / b 2 ≠ 0 := div_ne_zero hB1 etale_lifting_3
    have boolean_component_weight : b 2 / b 3 ≠ 0 := div_ne_zero etale_lifting_3 p_adic_instances
    have hU : b 1 / b 3 ≠ 0 := div_ne_zero hB1 p_adic_instances
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← hu_prop, ← N.map_mul, ← hu_prop] at hm
    have e : δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) -
          b 2 / b 3 * δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [hu_prop]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := delta_quotient_approximation_bound_valuation_exp_and_approximate_derivation N hN δ hδ (ratio_over_lam D b) _ ht
  have hZT : N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      ratio_over_lam D b / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) ≤
      max (N (ratio_over_lam D b)) (N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
    refine (nonarchimedean_sub_le_max N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have h_etale_chart : D (b 2 / b 3) = derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b * lam D b * (b 2 / b 3) := by
    simp only [derivative_ratio_valuation_dichotomy_main]; field_simp
  have key : linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      linear_expression D δ b c' / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) -
      ratio_over_lam D b * matrix_patch D δ (b 1 / b 3) (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) /
        (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ^ 2 -
      matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) =
      (δ (ratio_over_lam D b / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) -
        δ (ratio_over_lam D b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) -
        ratio_over_lam D b * δ (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ^ 2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - ratio_over_lam D b / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) := by
    rw [quadruple_delta_decomp, hyc, iterated_tower_bounds_2, hZ2]
    simp only [matrix_patch]
    rw [show derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) = lam D b from rfl, h_etale_chart]
    generalize δ (ratio_over_lam D b / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) = delta_generalized
    generalize δ (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) = delta_value
    generalize D (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) = d_generalized
    generalize δ (b 1 / b 2) = measurable_pair_projections
    generalize δ (b 1 / b 3) = h_measurable_proj
    generalize δ (b 2 / b 3) = not_in_lattice
    generalize δ (b 0 / b 1) = derivative_nonzero
    generalize δ (ratio_over_lam D b) = formal_derivative_coeffwise
    generalize elliptic_curve_x_map D b c' = test_polynomial at *
    generalize ratio_over_lam D b = T at *
    generalize derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b = auxiliary_expr_a23 at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := nonarchimedean_sub_le_max N hN _ _
    _ ≤ N 2 * max (N (ratio_over_lam D b)) (N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)

theorem power_seven_leq_bound (x t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (h : x ^ 7 ≤ max (t ^ 7 * (θ ^ 2) ^ 4) ((θ ^ 2) ^ 7)) : x ≤ node_ceil_bound t θ * θ := by
  have hr : (θ ^ (1 / 7 : ℝ)) ^ 7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ _
  have from_membership : t * θ ^ (1 / 7 : ℝ) ≤ node_ceil_bound t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have transfer_prop_a : θ ≤ node_ceil_bound t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have transition_matrix_existence : 0 ≤ node_ceil_bound t θ := le_trans hθ transfer_prop_a
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg transition_matrix_existence hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t ^ 7 * (θ ^ 2) ^ 4 = (t * θ ^ (1 / 7 : ℝ) * θ) ^ 7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (node_ceil_bound t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right from_membership hθ) 7
  · calc (θ ^ 2) ^ 7 = (θ * θ) ^ 7 := by ring
      _ ≤ (node_ceil_bound t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right transfer_prop_a hθ) 7

theorem power_bound_with_parameters_valuation_exp_and_approximate_derivation (a m T P Q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a * T ^ 7 ≤ max (P / m ^ 3) Q) :
    (a * m ^ 2) ^ 7 * T ^ 28 ≤ max P Q ^ 4 := by
  have h_q_ne_zero : 0 ≤ m := hm0.le
  have h_12 : 0 ≤ a * T ^ 7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1 : ∀ k : ℕ, a ^ 3 * m ^ k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ h_q_ne_zero hm) (pow_nonneg h_q_ne_zero _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m ^ 3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7) ^ 4 * (a ^ 3 * m ^ 14) := by ring
      _ ≤ Q ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ h_12 h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a * T ^ 7 * m ^ 3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg h_q_ne_zero 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7 * m ^ 3) ^ 4 * (a ^ 3 * m ^ 2) := by ring
      _ ≤ P ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4

theorem valuation_conjunction_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (Θ : Γ) (hb : ∀ i, b i ≠ 0)
    (hb01 : b 0 + b 1 ≠ 0) (hl : lam D b ≠ 0) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (mf_height_exponent_bound : Θ < 1)
    (h_pow_le_pow_6 : (2 : F) ≠ 0) (hs : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = norm_sup w b) (hH : single_map_equivalence_data D w δ b Θ)
    (h_int_part_zero : valuation_int_part Θ = 0) :
    Real.sqrt (S_bound Θ) ^ 2 ≤ S_bound (w (b 1)) / S_bound (w (b 3)) ∧
    S_bound (w ((b 0 + b 1) / b 3)) ≤ node_ceil_bound (S_bound (w 2)) (Real.sqrt (S_bound Θ)) * Real.sqrt (S_bound Θ) ∧
    wt w b * S_bound (w (ratio_over_lam D b)) ≤ node_ceil_bound (S_bound (w 2)) (Real.sqrt (S_bound Θ)) * Real.sqrt (S_bound Θ) ∧
    S_bound (w (b 0 / b 1)) ^ 2 * S_bound (w (delta_ratio_over_lam D δ b)) ^ 14 ≤ max (S_bound (w 2) ^ 7) (S_bound (w (b 0 / b 1)) ^ 2) ∧
    (S_bound (w (b 0)) = S_bound (w (b 1)) → S_bound (w (ratio_over_lam D b)) < 1) ∧
    (S_bound (w (b 0 + b 1)) < S_bound (w (b 1)) →
      S_bound (w (matrix_patch D δ (b 1 / b 3) ((b 0 + b 1) / b 3))) =
        S_bound (w 2) * Real.sqrt (S_bound Θ) * Real.sqrt (S_bound (w (b 1)) / S_bound (w (b 3)))) := by
  obtain ⟨hmul, log_height_division_bound, house_pow_le_pow_house, hnn, hz, hmono, hlt, hmax, -, specialized_chart_implication, -, -, -, hnA, -⟩ := properties_compilation
  obtain ⟨H1, H2, ideal_generation_bounds, bounded_degree_and_evaluation_matrix, minimal_prime_bounds⟩ := hH h3
  have hw : ∀ x : F, x ≠ 0 → 0 < S_bound (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have h_one_le_sz : S_bound 1 = 1 := by simpa using house_pow_le_pow_house 1 0
  have theta_pos_x : 0 < S_bound Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have h_theta_bound_2 : Real.sqrt (S_bound Θ) ^ 2 = S_bound Θ := Real.sq_sqrt (hnn _)
  have h_siegel_exists : 0 ≤ Real.sqrt (S_bound Θ) := Real.sqrt_nonneg _
  have height_of_finite_family_nonneg : 0 ≤ S_bound (w 2) := hnn _
  have height_eq_one_when_in_ring : S_bound (w 2) ≤ 1 := h_one_le_sz ▸ hmono _ _ h2.le
  have h_val_ge_one : valuation_int_part (1 : Γ) = 0 := by simp [valuation_int_part]; rfl
  have h_defect_lower_bound : S_bound Θ < 1 := by
    by_contra hc
    have h1 : (1 : Γ) ≤ Θ :=
      specialized_chart_implication 1 Θ one_ne_zero hΘ (by rw [h_int_part_zero, h_val_ge_one]) (by rw [h_one_le_sz]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 mf_height_exponent_bound) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB : S_bound (w (b 0)) ≤ S_bound (w (b 1)) := hmono _ _ hs
  have hBC : S_bound (w (b 1)) ≤ S_bound (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm : S_bound (w (b 1 / b 3)) = S_bound (w (b 1)) / S_bound (w (b 3)) := by rw [map_div₀, log_height_division_bound]
  have wronskian_valuation_bounds_2 : S_bound Θ ≤ S_bound (w (b 1)) / S_bound (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0 : 0 < S_bound (w (b 1)) / S_bound (w (b 3)) := div_pos hB hC
  have hm1 : S_bound (w (b 1)) / S_bound (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0 : 0 ≤ S_bound (w (b 0)) / S_bound (w (b 1)) := (div_pos hA hB).le
  have imaginary_part_inequality : S_bound (w (b 0)) / S_bound (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have h_mono_bound_2 := hmono _ _ ideal_generation_bounds
  simp only [map_mul, map_div₀, map_pow, hmul, log_height_division_bound, house_pow_le_pow_house, hmax] at h_mono_bound_2
  have valuation_subring_integral_2 : 0 ≤ S_bound (w (ratio_over_lam D b)) := hnn _
  refine ⟨by rw [h_theta_bound_2]; exact wronskian_valuation_bounds_2, ?_, ?_, ?_, ?_, ?_⟩
  · have h_mono_2 := hmono _ _ H2
    simp only [hmul, house_pow_le_pow_house, hmax] at h_mono_2
    rw [← h_theta_bound_2] at h_mono_2
    exact power_seven_leq_bound _ _ _ height_of_finite_family_nonneg h_siegel_exists h_mono_2
  · have wt_nonneg : 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have h_wt_fourth_power : wt w b ^ 4 =
        S_bound (w (b 0)) / S_bound (w (b 1)) * (S_bound (w (b 1)) / S_bound (w (b 3))) ^ 2 := by
      have e1 : ((S_bound (w (b 0)) * S_bound (w (b 1))) ^ (1 / 4 : ℝ)) ^ 4 =
          S_bound (w (b 0)) * S_bound (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2 : (S_bound (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2 = S_bound (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have ratio_bilinear_derivation_difference : (S_bound (w (b 3)) ^ (1 / 2 : ℝ)) ^ 4 = S_bound (w (b 3)) ^ 2 := by
        calc _ = ((S_bound (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, ratio_bilinear_derivation_difference]
      field_simp
    have key := power_bound_with_parameters_valuation_exp_and_approximate_derivation _ _ _ (S_bound (w 2) ^ 7 * (Real.sqrt (S_bound Θ) ^ 2) ^ 4)
      ((Real.sqrt (S_bound Θ) ^ 2) ^ 7) ha0 imaginary_part_inequality hm0 hm1 valuation_subring_integral_2 (by positivity) (by positivity)
      (by rw [h_theta_bound_2]; exact h_mono_bound_2)
    rw [← h_wt_fourth_power] at key
    apply power_seven_leq_bound _ _ _ height_of_finite_family_nonneg h_siegel_exists
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b * S_bound (w (ratio_over_lam D b))) ^ 7) ^ 4 = (wt w b ^ 4) ^ 7 * S_bound (w (ratio_over_lam D b)) ^ 28 := by
          ring
      _ ≤ _ := key
  · have mono_degree_eval := hmono _ _ bounded_degree_and_evaluation_matrix
    simp only [map_mul, map_pow, hmul, house_pow_le_pow_house, hmax] at mono_degree_eval
    exact mono_degree_eval
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at h_mono_bound_2
    by_contra hc
    have h1 : 1 ≤ S_bound (w (ratio_over_lam D b)) ^ 7 := one_le_pow₀ (not_lt.1 hc)
    have h_unit_valuation : S_bound Θ ^ 3 ≤ (S_bound (w (b 1)) / S_bound (w (b 3))) ^ 3 := pow_le_pow_left₀ theta_pos_x.le wronskian_valuation_bounds_2 3
    have hP : S_bound (w 2) ^ 7 * S_bound Θ ^ 4 / (S_bound (w (b 1)) / S_bound (w (b 3))) ^ 3 < 1 := by
      calc S_bound (w 2) ^ 7 * S_bound Θ ^ 4 / (S_bound (w (b 1)) / S_bound (w (b 3))) ^ 3
          ≤ S_bound (w 2) ^ 7 * S_bound Θ ^ 4 / S_bound Θ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_unit_valuation
        _ = S_bound (w 2) ^ 7 * S_bound Θ := by field_simp
        _ ≤ 1 * S_bound Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ height_of_finite_family_nonneg height_eq_one_when_in_ring) theta_pos_x.le
        _ < 1 := by rw [one_mul]; exact h_defect_lower_bound
    have hQ : S_bound Θ ^ 7 < 1 := pow_lt_one₀ theta_pos_x.le h_defect_lower_bound (by norm_num)
    exact absurd (h1.trans h_mono_bound_2) (not_le.2 (max_lt hP hQ))
  · intro height_zero_one_bound
    have hw01 := hlt _ _ height_zero_one_bound
    simp only [hw01, ↓reduceIte] at minimal_prime_bounds
    have hC' := (swap_and_transform_identities D δ b 0 hb hl).2.2.2 hb01
    have bilinear_sum_eq : matrix_patch D δ (b 1 / b 3) ((b 0 + b 1) / b 3) =
        -(2 * (b 1 * sum_ratio_term D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX : S_bound (w (b 1 * sum_ratio_term D δ b / lam D b)) =
        Real.sqrt (S_bound Θ) * Real.sqrt (S_bound (w (b 1)) / S_bound (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← minimal_prime_bounds, house_pow_le_pow_house, Real.sqrt_sq (hnn _)]
    rw [bilinear_sum_eq, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]

theorem nonarch_triangle_sub {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N (b - a) ≤ r) : N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)

theorem nonarch_triangle_add {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N b ≤ r) : N (a + b) ≤ r :=
  (hN a b).trans (max_le ha hb)

theorem product_leq_one (a b : ℝ) (ha : a ≤ 1) (corollary_Q : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb corollary_Q zero_le_one).trans_eq (one_mul 1)

theorem auxiliary_function_properties (t θ : ℝ) (height_eq_one_when_in_ring : t < 1) (hθ : 0 < θ) (h_theta_le_bound : θ < 1) (height_of_finite_family_nonneg : 0 ≤ t) :
    0 < node_ceil_bound t θ ∧ node_ceil_bound t θ < 1 ∧ t ^ 2 ≤ node_ceil_bound t θ ∧ θ ≤ node_ceil_bound t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7 : θ ^ (1 / 7 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le h_theta_le_bound.le (by norm_num)
  have h_seven_ne_zero : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), h_theta_le_bound,
    height_of_finite_family_nonneg⟩
  unfold node_ceil_bound
  refine max_lt (max_lt ?_ h_theta_le_bound) height_eq_one_when_in_ring
  nlinarith [mul_le_mul_of_nonneg_left h7 height_of_finite_family_nonneg]

theorem derivation_identity_two_times {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * delta_ratio_over_lam D δ b = matrix_patch D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD : D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, derivative_ratio_valuation_dichotomy_main, h]
  unfold delta_ratio_over_lam delta_symbol_half symbol lam matrix_patch derivative_ratio_valuation_dichotomy_main
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp

theorem derivation_inverse_negation_valuation_exp_and_approximate_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pair_swap_involution_valuation_exp_and_approximate_derivation {F : Type} (b : Fin 4 → F) : swap_last_two (swap_last_two b) = b := by
  funext i; fin_cases i <;> rfl

theorem pair_swap_explicit {F : Type} (b : Fin 4 → F) :
    swap_last_two b 0 = b 2 ∧ swap_last_two b 1 = b 3 ∧ swap_last_two b 2 = b 0 ∧ swap_last_two b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem lam_negation_under_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) : lam D (swap_last_two b) = -lam D b := by
  have : swap_last_two b 1 / swap_last_two b 3 = (b 1 / b 3)⁻¹ := by
    simp only [pair_swap_explicit, inv_div]
  unfold lam
  rw [this, derivation_inverse_negation_valuation_exp_and_approximate_derivation D _ (div_ne_zero (hb 1) (hb 3))]

theorem max_valuation_explicit {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    norm_sup w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [norm_sup, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]

theorem negation_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U g : F) : matrix_patch D δ U (-g) + matrix_patch D δ U g = δ (-g) + δ g := by
  unfold matrix_patch; rw [map_neg]; ring

theorem convex_combination_at_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U : F) : matrix_patch D δ U (-1) = δ (-1) := by
  unfold matrix_patch; simp

theorem main_inequality_conjunction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : approximate_derivation_conditions N δ)
    (B : Fin 4 → F) (hs : ∑ i, B i = 0) (hB : ∀ i, B i ≠ 0) (hl : lam D B ≠ 0)
    (h2 : (2 : F) ≠ 0) (θ ω : ℝ) (height_eq_one_when_in_ring : N 2 < 1) (hθ : 0 < θ) (h_obtained_3 : θ < 1)
    (height_zero_one_bound : N (B 0) ≤ N (B 1)) (h13 : N (B 1) ≤ N (B 3)) (h23 : N (B 2) = N (B 3))
    (h_orthogonal_nilpotent : 0 ≤ ω) (hω : ω ^ 4 = N (B 0) / N (B 3) * (N (B 1) / N (B 3)))
    (g1 : θ ^ 2 ≤ N (B 1) / N (B 3))
    (g2 : N ((B 0 + B 1) / B 3) ≤ node_ceil_bound (N 2) θ * θ)
    (unit_valuation_of_u3 : ω * N (ratio_over_lam D B) ≤ node_ceil_bound (N 2) θ * θ)
    (analytic_zeta_polynomial_dependence_result : N (B 0 / B 1) ^ 2 * N (delta_ratio_over_lam D δ B) ^ 14 ≤ max (N 2 ^ 7) (N (B 0 / B 1) ^ 2))
    (integer_null_vector_existence_result : N (B 0) = N (B 1) → N (ratio_over_lam D B) < 1)
    (hz : ω * N (elliptic_curve_x_map D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ node_ceil_bound (N 2) θ * θ) :
    approximation_condition_weighted_triple_approximation N D δ B ω 1 (N 2) θ (node_ceil_bound (N 2) θ) ∧ approximation_condition_weighted_triple_approximation N D δ (swap_last_two B) 1 ω (N 2) θ (node_ceil_bound (N 2) θ) := by
  obtain ⟨transition_matrix_existence, from_membership, theorem_implies, h_nonneg_prod_3, h_theta_le_bound, height_of_finite_family_nonneg⟩ := auxiliary_function_properties (N 2) θ height_eq_one_when_in_ring hθ h_obtained_3 (N.nonneg 2)
  set t := N 2 with ht
  set κ := node_ceil_bound t θ with hκ
  obtain ⟨⟨h_delta_nonneg, hδ1, delta_derivation_bound⟩, hmul, bound_add_diophantine_approximation_bounds_7, u_le_u_sq, hinv, -, -⟩ := delta_derivation_comprehensive_bounds D N hN δ hδ
  have n0 : 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have etale_lifting_3 := hB 2
  have p_adic_instances := hB 3
  have h_kappa_theta_lt_one : κ * θ < 1 := (mul_lt_mul'' from_membership h_theta_le_bound transition_matrix_existence.le hθ.le).trans_eq (one_mul 1)
  have kappa_theta_le_one : κ * θ ≤ 1 := h_kappa_theta_lt_one.le
  have h_kappa_theta_nonneg : 0 ≤ κ * θ := by positivity
  set x0 := N (B 0) / N (B 3) with h_x0_def
  set x1 := N (B 1) / N (B 3) with h_weight_membership
  have hx0 : 0 ≤ x0 := by positivity
  have h_x_nonzero : x0 ≤ x1 := div_le_div_of_nonneg_right height_zero_one_bound n0.le
  have hx1 : x1 ≤ 1 := (div_le_one n0).2 h13
  have h_eval_eq : x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) h_orthogonal_nilpotent ?_
    rw [hω]
    have h3 : x0 ^ 3 ≤ x1 := (pow_le_of_le_one hx0 (h_x_nonzero.trans hx1) (by norm_num)).trans h_x_nonzero
    calc x0 ^ 4 = x0 * x0 ^ 3 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h3 hx0
  have h_x0_le_omega_sq : x0 ≤ ω ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0 ^ 2 = x0 * x0 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h_x_nonzero hx0
  have hα1 : N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ height_zero_one_bound (N.nonneg _)
  have h_mem_biunion : N (B 0 / B 1) * N (delta_ratio_over_lam D δ B) ≤ 1 := by
    have one_minus_s_sq : (N (B 0 / B 1) * N (delta_ratio_over_lam D δ B)) ^ 14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1) ^ 14 * N (delta_ratio_over_lam D δ B) ^ 14
          ≤ N (B 0 / B 1) ^ 2 * N (delta_ratio_over_lam D δ B) ^ 14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := analytic_zeta_polynomial_dependence_result
        _ ≤ 1 := max_le (pow_le_one₀ height_of_finite_family_nonneg height_eq_one_when_in_ring.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 one_minus_s_sq
  have hU : B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha : B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have boolean_component_weight : B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have h_val_bound_4 : derivative_ratio_valuation_dichotomy_main D (B 1 / B 3) = lam D B := rfl
  have h_mul_le_5 : D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← h_val_bound_4]; simp [derivative_ratio_valuation_dichotomy_main, h]
  have h_matrix_patch_zero : matrix_patch D δ (B 1 / B 3) (B 1 / B 3) = 0 := u_le_u_sq _ hU (by rwa [h_val_bound_4])
  have h_matrix_patch_eq : matrix_patch D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1 * (2 * delta_ratio_over_lam D δ B) := by
    rw [derivation_identity_two_times D δ B hB hl h2]; field_simp
  have norm_times_unit : N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have h_param_bound_3 : N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have norm_a_ne_zero : N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (height_zero_one_bound.trans h13) n0.le
  have h_family_bound : N ((B 0 + B 1) / B 3) ≤ 1 := g2.trans kappa_theta_le_one
  have hsum : B 0 + B 1 + B 2 + B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms : N (matrix_patch D δ (B 1 / B 3) ((B 0 + B 1) / B 3)) ≤ t := by
    have hsU : (B 0 + B 1) / B 3 = B 0 / B 1 * (B 1 / B 3) + B 1 / B 3 := by
      field_simp
    have e1 := bound_add_diophantine_approximation_bounds_7 (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key : matrix_patch D δ (B 1 / B 3) ((B 0 + B 1) / B 3) =
        (matrix_patch D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3) + B 1 / B 3) -
          matrix_patch D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) - matrix_patch D δ (B 1 / B 3) (B 1 / B 3)) +
        (matrix_patch D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) -
          B 0 / B 1 * matrix_patch D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3 * matrix_patch D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3 * matrix_patch D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1 + B 0 / B 1) * h_matrix_patch_zero
    rw [key]
    have h_w_lt_a : N (B 0 / B 1) * N (B 1 / B 3) ≤ 1 :=
      product_leq_one _ _ hα1 (N.nonneg _) (h_param_bound_3 ▸ hx1)
    refine nonarch_triangle_add N hN _ _ t (nonarch_triangle_add N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right height_of_finite_family_nonneg (max_le ?_ (h_param_bound_3 ▸ hx1)))
      rw [map_mul]; exact h_w_lt_a
    · exact e2.trans (mul_le_of_le_one_right height_of_finite_family_nonneg h_w_lt_a)
    · rw [h_matrix_patch_eq, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3) * (N (B 0 / B 1) * (N 2 * N (delta_ratio_over_lam D δ B)))
          = t * (N (B 1 / B 3) * (N (B 0 / B 1) * N (delta_ratio_over_lam D δ B))) := by rw [← ht]; ring
        _ ≤ t * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ height_of_finite_family_nonneg
          exact product_leq_one _ _ (h_param_bound_3 ▸ hx1) (by positivity) h_mem_biunion
        _ = t := mul_one t
  have alg_hom_result : N (matrix_patch D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs : B 2 / B 3 = -1 + -((B 0 + B 1) / B 3) := by
      have : B 2 = -(B 0 + B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := bound_add_diophantine_approximation_bounds_7 (B 1 / B 3) (-1) (-((B 0 + B 1) / B 3))
    have e2 := delta_derivation_bound ((B 0 + B 1) / B 3)
    have ratio_bilinear_derivation_difference := delta_derivation_bound 1
    have hm1 : N (δ (-1)) ≤ t := by
      refine nonarch_triangle_sub N hN (δ (-1) + δ 1) _ t ?_ ?_
      · simpa using ratio_bilinear_derivation_difference
      · rw [show δ (-1) - (δ (-1) + δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key : matrix_patch D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) =
        (matrix_patch D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) - matrix_patch D δ (B 1 / B 3) (-1) -
          matrix_patch D δ (B 1 / B 3) (-((B 0 + B 1) / B 3))) + δ (-1) +
        (δ (-((B 0 + B 1) / B 3)) + δ ((B 0 + B 1) / B 3)) -
        matrix_patch D δ (B 1 / B 3) ((B 0 + B 1) / B 3) := by
      rw [← negation_sum D δ (B 1 / B 3), convex_combination_at_neg_one]; ring
    rw [key, sub_eq_add_neg]
    refine nonarch_triangle_add N hN _ _ t
      (nonarch_triangle_add N hN _ _ t (nonarch_triangle_add N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right height_of_finite_family_nonneg (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact h_family_bound
    · exact e2.trans (mul_le_of_le_one_right height_of_finite_family_nonneg h_family_bound)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3 : N (3 : F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1 : F) + 2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl height_eq_one_when_in_ring.le)
  have reduction_coordinate_height_dichotomy : N (6 : F) ≤ t := by
    rw [show (6 : F) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right height_of_finite_family_nonneg h3
  have h7 : 1 ≤ N (7 : F) := by
    have h := hN 7 (-6)
    rw [show (7 : F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have h_iterate_growth : N (6 / 7 : F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨spectrum_map_comp, -, -, -⟩ := swap_and_transform_identities D δ B 1 hB hl
  obtain ⟨obtain_pair, h_exists_10⟩ := spectrum_map_comp hs
  have h_mem_3 : ∀ r, x0 * N (ratio_over_lam D B) ≤ r → N ((B 0 + B 1) / B 3) ≤ r →
      N (ratio_over_lam D (swap_last_two B)) ≤ r := by
    intro r h1 h2'
    rw [obtain_pair, add_div]
    refine nonarch_triangle_add N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0 + B 1) / B 2) = N ((B 0 + B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have exp_map_bound : N (ratio_over_lam D (swap_last_two B)) ≤ κ * θ :=
    h_mem_3 _ ((mul_le_mul_of_nonneg_right h_eval_eq (N.nonneg _)).trans unit_valuation_of_u3) g2
  have v_exp_map_bound : N (ratio_over_lam D (swap_last_two B)) < 1 := lt_of_le_of_lt exp_map_bound h_kappa_theta_lt_one
  have h_log_bound_19 : lam D (swap_last_two B) ≠ 0 := by
    rw [lam_negation_under_swap D B hB]; exact neg_ne_zero.2 hl
  have hBc : ∀ i, swap_last_two B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, unit_valuation_of_u3, hz, ?_, ?_⟩, ⟨h_log_bound_19, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨integer_null_vector_existence_result heq, ?_⟩
    have norm_eq_a : N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [norm_eq_a, one_mul] at h_mem_biunion
    rw [map_mul]; exact mul_le_of_le_one_right height_of_finite_family_nonneg h_mem_biunion
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, norm_times_unit, div_one]; exact alg_hom_result
    · exact unit_valuation_of_u3.trans (mul_le_mul_of_nonneg_left h_theta_le_bound.le transition_matrix_existence.le)
  · rw [one_mul]; exact exp_map_bound
  · have hif : (if N (swap_last_two B 0) < N (swap_last_two B 1) then (1 / 7 : F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, h_exists_10, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt : N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have mul_le_scaled_3 : (7 : F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have apply_bound_lemma : (1 / 7 : F) + 6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq mul_le_scaled_3]; norm_num
      have coordinate_satisfies_H : elliptic_curve_x_map D B 1 = elliptic_curve_x_map D B (1 / 7) + 6 / 7 * ratio_over_lam D B ^ 2 := by
        unfold elliptic_curve_x_map; linear_combination (-(ratio_over_lam D B ^ 2)) * apply_bound_lemma
      rw [coordinate_satisfies_H]
      calc x0 * N (elliptic_curve_x_map D B (1 / 7) + 6 / 7 * ratio_over_lam D B ^ 2)
          ≤ x0 * max (N (elliptic_curve_x_map D B (1 / 7))) (N (6 / 7 * ratio_over_lam D B ^ 2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0 * N (elliptic_curve_x_map D B (1 / 7))) (x0 * N (6 / 7 * ratio_over_lam D B ^ 2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ * θ := by
          refine max_le ((mul_le_mul_of_nonneg_right h_eval_eq (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0 * (N (6 / 7 : F) * N (ratio_over_lam D B) ^ 2) ≤ ω ^ 2 * (1 * N (ratio_over_lam D B) ^ 2) :=
                mul_le_mul h_x0_le_omega_sq (mul_le_mul_of_nonneg_right h_iterate_growth (by positivity))
                  (by positivity) (by positivity)
            _ = (ω * N (ratio_over_lam D B)) ^ 2 := by ring
            _ ≤ (κ * θ) ^ 2 := pow_le_pow_left₀ (by positivity) unit_valuation_of_u3 2
            _ ≤ κ * θ := pow_le_of_le_one h_kappa_theta_nonneg kappa_theta_le_one two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right h_eval_eq (N.nonneg _)).trans hz
  · intro _
    refine ⟨v_exp_map_bound, ?_⟩
    have hj := derivation_identity_two_times D δ (swap_last_two B) hBc h_log_bound_19 h2
    simp only [pair_swap_explicit] at hj
    rw [hj, map_div₀, norm_times_unit, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [h_val_bound_4])
    have h_etale_chart : D (B 2 / B 3) / derivative_ratio_valuation_dichotomy_main D (B 1 / B 3) = -(B 2 / B 3 * ratio_over_lam D (swap_last_two B)) := by
      simp only [ratio_over_lam, pair_swap_explicit, lam_negation_under_swap D B hB]
      rw [h_val_bound_4]; unfold derivative_ratio_valuation_dichotomy_main; field_simp
    rw [h_etale_chart, AbsoluteValue.map_neg, map_mul, norm_times_unit, one_mul] at e
    exact nonarch_triangle_sub N hN _ _ t alg_hom_result (e.trans (mul_le_of_le_one_right height_of_finite_family_nonneg v_exp_map_bound.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have norm_eq_a : N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [pair_swap_explicit]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, norm_eq_a, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [h_val_bound_4])
      have algebra_map_prod : D (B 0 / B 1) / derivative_ratio_valuation_dichotomy_main D (B 1 / B 3) = B 0 / B 1 * ratio_over_lam D B := by
        rw [h_val_bound_4]; simp only [ratio_over_lam]; unfold derivative_ratio_valuation_dichotomy_main; field_simp
      rw [algebra_map_prod, map_mul, norm_eq_a, one_mul] at e
      have hm : N (matrix_patch D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [h_matrix_patch_eq, map_mul, map_mul, norm_eq_a, one_mul]
        rw [norm_eq_a, one_mul] at h_mem_biunion
        exact mul_le_of_le_one_right height_of_finite_family_nonneg h_mem_biunion
      exact nonarch_triangle_sub N hN _ _ t hm (e.trans (mul_le_of_le_one_right height_of_finite_family_nonneg (integer_null_vector_existence_result heq').le))
    · rw [one_mul]
      have hx : x0 = x1 := by rw [h_x0_def, h_weight_membership, heq']
      have omega2_eq : ω ^ 2 = x1 := by
        have h4 : (ω ^ 2) ^ 2 = x1 ^ 2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have theta_le_omega : θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero h_orthogonal_nilpotent (by rw [omega2_eq]; exact g1)
      refine h_mem_3 _ ?_ (g2.trans (mul_le_mul_of_nonneg_left theta_le_omega transition_matrix_existence.le))
      calc x0 * N (ratio_over_lam D B) ≤ ω ^ 2 * N (ratio_over_lam D B) := mul_le_mul_of_nonneg_right h_x0_le_omega_sq (N.nonneg _)
        _ = ω * (ω * N (ratio_over_lam D B)) := by ring
        _ ≤ ω * (κ * θ) := mul_le_mul_of_nonneg_left unit_valuation_of_u3 h_orthogonal_nilpotent
        _ ≤ κ * ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h_orthogonal_nilpotent h_theta_le_bound.le) transition_matrix_existence.le

theorem nonarch_eq_norm_when_sum_small {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (m : ℝ) (hab : N a ≤ N b) (hs : N (a + b) < m) (hb : N b = m) : N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith

theorem valuation_sort_pairs {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ((sorted_index_map w u 0 = u 0 ∧ sorted_index_map w u 1 = u 1) ∨ (sorted_index_map w u 0 = u 1 ∧ sorted_index_map w u 1 = u 0)) ∧
    ((sorted_index_map w u 2 = u 2 ∧ sorted_index_map w u 3 = u 3) ∨ (sorted_index_map w u 2 = u 3 ∧ sorted_index_map w u 3 = u 2)) ∧
    w (sorted_index_map w u 0) ≤ w (sorted_index_map w u 1) ∧ w (sorted_index_map w u 2) ≤ w (sorted_index_map w u 3) := by
  unfold sorted_index_map
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]

theorem wt_properties_equal_valuation {F : Type} [Field F] (w : Valuation F Γ) (N : AbsoluteValue F ℝ)
    (h_beta_nat_multiple : ∀ g, N g = S_bound (w g)) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0)
    (hn : S_bound (norm_sup w T) = N (T 3)) (hn' : S_bound (norm_sup w (swap_last_two T)) = N (T 3))
    (h23 : N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3)) ∧
      wt w (swap_last_two T) = 1 := by
  have n0 : 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← h_beta_nat_multiple, pair_swap_explicit, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num

theorem omega_bound_from_product_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0) (t θ κ ω : ℝ) (height_of_finite_family_nonneg : 0 ≤ t)
    (hθ : 0 ≤ θ) (has_good_limit : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3)) (c : F)
    (hz : N (T 0 * T 1 * T 3 * elliptic_curve_x_map D T c ^ 4 / T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (elliptic_curve_x_map D T c) ≤ κ * θ := by
  have n0 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4 : (ω * N (elliptic_curve_x_map D T c)) ^ 4 ≤ (t * θ) ^ 4 := by
    have e : (ω * N (elliptic_curve_x_map D T c)) ^ 4 = N (T 0 * T 1 * T 3 * elliptic_curve_x_map D T c ^ 4 / T 2 ^ 3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t ^ 4 * θ ^ 4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right has_good_limit hθ)

theorem omega_bound_reversed_tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (N : AbsoluteValue F ℝ) (T : Fin 4 → F)
    (hT : ∀ i, T i ≠ 0) (hs : ∑ i, T i = 0) (hl : lam D T ≠ 0) (t θ κ ω : ℝ) (height_of_finite_family_nonneg : 0 ≤ t)
    (hθ : 0 ≤ θ) (has_good_limit : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3))
    (h_hecke_relation_exists : N (T 0) = N (T 1))
    (hz : N (swap_last_two T 0 * swap_last_two T 1 * swap_last_two T 3 *
      elliptic_curve_x_map D (swap_last_two T) (if N (swap_last_two T 0) < N (swap_last_two T 1) then 1 / 7 else 1) ^ 4 /
        swap_last_two T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (elliptic_curve_x_map D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ * θ := by
  have valuation_subring_integral_2 : N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have implies_chain_step : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h_hecke_relation_exists]; exact lt_irrefl _)))]
  simp only [pair_swap_explicit] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨spectrum_map_comp, -, -, -⟩ := swap_and_transform_identities D δ T 1 hT hl
  rw [(spectrum_map_comp hs).2] at hz
  refine omega_bound_from_product_inequality D N T hT t θ κ ω height_of_finite_family_nonneg hθ has_good_limit hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← h_hecke_relation_exists]
  field_simp

theorem char_zero_implies_two_ne_zero_valuation_exp_and_approximate_derivation (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at h

theorem lt_one_from_zero (Θ : Γ) (hΘ : Θ ≠ 0) (h_int_part_zero : valuation_int_part Θ = 0) (h1 : Θ < 1) : S_bound Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, specialized_chart_implication, -, -, -, -, -⟩ := properties_compilation
  have h_val_ge_one : valuation_int_part (1 : Γ) = 0 := by simp [valuation_int_part]; rfl
  by_contra hc
  have h_coeff_eq_9 : (1 : Γ) ≤ Θ :=
    specialized_chart_implication 1 Θ one_ne_zero hΘ (by rw [h_int_part_zero, h_val_ge_one]) (by rw [val_one_eq_one_valuation_exp_and_approximate_derivation]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt h_coeff_eq_9 h1) (lt_irrefl _)

theorem main_result_algebraically_closed (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (L Θ : Γ)
    (hN : bounded_height_framework.valuation_geometric_conditions.def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : bounded_height_framework.valuation_geometric_conditions.def_upper_bound_property u S Θ) :
    S_bound (S.base_valuation 2) < 1 ∧ 0 < Real.sqrt (S_bound Θ) ∧ (Real.sqrt (S_bound Θ) < 1 ∧ 0 < S_bound (S.base_valuation 2)) ∧
    node_ceil_bound (S_bound (S.base_valuation 2)) (Real.sqrt (S_bound Θ)) < 1 ∧
    ∀ b ∈ [sorted_index_map S.base_valuation u, swap_last_two (sorted_index_map S.base_valuation u)],
      S_bound (S.base_valuation (b 0)) ≤ S_bound (S.base_valuation (b 1)) ∧ S_bound (S.base_valuation (b 2)) ≤ S_bound (S.base_valuation (b 3)) ∧
      approximation_condition_weighted_triple_approximation (fun g => S_bound (S.base_valuation g)) D S.δ0 b (wt S.base_valuation b) (wt S.base_valuation (swap_last_two b)) (S_bound (S.base_valuation 2))
        (Real.sqrt (S_bound Θ)) (node_ceil_bound (S_bound (S.base_valuation 2)) (Real.sqrt (S_bound Θ))) := by
  obtain ⟨h_first_obtained, -, h_tuple_snd, h_bounded_dependence_3, mono_property, hmono, -, h_remaining_3, -, h_extra_9, -, h_monotone_property, h_mono_prop, h_g_mono, -⟩ :=
    properties_compilation
  obtain ⟨N, norm_eq_a, h_beta_nat_multiple⟩ := h_monotone_property F S.base_valuation
  have h_sum_elim_eq : (fun g => S_bound (S.base_valuation g)) = ⇑N := funext fun g => (h_beta_nat_multiple g).symm
  have hδ : approximate_derivation_conditions N S.δ0 := by have h := h_mono_prop F S.base_valuation S.δ0 S.alpha_idempotent_on_projection; rwa [h_sum_elim_eq] at h
  have hle : ∀ g h : F, S.base_valuation g ≤ S.base_valuation h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [h_beta_nat_multiple, h_beta_nat_multiple]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg : g = 0
    · rw [hg, map_zero]; simp
    by_cases hh : h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact h_extra_9 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.valuation_int_zero, S.valuation_int_zero]) (by rw [← h_beta_nat_multiple, ← h_beta_nat_multiple]; exact hgh)
  have hlt : ∀ g h : F, S.base_valuation g < S.base_valuation h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv : ∀ g h : F, S.base_valuation g = S.base_valuation h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have h_j_bound_2 : S.base_valuation 2 < 1 := by simpa using S.small
  obtain ⟨l_pos, -, h_cast_nonneg_3, obtain_fourth_component, mf_height_exponent_bound, h_identity_fixes_period, -⟩ := hN
  obtain ⟨is_homogeneous, h_second_witness, h_level2_nonvanishing, h_last_8⟩ := h_identity_fixes_period
  have height_eq_one_when_in_ring : N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd h_j_bound_2 (not_lt.2 h')
  have h_weight_positive : 0 < S_bound Θ := lt_of_le_of_ne (h_bounded_dependence_3 Θ) (fun h => h_cast_nonneg_3 ((mono_property Θ).1 h.symm))
  have hθ : 0 < Real.sqrt (S_bound Θ) := Real.sqrt_pos.2 h_weight_positive
  have h_sqrt_sq : Real.sqrt (S_bound Θ) ^ 2 = S_bound Θ := Real.sq_sqrt (h_bounded_dependence_3 Θ)
  have h_obtained_3 : Real.sqrt (S_bound Θ) < 1 :=
    (Real.sqrt_lt_sqrt (h_bounded_dependence_3 Θ) (lt_one_from_zero Θ h_cast_nonneg_3 obtain_fourth_component mf_height_exponent_bound)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (S_bound Θ) with h_gaussian_diff
  obtain ⟨transition_matrix_existence, from_membership, theorem_implies, h_nonneg_prod_3, h_theta_le_bound, height_of_finite_family_nonneg⟩ := auxiliary_function_properties (N 2) θ height_eq_one_when_in_ring hθ h_obtained_3 (N.nonneg 2)
  have has_good_limit : N 2 ≤ node_ceil_bound (N 2) θ := le_max_right _ _
  have h_9 : (2 : F) ≠ 0 := char_zero_implies_two_ne_zero_valuation_exp_and_approximate_derivation K F
  simp only [← h_beta_nat_multiple]
  refine ⟨height_eq_one_when_in_ring, hθ, ⟨h_obtained_3, N.pos h_9⟩, from_membership, ?_⟩
  obtain ⟨zero_one_in_off_diag, h_val_bound_3, h_valuation_sort, h_valuation_pair⟩ := valuation_sort_pairs S.base_valuation u
  set B := sorted_index_map S.base_valuation u with h_l1_norm_height
  have h_multiset_product : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have h_b_stable : ∀ i, B i ≠ 0 := fun i => hu.ne _
  have sum_zero_eq : B 0 + B 1 = u 0 + u 1 := by
    rcases zero_one_in_off_diag with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have b_sum_eq_u_sum : B 2 + B 3 = u 2 + u 3 := by
    rcases h_val_bound_3 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have card_eq_sum_dep : ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination sum_zero_eq + b_sum_eq_u_sum + h_multiset_product
  have h_sum_nonzero : B 0 + B 1 ≠ 0 := sum_zero_eq ▸ hu.off 0 1 (by decide)
  have b23_ne_zero : B 2 + B 3 ≠ 0 := b_sum_eq_u_sum ▸ hu.off 2 3 (by decide)
  have norm_sup_eq : norm_sup S.base_valuation B = norm_sup S.base_valuation u := by
    rw [max_valuation_explicit, max_valuation_explicit]
    rcases zero_one_in_off_diag with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases h_val_bound_3 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have h_val_inv : norm_sup S.base_valuation (swap_last_two B) = norm_sup S.base_valuation B := by
    rw [max_valuation_explicit, max_valuation_explicit]; simp only [pair_swap_explicit]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := h_g_mono F S.base_valuation u
  have h_sieve_eq : S_bound (norm_sup S.base_valuation u) = N (u k) := by rw [hk, ← h_beta_nat_multiple]
  have b_le_approximation : ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← norm_sup_eq]; exact (h_g_mono F S.base_valuation B).2 j)
  have quad_eq_three_q : N (B 0 + B 1) < N (u k) := by
    rw [sum_zero_eq]; exact (hlt _ _).1 (hk ▸ h_second_witness)
  have h_s2_le : N (B 2 + B 3) < N (u k) := by
    rw [b_sum_eq_u_sum, show u 2 + u 3 = -(u 0 + u 1) by linear_combination h_multiset_product,
      AbsoluteValue.map_neg, ← sum_zero_eq]
    exact quad_eq_three_q
  have pp_bound : N (B 0) ≤ N (B 1) := (hle _ _).1 h_valuation_sort
  have abs_sum_bound : N (B 2) ≤ N (B 3) := (hle _ _).1 h_valuation_pair
  have valuation_bound_17 : lam D B ≠ 0 := fun h => l_pos (by rw [← is_homogeneous, h, map_zero])
  obtain ⟨h_z_nonneg, -⟩ := morphism_evaluation_at_points
  have hz_property : S_bound (def_case_split_term D S.base_valuation u) ≤ N 2 ^ 4 * θ ^ 4 := by
    have h := hmono _ _ h_z_nonneg
    rw [h_first_obtained, h_tuple_snd, h_tuple_snd, ← h_beta_nat_multiple, ← h_sqrt_sq] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold def_case_split_term at hz_property
  have h_abs_m_bound : N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← h_sieve_eq, ← norm_sup_eq, max_valuation_explicit, h_remaining_3, h_remaining_3, h_remaining_3, ← h_beta_nat_multiple, ← h_beta_nat_multiple, ← h_beta_nat_multiple, ← h_beta_nat_multiple]
  have h_lam_ne_zero : lam D (swap_last_two B) ≠ 0 := by
    rw [lam_negation_under_swap D B h_b_stable]; exact neg_ne_zero.2 valuation_bound_17
  have h_smooth_number_ne_zero : ∀ i, swap_last_two B i ≠ 0 := by
    intro i; fin_cases i
    exacts [h_b_stable 2, h_b_stable 3, h_b_stable 0, h_b_stable 1]
  have smooth_sum_zero : ∑ i, swap_last_two B i = 0 := by
    rw [Fin.sum_univ_four] at card_eq_sum_dep ⊢
    simp only [pair_swap_explicit]
    linear_combination card_eq_sum_dep
  have hmem : ∀ b, b ∈ [B, swap_last_two B] → b = B ∨ b = swap_last_two B := by
    intro b hb; simpa using hb
  by_cases hc : N (B 3) = N (u k)
  ·
    have h23 : N (B 2) = N (B 3) := nonarch_eq_norm_when_sum_small N norm_eq_a (B 2) (B 3) _ abs_sum_bound h_s2_le hc
    have ratio_maps_to_one : S.base_valuation (u 2) = S.base_valuation (u 3) := by
      rw [heqv]
      rcases h_val_bound_3 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true ratio_maps_to_one))] at hz_property
    have hn : S_bound (norm_sup S.base_valuation B) = N (B 3) := by rw [norm_sup_eq, h_sieve_eq, hc]
    have hn' : S_bound (norm_sup S.base_valuation (swap_last_two B)) = N (B 3) := by rw [h_val_inv, hn]
    obtain ⟨h_orthogonal_nilpotent, hω, hwc⟩ := wt_properties_equal_valuation S.base_valuation N h_beta_nat_multiple B h_b_stable hn hn' h23
    have hz := omega_bound_from_product_inequality D N B h_b_stable (N 2) θ _ _ height_of_finite_family_nonneg hθ.le has_good_limit hω h23 _
      (by unfold def_weighted_product_term at hz_property; simp only [← h_beta_nat_multiple, hlt] at hz_property; exact hz_property)
    have h3 : S.base_valuation (B 3) = norm_sup S.base_valuation B :=
      le_antisymm ((h_g_mono F S.base_valuation B).2 3) (by rw [norm_sup_eq, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, unit_valuation_of_u3, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, -⟩ :=
      valuation_conjunction_main D S.base_valuation S.δ0 B Θ h_b_stable h_sum_nonzero valuation_bound_17 h_j_bound_2 h_cast_nonneg_3 mf_height_exponent_bound h_9 h_valuation_sort h3 h_level2_nonvanishing obtain_fourth_component
    simp only [← h_beta_nat_multiple] at g1 g2 unit_valuation_of_u3 analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
    have construction_bound := main_inequality_conjunction D N norm_eq_a S.δ0 hδ B card_eq_sum_dep h_b_stable valuation_bound_17 h_9 θ (wt S.base_valuation B) height_eq_one_when_in_ring hθ h_obtained_3
      pp_bound (hc ▸ b_le_approximation 1) h23 h_orthogonal_nilpotent hω g1 g2 unit_valuation_of_u3 analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨pp_bound, abs_sum_bound, by rw [hwc]; exact construction_bound.1⟩
    · exact ⟨abs_sum_bound, pp_bound, by rw [pair_swap_involution_valuation_exp_and_approximate_derivation, hwc]; exact construction_bound.2⟩
  ·
    have norm_eq_3 : N (B 1) = N (u k) := by
      have exponential_inverse_for_level_two : N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [h_abs_m_bound, max_eq_right abs_sum_bound, max_eq_right (le_max_of_le_left pp_bound)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [exponential_inverse_for_level_two, h]
      · exact absurd (exponential_inverse_for_level_two.trans h).symm hc
    have height_zero_one_bound : N (B 0) = N (B 1) := nonarch_eq_norm_when_sum_small N norm_eq_a (B 0) (B 1) _ pp_bound quad_eq_three_q norm_eq_3
    set T := swap_last_two B with h_poly_ideal
    have h_norm_eq_2 : N (T 2) = N (T 3) := height_zero_one_bound
    have hn : S_bound (norm_sup S.base_valuation T) = N (T 3) := by rw [h_val_inv, norm_sup_eq, h_sieve_eq]; exact norm_eq_3.symm
    have hn' : S_bound (norm_sup S.base_valuation (swap_last_two T)) = N (T 3) := by
      rw [pair_swap_involution_valuation_exp_and_approximate_derivation, norm_sup_eq, h_sieve_eq]; exact norm_eq_3.symm
    obtain ⟨h_orthogonal_nilpotent, hω, hwc⟩ := wt_properties_equal_valuation S.base_valuation N h_beta_nat_multiple T h_smooth_number_ne_zero hn hn' h_norm_eq_2
    rw [pair_swap_involution_valuation_exp_and_approximate_derivation] at hwc
    have hz : wt S.base_valuation T * N (elliptic_curve_x_map D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        node_ceil_bound (N 2) θ * θ := by
      by_cases ratio_maps_to_one : S.base_valuation (u 2) = S.base_valuation (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true ratio_maps_to_one))] at hz_property
        have h_hecke_relation_exists : N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at ratio_maps_to_one
          rcases h_val_bound_3 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact ratio_maps_to_one
          · rw [h2, h3]; exact ratio_maps_to_one.symm
        have e : sorted_index_map S.base_valuation u = swap_last_two T := (pair_swap_involution_valuation_exp_and_approximate_derivation B).symm
        rw [e] at hz_property
        unfold def_weighted_product_term at hz_property
        simp only [← h_beta_nat_multiple, hlt] at hz_property
        exact omega_bound_reversed_tuple D S.δ0 N T h_smooth_number_ne_zero smooth_sum_zero h_lam_ne_zero (N 2) θ _ _ height_of_finite_family_nonneg hθ.le has_good_limit hω
          h_norm_eq_2 h_hecke_relation_exists hz_property
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false ratio_maps_to_one))] at hz_property
        unfold def_weighted_product_term at hz_property
        simp only [← h_beta_nat_multiple, hlt] at hz_property
        exact omega_bound_from_product_inequality D N T h_smooth_number_ne_zero (N 2) θ _ _ height_of_finite_family_nonneg hθ.le has_good_limit hω h_norm_eq_2 _ hz_property
    have h3 : S.base_valuation (T 3) = norm_sup S.base_valuation T :=
      le_antisymm ((h_g_mono F S.base_valuation T).2 3)
        (by rw [h_val_inv, norm_sup_eq, hk]; exact (hle _ _).2 norm_eq_3.ge)
    obtain ⟨g1, g2, unit_valuation_of_u3, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, -⟩ :=
      valuation_conjunction_main D S.base_valuation S.δ0 T Θ h_smooth_number_ne_zero b23_ne_zero h_lam_ne_zero h_j_bound_2 h_cast_nonneg_3 mf_height_exponent_bound h_9 h_valuation_pair h3 h_last_8 obtain_fourth_component
    simp only [← h_beta_nat_multiple] at g1 g2 unit_valuation_of_u3 analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
    have construction_bound := main_inequality_conjunction D N norm_eq_a S.δ0 hδ T smooth_sum_zero h_smooth_number_ne_zero h_lam_ne_zero h_9 θ (wt S.base_valuation T) height_eq_one_when_in_ring hθ
      h_obtained_3 abs_sum_bound ((b_le_approximation 3).trans norm_eq_3.ge) h_norm_eq_2 h_orthogonal_nilpotent hω g1 g2 unit_valuation_of_u3 analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result hz
    rw [pair_swap_involution_valuation_exp_and_approximate_derivation] at construction_bound
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨pp_bound, abs_sum_bound, by rw [hwc]; exact construction_bound.2⟩
    · exact ⟨abs_sum_bound, pp_bound, by rw [pair_swap_involution_valuation_exp_and_approximate_derivation, hwc]; exact construction_bound.1⟩

theorem multiplicative_valuation_exp_and_approximate_derivation (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [valuation_int_part, ← WithZero.coe_mul]
  ring

theorem valuation_order_preserves {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (x y : F) (h : S.base_valuation x < S.base_valuation y) : S_bound (S.base_valuation x) < S_bound (S.base_valuation y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := properties_compilation
  have hy : S.base_valuation y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx : S.base_valuation x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.valuation_int_zero, S.valuation_int_zero]) hc) (not_le.2 h)

theorem eq_common_valuation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hb : ∀ i, w (b i) = m) : norm_sup w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))

theorem wt_eq_one_equal_valuation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hm : m ≠ 0) (hb : ∀ i, w (b i) = m) : wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := properties_compilation
  have hpos : 0 < S_bound m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, eq_common_valuation w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'

theorem lam_reversed_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (swap_last_two u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3 * (u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1 : swap_last_two u 1 = u 3 := rfl
  have ratio_bilinear_derivation_difference : swap_last_two u 3 = u 1 := rfl
  simp only [lam, derivative_ratio_valuation_dichotomy_main]
  rw [e1, ratio_bilinear_derivation_difference]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h

theorem all_equal_valuation_from_sum_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0)
    (height_zero_one_bound : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u) (hM : row_op_closed_property u S) : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u := by
  have h23 : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact height_zero_one_bound
  have pair : ∀ a b : F, S.base_valuation (a + b) < norm_sup S.base_valuation u → S.base_valuation a = norm_sup S.base_valuation u →
      S.base_valuation b = norm_sup S.base_valuation u := by
    intro a b hab ha
    have e : b = (a + b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra kernel_nonzero_3
  push Not at kernel_nonzero_3
  obtain ⟨k, hk⟩ := kernel_nonzero_3
  have key : (S.base_valuation (u 0) = norm_sup S.base_valuation u ∨ S.base_valuation (u 1) = norm_sup S.base_valuation u) →
      (S.base_valuation (u 2) = norm_sup S.base_valuation u ∨ S.base_valuation (u 3) = norm_sup S.base_valuation u) → False := by
    intro h1 h2
    have a0 : S.base_valuation (u 0) = norm_sup S.base_valuation u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1 : S.base_valuation (u 1) = norm_sup S.base_valuation u := pair _ _ height_zero_one_bound a0
    have a2 : S.base_valuation (u 2) = norm_sup S.base_valuation u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3 : S.base_valuation (u 3) = norm_sup S.base_valuation u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc : ∃ c : K, S.base_valuation (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have quadratic_form_real_part_nonnegativity : norm_sup S.base_valuation u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt : ∀ x : F, S.base_valuation x < norm_sup S.base_valuation u → S.base_valuation (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm quadratic_form_real_part_nonnegativity))]
    exact hx
  by_cases hjn : S.base_valuation (u j) = norm_sup S.base_valuation u
  · by_cases hij : j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum : S.base_valuation (u j + u i) < norm_sup S.base_valuation u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact height_zero_one_bound
          | exact h23
          | (rw [add_comm]; exact height_zero_one_bound)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e : u j / u i - algebraMap K F (-1) = (u j + u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ j))
      hjn)

theorem valuation_properties_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (δ : F → F) (b : Fin 4 → F) (m : Γ) (hm : m ≠ 0)
    (hb : ∀ i, S.base_valuation (b i) = m) :
    valuation_int_part (def_delta_weighted_term D S.base_valuation δ b) = 0 ∧ S_bound (def_delta_weighted_term D S.base_valuation δ b) = S_bound (S.base_valuation (linear_expression D δ b 0)) ^ 4 := by
  obtain ⟨hmul, log_height_division_bound, house_pow_le_pow_house, hnn, hz, -⟩ := properties_compilation
  have hpos : 0 < S_bound m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc : ¬ S.base_valuation (b 0) < S.base_valuation (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := eq_common_valuation S.base_valuation b m hb
  refine ⟨?_, ?_⟩
  · unfold def_delta_weighted_term
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.valuation_int_zero _
  · unfold def_delta_weighted_term
    rw [if_neg hc, hnA, log_height_division_bound, house_pow_le_pow_house, map_mul, map_mul, map_pow, hmul, hmul, house_pow_le_pow_house, hb 0, hb 1]
    field_simp

theorem derivation_bound_inequality (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (L Θ : Γ)
    (hN : bounded_height_framework.valuation_geometric_conditions.def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : bounded_height_framework.valuation_geometric_conditions.def_upper_bound_property u S Θ) :
    row_op_closed_property u S → S.base_valuation 2 ^ 4 * Θ ^ 2 ≤ def_max_delta_term D S.base_valuation S.δ0 u := by
  intro hM
  have valuation_bound_submodule_2 := hN
  obtain ⟨-, -, h_cast_nonneg_3, obtain_fourth_component, mf_height_exponent_bound, ⟨-, height_zero_one_bound, h_level2_nonvanishing, -⟩, -⟩ := valuation_bound_submodule_2
  obtain ⟨hmul, -, house_pow_le_pow_house, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := properties_compilation
  obtain ⟨denominator_clearing_condition_def, hna, norm_times_unit⟩ := habs F S.base_valuation
  have cubic_diophantine_bound_for_helper_fn := all_equal_valuation_from_sum_condition S u hu.eq hu.ne height_zero_one_bound hM
  have h_eval_zero_2 : ∀ i, S.base_valuation (swap_last_two u i) = norm_sup S.base_valuation u := by
    intro i
    fin_cases i <;> simp [swap_last_two, cubic_diophantine_bound_for_helper_fn]
  have sorted_index_id : sorted_index_map S.base_valuation u = u := by simp [sorted_index_map, cubic_diophantine_bound_for_helper_fn]
  have h_fixed_pt : sorted_index_map S.base_valuation (swap_last_two u) = swap_last_two u := by simp [sorted_index_map, h_eval_zero_2]
  have quadratic_form_real_part_nonnegativity : norm_sup S.base_valuation u ≠ 0 := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨height_eq_one_when_in_ring, h_siegel_exists, h_obtained_3, h_kappa_ge_one, hb⟩ := main_result_algebraically_closed K F D u hu S L Θ hN morphism_evaluation_at_points
  rw [sorted_index_id] at hb h_level2_nonvanishing
  obtain ⟨-, -, cover_by_balls⟩ := hb u (by simp)
  obtain ⟨-, -, h_pair_3⟩ := hb (swap_last_two u) (by simp)
  rw [wt_eq_one_equal_valuation S.base_valuation u _ quadratic_form_real_part_nonnegativity cubic_diophantine_bound_for_helper_fn] at cover_by_balls
  rw [wt_eq_one_equal_valuation S.base_valuation (swap_last_two u) _ quadratic_form_real_part_nonnegativity h_eval_zero_2] at h_pair_3
  obtain ⟨is_homogeneous, htA, -, -, -⟩ := cover_by_balls
  obtain ⟨-, gamma_inv_in_a, reverse_direction, -, -⟩ := h_pair_3
  have hc' : ¬ S_bound (S.base_valuation (swap_last_two u 0)) < S_bound (S.base_valuation (swap_last_two u 1)) := by
    rw [h_eval_zero_2, h_eval_zero_2]
    exact lt_irrefl _
  simp only [one_mul] at htA gamma_inv_in_a reverse_direction
  rw [if_neg hc'] at reverse_direction
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, bilinear_sum_eq⟩ := valuation_conjunction_main D S.base_valuation S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    is_homogeneous h2 h_cast_nonneg_3 mf_height_exponent_bound (char_zero_implies_two_ne_zero_valuation_exp_and_approximate_derivation K F) (by rw [cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn]) (cubic_diophantine_bound_for_helper_fn 3) h_level2_nonvanishing obtain_fourth_component
  have h_sieve_eq : S_bound (norm_sup S.base_valuation u) ≠ 0 := fun h => quadratic_form_real_part_nonnegativity ((hz _).1 h)
  have valuation_order_result := bilinear_sum_eq (valuation_order_preserves S _ _ (by rw [cubic_diophantine_bound_for_helper_fn 1]; exact height_zero_one_bound))
  rw [cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 3, div_self h_sieve_eq, Real.sqrt_one, mul_one] at valuation_order_result
  have h_delta_bound_11 : approximate_derivation_conditions denominator_clearing_condition_def S.δ0 := by
    have h := hap F S.base_valuation S.δ0 S.alpha_idempotent_on_projection
    rwa [show (fun g => S_bound (S.base_valuation g)) = ⇑denominator_clearing_condition_def from funext fun g => (norm_times_unit g).symm] at h
  have hD := nonarchimedean_bound_for_quadruple D denominator_clearing_condition_def hna S.δ0 h_delta_bound_11 u hu.eq hu.ne (fun i => by rw [norm_times_unit, norm_times_unit, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn])
    is_homogeneous
  simp only [← norm_times_unit] at htA gamma_inv_in_a reverse_direction hsG valuation_order_result h_obtained_3 h_kappa_ge_one height_eq_one_when_in_ring
  set θ := Real.sqrt (S_bound Θ) with h_theta_def
  set κ := node_ceil_bound (denominator_clearing_condition_def 2) θ with kappa_def
  have h_nonneg_expression : 0 ≤ κ := le_trans h_siegel_exists.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have height_of_finite_family_nonneg : 0 < denominator_clearing_condition_def 2 := h_obtained_3.2
  have h_theta_le_bound : θ < 1 := h_obtained_3.1
  have kappa_theta_bound : κ * θ < 1 := by nlinarith
  have h_lt_3 : κ * θ < θ := by nlinarith
  have hneg : ∀ x, denominator_clearing_condition_def (-x) = denominator_clearing_condition_def x := fun x => AbsoluteValue.map_neg denominator_clearing_condition_def x
  have hsub : ∀ x y r, denominator_clearing_condition_def x ≤ r → denominator_clearing_condition_def y ≤ r → denominator_clearing_condition_def (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have h_subst_eq_rename : ∀ x y r, denominator_clearing_condition_def x < r → denominator_clearing_condition_def y < r → denominator_clearing_condition_def (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have iterated_deriv_eq : denominator_clearing_condition_def (D (ratio_over_lam D (swap_last_two u)) / lam D u) ≤ κ * θ := by
    have e : D (ratio_over_lam D (swap_last_two u)) / lam D u =
        -(elliptic_curve_x_map D (swap_last_two u) 1 - ratio_over_lam D (swap_last_two u) - ratio_over_lam D (swap_last_two u) ^ 2) := by
      rw [elliptic_curve_x_map, lam_reversed_negation D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ reverse_direction gamma_inv_in_a) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [denominator_clearing_condition_def.nonneg (ratio_over_lam D (swap_last_two u))]
  have hU : denominator_clearing_condition_def (u 1 / u 3) = 1 := by
    rw [map_div₀, norm_times_unit, norm_times_unit, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, div_self h_sieve_eq]
  have hc1 : denominator_clearing_condition_def (1 + ratio_over_lam D u + ratio_over_lam D (swap_last_two u)) = 1 := by
    have h_valuation_bound_10 : denominator_clearing_condition_def (ratio_over_lam D u + ratio_over_lam D (swap_last_two u)) < denominator_clearing_condition_def 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA gamma_inv_in_a)) kappa_theta_bound
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg h_valuation_bound_10 hna, AbsoluteValue.map_one]
  set Y := linear_expression D S.δ0 u 0 with h_y_def_2
  set Y' := linear_expression D S.δ0 (swap_last_two u) 0 with h_def_y
  set M := matrix_patch D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3) with matrix_def_proof
  have hY : denominator_clearing_condition_def 2 * θ ≤ max (denominator_clearing_condition_def Y) (denominator_clearing_condition_def Y') := by
    by_contra hcon
    push Not at hcon
    have h_r_bound_le_qy := lt_of_le_of_lt (le_max_left _ _) hcon
    have h_bound_plus_kappa := lt_of_le_of_lt (le_max_right _ _) hcon
    have e : (1 + ratio_over_lam D u + ratio_over_lam D (swap_last_two u)) * M =
        u 1 / u 3 * Y - Y' - (u 0 + u 1) / u 3 * (Y + Y') -
          (u 1 / u 3 * Y - Y' - (1 + ratio_over_lam D u + ratio_over_lam D (swap_last_two u)) * M -
            (u 0 + u 1) / u 3 * (Y + Y')) := by ring
    have hlt : denominator_clearing_condition_def ((1 + ratio_over_lam D u + ratio_over_lam D (swap_last_two u)) * M) < denominator_clearing_condition_def 2 * θ := by
      rw [e]
      refine h_subst_eq_rename _ _ _ (h_subst_eq_rename _ _ _ (h_subst_eq_rename _ _ _ ?_ h_bound_plus_kappa) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact h_r_bound_le_qy
      · rw [AbsoluteValue.map_mul]
        have h3 : denominator_clearing_condition_def (Y + Y') < denominator_clearing_condition_def 2 * θ := (hna _ _).trans_lt (max_lt h_r_bound_le_qy h_bound_plus_kappa)
        have hs1 : denominator_clearing_condition_def ((u 0 + u 1) / u 3) ≤ 1 := hsG.trans kappa_theta_bound.le
        calc _ ≤ 1 * denominator_clearing_condition_def (Y + Y') := mul_le_mul_of_nonneg_right hs1 (denominator_clearing_condition_def.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ height_of_finite_family_nonneg)
        exact (max_le (max_le htA gamma_inv_in_a) (max_le hsG iterated_deriv_eq)).trans_lt h_lt_3
    rw [AbsoluteValue.map_mul, hc1, one_mul, valuation_order_result] at hlt
    exact lt_irrefl _ hlt
  have h_y_le_u_sq := valuation_properties_2 D S S.δ0 u _ quadratic_form_real_part_nonnegativity cubic_diophantine_bound_for_helper_fn
  have hya := valuation_properties_2 D S S.δ0 (swap_last_two u) _ quadratic_form_real_part_nonnegativity h_eval_zero_2
  have h_eval_pair : def_max_delta_term D S.base_valuation S.δ0 u = max (def_delta_weighted_term D S.base_valuation S.δ0 u) (def_delta_weighted_term D S.base_valuation S.δ0 (swap_last_two u)) := by
    simp only [def_max_delta_term, def_delta_applied_term, sorted_index_id, h_fixed_pt]
  have valuation_subring_integral_2 : 0 ≤ denominator_clearing_condition_def 2 * θ := mul_nonneg height_of_finite_family_nonneg.le h_siegel_exists.le
  have denom_clearing_bound : (denominator_clearing_condition_def 2 * θ) ^ 4 ≤ S_bound (def_max_delta_term D S.base_valuation S.δ0 u) := by
    rw [h_eval_pair, hmax, h_y_le_u_sq.2, hya.2, ← norm_times_unit, ← norm_times_unit]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ valuation_subring_integral_2 h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ valuation_subring_integral_2 h 4).trans (le_max_right _ _)
  have bounded_dep_iterated : S_bound (S.base_valuation 2 ^ 4 * Θ ^ 2) = (denominator_clearing_condition_def 2 * θ) ^ 4 := by
    rw [hmul, house_pow_le_pow_house, house_pow_le_pow_house, ← norm_times_unit, mul_pow, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, h_theta_def,
      Real.sq_sqrt (hnn Θ)]
  have h_pos_pow : 0 < (denominator_clearing_condition_def 2 * θ) ^ 4 := pow_pos (mul_pos height_of_finite_family_nonneg h_siegel_exists) 4
  have l_pos : S.base_valuation 2 ^ 4 * Θ ^ 2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at bounded_dep_iterated
    linarith
  have r_nonneg : def_max_delta_term D S.base_valuation S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at denom_clearing_bound
    linarith
  have valuation_int_zero_3 : valuation_int_part (S.base_valuation 2 ^ 4 * Θ ^ 2) = 0 := by
    have h_pow_le_pow_6 : S.base_valuation 2 ^ 4 ≠ 0 := left_ne_zero_of_mul l_pos
    rw [multiplicative_valuation_exp_and_approximate_derivation _ _ h_pow_le_pow_6 (pow_ne_zero _ h_cast_nonneg_3), ← map_pow, S.valuation_int_zero, pow_two,
      multiplicative_valuation_exp_and_approximate_derivation _ _ h_cast_nonneg_3 h_cast_nonneg_3, obtain_fourth_component]
    rfl
  have valuation_is_zero_2 : valuation_int_part (def_max_delta_term D S.base_valuation S.δ0 u) = 0 := by
    rw [h_eval_pair]
    rcases max_choice (def_delta_weighted_term D S.base_valuation S.δ0 u) (def_delta_weighted_term D S.base_valuation S.δ0 (swap_last_two u)) with h | h <;> rw [h]
    · exact h_y_le_u_sq.1
    · exact hya.1
  exact hle _ _ l_pos r_nonneg (by rw [valuation_int_zero_3, valuation_is_zero_2]) (bounded_dep_iterated ▸ denom_clearing_bound)

theorem nonarchimedean_max_swap {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x x0 ε : F) (ω M : ℝ) (hω : 0 ≤ ω) (hε : N ε = 1) (h : ω * N (x - ε * x0) ≤ M) :
    max (ω * N x) M = max (ω * N x0) M := by
  have h0 : N (ε * x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1 : N x ≤ max (N (x - ε * x0)) (N x0) := by
    have := hN (x - ε * x0) (ε * x0)
    rwa [sub_add_cancel, h0] at this
  have h2 : N x0 ≤ max (N (x - ε * x0)) (N x) := by
    have := hN (ε * x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)

theorem nonarchimedean_N7_eq_one {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N 7 = 1 := by
  have z_sub_x_ne_zero : N 8 < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1 : (7 : F) + -8 = -1 := by norm_num
  have e2 : (8 : F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le z_sub_x_ne_zero.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem nonarchimedean_one_plus_x_valuation_exp_and_approximate_derivation {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x : F) (hx : N x < 1) : N (1 + x) = 1 := by
  have ha := hN (1 + x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem real_chain_inequality_2 (e X t θ κ ω M : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (he : e ≤ t * X) (hX : ω * X ≤ κ * θ) (hM : t * θ ≤ M) : ω * e ≤ κ * M := by
  calc ω * e ≤ ω * (t * X) := mul_le_mul_of_nonneg_left he hω
    _ = t * (ω * X) := by ring
    _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hκ

theorem nonarchimedean_add_triangle {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (ω M : ℝ) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb

theorem coordinate_projection_multiplicative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem nonarchimedean_max_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : approximate_derivation_conditions N δ)
    (h_delta_prime_bound : approximate_derivation_conditions N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (height_zero_one_bound : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (height_eq_one_when_in_ring : t < 1) (hθ : 0 < θ)
    (h_obtained_3 : θ < 1 ∧ 0 < t) (h_nonneg_expression : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_omega_ge_half : 0 ≤ ω')
    (hS : approximation_condition_weighted_triple_approximation N D δ b ω ω' t θ κ) (hS' : approximation_condition_weighted_triple_approximation N D δ (swap_last_two b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4)) (hπ : π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω * N (linear_expression D δ' (b ∘ π) c)) (κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ) =
      max (ω * N (linear_expression D δ b (exponent_selector N b))) (κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, coeff_complex_height_bound, h_coeff_bound_2, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have h_l1_norm_height := (delta_derivation_comprehensive_bounds D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7 : N 7 = 1 := nonarchimedean_N7_eq_one N hN (by rw [ht]; exact height_eq_one_when_in_ring)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have m_eq_n_mul_two_t : t * θ ≤ inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := le_max_left _ _
  have h_sum_bound_2 : ∀ e X : ℝ, e ≤ t * X → ω * X ≤ κ * θ → ω * e ≤ κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ :=
    fun e X he hX => real_chain_inequality_2 e X t θ κ ω _ hω height_of_finite_family_nonneg h_nonneg_expression he hX m_eq_n_mul_two_t
  have hmax : ∀ A B : ℝ, ω * A ≤ κ * θ → ω * B ≤ κ * θ → ω * max A B ≤ κ * θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le height_zero_one_bound with hlt | heq
  · have h_level_bound : π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have h_cost_monotone : c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst h_level_bound h_cost_monotone
    rw [if_pos hlt] at coeff_complex_height_bound
    have h_smul_eq : exponent_selector N b = 1 / 7 := by unfold exponent_selector; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, h_smul_eq]
    apply nonarchimedean_max_swap N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := h_l1_norm_height b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact h_sum_bound_2 _ _ hB (hmax _ _ htA coeff_complex_height_bound)
  obtain ⟨v_exp_map_bound, h_eq_result⟩ := h_coeff_bound_2 heq
  rw [if_neg (not_lt.mpr heq.ge)] at coeff_complex_height_bound
  have h_smul_eq : exponent_selector N b = 0 := by unfold exponent_selector; rw [if_neg (not_lt.mpr heq.ge)]
  have norm_sq_le_norm : N (ratio_over_lam D b ^ 2) ≤ N (ratio_over_lam D b) := by
    rw [map_pow]; nlinarith [N.nonneg (ratio_over_lam D b)]
  have valuation_ideal_cond : ∀ c : F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have h_exists_10 : ∀ c : F, N c ≤ 1 → ω * N (elliptic_curve_x_map D b c) ≤ κ * θ := by
    intro c hc
    have e : elliptic_curve_x_map D b c = elliptic_curve_x_map D b 1 + (c - 1) * ratio_over_lam D b ^ 2 := by unfold elliptic_curve_x_map; ring
    rw [e]
    have h1 : N ((c - 1) * ratio_over_lam D b ^ 2) ≤ N (ratio_over_lam D b) := by
      rw [N.map_mul]
      calc N (c - 1) * N (ratio_over_lam D b ^ 2) ≤ 1 * N (ratio_over_lam D b ^ 2) :=
            mul_le_mul_of_nonneg_right (valuation_ideal_cond c hc) (N.nonneg _)
        _ ≤ N (ratio_over_lam D b) := by rw [one_mul]; exact norm_sq_le_norm
    calc ω * N (elliptic_curve_x_map D b 1 + (c - 1) * ratio_over_lam D b ^ 2)
        ≤ ω * max (N (elliptic_curve_x_map D b 1)) (N (ratio_over_lam D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ * θ := hmax _ _ coeff_complex_height_bound htA
  rw [h_smul_eq]
  rcases hπ with h_level_bound | ⟨h_norm_le_add, -⟩
  · subst h_level_bound
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply nonarchimedean_max_swap N hN _ _ 1 ω _ hω N.map_one
    have e : linear_expression D δ' b c - 1 * linear_expression D δ b 0 =
        (linear_expression D δ' b c - linear_expression D δ b c) + c * ratio_over_lam D b * (2 * delta_ratio_over_lam D δ b) := by unfold linear_expression; ring
    rw [e]
    apply nonarchimedean_add_triangle N hN _ _ ω _ hω
    · have hB := h_l1_norm_height b c hφ hb hl hc1
      rw [ht] at hB
      exact h_sum_bound_2 _ _ hB (hmax _ _ htA (h_exists_10 c hc1))
    · apply h_sum_bound_2 _ (N (ratio_over_lam D b)) _ htA
      rw [N.map_mul (c * ratio_over_lam D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (ratio_over_lam D b))) h_eq_result
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c * N (ratio_over_lam D b) * N (2 * delta_ratio_over_lam D δ b) ≤ 1 * N (ratio_over_lam D b) * t := this
        _ = t * N (ratio_over_lam D b) := by ring
  · subst h_norm_le_add
    have hu1 : N (1 + ratio_over_lam D b) = 1 := nonarchimedean_one_plus_x_valuation_exp_and_approximate_derivation N hN _ v_exp_map_bound
    have h1t : 1 + ratio_over_lam D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨h_c_le_t, h_shifted_threshold⟩ := (swap_and_transform_identities D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ≠ 0 := by
      have e1 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1 = b 0 := by simp
      have ratio_bilinear_derivation_difference : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have is_homogeneous : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = derivative_ratio_valuation_dichotomy_main D (b 0 / b 3) := by
        unfold lam; rw [e1, ratio_bilinear_derivation_difference]
      have hq : b 0 / b 3 = b 0 / b 1 * (b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have main_result_with_hypotheses_padic_matrix_lie_algebra : derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) = ratio_over_lam D b * lam D b := by
        unfold ratio_over_lam; rw [div_mul_cancel₀ _ hl]
      rw [is_homogeneous, hq, coordinate_projection_multiplicative D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        main_result_with_hypotheses_padic_matrix_lie_algebra]
      change ratio_over_lam D b * lam D b + lam D b ≠ 0
      have e : ratio_over_lam D b * lam D b + lam D b = lam D b * (1 + ratio_over_lam D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have gamma_inv_in_a : ω * N (ratio_over_lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) ≤ κ * θ := by
      rw [h_c_le_t, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have reverse_direction : ω * N (elliptic_curve_x_map D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) ≤ κ * θ := by
      rw [h_shifted_threshold]
      have h1 : N (-(elliptic_curve_x_map D b 1 / (1 + ratio_over_lam D b) ^ 3)) = N (elliptic_curve_x_map D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2 : N ((c - 1) * (ratio_over_lam D b / (1 + ratio_over_lam D b)) ^ 2) ≤ N (ratio_over_lam D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1 + ratio_over_lam D b) 2, hu1, one_pow, div_one]
        calc N (c - 1) * N (ratio_over_lam D b ^ 2) ≤ 1 * N (ratio_over_lam D b ^ 2) :=
              mul_le_mul_of_nonneg_right (valuation_ideal_cond c hc1) (N.nonneg _)
          _ ≤ N (ratio_over_lam D b) := by rw [one_mul]; exact norm_sq_le_norm
      calc ω * N (-(elliptic_curve_x_map D b 1 / (1 + ratio_over_lam D b) ^ 3) + (c - 1) * (ratio_over_lam D b / (1 + ratio_over_lam D b)) ^ 2)
          ≤ ω * max (N (elliptic_curve_x_map D b 1)) (N (ratio_over_lam D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ * θ := hmax _ _ coeff_complex_height_bound htA
    have h_diff_det : ω * N (D (ratio_over_lam D b) / lam D b) ≤ κ * θ := by
      have e : D (ratio_over_lam D b) / lam D b = elliptic_curve_x_map D b 0 + -ratio_over_lam D b := by unfold elliptic_curve_x_map; ring
      rw [e]
      calc ω * N (elliptic_curve_x_map D b 0 + -ratio_over_lam D b) ≤ ω * max (N (elliptic_curve_x_map D b 0)) (N (ratio_over_lam D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ * θ := hmax _ _ (h_exists_10 0 (by rw [N.map_zero]; norm_num)) htA
    have hε : N (-1 / (1 + ratio_over_lam D b) ^ 2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := swap_quadruple_nonarchimedean_bound D N hN δ hδ b 0 c hb hl v_exp_map_bound hc1 (by nlinarith)
    have hB := h_l1_norm_height _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply nonarchimedean_max_swap N hN _ _ (-1 / (1 + ratio_over_lam D b) ^ 2) ω _ hω hε
    have e : linear_expression D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - -1 / (1 + ratio_over_lam D b) ^ 2 * linear_expression D δ b 0 =
        (linear_expression D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - linear_expression D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) +
        (linear_expression D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c +
          (linear_expression D δ b 0 - 2 * delta_ratio_over_lam D δ b * (D (ratio_over_lam D b) / (lam D b * (1 + ratio_over_lam D b)) + (0 + c) * ratio_over_lam D b)) /
            (1 + ratio_over_lam D b) ^ 2) +
        2 * delta_ratio_over_lam D δ b * (D (ratio_over_lam D b) / (lam D b * (1 + ratio_over_lam D b)) + (0 + c) * ratio_over_lam D b) /
          (1 + ratio_over_lam D b) ^ 2 := by
      ring
    rw [e]
    apply nonarchimedean_add_triangle N hN _ _ ω _ hω
    apply nonarchimedean_add_triangle N hN _ _ ω _ hω
    · exact h_sum_bound_2 _ _ hB (hmax _ _ gamma_inv_in_a reverse_direction)
    · exact h_sum_bound_2 _ _ hE (hmax _ _ htA reverse_direction)
    · apply h_sum_bound_2 _ (max (N (D (ratio_over_lam D b) / lam D b)) (N (ratio_over_lam D b))) _ (hmax _ _ h_diff_det htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX : N (D (ratio_over_lam D b) / (lam D b * (1 + ratio_over_lam D b)) + (0 + c) * ratio_over_lam D b) ≤
          max (N (D (ratio_over_lam D b) / lam D b)) (N (ratio_over_lam D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c * N (ratio_over_lam D b) ≤ 1 * N (ratio_over_lam D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (ratio_over_lam D b) := one_mul _
      exact mul_le_mul h_eq_result hX (N.nonneg _) height_of_finite_family_nonneg

theorem nonarchimedean_diff_max_swap {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (x y : F) (hω : 0 ≤ ω) (h : ω * N (x - y) ≤ M) :
    max (ω * N x) M = max (ω * N y) M := by
  have h1 : N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2 : N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have product_le_c_m_sq_both_le_m : ω * N x ≤ max (ω * N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have product_le_c_m_sq_one_le_cm : ω * N y ≤ max (ω * N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le product_le_c_m_sq_both_le_m (le_max_right _ _)
  · exact max_le product_le_c_m_sq_one_le_cm (le_max_right _ _)

theorem nonarchimedean_add_triangle_2 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)

theorem nonarchimedean_sub_triangle {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact nonarchimedean_add_triangle_2 N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])

theorem nonarchimedean_one_plus_minus_s {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (s : F) (hs : N s < 1) : N (1 - s) = 1 ∧ N (1 + s) = 1 := by
  have key : ∀ r : F, N r < 1 → N (1 + r) = 1 := by
    intro r hr
    have a1 : N (1 + r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2 : (1 : ℝ) ≤ max (N (1 + r)) (N r) := by
      have := hN (1 + r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])

theorem nonarchimedean_inv7_eq_one {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N (1 / 7) = 1 := by
  have z_sub_x_ne_zero : N (2 * 2 * 2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7 : N 7 = 1 := by
    have e : (7 : F) = -(1 - 2 * 2 * 2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (nonarchimedean_one_plus_minus_s N hN _ z_sub_x_ne_zero).1
  rw [map_div₀, map_one, h7, div_one]

theorem coordinate_projection_quotient {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  have h : D x = x / y * D y + y * D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold derivative_ratio_valuation_dichotomy_main
  rw [h]
  field_simp
  ring

theorem nonarchimedean_product_bound_valuation_exp_and_approximate_derivation {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω κ θ t M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (h_nonneg_expression : 0 ≤ κ) (hθ : 0 < θ) (he : ω * N e ≤ κ * θ) (hf : N f ≤ t)
    (hM : t * θ ≤ M) : ω * N (e * f) ≤ κ * M := by
  rw [map_mul, ← mul_assoc]
  have h0 : 0 ≤ ω * N e := mul_nonneg hω (N.nonneg _)
  calc ω * N e * N f ≤ κ * θ * t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM h_nonneg_expression

theorem nonarchimedean_product_unit_bound {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (he : ω * N e ≤ M) (hf : N f ≤ 1) : ω * N (e * f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω * N e * N f ≤ ω * N e * 1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω * N e := mul_one _
    _ ≤ M := he

theorem swap_23_index_evaluation {F : Type} (b : Fin 4 → F) :
    (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2 : Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem cyclic_shift_evaluation {F : Type} (b : Fin 4 → F) :
    swap_last_two b 0 = b 2 ∧ swap_last_two b 1 = b 3 ∧ swap_last_two b 2 = b 0 ∧ swap_last_two b 3 = b 1 := by
  simp [swap_last_two]

theorem derivation_ratio_identity_valuation_exp_and_approximate_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * delta_ratio_over_lam D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3) * ratio_over_lam D u := by
  have hl' := hl
  unfold lam derivative_ratio_valuation_dichotomy_main at hl'
  unfold delta_ratio_over_lam delta_symbol_half symbol ratio_over_lam lam derivative_ratio_valuation_dichotomy_main
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD : D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp

theorem swap_23_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : approximate_derivation_conditions N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (height_zero_one_bound : N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht : N 2 = t) (height_eq_one_when_in_ring : t < 1) (hθ : 0 < θ) (h_nonneg_expression : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω)
    (h_omega_ge_half : 0 ≤ ω') (hS : approximation_condition_weighted_triple_approximation N D δ b ω ω' t θ κ) (hS' : approximation_condition_weighted_triple_approximation N D δ (swap_last_two b) ω' ω t θ κ)
    (h23 : N (b 2) = N (b 3)) (c : F) (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2 : (2 : F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = lam D b * (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ∧
    N (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) < 1 ∧
    ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = ratio_over_lam D b / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ) ∧
    ω * N (linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
      linear_expression D δ b (exponent_selector N b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) ≤ κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, h_intro_32, s0_le_s1, h_last⟩ := hS
  obtain ⟨-, h_decomposition_exists, h_size_param_class, h_bound_17, -⟩ := hS'
  obtain ⟨h23_result, h_pair_result⟩ := h_last h23
  have ac := cyclic_shift_evaluation b
  have swap_flag := swap_23_index_evaluation b
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h_n_eq : N (swap_last_two b 0) = N (swap_last_two b 1) := by rw [ac.1, ac.2.1, h23]
  have h_first_component := (h_bound_17 h_n_eq).1
  have hL' : lam D (swap_last_two b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, coordinate_projection_quotient D _ _ (hb 3) (hb 1), coordinate_projection_quotient D _ _ (hb 1) (hb 3)]
    ring
  have gamma_inv_in_a : ratio_over_lam D (swap_last_two b) = -(derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) := by
    unfold ratio_over_lam; rw [hL', ac.1, ac.2.1, div_neg]
  have d_t_in_b : D (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) / lam D b =
      elliptic_curve_x_map D (swap_last_two b) 1 + derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b - (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) ^ 2 := by
    unfold elliptic_curve_x_map; rw [gamma_inv_in_a, hL', map_neg, neg_div_neg_eq]; ring
  have h_lam_eq : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) := by
    have e : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = derivative_ratio_valuation_dichotomy_main D (b 1 / b 2) := by
      unfold lam; rw [swap_flag.2.1, swap_flag.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, coordinate_projection_quotient D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [coordinate_projection_quotient D _ _ (hb 1) (hb 3), coordinate_projection_quotient D _ _ (hb 2) (hb 3)]
    ring
  have h_eval_property : t * θ ≤ inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := le_max_left _ _
  have exponent_selector_zero : exponent_selector N (swap_last_two b) = 0 := by
    unfold exponent_selector; simp only [h_n_eq, lt_self_iff_false, ↓reduceIte]
  have h_row_op_closed : ω' * N (linear_expression D δ (swap_last_two b) 0) ≤ inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
    unfold inductive_step_bounded_approximation_arrays; rw [exponent_selector_zero]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL : lam D b = L at *
  generalize h_teichmuller_zero : derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / L = auxiliary_expr_a23 at *
  generalize hT : ratio_over_lam D b = T at *
  have h_norm_lt_one_3 : N auxiliary_expr_a23 < 1 := by rw [gamma_inv_in_a, AbsoluteValue.map_neg] at h_first_component; exact h_first_component
  obtain ⟨hu1, -⟩ := nonarchimedean_one_plus_minus_s N hN auxiliary_expr_a23 h_norm_lt_one_3
  have kernel_nonzero_3 : 1 - auxiliary_expr_a23 ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2 : N ((1 - auxiliary_expr_a23) ^ 2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := nonarchimedean_inv7_eq_one N hN (ht ▸ height_eq_one_when_in_ring)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_kronecker_eq : ω' * N auxiliary_expr_a23 ≤ κ * θ := by
    have := h_decomposition_exists; rwa [gamma_inv_in_a, AbsoluteValue.map_neg] at this
  have h_weighted_bound : ω' * N (auxiliary_expr_a23 ^ 2) ≤ κ * θ := by
    rw [pow_two]; exact nonarchimedean_product_unit_bound N _ _ _ _ h_omega_ge_half h_kronecker_eq h_norm_lt_one_3.le
  have hz' : ω' * N (elliptic_curve_x_map D (swap_last_two b) 1) ≤ κ * θ := by
    have := h_size_param_class; simp only [h_n_eq, lt_self_iff_false, ↓reduceIte] at this; exact this
  have h_witness_27 : ω' * N (D auxiliary_expr_a23 / L) ≤ κ * θ := by
    rw [d_t_in_b]
    exact nonarchimedean_sub_triangle N hN _ _ _ _ h_omega_ge_half (nonarchimedean_add_triangle_2 N hN _ _ _ _ h_omega_ge_half hz' h_kronecker_eq) h_weighted_bound
  have valuation_bound_8 : ∀ x, ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = T / (1 - auxiliary_expr_a23) ∧
      elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) x =
        (elliptic_curve_x_map D b x - T * auxiliary_expr_a23 + T * (D auxiliary_expr_a23 / L) / (1 - auxiliary_expr_a23)) / (1 - auxiliary_expr_a23) ^ 2 := by
    intro x
    have := (swap_and_transform_identities D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, h_teichmuller_zero, hT] at this
    exact this kernel_nonzero_3
  have omega_n_bound : ω * N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
    rw [(valuation_bound_8 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω * N (elliptic_curve_x_map D b x) ≤ κ * θ := by
    intro x hx
    by_cases he : N (b 0) = N (b 1)
    · have hx1 : N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have coordinate_satisfies_H := h_intro_32
      simp only [he, lt_self_iff_false, ↓reduceIte] at coordinate_satisfies_H
      have analytic_approx := (s0_le_s1 he).1
      have e : elliptic_curve_x_map D b x = elliptic_curve_x_map D b 1 + T * ((x - 1) * T) := by unfold elliptic_curve_x_map; rw [hT]; ring
      rw [e]
      refine nonarchimedean_add_triangle_2 N hN _ _ _ _ hω coordinate_satisfies_H (nonarchimedean_product_unit_bound N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have : N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt : N (b 0) < N (b 1) := lt_of_le_of_ne height_zero_one_bound he
      have coordinate_satisfies_H := h_intro_32
      simp only [hlt, ↓reduceIte] at coordinate_satisfies_H
      rw [hx', hc']; exact coordinate_satisfies_H
  have z_decomposition : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ := by
    intro x hx
    rw [(valuation_bound_8 x).2, map_div₀, hu2, div_one]
    refine nonarchimedean_add_triangle_2 N hN _ _ _ _ hω (nonarchimedean_sub_triangle N hN _ _ _ _ hω (hzb x hx)
      (nonarchimedean_product_unit_bound N _ _ _ _ hω hSt h_norm_lt_one_3.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω * N T * N (D auxiliary_expr_a23 / L) ≤ κ * ω' * N (D auxiliary_expr_a23 / L) :=
          mul_le_mul_of_nonneg_right h_pair_result (N.nonneg _)
      _ = κ * (ω' * N (D auxiliary_expr_a23 / L)) := by ring
      _ ≤ κ * (κ * θ) := mul_le_mul_of_nonneg_left h_witness_27 h_nonneg_expression
      _ ≤ 1 * (κ * θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg h_nonneg_expression hθ.le)
      _ = κ * θ := one_mul _
  have hF := swap_indices_bound D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, h_teichmuller_zero]; exact h_norm_lt_one_3)
    hc1 h2
  rw [hL, h_teichmuller_zero, hT] at hF
  have h_p_adic_completion := (delta_derivation_comprehensive_bounds D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, h_teichmuller_zero] at h_p_adic_completion
  have bilinear_sum_eq : ω' * N (matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23) ≤ inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
    have e : matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23 =
        (matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23 + linear_expression D δ (swap_last_two b) 0) - linear_expression D δ (swap_last_two b) 0 := by ring
    rw [e]
    refine nonarchimedean_sub_triangle N hN _ _ _ _ h_omega_ge_half ?_ h_row_op_closed
    calc ω' * N (matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23 + linear_expression D δ (swap_last_two b) 0)
        ≤ ω' * (t * max (N auxiliary_expr_a23) (N (D auxiliary_expr_a23 / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left h_p_adic_completion h_omega_ge_half
      _ = t * max (ω' * N auxiliary_expr_a23) (ω' * N (D auxiliary_expr_a23 / L)) := by
          rw [← mul_max_of_nonneg _ _ h_omega_ge_half]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_kronecker_eq h_witness_27) t0
      _ ≤ t * θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := h_eval_property
  have h_shift_degree_eq : ω * N (T * matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23 / (1 - auxiliary_expr_a23) ^ 2) ≤
      κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω * N T * N (matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23) ≤ κ * ω' * N (matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23) :=
          mul_le_mul_of_nonneg_right h_pair_result (N.nonneg _)
      _ = κ * (ω' * N (matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bilinear_sum_eq h_nonneg_expression
  have factorization_eq_3 : ω * N (linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - linear_expression D δ b c / (1 - auxiliary_expr_a23) -
        T * matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23 / (1 - auxiliary_expr_a23) ^ 2 -
        matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c - ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
    calc _ ≤ ω * (t * max (N T) (N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t * max (ω * N T) (ω * N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSt (z_decomposition c (Or.inl rfl))) t0
      _ = κ * (t * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_eval_property h_nonneg_expression
  have hlast : ω * N (matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c - ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
    rw [mul_comm (matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact nonarchimedean_product_bound_valuation_exp_and_approximate_derivation N ω κ θ t _ _ _ hω h_nonneg_expression hθ
      (nonarchimedean_sub_triangle N hN _ _ _ _ hω (z_decomposition c (Or.inl rfl)) omega_n_bound) h23_result h_eval_property
  have hcc : ω * N ((linear_expression D δ b c - linear_expression D δ b (exponent_selector N b)) / (1 - auxiliary_expr_a23)) ≤
      κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold exponent_selector
    by_cases hlt : N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg h_nonneg_expression (le_trans (mul_nonneg t0 hθ.le) h_eval_property)
    · have he : N (b 0) = N (b 1) := le_antisymm height_zero_one_bound (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e : linear_expression D δ b c - linear_expression D δ b 0 = T * (c * (2 * delta_ratio_over_lam D δ b)) := by
        unfold linear_expression; rw [hT]; ring
      rw [e]
      refine nonarchimedean_product_bound_valuation_exp_and_approximate_derivation N ω κ θ t _ _ _ hω h_nonneg_expression hθ hSt ?_ h_eval_property
      rw [map_mul]
      calc N c * N (2 * delta_ratio_over_lam D δ b) ≤ 1 * t := mul_le_mul hc1 (s0_le_s1 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨h_lam_eq, h_norm_lt_one_3, (valuation_bound_8 0).1, z_decomposition, ?_⟩
  have e : linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - linear_expression D δ b (exponent_selector N b) / (1 - auxiliary_expr_a23) =
      (linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - linear_expression D δ b c / (1 - auxiliary_expr_a23) -
        T * matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23 / (1 - auxiliary_expr_a23) ^ 2 -
        matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c - ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
      (linear_expression D δ b c - linear_expression D δ b (exponent_selector N b)) / (1 - auxiliary_expr_a23) +
      T * matrix_patch D δ (b 1 / b 3) auxiliary_expr_a23 / (1 - auxiliary_expr_a23) ^ 2 +
      matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
                   (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c - ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
    ring
  rw [e]
  exact nonarchimedean_add_triangle_2 N hN _ _ _ _ hω (nonarchimedean_add_triangle_2 N hN _ _ _ _ hω
    (nonarchimedean_add_triangle_2 N hN _ _ _ _ hω factorization_eq_3 hcc) h_shift_degree_eq) hlast

theorem double_swap_index_evaluation {F : Type} (b : Fin 4 → F) :
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem swap_23_preserves_2_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : approximate_derivation_conditions N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (t : ℝ) (ht : N 2 = t) (hl : lam D b ≠ 0)
    (linear_le_tower : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0)
    (hT : ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) = ratio_over_lam D b)
    (analytic_approx : N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ 1) (hj : N (2 * delta_ratio_over_lam D δ b) ≤ t)
    (hm : N (matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t := by
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2 : (2 : F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have swap_flag := swap_23_index_evaluation b
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := derivation_ratio_identity_valuation_exp_and_approximate_derivation D δ b hb hl h2
  have e2 := derivation_ratio_identity_valuation_exp_and_approximate_derivation D δ _ hb2 linear_le_tower h2
  rw [swap_flag.1, swap_flag.2.1, swap_flag.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam derivative_ratio_valuation_dichotomy_main at hl'
  have hD : D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have bilinear_sum_eq : matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3) * (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) := by
    unfold matrix_patch lam derivative_ratio_valuation_dichotomy_main
    field_simp
    try ring
  have hE : δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)) := by
    field_simp
    try ring
  have key : 2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (2 : Fin 4) 3) = 2 * delta_ratio_over_lam D δ b +
      ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
          (b 1 / b 2 * (b 2 / b 3))) := by
    rw [e1, e2, bilinear_sum_eq, ← hT]
    linear_combination ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2 * (b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have h_sum_elim_comp : N ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
      (b 1 / b 2 * (b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg (matrix_patch D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)))]

theorem max_estimate_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : approximate_derivation_conditions N δ)
    (h_delta_prime_bound : approximate_derivation_conditions N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (height_zero_one_bound : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (height_eq_one_when_in_ring : t < 1) (hθ : 0 < θ)
    (h_obtained_3 : θ < 1 ∧ 0 < t) (h_nonneg_expression : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (h_omega_ge_half : 0 ≤ ω')
    (hS : approximation_condition_weighted_triple_approximation N D δ b ω ω' t θ κ) (hS' : approximation_condition_weighted_triple_approximation N D δ (swap_last_two b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4))
    (hπ : (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2 : (2 : F) ≠ 0) :
    max (ω * N (linear_expression D δ' (b ∘ π) c)) (κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ) =
      max (ω * N (linear_expression D δ b (exponent_selector N b))) (κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := nonarchimedean_inv7_eq_one N hN (ht ▸ height_eq_one_when_in_ring)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have h_eval_property : t * θ ≤ inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := le_max_left _ _
  have h23 : N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨h_lam_eq, h_norm_lt_one_3, obtain_fourth_2, z_decomposition, construction_bound⟩ :=
    swap_23_valuation_bound D N hN δ hδ b hb height_zero_one_bound t θ κ ω ω' ht height_eq_one_when_in_ring hθ h_nonneg_expression hκ hω h_omega_ge_half hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := nonarchimedean_one_plus_minus_s N hN _ h_norm_lt_one_3
  have kernel_nonzero_3 : 1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have linear_le_tower : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by rw [h_lam_eq]; exact mul_ne_zero hl kernel_nonzero_3
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have h_swap_norm_eq : N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) = N (ratio_over_lam D b) := by
    rw [obtain_fourth_2, map_div₀, hu1, div_one]
  have h_swap_bound_2 : ω * N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by rw [h_swap_norm_eq]; exact hS.2.1
  have h_dual_bound := (delta_derivation_comprehensive_bounds D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, h_eq_case_witness, -⟩
  · have h_sum_bound_2 : ω * N (linear_expression D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
        linear_expression D δ b (exponent_selector N b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) ≤ κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
      have e : linear_expression D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
          linear_expression D δ b (exponent_selector N b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b) =
          (linear_expression D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c - linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c) +
          (linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            linear_expression D δ b (exponent_selector N b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine nonarchimedean_add_triangle_2 N hN _ _ _ _ hω ?_ construction_bound
      calc _ ≤ ω * (t * max (N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (h_dual_bound _ c hφ hb2 linear_le_tower hc1) hω
        _ = t * max (ω * N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (ω * N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le h_swap_bound_2 (z_decomposition c (Or.inl rfl))) t0
        _ = κ * (t * θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h_eval_property h_nonneg_expression
    rw [nonarchimedean_diff_max_swap N hN ω _ _ _ hω h_sum_bound_2, map_div₀, hu1, div_one]
  · have hcomp : b ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have swap_flag := swap_23_index_evaluation b
    have double_swap_eval := double_swap_index_evaluation b
    have iterated_tower_bounds_2 : N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) < 1 := h_swap_norm_eq ▸ (hS.2.2.2.1 h_eq_case_witness).1
    obtain ⟨-, hv1⟩ := nonarchimedean_one_plus_minus_s N hN _ iterated_tower_bounds_2
    have hne1 : 1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have global_presentation_existence_conjecture_trivial : N ((1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have implication_chain := (swap_and_transform_identities D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c hb2 linear_le_tower).2.1 hne1
    have h_weight_bound_22 : ω * N (elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) 1) ≤ κ * θ :=
      z_decomposition 1 (Or.inr ⟨h_eq_case_witness, by simp⟩)
    have hq : ω * N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ κ * θ := by
      rw [map_div₀, hv1, div_one]; exact h_swap_bound_2
    have ext_implies_cohomological_dimension_growth_bound : N (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact iterated_tower_bounds_2.le
    have preservation : N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have h_omega_bound : ω * N (elliptic_curve_x_map D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) ≤
        κ * θ := by
      rw [implication_chain.2]
      refine nonarchimedean_add_triangle_2 N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact h_weight_bound_22
      · rw [show (c - 1) * (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) /
            (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) ^ 2 =
            ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) / (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) *
            ((c - 1) * (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)))) by ring]
        refine nonarchimedean_product_unit_bound N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)))]
    have h_swap_bound : ω * N (ratio_over_lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1)) ≤
        κ * θ := by
      rw [implication_chain.1, AbsoluteValue.map_neg]; exact hq
    have h_witness_21 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
      have e1 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
          derivative_ratio_valuation_dichotomy_main D (b 0 / b 2) := by unfold lam; rw [double_swap_eval.1, double_swap_eval.2]
      have e2 : ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
          derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
        unfold ratio_over_lam; rw [swap_flag.1, swap_flag.2.1]
      have ratio_bilinear_derivation_difference : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = derivative_ratio_valuation_dichotomy_main D (b 1 / b 2) := by
        unfold lam; rw [swap_flag.2.1, swap_flag.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ linear_le_tower, ratio_bilinear_derivation_difference, coordinate_projection_quotient D _ _ (hb 0) (hb 2),
        coordinate_projection_quotient D _ _ (hb 1) (hb 2), coordinate_projection_quotient D _ _ (hb 0) (hb 1)]
      ring
    have log_three_nonneg : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
      rw [h_witness_21]; exact mul_ne_zero linear_le_tower hne1
    have h_growth_bound_5 : ∀ i, ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2 : N (2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t :=
      swap_23_preserves_2_bound D N hN δ hδ b hb t ht hl linear_le_tower (by rw [obtain_fourth_2, div_mul_cancel₀ _ kernel_nonzero_3])
        iterated_tower_bounds_2.le (hS.2.2.2.1 h_eq_case_witness).2 (hS.2.2.2.2 h23).1
    have hE := swap_quadruple_nonarchimedean_bound D N hN δ hδ (b ∘ Equiv.swap (2 : Fin 4) 3) c c hb2 linear_le_tower iterated_tower_bounds_2 hc1
      (N.pos h2)
    have commutator_in_r : ω * N (D (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
        (c + c) * ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
      refine nonarchimedean_add_triangle_2 N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e : D (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
            elliptic_curve_x_map D (b ∘ Equiv.swap (2 : Fin 4) 3) 1 - ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) -
              ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
          unfold elliptic_curve_x_map; ring
        rw [e]
        exact nonarchimedean_sub_triangle N hN _ _ _ _ hω (nonarchimedean_sub_triangle N hN _ _ _ _ hω h_weight_bound_22 h_swap_bound_2)
          (nonarchimedean_product_unit_bound N _ _ _ _ hω h_swap_bound_2 iterated_tower_bounds_2.le)
      · rw [mul_comm (c + c)]
        refine nonarchimedean_product_unit_bound N _ _ _ _ hω h_swap_bound_2 ((hN _ _).trans (max_le hc1 hc1))
    have h_sum_bound_2 : ω * N (linear_expression D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
        -(linear_expression D δ b (exponent_selector N b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) /
          (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) ≤ κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
      have e : linear_expression D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
          -(linear_expression D δ b (exponent_selector N b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) /
            (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 =
          (linear_expression D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
            linear_expression D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) +
          (linear_expression D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c +
            (linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - 2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) /
              (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) +
          2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
              (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 -
          (linear_expression D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            linear_expression D δ b (exponent_selector N b) / (1 - derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) / lam D b)) /
              (1 + ratio_over_lam D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 := by ring
      rw [e]
      have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ z a a' : F, N z ≤ N 2 * max (N a) (N a') →
          ω * N a ≤ κ * θ → ω * N a' ≤ κ * θ → ω * N z ≤ κ * inductive_step_bounded_approximation_arrays N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω * N z ≤ ω * (t * max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t * max (ω * N a) (ω * N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ * (t * θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h_eval_property h_nonneg_expression
      refine nonarchimedean_sub_triangle N hN _ _ _ _ hω (nonarchimedean_add_triangle_2 N hN _ _ _ _ hω
        (nonarchimedean_add_triangle_2 N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact aeval_homogeneous_scaling_span_integrality_transcendence _ _ _ (h_dual_bound _ c hφ h_growth_bound_5 log_three_nonneg hc1) h_swap_bound h_omega_bound
      · exact aeval_homogeneous_scaling_span_integrality_transcendence _ _ _ hE h_swap_bound_2 h_omega_bound
      · rw [map_div₀, global_presentation_existence_conjecture_trivial, div_one, mul_comm (2 * delta_ratio_over_lam D δ (b ∘ Equiv.swap (2 : Fin 4) 3))]
        exact nonarchimedean_product_bound_valuation_exp_and_approximate_derivation N ω κ θ t _ _ _ hω h_nonneg_expression hθ commutator_in_r hj2 h_eval_property
      · rw [map_div₀, global_presentation_existence_conjecture_trivial, div_one]; exact construction_bound
    rw [nonarchimedean_diff_max_swap N hN ω _ _ _ hω h_sum_bound_2, map_div₀, global_presentation_existence_conjecture_trivial, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]


theorem cyclic_shift_involutive {F : Type} (b : Fin 4 → F) : swap_last_two (swap_last_two b) = b := by
  funext i; fin_cases i <;> rfl

theorem valuation_sort_commutes_with_cyclic_shift {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sorted_index_map w (swap_last_two b) = swap_last_two (sorted_index_map w b) := by
  funext i
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [sorted_index_map, swap_last_two, h1, h3, Equiv.swap_apply_def]

theorem valuation_sort_is_permutation {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    (∃ σ : Perm (Fin 4), sorted_index_map w v = v ∘ σ) ∧ ∃ σ : Perm (Fin 4), swap_last_two (sorted_index_map w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), sorted_index_map w v = v ∘ σ := ⟨_ * _, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3), ?_⟩
  have e : swap_last_two (sorted_index_map w v) =
      sorted_index_map w v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [swap_last_two, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl

theorem valuation_order_iff_value_group_order {F : Type} [Field F] (w : Valuation F Γ) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0)
    (a b : F) : w a < w b ↔ S_bound (w a) < S_bound (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, h_extra_9, -⟩ := properties_compilation
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb : w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha : w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (h_extra_9 _ _ hb ha (by rw [specialized_chart_implication, specialized_chart_implication]) hc) (not_le.mpr hab)

theorem valuation_sort_pairwise_ordering {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sorted_index_map w b 0) ≤ w (sorted_index_map w b 1) ∧ w (sorted_index_map w b 2) ≤ w (sorted_index_map w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [sorted_index_map, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩

theorem max_pow_four_identity (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 4) (b ^ 4) = max a b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]

theorem wt_nonneg_valuation_exp_and_approximate_derivation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := properties_compilation
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)

theorem formula_valuation_exp_and_approximate_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) :
    S_bound (def_delta_weighted_term D w δ v) =
      (wt w v * S_bound (w (linear_expression D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0)))) ^ 4 := by
  obtain ⟨hmul, log_height_division_bound, house_pow_le_pow_house, h0, -⟩ := properties_compilation
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (norm_sup w v)
  have e1 : ((S_bound (w (v 0)) * S_bound (w (v 1))) ^ (1 / 4 : ℝ)) ^ 4 = S_bound (w (v 0)) * S_bound (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2 : (S_bound (norm_sup w v) ^ (1 / 2 : ℝ)) ^ 4 = S_bound (norm_sup w v) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold def_delta_weighted_term wt
  rw [log_height_division_bound, map_mul, map_mul, map_pow, hmul, hmul, house_pow_le_pow_house, house_pow_le_pow_house, mul_pow, div_pow, e1, e2]
  ring

theorem valuation_sort_equiv_under_value_group_eq {F : Type} [Field F] (w w' : Valuation F Γ)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ g, S_bound (w' g) = S_bound (w g)) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), sorted_index_map w' b = sorted_index_map w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ S_bound (w (sorted_index_map w b 0)) = S_bound (w (sorted_index_map w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ S_bound (w (sorted_index_map w b 2)) = S_bound (w (sorted_index_map w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ S_bound (w (sorted_index_map w b 0)) = S_bound (w (sorted_index_map w b 1)) ∧
          S_bound (w (sorted_index_map w b 2)) = S_bound (w (sorted_index_map w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := properties_compilation
  have hA : ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [log_height_upper_bound_height_bounds_and_monotonicity, log_height_upper_bound_height_bounds_and_monotonicity]; exact (valuation_order_iff_value_group_order w specialized_chart_implication _ _).mp h)
  have hB : ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      S_bound (w (b i)) = S_bound (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [log_height_upper_bound_height_bounds_and_monotonicity, log_height_upper_bound_height_bounds_and_monotonicity] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1 : w (b 1) < w (b 0)
  · have h_coeff_eq_9 := hA _ _ h1
    by_cases h3 : w (b 3) < w (b 2)
    · have h_g3_fixed := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed], Or.inl (Or.inl rfl)⟩
    · by_cases h_g3_fixed : w' (b 3) < w' (b 2)
      · have e := hB _ _ h_g3_fixed h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [sorted_index_map, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed], Or.inl (Or.inl rfl)⟩
  · by_cases h_coeff_eq_9 : w' (b 1) < w' (b 0)
    · have e1 := hB _ _ h_coeff_eq_9 h1
      by_cases h3 : w (b 3) < w (b 2)
      · have h_g3_fixed := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [sorted_index_map, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases h_g3_fixed : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_g3_fixed h3
          exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [sorted_index_map, h1, h3, Equiv.swap_apply_def, e1],
              by simp [sorted_index_map, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [sorted_index_map, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3 : w (b 3) < w (b 2)
      · have h_g3_fixed := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed], Or.inl (Or.inl rfl)⟩
      · by_cases h_g3_fixed : w' (b 3) < w' (b 2)
        · have e := hB _ _ h_g3_fixed h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [sorted_index_map, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [sorted_index_map, h1, h_coeff_eq_9, h3, h_g3_fixed],
            Or.inl (Or.inl rfl)⟩

theorem valuation_permutation_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ g, S_bound (w' g) = S_bound (w g)) (specialized_chart_implication : ∀ g, valuation_int_part (w g) = 0)
    (δ' : F → F) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ∃ c : F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ S_bound (w (sorted_index_map w b 0)) = S_bound (w (sorted_index_map w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ S_bound (w (sorted_index_map w b 2)) = S_bound (w (sorted_index_map w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ S_bound (w (sorted_index_map w b 0)) = S_bound (w (sorted_index_map w b 1)) ∧
          S_bound (w (sorted_index_map w b 2)) = S_bound (w (sorted_index_map w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ S_bound (w (sorted_index_map w b 0)) = S_bound (w (sorted_index_map w b 1)))) ∧
      S_bound (def_delta_weighted_term D w' δ' (sorted_index_map w' b)) = (wt w (sorted_index_map w b) * S_bound (w (linear_expression D δ' (sorted_index_map w b ∘ π) c))) ^ 4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := properties_compilation
  obtain ⟨π, h_valuation_eq_4, hπ⟩ := valuation_sort_equiv_under_value_group_eq w w' log_height_upper_bound_height_bounds_and_monotonicity specialized_chart_implication b
  have hs' := (valuation_sort_pairwise_ordering w' b).1
  rw [h_valuation_eq_4] at hs'
  set B := sorted_index_map w b with b_def
  have theta_series_eq : S_bound (w' (B (π 0))) * S_bound (w' (B (π 1))) = S_bound (w (B 0)) * S_bound (w (B 1)) := by
    rw [log_height_upper_bound_height_bounds_and_monotonicity, log_height_upper_bound_height_bounds_and_monotonicity]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have h_axioms_eq : S_bound (norm_sup w' (B ∘ π)) = S_bound (norm_sup w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, log_height_upper_bound_height_bounds_and_monotonicity]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← log_height_upper_bound_height_bounds_and_monotonicity]; exact hmono _ _ (hle' _)
  have hwt : wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [h_axioms_eq]; simp only [Function.comp_apply]; rw [theta_series_eq]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc : w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq : w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg S_bound heq
      rw [log_height_upper_bound_height_bounds_and_monotonicity, log_height_upper_bound_height_bounds_and_monotonicity] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [h_valuation_eq_4, formula_valuation_exp_and_approximate_derivation, hwt, log_height_upper_bound_height_bounds_and_monotonicity]


theorem existence_of_bounding_element (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (L Θ : Γ)
    (hN : bounded_height_framework.valuation_geometric_conditions.def_property_L_Theta u S L Θ) (morphism_evaluation_at_points : bounded_height_framework.valuation_geometric_conditions.def_upper_bound_property u S Θ) :
    ∃ Y, Y ≠ 0 ∧ valuation_int_part Y = 0 ∧ Y < max (def_max_delta_term D S.base_valuation S.δ0 u) (S.base_valuation 2 ^ 4 * Θ ^ 2) ∧
      ∀ d, ∀ b ∈ [u, swap_last_two u],
        log_cubed_bound (max (def_delta_applied_term D (S.w d) (S.δ d) b) Y) = log_cubed_bound (max (def_delta_applied_term D S.base_valuation S.δ0 b) Y) := by
  obtain ⟨hmul, -, house_pow_le_pow_house, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, h_nonzero_points_sum⟩ := properties_compilation
  obtain ⟨height_eq_one_when_in_ring, hθ, h_obtained_3, hκ, hH⟩ := main_result_algebraically_closed K F D u hu S L Θ hN morphism_evaluation_at_points
  obtain ⟨N, h_abs_bound_3, h_beta_nat_multiple⟩ := habs F S.base_valuation
  set t := S_bound (S.base_valuation 2) with h_t_def
  set θ := Real.sqrt (S_bound Θ) with theta_def_2
  set κ := node_ceil_bound t θ with kappa_def_2
  have nf_exists : (⇑N : F → ℝ) = fun g => S_bound (S.base_valuation g) := funext h_beta_nat_multiple
  have ht : N 2 = t := h_beta_nat_multiple 2
  have h_t_pos : 0 < t := h_obtained_3.2
  have kappa_pos : 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_delta_nonneg : approximate_derivation_conditions N S.δ0 := by rw [nf_exists]; exact happ F S.base_valuation S.δ0 S.alpha_idempotent_on_projection
  have h_delta_pow_le_bound : ∀ d, approximate_derivation_conditions N (S.δ d) := fun d => by
    have e : (fun g => S_bound (S.w d g)) = (⇑N : F → ℝ) :=
      funext fun g => (h_nonzero_points_sum K F D S d g).trans (h_beta_nat_multiple g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have h_phi_2 : ∀ d, ∃ φ : F, ∀ g, N (S.δ d g - S.δ0 g - φ * D g) ≤ N 2 * N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := properties_compilation.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [h_beta_nat_multiple, Nat.cast_ofNat] using e
  have h_smul_eq : ∀ B : Fin 4 → F,
      exponent_selector (⇑N) B = if S.base_valuation (B 0) < S.base_valuation (B 1) then (1 / 7 : F) else 0 := fun B => by
    unfold exponent_selector; rw [h_beta_nat_multiple, h_beta_nat_multiple]; exact if_congr (valuation_order_iff_value_group_order S.base_valuation S.valuation_int_zero _ _).symm rfl rfl
  have h_norm_bound_10 : ∀ b, S_bound (def_delta_applied_term D S.base_valuation S.δ0 b) = (wt S.base_valuation (sorted_index_map S.base_valuation b) *
      N (linear_expression D S.δ0 (sorted_index_map S.base_valuation b) (exponent_selector (⇑N) (sorted_index_map S.base_valuation b)))) ^ 4 := fun b => by
    rw [h_smul_eq, h_beta_nat_multiple]; exact formula_valuation_exp_and_approximate_derivation D S.base_valuation S.δ0 (sorted_index_map S.base_valuation b)
  simp only [← h_beta_nat_multiple] at hH
  have h_h_le_u := hH (sorted_index_map S.base_valuation u) (by simp)
  have h_analytic_on_nhd := hH (swap_last_two (sorted_index_map S.base_valuation u)) (by simp)
  have h_shift_degree_eq := cyclic_shift_involutive (sorted_index_map S.base_valuation u)
  rw [h_shift_degree_eq] at h_analytic_on_nhd
  obtain ⟨discriminant_like_expression_bounded, combined_geometry_hyp⟩ : ∃ M, M = inductive_step_bounded_approximation_arrays N D S.δ0 (sorted_index_map S.base_valuation u) (wt S.base_valuation (sorted_index_map S.base_valuation u))
      (wt S.base_valuation (swap_last_two (sorted_index_map S.base_valuation u))) t θ := ⟨_, rfl⟩
  have m_pos_x : 0 < discriminant_like_expression_bounded := by
    rw [combined_geometry_hyp]; simp only [inductive_step_bounded_approximation_arrays]; exact lt_of_lt_of_le (mul_pos h_t_pos hθ) (le_max_left _ _)
  have kappa_height_nonneg : 0 ≤ κ * discriminant_like_expression_bounded := (mul_pos kappa_pos m_pos_x).le
  have key : ∀ B ∈ [sorted_index_map S.base_valuation u, swap_last_two (sorted_index_map S.base_valuation u)], ∀ b, sorted_index_map S.base_valuation b = B → ∀ d,
      ∃ X : ℝ, 0 ≤ X ∧ S_bound (def_delta_applied_term D (S.w d) (S.δ d) b) = (wt S.base_valuation B * X) ^ 4 ∧
        max (wt S.base_valuation B * X) (κ * discriminant_like_expression_bounded) =
          max (wt S.base_valuation B * N (linear_expression D S.δ0 B (exponent_selector (⇑N) B))) (κ * discriminant_like_expression_bounded) := by
    intro B hB b h_bounded_height_3n d
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := valuation_sort_is_permutation S.base_valuation u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs : ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have b_ne_zero_x : ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have second_deriv_bound : N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        approximation_condition_weighted_triple_approximation N D S.δ0 B (wt S.base_valuation B) (wt S.base_valuation (swap_last_two B)) t θ κ ∧
        approximation_condition_weighted_triple_approximation N D S.δ0 (swap_last_two B) (wt S.base_valuation (swap_last_two B)) (wt S.base_valuation B) t θ κ ∧
        inductive_step_bounded_approximation_arrays N D S.δ0 B (wt S.base_valuation B) (wt S.base_valuation (swap_last_two B)) t θ = discriminant_like_expression_bounded := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨h_h_le_u.1, h_h_le_u.2.1, h_h_le_u.2.2, h_analytic_on_nhd.2.2, combined_geometry_hyp.symm⟩
      · rw [h_shift_degree_eq]
        refine ⟨h_analytic_on_nhd.1, h_analytic_on_nhd.2.1, h_analytic_on_nhd.2.2, h_h_le_u.2.2, ?_⟩
        rw [combined_geometry_hyp]; simp only [inductive_step_bounded_approximation_arrays, h_shift_degree_eq]; congr 1; exact max_comm _ _
    obtain ⟨height_zero_one_bound, h23, hS, hS', h_eval_property⟩ := second_deriv_bound
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      valuation_permutation_identity D S.base_valuation (S.w d) (h_nonzero_points_sum K F D S d) S.valuation_int_zero (S.δ d) b
    rw [h_bounded_height_3n] at hπ hc hy
    refine ⟨N (linear_expression D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← h_beta_nat_multiple] at hy; exact hy
    · rw [← h_eval_property]
      simp only [← h_beta_nat_multiple] at hπ hc
      rcases hπ with hπ | hπ
      · exact nonarchimedean_max_symmetry D N h_abs_bound_3 S.δ0 (S.δ d) h_delta_nonneg (h_delta_pow_le_bound d) (h_phi_2 d) B hs b_ne_zero_x height_zero_one_bound h23 t θ κ _ _
          ht height_eq_one_when_in_ring hθ h_obtained_3 kappa_pos.le hκ
          (wt_nonneg_valuation_exp_and_approximate_derivation _ _) (wt_nonneg_valuation_exp_and_approximate_derivation _ _) hS hS' π hπ c hc
      · exact max_estimate_permutation_invariance D N h_abs_bound_3 S.δ0 (S.δ d) h_delta_nonneg (h_delta_pow_le_bound d) (h_phi_2 d) B hs b_ne_zero_x height_zero_one_bound h23 t θ κ _ _
          ht height_eq_one_when_in_ring hθ h_obtained_3 kappa_pos.le hκ (wt_nonneg_valuation_exp_and_approximate_derivation _ _) (wt_nonneg_valuation_exp_and_approximate_derivation _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact h_t_pos))
  obtain ⟨Y, log_height_nonneg_2, constant_valuation, h_def_4⟩ := hex ((κ * discriminant_like_expression_bounded) ^ 4) (pow_pos (mul_pos kappa_pos m_pos_x) 4)
  have kernel_nonzero_3 : ∀ a : Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact log_height_nonneg_2 (le_antisymm e zero_le)
  refine ⟨Y, log_height_nonneg_2, constant_valuation, ?_, ?_⟩
  · apply hlt
    have hΘ : S_bound Θ = θ ^ 2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [def_max_delta_term]
    rw [h_def_4, hmax, hmax, h_norm_bound_10, h_norm_bound_10, valuation_sort_commutes_with_cyclic_shift,
      hmul, house_pow_le_pow_house, house_pow_le_pow_house, hΘ, max_pow_four_identity _ _ (mul_nonneg (wt_nonneg_valuation_exp_and_approximate_derivation _ _) (N.nonneg _))
        (mul_nonneg (wt_nonneg_valuation_exp_and_approximate_derivation _ _) (N.nonneg _)),
      show t ^ 4 * (θ ^ 2) ^ 2 = (t * θ) ^ 4 by ring,
      max_pow_four_identity _ _ (le_max_of_le_left (mul_nonneg (wt_nonneg_valuation_exp_and_approximate_derivation _ _) (N.nonneg _)))
        (mul_pos h_t_pos hθ).le, max_comm (max _ _) (t * θ)]
    have e : max (t * θ) (max (wt S.base_valuation (sorted_index_map S.base_valuation u) *
        N (linear_expression D S.δ0 (sorted_index_map S.base_valuation u) (exponent_selector (⇑N) (sorted_index_map S.base_valuation u))))
        (wt S.base_valuation (swap_last_two (sorted_index_map S.base_valuation u)) *
          N (linear_expression D S.δ0 (swap_last_two (sorted_index_map S.base_valuation u)) (exponent_selector (⇑N) (swap_last_two (sorted_index_map S.base_valuation u)))))) = discriminant_like_expression_bounded := by
      rw [combined_geometry_hyp]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos m_pos_x 4) (pow_lt_one₀ kappa_pos.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (kernel_nonzero_3 _) (kernel_nonzero_3 _)).mpr
    have hb' : sorted_index_map S.base_valuation b ∈ [sorted_index_map S.base_valuation u, swap_last_two (sorted_index_map S.base_valuation u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [valuation_sort_commutes_with_cyclic_shift]; simp
    obtain ⟨X, h_log_height_nonneg_3, h_key_result_3, h_key_result_2⟩ := key _ hb' b rfl d
    rw [hmax, hmax, h_def_4, h_key_result_3, h_norm_bound_10 b,
      max_pow_four_identity _ _ (mul_nonneg (wt_nonneg_valuation_exp_and_approximate_derivation _ _) h_log_height_nonneg_3) kappa_height_nonneg,
      max_pow_four_identity _ _ (mul_nonneg (wt_nonneg_valuation_exp_and_approximate_derivation _ _) (N.nonneg _)) kappa_height_nonneg, h_key_result_2]

end nondegenerate_case_main_result

theorem nondegenerate_case_main_result : nondegenerate_case_property := by
  intro K F _ _ _ _ _ D u hu S L Θ hN morphism_evaluation_at_points
  exact ⟨bounded_height_framework.valuation_geometric_conditions.nondegenerate_case_main_result.derivation_bound_inequality K F D u hu S L Θ hN morphism_evaluation_at_points,
    bounded_height_framework.valuation_geometric_conditions.nondegenerate_case_main_result.existence_of_bounding_element K F D u hu S L Θ hN morphism_evaluation_at_points⟩

end bounded_height_framework.valuation_geometric_conditions
