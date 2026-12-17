import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace main_result_positivity

theorem valuation_of_lex_decomposition (x : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [valuation_int_part]

theorem zero_valuation_int_part_algebraic_laws : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]

theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, valuation_of_lex_decomposition]; simp

theorem second_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, valuation_of_lex_decomposition, valuation_of_lex_decomposition, valuation_of_lex_decomposition, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem log_valuation_inv (a : Γ) : valuation_int_part a⁻¹ = -valuation_int_part a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [zero_valuation_int_part_algebraic_laws]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, valuation_of_lex_decomposition, valuation_of_lex_decomposition]
  simp

theorem valuation_mul_nonneg {a b : Γ} (ha : 0 ≤ valuation_int_part a) (hb : 0 ≤ valuation_int_part b) : 0 ≤ valuation_int_part (a * b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [zero_valuation_int_part_algebraic_laws]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [zero_valuation_int_part_algebraic_laws]
  rw [second_component_multiplicative h1 h2]; omega

theorem valuation_mul_nonpos {a b : Γ} (ha : valuation_int_part a ≤ 0) (hb : valuation_int_part b ≤ 0) : valuation_int_part (a * b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [zero_valuation_int_part_algebraic_laws]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [zero_valuation_int_part_algebraic_laws]
  rw [second_component_multiplicative h1 h2]; omega

theorem norm_pow_valuation_derivation_core {a : Γ} (ha : 0 ≤ valuation_int_part a) (n : ℕ) : 0 ≤ valuation_int_part (a ^ n) := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ]; exact valuation_mul_nonneg ih ha

theorem valuation_pow_nonpos {a : Γ} (ha : valuation_int_part a ≤ 0) (n : ℕ) : valuation_int_part (a ^ n) ≤ 0 := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ]; exact valuation_mul_nonpos ih ha

theorem valuation_div_nonneg {a b : Γ} (ha : 0 ≤ valuation_int_part a) (hb : valuation_int_part b ≤ 0) : 0 ≤ valuation_int_part (a / b) := by
  rw [div_eq_mul_inv]; exact valuation_mul_nonneg ha (by rw [log_valuation_inv]; omega)

theorem valuation_div_nonpos {a b : Γ} (ha : valuation_int_part a ≤ 0) (hb : 0 ≤ valuation_int_part b) : valuation_int_part (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact valuation_mul_nonpos ha (by rw [log_valuation_inv]; omega)

theorem exists_unit_with_max_valuation {a b : Γ} (ha : 0 ≤ valuation_int_part a) (hb : 0 ≤ valuation_int_part b) : 0 ≤ valuation_int_part (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem valuation_max_nonpos {a b : Γ} (ha : valuation_int_part a ≤ 0) (hb : valuation_int_part b ≤ 0) : valuation_int_part (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem valuation_min_nonneg {a b : Γ} (ha : 0 ≤ valuation_int_part a) (hb : 0 ≤ valuation_int_part b) : 0 ≤ valuation_int_part (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem valuation_min_nonpos {a b : Γ} (ha : valuation_int_part a ≤ 0) (hb : valuation_int_part b ≤ 0) : valuation_int_part (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem valuation_bot_eq_zero : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le

theorem valuation_finset_sup_nonneg {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ valuation_int_part (f i)) :
    0 ≤ valuation_int_part (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ valuation_int_part a) (by rw [valuation_bot_eq_zero]; simp [zero_valuation_int_part_algebraic_laws])
    (fun _ ha _ hb => exists_unit_with_max_valuation ha hb) (fun i _ => h i)

theorem sup_of_nonpos_le_zero {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, valuation_int_part (f i) ≤ 0) :
    valuation_int_part (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => valuation_int_part a ≤ 0) (by rw [valuation_bot_eq_zero]; simp [zero_valuation_int_part_algebraic_laws])
    (fun _ ha _ hb => valuation_max_nonpos ha hb) (fun i _ => h i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (x : F) : Prop := x ∈ R ∧ x⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem unit_group_mul {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem unit_group_inv {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem unit_group_div {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact unit_group_mul hx (unit_group_inv hy)

theorem unit_group_neg {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem unit_group_pow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem unit_group_two : U R (2 : F) :=
  ⟨by have := R.algebraMap_mem (2 : K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹ : K); rwa [map_inv₀, map_ofNat] at this⟩

def message_type (R : Subalgebra K F) (v : Fin 4 → F) : Prop := ∀ i j, U R (v i) ∧ U R (v i + v j)

theorem good_tuple_perm_invariant {v : Fin 4 → F} (h : message_type R v) (σ : Equiv.Perm (Fin 4)) : message_type R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)

theorem good_tuple_triple_invariant {v : Fin 4 → F} (h : message_type R v) (i : Fin 3) : message_type R (good_tuple_drop i v) :=
  good_tuple_perm_invariant h _

theorem good_tuple_neg_invariant {v : Fin 4 → F} (h : message_type R v) : message_type R (swap_last_two v) := by
  have key : ∀ i, ∃ j, swap_last_two v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b

variable {D : Derivation K F F} {δ q : F → F}

theorem quotient_in_set (hD : ∀ g ∈ R, D g ∈ R) {g : F} (hg : U R g) : bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main D g ∈ R := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2

theorem mixed_expr_in_set (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) {g h : F} (hg : U R g)
    (hh : U R h) : bounded_height_framework.valuation_dichotomy_main.delta_symbol_half D δ g h ∈ R := by
  unfold bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (unit_group_mul hg hh).2) unit_group_two.2

theorem trilinear_op_preserves_units (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    {g h : F} (hg : U R g) (hh : U R h) : bounded_height_framework.valuation_dichotomy_main.submodule_x D δ q g h ∈ R := by
  unfold bounded_height_framework.valuation_dichotomy_main.submodule_x
  have e1 : q g / g ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (unit_group_pow hg 2).2
  have e2 : q h / h ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (unit_group_pow hh 2).2
  have a := mixed_expr_in_set hD hδ hg hh
  have b := quotient_in_set hD hg
  have c := quotient_in_set hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)

variable {w : Valuation F Γ}

theorem weight_zero_on_units (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g)) {x : F} (hx : U R x) : valuation_int_part (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, log_valuation_inv] at h2; omega

end

end main_result_positivity

namespace main_result_positivity

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  {D : Derivation K F F} {δ q : F → F} {w : Valuation F Γ} {v : Fin 4 → F}

theorem div_unit_in_subalgebra {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem weight_zero (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g)) (boolean_component_weight : message_type R v) : valuation_int_part (norm_sup w v) = 0 := by
  unfold bounded_height_framework.derivation_valuation_complex.norm_sup
  have h1 := valuation_finset_sup_nonneg Finset.univ (fun i => w (v i)) fun i => (weight_zero_on_units hw (boolean_component_weight i i).1).ge
  have h2 := sup_of_nonpos_le_zero Finset.univ (fun i => w (v i)) fun i => (weight_zero_on_units hw (boolean_component_weight i i).1).le
  omega

theorem weight_zero_valuation_and_unit_group_properties (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g)) (boolean_component_weight : message_type R v) : valuation_int_part (min_pair_ratio w v) = 0 := by
  unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
  have a : ∀ i, valuation_int_part (w (v i)) = 0 := fun i => weight_zero_on_units hw (boolean_component_weight i i).1
  have n := weight_zero hw boolean_component_weight
  have h1 := valuation_div_nonneg (valuation_min_nonneg (exists_unit_with_max_valuation (a 0).ge (a 1).ge) (exists_unit_with_max_valuation (a 2).ge (a 3).ge)) n.le
  have h2 := valuation_div_nonpos (valuation_min_nonpos (valuation_max_nonpos (a 0).le (a 1).le) (valuation_max_nonpos (a 2).le (a 3).le)) n.ge
  omega

theorem weight_nonneg_pp (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g)) (boolean_component_weight : message_type R v) (i j : Fin 4) :
    0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.pp D w v i j) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  exact valuation_div_nonneg (hw _ (mul_mem (mul_mem (boolean_component_weight i i).1.1 (boolean_component_weight j j).1.1)
    (pow_mem (quotient_in_set hD (unit_group_div (boolean_component_weight i i).1 (boolean_component_weight j j).1)) 7))) (valuation_pow_nonpos (weight_zero hw boolean_component_weight).le 2)

theorem weight_nonneg_x (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g)) (boolean_component_weight : message_type R v) :
    0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.pair_sup D w v) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  exact valuation_finset_sup_nonneg _ _ fun c => weight_nonneg_pp hD hw boolean_component_weight c.1 c.2

theorem nonneg_single_derivative (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g)) (boolean_component_weight : message_type R v) :
    0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v) := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  exact exists_unit_with_max_valuation (weight_nonneg_pp hD hw boolean_component_weight 0 1) (weight_nonneg_pp hD hw boolean_component_weight 2 3)

theorem nonneg_double_derivative (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g))
    (boolean_component_weight : message_type R v) : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.product_weight D w δ v) := by
  unfold bounded_height_framework.valuation_dichotomy_main.product_weight
  exact valuation_div_nonneg (hw _ (mul_mem (prod_mem fun i _ => (boolean_component_weight i i).1.1)
    (pow_mem (mixed_expr_in_set hD hδ (unit_group_div (boolean_component_weight 1 1).1 (boolean_component_weight 3 3).1) (unit_group_div (boolean_component_weight 2 2).1 (boolean_component_weight 3 3).1)) 7)))
    (valuation_pow_nonpos (weight_zero hw boolean_component_weight).le 4)

theorem triple_expr_in_set (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (boolean_component_weight : message_type R v) :
    bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ v ∈ R := by
  unfold bounded_height_framework.valuation_dichotomy_main.sum_ratio_term
  exact div_unit_in_subalgebra (mul_mem (boolean_component_weight 0 1).2.1
    (mixed_expr_in_set hD hδ (unit_group_div (boolean_component_weight 1 1).1 (boolean_component_weight 3 3).1) (unit_group_div (boolean_component_weight 0 1).2 (boolean_component_weight 3 3).1)))
    (unit_group_mul (boolean_component_weight 1 1).1 (boolean_component_weight 3 3).1)

theorem nonneg_derivative_delta_weighted (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g))
    (boolean_component_weight : message_type R v) : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ v) := by
  unfold bounded_height_framework.valuation_dichotomy_main.case_bound
  split_ifs
  · exact valuation_mul_nonneg (hw _ (mul_mem (prod_mem fun i _ => (boolean_component_weight i i).1.1)
      (pow_mem (triple_expr_in_set hD hδ boolean_component_weight) 7))) (norm_pow_valuation_derivation_core (weight_zero hw boolean_component_weight).ge 3)
  · exact nonneg_double_derivative hD hδ hw boolean_component_weight
  · exact nonneg_double_derivative hD hδ hw (good_tuple_neg_invariant boolean_component_weight)

theorem nonneg_second_derivative_delta_weighted (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g))
    (boolean_component_weight : message_type R v) : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.key_bound D w δ v) := by
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  have e := weight_nonneg_x hD hw boolean_component_weight
  have n := nonneg_single_derivative hD hw boolean_component_weight
  have s := weight_zero_valuation_and_unit_group_properties hw boolean_component_weight
  have j := nonneg_derivative_delta_weighted hD hδ hw boolean_component_weight
  have a : valuation_int_part (w (v 0 + v 1)) = 0 := weight_zero_on_units hw (boolean_component_weight 0 1).2
  have m := weight_zero hw boolean_component_weight
  exact exists_unit_with_max_valuation (exists_unit_with_max_valuation (norm_pow_valuation_derivation_core (valuation_mul_nonneg e n) 7)
    (norm_pow_valuation_derivation_core (valuation_div_nonneg (valuation_mul_nonneg (norm_pow_valuation_derivation_core (valuation_div_nonneg a.ge m.le) 7) (norm_pow_valuation_derivation_core e 2)) (valuation_pow_nonpos s.le 5)) 7))
    (exists_unit_with_max_valuation (valuation_mul_nonneg (norm_pow_valuation_derivation_core (valuation_mul_nonneg s.ge e) 6) (norm_pow_valuation_derivation_core j 8)) (norm_pow_valuation_derivation_core j 14))

theorem nonneg_iterated_derivative_delta_weighted (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g))
    (boolean_component_weight : message_type R v) : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ v) := by
  unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
  split_ifs
  · exact nonneg_second_derivative_delta_weighted hD hδ hw (good_tuple_triple_invariant boolean_component_weight _)
  · exact norm_pow_valuation_derivation_core (exists_unit_with_max_valuation (weight_nonneg_x hD hw boolean_component_weight) (valuation_finset_sup_nonneg _ _ fun _ => nonneg_double_derivative hD hδ hw (good_tuple_perm_invariant boolean_component_weight _))) 14

theorem derivative_delta_quotient_in_ring (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (boolean_component_weight : message_type R v) : bounded_height_framework.valuation_dichotomy_main.specific_cross_term D δ q v ∈ R := by
  unfold bounded_height_framework.valuation_dichotomy_main.specific_cross_term
  exact trilinear_op_preserves_units hD hδ hq (unit_group_div (unit_group_neg (boolean_component_weight 1 1).1) (boolean_component_weight 3 3).1)
    (unit_group_div (unit_group_neg (boolean_component_weight 2 2).1) (boolean_component_weight 3 3).1)

theorem derivative_delta_quotient_sum_zero_in_ring (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (boolean_component_weight : message_type R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) :
    bounded_height_framework.valuation_dichotomy_main.normalized_cross_term D δ q v ∈ R := by
  have hb : U R ((v 0 + v 1) / v 3) := unit_group_div (boolean_component_weight 0 1).2 (boolean_component_weight 3 3).1
  have hU : U R (-v 1 / v 3) := unit_group_div (unit_group_neg (boolean_component_weight 1 1).1) (boolean_component_weight 3 3).1
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1 : U R ((1 + (v 0 + v 1) / v 3) ^ 2) := by
    rw [e]; exact unit_group_pow (unit_group_neg (unit_group_div (boolean_component_weight 2 2).1 (boolean_component_weight 3 3).1)) 2
  dsimp only [bounded_height_framework.valuation_dichotomy_main.normalized_cross_term]
  exact div_unit_in_subalgebra (add_mem (mul_mem (pow_mem hb.1 2) (trilinear_op_preserves_units hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (quotient_in_set hD hU)) (sub_mem (quotient_in_set hD hb) (quotient_in_set hD hU)))) h1

theorem single_derivative_in_ring (hD : ∀ g ∈ R, D g ∈ R) (boolean_component_weight : message_type R v) : bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios D v ∈ R := by
  unfold bounded_height_framework.valuation_dichotomy_main.weight_function_sum_of_ratios
  exact add_mem (quotient_in_set hD (unit_group_div (boolean_component_weight 0 0).1 (boolean_component_weight 1 1).1)) (quotient_in_set hD (unit_group_div (boolean_component_weight 2 2).1 (boolean_component_weight 3 3).1))

theorem derivative_delta_quotient_element_in_ring (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (boolean_component_weight : message_type R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) {E : F}
    (hE : bounded_height_framework.valuation_dichotomy_main.solution_form D w δ q v E) : E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact div_unit_in_subalgebra (derivative_delta_quotient_sum_zero_in_ring hD hδ hq boolean_component_weight hs h3) (boolean_component_weight 0 0).1
  · exact div_unit_in_subalgebra (derivative_delta_quotient_in_ring hD hδ hq boolean_component_weight) (boolean_component_weight 0 0).1
  · exact add_mem (div_unit_in_subalgebra (mul_mem (boolean_component_weight 0 0).1.1 (derivative_delta_quotient_in_ring hD hδ hq (good_tuple_perm_invariant boolean_component_weight _)))
      (unit_group_pow (boolean_component_weight 2 2).1 2))
      (div_unit_in_subalgebra (mul_mem (quotient_in_set hD (unit_group_div (boolean_component_weight 1 1).1 (boolean_component_weight 3 3).1)) (single_derivative_in_ring hD boolean_component_weight)) (boolean_component_weight 2 2).1)

theorem nonneg_componentwise_derivative_delta_quotient (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hw : ∀ g ∈ R, 0 ≤ valuation_int_part (w g)) {u : Fin 4 → F} (hu : message_type R u) (hs : ∑ i, u i = 0)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (k : Fin 4) : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.normed_field_to_absolute_value_eq_norm D w δ q u k) := by
  unfold bounded_height_framework.valuation_dichotomy_main.normed_field_to_absolute_value_eq_norm
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have boolean_component_weight := good_tuple_perm_invariant hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0 + (u ∘ h.choose.1) 1 + (u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := derivative_delta_quotient_element_in_ring hD hδ hq boolean_component_weight hs' (kernel_nonzero_3 _) hc
    unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r
    exact norm_pow_valuation_derivation_core (hw _ (div_unit_in_subalgebra (mul_mem (pow_mem (prod_mem fun i _ => (boolean_component_weight i i).1.1) 2)
      (pow_mem hE 7)) (boolean_component_weight 0 0).1)) 7
  · simp [zero_valuation_int_part_algebraic_laws]

end

end main_result_positivity

theorem main_result_positivity : choice_nonneg_valuation := by
  intro K F _ _ _ _ _ D u h_solution_exists S q0 q _ _ _ d B hB
  have hu : ∀ R : Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → main_result_positivity.message_type R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, h_subalgebra_le, hR⟩ := hF
    exact main_result_positivity.nonneg_iterated_derivative_delta_weighted (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R h_subalgebra_le)
  · obtain ⟨R, h_subalgebra_le, hR⟩ := hF
    exact main_result_positivity.nonneg_componentwise_derivative_delta_quotient (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R h_subalgebra_le) h_solution_exists.eq h_solution_exists.ne k

end bounded_height_framework.valuation_dichotomy_main
