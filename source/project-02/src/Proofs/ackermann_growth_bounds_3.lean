import Proofs.adic_valuation_chain

noncomputable section

open NumberField Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
open Cone coefficient_bundle

private def tower_bound_def_adic_valuation_main_theorems (b : ℕ) : ℕ := (b + 2) ^ (b + 2)

private theorem sq_le_ack3 (a : ℕ) : a ^ 2 ≤ ack 3 a := by
  have h := ack_add_one_sq_lt_ack_add_three 0 a
  rw [ack_zero] at h
  exact le_trans (Nat.pow_le_pow_left (by omega) 2) h

private theorem shifted_sq_le_ack3 (b : ℕ) : (b + 2) ^ 2 ≤ ack 3 b := by
  have h := ack_add_one_sq_lt_ack_add_three 0 b
  rw [ack_zero] at h
  exact h

private theorem two_pow_x_le_ackermann_3 (a : ℕ) : 2 ^ a ≤ ack 3 a := by
  rw [ack_three]
  have h1 : 2 ^ (a + 3) = 2 ^ a * 8 := by rw [pow_add]; norm_num
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  omega

private theorem linear_le_ack3_shifted (b : ℕ) : 2 * b + 99 ≤ ack 3 (b + 4) := by
  rw [ack_three]
  have h1 : 2 ^ (b + 4 + 3) = 2 ^ b * 128 := by rw [show b + 4 + 3 = b + 7 by ring, pow_add]; norm_num
  have h2 : b < 2 ^ b := Nat.lt_two_pow_self
  omega

private theorem factorial_le_double_exp (a : ℕ) : a.factorial ≤ 2 ^ (a ^ 2) :=
  calc a.factorial ≤ a ^ a := Nat.factorial_le_pow a
    _ ≤ (2 ^ a) ^ a := Nat.pow_le_pow_left Nat.lt_two_pow_self.le a
    _ = 2 ^ (a ^ 2) := by rw [← pow_mul, pow_two]

private theorem iterate_le_ackermann {f : ℕ → ℕ} {m : ℕ} (hf : ∀ x, f x ≤ ack m x) (b : ℕ) :
    ∀ k, f^[k] b ≤ ack (m + 1) (b + k)
  | 0 => (lt_ack_right _ _).le
  | k + 1 => by
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact (hf _).trans (ack_mono_right m (iterate_le_ackermann hf b k))

private theorem tower_bound_le_ack5 (b : ℕ) : tower_bound_def_adic_valuation_main_theorems b ≤ ack 5 b :=
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) ^ 2) := by rw [← pow_mul, pow_two]
    _ ≤ ack 3 ((b + 2) ^ 2) := two_pow_x_le_ackermann_3 _
    _ ≤ ack 3 (ack 3 b) := ack_mono_right 3 (shifted_sq_le_ack3 b)
    _ ≤ ack 5 b := (ack_ack_lt_ack_max_add_two 3 3 b).le

private theorem iterated_tower_le_ack12 (b : ℕ) : iterated_99_composition tower_bound_def_adic_valuation_main_theorems b ≤ ack 12 (b + 4) := by
  have h_iterate_bound_42 : tower_bound_def_adic_valuation_main_theorems^[99] b ≤ ack 8 (b + 4) :=
    calc tower_bound_def_adic_valuation_main_theorems^[99] b ≤ ack 6 (b + 99) := iterate_le_ackermann tower_bound_le_ack5 b 99
      _ ≤ ack 6 (ack 3 (b + 4)) := ack_mono_right 6 ((by omega : b + 99 ≤ 2 * b + 99).trans
          (linear_le_ack3_shifted b))
      _ ≤ ack 8 (b + 4) := (ack_ack_lt_ack_max_add_two 6 3 _).le
  have hb : b + 4 < ack 8 (b + 4) := lt_ack_right _ _
  have hsum : b + tower_bound_def_adic_valuation_main_theorems^[99] b ≤ ack 10 (b + 4) :=
    calc b + tower_bound_def_adic_valuation_main_theorems^[99] b ≤ ack 2 (ack 8 (b + 4)) := by rw [ack_two]; omega
      _ ≤ ack 10 (b + 4) := (ack_ack_lt_ack_max_add_two 2 8 _).le
  calc iterated_99_composition tower_bound_def_adic_valuation_main_theorems b ≤ ack 6 (b + tower_bound_def_adic_valuation_main_theorems^[99] b) := iterate_le_ackermann tower_bound_le_ack5 b _
    _ ≤ ack 6 (ack 10 (b + 4)) := ack_mono_right 6 hsum
    _ ≤ ack 12 (b + 4) := (ack_ack_lt_ack_max_add_two 6 10 _).le

private theorem holds_for_tower_bound_adic_valuation_main_theorems_2 : good_function_structure_probabilistic_independence_bounds tower_bound_def_adic_valuation_main_theorems := by
  refine ⟨fun a b hab => ?_, fun _ => le_rfl⟩
  unfold tower_bound_def_adic_valuation_main_theorems
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem holds_for_tower_bound_adic_valuation_main_theorems_3 : level_relation 1 tower_bound_def_adic_valuation_main_theorems (iterated_99_composition tower_bound_def_adic_valuation_main_theorems) :=
  ⟨holds_for_tower_bound_adic_valuation_main_theorems_2, fun b => by rw [Function.iterate_one]⟩

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {P : MvPolynomial σ ℤ} {s s' : ℕ} (h : bounded_height_number_field_structure s P) (hs : s ≤ s') :
    bounded_height_number_field_structure s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem size_monotone_inductive_step_arithmetic {Q : System} {s s' : ℕ} (h : Q.has_nat_size s) (hs : s ≤ s') : Q.has_nat_size s' :=
  ⟨h.1.trans hs, fun i => ⟨poly_degree_monotone_algebraic_independence_bounding (h.2 i).1 hs,
    fun S => ⟨poly_degree_monotone_algebraic_independence_bounding ((h.2 i).2 S).1 hs, poly_degree_monotone_algebraic_independence_bounding ((h.2 i).2 S).2 hs⟩⟩⟩

private theorem discriminant_log_inequality (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (F : Type) [Field F] [NumberField F]
    (S : Set (FinitePlace F)) : 0 ≤ sum_log_abs_norm_places S + Real.log |(discr F : ℝ)| := by
  have h1 : 0 ≤ sum_log_abs_norm_places S := (tensor_add_subgroup_closure.1 F S S).1
  have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h2]

private theorem system_property_monotone_relaxation (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) {Q : System} {r r' : ℕ} {ε ε' B B' : ℝ}
    (h : Q.cone_system_height_sum_bound r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : Q.cone_system_height_sum_bound r' ε' B' := by
  intro F _ _ hF x S hx hS cone_satisfaction
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := h F (hF.trans hr) x S hx hS cone_satisfaction
  refine ⟨E, inferInstance, inferInstance, inferInstance, a, b, ha, hb, hfin, hsum.trans ?_⟩
  have hP := discriminant_log_inequality tensor_add_subgroup_closure F S
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hP) hB)
    (Nat.cast_nonneg _)

private theorem bound_property_monotone_in_B {g r : ℕ} {ε B B' : ℝ} (h : uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε B) (hB : B ≤ B') :
    uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε B' := by
  intro F _ _ hF A S hA hS
  obtain ⟨E, _, _, _, μ, ν, h1, h2, h3, h4⟩ := h F hF A S hA hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h1, h2, h3,
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem ackermann_bound_11 {g s : ℕ} (hg : g ≤ s) :
    s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 11 s := by
  have hp : 4 * g + 4 ≤ ack 4 s :=
    calc 4 * g + 4 ≤ ack 2 (ack 2 s) := by rw [ack_two, ack_two]; omega
      _ ≤ ack 4 s := (ack_ack_lt_ack_max_add_two 2 2 s).le
  have hp2 : 2 ^ (4 * g + 4) ^ 2 ≤ ack 7 s :=
    calc 2 ^ (4 * g + 4) ^ 2 ≤ ack 3 ((4 * g + 4) ^ 2) := two_pow_x_le_ackermann_3 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (sq_le_ack3 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 4 s) := ack_mono_right 5 hp
      _ ≤ ack 7 s := (ack_ack_lt_ack_max_add_two 5 4 s).le
  have hn : (4 * g + 2) ^ 4 ≤ ack 5 (4 * g + 4) :=
    calc (4 * g + 2) ^ 4 ≤ ((4 * g + 4) ^ 2) ^ 2 := by
          rw [← pow_mul]; exact Nat.pow_le_pow_left (by omega) 4
      _ ≤ ack 3 ((4 * g + 4) ^ 2) := sq_le_ack3 _
      _ ≤ ack 3 (ack 3 (4 * g + 4)) := ack_mono_right 3 (sq_le_ack3 _)
      _ ≤ ack 5 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
  have h_j_bound_5 : small g ≤ ack 9 s :=
    calc small g = ((4 * g + 2) ^ 4).factorial := rfl
      _ ≤ 2 ^ (((4 * g + 2) ^ 4) ^ 2) := factorial_le_double_exp _
      _ ≤ ack 3 (((4 * g + 2) ^ 4) ^ 2) := two_pow_x_le_ackermann_3 _
      _ ≤ ack 3 (ack 3 ((4 * g + 2) ^ 4)) := ack_mono_right 3 (sq_le_ack3 _)
      _ ≤ ack 5 ((4 * g + 2) ^ 4) := (ack_ack_lt_ack_max_add_two 3 3 _).le
      _ ≤ ack 5 (ack 5 (4 * g + 4)) := ack_mono_right 5 hn
      _ ≤ ack 7 (4 * g + 4) := (ack_ack_lt_ack_max_add_two 5 5 _).le
      _ ≤ ack 7 (ack 4 s) := ack_mono_right 7 hp
      _ ≤ ack 9 s := (ack_ack_lt_ack_max_add_two 7 4 s).le
  have iterate_monotone_x : ack 7 s ≤ ack 9 s := ack_le_ack (by norm_num) le_rfl
  have hs : s ≤ ack 9 s := (lt_ack_right 9 s).le
  calc s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 9 s * (3 * ack 9 s) := Nat.mul_le_mul hs (by omega)
    _ ≤ ack 2 (ack 9 s) ^ 2 := by rw [ack_two]; nlinarith
    _ ≤ ack 3 (ack 2 (ack 9 s)) := sq_le_ack3 _
    _ ≤ ack 5 (ack 9 s) := (ack_ack_lt_ack_max_add_two 3 2 _).le
    _ ≤ ack 11 s := (ack_ack_lt_ack_max_add_two 5 9 s).le

private theorem ackermann_bound_19 {g s : ℕ} (hg : g ≤ s) : iterated_99_composition tower_bound_def_adic_valuation_main_theorems g + s + 6 ≤ ack 19 (s + 4) := by
  have h1 := (iterated_tower_le_ack12 g).trans (ack_mono_right 12 (by omega : g + 4 ≤ s + 4))
  have h2 : s + 4 < ack 12 (s + 4) := lt_ack_right _ _
  calc iterated_99_composition tower_bound_def_adic_valuation_main_theorems g + s + 6 ≤ ack 2 (ack 12 (s + 4)) := by rw [ack_two]; omega
    _ ≤ ack 14 (s + 4) := (ack_ack_lt_ack_max_add_two 2 12 _).le
    _ ≤ ack 19 (s + 4) := ack_le_ack (by norm_num) le_rfl

private theorem ackermann_18_19_comparison {g s t : ℕ} (hg : g ≤ s) (hst : s ≤ t) (ht : t + 6 ≤ ack 19 (s + 4)) :
    ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 19 (s + 5) := by
  have hX := (ackermann_bound_11 hg).trans (ack_le_ack (by norm_num : 11 ≤ 18) (by omega : s ≤ t + 5))
  calc ack 18 (t + 5) + s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ ack 2 (ack 18 (t + 5)) := by
        rw [ack_two]; omega
    _ ≤ ack 17 (ack 18 (t + 5)) := ack_le_ack (by norm_num) le_rfl
    _ = ack 18 (t + 6) := (ack_succ_succ 17 (t + 5)).symm
    _ ≤ ack 18 (ack 19 (s + 4)) := ack_mono_right 18 ht
    _ = ack 19 (s + 5) := (ack_succ_succ 18 (s + 4)).symm

private theorem achieved_with_ackermann_bound (tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture) (galois_invariant_subfield : existence_of_encoding_system)
    (f_is_additive : holds_for_all_encodings System.entropy_admissibility) (triple_from_pair : holds_for_all_encodings System.differential_operator_structure)
    (height : cone_system_growth_condition fun s => ack 18 (s + 5)) (encoding_height_bound : epsilon_bound_propagation) {g t r : ℕ} {ε : ℝ}
    (hg : 0 < g) (ht : iterated_99_composition tower_bound_def_adic_valuation_main_theorems g ≤ t) (hr : r ≤ t) (hε : 1 / ((t : ℝ) + 1) ≤ ε) :
    uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε (ack 18 (t + 5) + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g)) := by
  refine encoding_height_bound g r ε _ hg fun S₀ hS => ?_
  obtain ⟨Q, co, cell, hD, hsize⟩ := galois_invariant_subfield _ _ holds_for_tower_bound_adic_valuation_main_theorems_3 g S₀ hg hS
  have hQ := height t Q (size_monotone_inductive_step_arithmetic hsize ht) (f_is_additive g S₀ Q co cell hg hD) (triple_from_pair g S₀ Q co cell hg hD)
  exact ⟨Q, co, cell, hD, system_property_monotone_relaxation tensor_add_subgroup_closure hQ hr hε le_rfl⟩

theorem modular_form_main_implication : prop_implication_i_statement := by
  intro tensor_add_subgroup_closure galois_invariant_subfield f_is_additive triple_from_pair height encoding_height_bound
  refine ⟨fun s g hg hgs => ?_, fun g r hg ε hε => ?_⟩
  · have hε : 1 / (((iterated_99_composition tower_bound_def_adic_valuation_main_theorems g + s : ℕ) : ℝ) + 1) ≤ 1 / ((s : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ iterated_99_composition tower_bound_def_adic_valuation_main_theorems g)])
    refine bound_property_monotone_in_B (achieved_with_ackermann_bound tensor_add_subgroup_closure galois_invariant_subfield f_is_additive triple_from_pair height encoding_height_bound hg
      (by omega) (by omega) hε) ?_
    exact_mod_cast ackermann_18_19_comparison hgs (by omega) (by have := ackermann_bound_19 hgs; omega)
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨_, achieved_with_ackermann_bound tensor_add_subgroup_closure galois_invariant_subfield f_is_additive triple_from_pair height encoding_height_bound (t := iterated_99_composition tower_bound_def_adic_valuation_main_theorems g + r + n) hg
      (by omega) (by omega) ?_⟩
    generalize iterated_99_composition tower_bound_def_adic_valuation_main_theorems g = J
    have hn' : (n : ℝ) ≤ ((J + r + n : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : 1 < n * ε := (div_lt_iff₀ hε).mp hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure
