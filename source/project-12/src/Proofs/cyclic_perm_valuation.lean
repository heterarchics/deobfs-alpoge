import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace cyclic_permutation_valuation_order

theorem min_valuation_perm_invariant_cyclic_permutation_valuation_order {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    norm_sup w (u ∘ π) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem pp_perm_reindex_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) (a b : Fin 4) :
    pp D w (u ∘ π) a b = pp D w u (π a) (π b) := by
  simp only [pp, min_valuation_perm_invariant_cyclic_permutation_valuation_order]; rfl

def double_swap_perm : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem cyclic_perm_zero : double_swap_perm 0 = 2 := by decide
theorem cyclic_perm_one : double_swap_perm 1 = 3 := by decide
theorem cyclic_perm_two : double_swap_perm 2 = 0 := by decide
theorem cyclic_perm_three : double_swap_perm 3 = 1 := by decide

theorem cyclic_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ ((σ * double_swap_perm : Perm (Fin 4)) : Fin 4 → Fin 4)) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order]
  simp only [Perm.coe_mul, Function.comp_apply, cyclic_perm_zero, cyclic_perm_one, cyclic_perm_two, cyclic_perm_three]
  exact max_comm _ _

theorem quotient_rule_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main D (x / y) = D x / x - D y / y := by
  unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem derivation_log_ratio_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (b : Fin 4) :
    ∑ i, u i * (D (u i) / u i - D (u b) / u b) = 0 := by
  have h1 : ∀ i, u i * (D (u i) / u i - D (u b) / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [mul_sub]
    congr 1
    field_simp [h_solution_exists.ne i]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, h_solution_exists.eq, map_zero,
    zero_mul, sub_zero]

theorem ordered_group_power_max_bound {A B C E e1 e2 ratio_bilinear_derivation_difference : Γ} (hA : A ≠ 0) (hC : C ≤ A) (hE : E ≤ A)
    (h : A * e1 ≤ max (C * e2) (E * ratio_bilinear_derivation_difference)) :
    A * B * e1 ^ 7 ≤ max (C * B * e2 ^ 7) (E * B * ratio_bilinear_derivation_difference ^ 7) := by
  have key : ∀ X e : Γ, X ≤ A → A * e1 ≤ X * e → A * B * e1 ^ 7 ≤ X * B * e ^ 7 := by
    intro X e hX h1
    have hpos : (0 : Γ) < A ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ hA)
    have h7 : ∀ Y : Γ, Y ^ 7 = Y ^ 6 * Y := fun Y => pow_succ Y 6
    have h_finrank_sum_eq : A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := by
      rw [mul_pow, h7 A]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    have finrank_dual_sum : B * (X * e) ^ 7 = X ^ 6 * (X * B * e ^ 7) := by
      rw [mul_pow, h7 X]
      simp only [mul_comm, mul_assoc, mul_left_comm]
    apply le_of_mul_le_mul_left _ hpos
    calc A ^ 6 * (A * B * e1 ^ 7) = B * (A * e1) ^ 7 := h_finrank_sum_eq
      _ ≤ B * (X * e) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h1 7)
      _ = X ^ 6 * (X * B * e ^ 7) := finrank_dual_sum
      _ ≤ A ^ 6 * (X * B * e ^ 7) := mul_le_mul' (pow_le_pow_left' hX 6) le_rfl
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (key C e2 hC h)
  · exact le_max_of_le_right (key E ratio_bilinear_derivation_difference hE h)

theorem ordered_group_product_max_bound {A B C e1 e2 ratio_bilinear_derivation_difference : Γ} (hA : A ≤ C) (hB : B ≤ C) (h : e1 ≤ max e2 ratio_bilinear_derivation_difference) :
    A * B * e1 ^ 7 ≤ max (A * C * e2 ^ 7) (C * B * ratio_bilinear_derivation_difference ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' le_rfl hB) (pow_le_pow_left' h 7))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' hA le_rfl) (pow_le_pow_left' h 7))

theorem pp_triangle_inequality_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (a b c d : Fin 4)
    (hcov : ∀ m : Fin 4, m = a ∨ m = b ∨ m = c ∨ m = d)
    (hPb : u a * (D (u a) / u a - D (u b) / u b) + u c * (D (u c) / u c - D (u b) / u b)
      + u d * (D (u d) / u d - D (u b) / u b) = 0)
    (hPa : u b * (D (u b) / u b - D (u a) / u a) + u c * (D (u c) / u c - D (u a) / u a)
      + u d * (D (u d) / u d - D (u a) / u a) = 0) :
    pp D w u a b ≤
      max (max (pp D w u a c) (pp D w u c b)) (max (pp D w u a d) (pp D w u d b)) := by
  have hpp : ∀ x y, pp D w u x y =
      w (u x) * w (u y) * w (D (u x) / u x - D (u y) / u y) ^ 7 / norm_sup w u ^ 2 := by
    intro x y
    unfold pp
    rw [quotient_rule_cyclic_permutation_valuation_order D (h_solution_exists.ne x) (h_solution_exists.ne y), map_mul, map_mul, map_pow]
  have hmono : Monotone (fun x : Γ => x / norm_sup w u ^ 2) := fun x y h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  have exponential_inverse_for_level_two : ∀ x y : Γ, max (x / norm_sup w u ^ 2) (y / norm_sup w u ^ 2) = max x y / norm_sup w u ^ 2 :=
    fun x y => (hmono.map_max (a := x) (b := y)).symm
  rw [hpp a b, hpp a c, hpp c b, hpp a d, hpp d b, exponential_inverse_for_level_two, exponential_inverse_for_level_two, exponential_inverse_for_level_two]
  apply hmono
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hmax : ∀ i, w (u i) ≤ w (u m) := fun i => by
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    rw [hm] at this
    exact this
  have kernel_nonzero_3 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (h_solution_exists.ne i)
  set va := D (u a) / u a
  set vb := D (u b) / u b
  set pi_coding := D (u c) / u c
  set prime_divisor_valuation_one := D (u d) / u d
  rcases hcov m with h | h | h | h <;> rw [h] at hmax
  · have intertwining_structured_decomposition_partition_3 : w (u a) * w (va - vb) ≤ max (w (u c) * w (pi_coding - vb)) (w (u d) * w (prime_divisor_valuation_one - vb)) := by
      have e : u a * (va - vb) = -(u c * (pi_coding - vb) + u d * (prime_divisor_valuation_one - vb)) := by
        linear_combination hPb
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := ordered_group_power_max_bound (B := w (u b)) (kernel_nonzero_3 a) (hmax c) (hmax d) intertwining_structured_decomposition_partition_3
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_of_le_right (le_max_right _ _)))
  · have intertwining_structured_decomposition_partition_3 : w (u b) * w (vb - va) ≤ max (w (u c) * w (pi_coding - va)) (w (u d) * w (prime_divisor_valuation_one - va)) := by
      have e : u b * (vb - va) = -(u c * (pi_coding - va) + u d * (prime_divisor_valuation_one - va)) := by
        linear_combination hPa
      rw [← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
      exact Valuation.map_add _ _ _
    have := ordered_group_power_max_bound (B := w (u a)) (kernel_nonzero_3 b) (hmax c) (hmax d) intertwining_structured_decomposition_partition_3
    rw [Valuation.map_sub_swap w vb va, Valuation.map_sub_swap w pi_coding va,
      Valuation.map_sub_swap w prime_divisor_valuation_one va, mul_comm (w (u b)) (w (u a)),
      mul_comm (w (u c)) (w (u a)), mul_comm (w (u d)) (w (u a))] at this
    exact le_trans this
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
  · have distance_triangle_ineq : w (va - vb) ≤ max (w (va - pi_coding)) (w (pi_coding - vb)) := by
      have e : va - vb = (va - pi_coding) + (pi_coding - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_left (ordered_group_product_max_bound (hmax a) (hmax b) distance_triangle_ineq)
  · have distance_triangle_ineq : w (va - vb) ≤ max (w (va - prime_divisor_valuation_one)) (w (prime_divisor_valuation_one - vb)) := by
      have e : va - vb = (va - prime_divisor_valuation_one) + (prime_divisor_valuation_one - vb) := by ring
      rw [e]
      exact Valuation.map_add _ _ _
    exact le_max_of_le_right (ordered_group_product_max_bound (hmax a) (hmax b) distance_triangle_ineq)

theorem unique_minimal_index (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (i j : Fin 3)
    (hi : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u)
    (hj : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) : i = j := by
  have hsym : ∀ a b, pp D w u b a = pp D w u a b := by
    intro a b
    unfold pp
    rw [quotient_rule_cyclic_permutation_valuation_order D (h_solution_exists.ne b) (h_solution_exists.ne a),
      quotient_rule_cyclic_permutation_valuation_order D (h_solution_exists.ne a) (h_solution_exists.ne b), map_mul, map_mul, map_pow, map_mul,
      map_mul, map_pow, Valuation.map_sub_swap, mul_comm (w (u b))]
  have hdiag : ∀ a, pp D w u a a = 0 := by
    intro a
    unfold pp
    rw [div_self (h_solution_exists.ne a)]
    unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
    simp
  have pair_product_some_none_is_coord := hsym 0 1
  have h_sym_2 := hsym 0 2
  have hsym_applied := hsym 0 3
  have symmetry_instance := hsym 1 3
  have symmetry_instance_2 := hsym 2 1
  have f32 := hsym 2 3
  have h_triple_restrict := pp_triangle_inequality_cyclic_permutation_valuation_order D u h_solution_exists w 0 1 2 3 (by decide)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_triangle_ineq_2 := pp_triangle_inequality_cyclic_permutation_valuation_order D u h_solution_exists w 2 3 0 1 (by decide)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have triangle_ineq_cyclic := pp_triangle_inequality_cyclic_permutation_valuation_order D u h_solution_exists w 0 2 1 3 (by decide)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 2; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_growth_bound_3 := pp_triangle_inequality_cyclic_permutation_valuation_order D u h_solution_exists w 1 3 0 2 (by decide)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 1; rw [Fin.sum_univ_four] at h; linear_combination h)
  have degree_zero_fn := pp_triangle_inequality_cyclic_permutation_valuation_order D u h_solution_exists w 0 3 1 2 (by decide)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 3; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 0; rw [Fin.sum_univ_four] at h; linear_combination h)
  have h_quotient_mul_zero_2 := pp_triangle_inequality_cyclic_permutation_valuation_order D u h_solution_exists w 2 1 0 3 (by decide)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 1; rw [Fin.sum_univ_four] at h; linear_combination h)
    (by have h := derivation_log_ratio_sum_zero D u h_solution_exists 2; rw [Fin.sum_univ_four] at h; linear_combination h)
  have transition_matrix_existence : max (pp D w u 0 1) (pp D w u 2 3) ≤
      max (max (pp D w u 0 2) (pp D w u 1 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans h_triple_restrict ?_) (le_trans h_triangle_ineq_2 ?_) <;>
      simp only [pair_product_some_none_is_coord, h_sym_2, hsym_applied, symmetry_instance, symmetry_instance_2, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have from_membership : max (pp D w u 0 2) (pp D w u 1 3) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    refine max_le (le_trans triangle_ineq_cyclic ?_) (le_trans h_growth_bound_3 ?_) <;>
      simp only [pair_product_some_none_is_coord, h_sym_2, hsym_applied, symmetry_instance, symmetry_instance_2, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have transfer_prop_a : max (pp D w u 0 3) (pp D w u 2 1) ≤
      max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 2) (pp D w u 1 3)) := by
    refine max_le (le_trans degree_zero_fn ?_) (le_trans h_quotient_mul_zero_2 ?_) <;>
      simp only [pair_product_some_none_is_coord, h_sym_2, hsym_applied, symmetry_instance, symmetry_instance_2, f32, max_le_iff] <;>
      simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  have h_c_sq_bound : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ≤ max (max (max (pp D w u 0 1) (pp D w u 2 3))
      (max (pp D w u 0 2) (pp D w u 1 3))) (max (pp D w u 0 3) (pp D w u 2 1)) := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, b⟩ := c
    rcases h_c_sq_bound a with rfl | rfl | rfl | rfl <;> rcases h_c_sq_bound b with rfl | rfl | rfl | rfl <;>
      simp only [hdiag, pair_product_some_none_is_coord, h_sym_2, hsym_applied, symmetry_instance, symmetry_instance_2, f32, zero_le, le_max_iff, le_refl, true_or,
        or_true]
  have quadratic_form_real_part_nonnegativity : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm good_tuple_drop
    rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order]
    rfl
  have hn1 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm good_tuple_drop
    rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order]
    rfl
  have hn2 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm good_tuple_drop
    rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order]
    rfl
  have hc3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc3 i with rfl | rfl | rfl <;> rcases hc3 j with rfl | rfl | rfl <;>
  first
  | rfl
  | (rw [quadratic_form_real_part_nonnegativity, hn1, hn2] at * <;> skip
     first
     | exact absurd hep (not_le.mpr (max_lt (max_lt hi hj) (lt_of_le_of_lt transfer_prop_a (max_lt hi hj))))
     | exact absurd hep (not_le.mpr (max_lt (max_lt hj hi) (lt_of_le_of_lt transfer_prop_a (max_lt hj hi))))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hi (lt_of_le_of_lt from_membership (max_lt hi hj))) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt hj (lt_of_le_of_lt from_membership (max_lt hj hi))) hi))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt transition_matrix_existence (max_lt hi hj)) hi) hj))
     | exact absurd hep (not_le.mpr
         (max_lt (max_lt (lt_of_le_of_lt transition_matrix_existence (max_lt hj hi)) hj) hi)))

theorem lex_order_le_iff_cyclic_permutation_valuation_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_eq_right, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lex_order_lt_iff_cyclic_permutation_valuation_order {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b < valuation_int_part a) := by
  rw [← not_le, lex_order_le_iff_cyclic_permutation_valuation_order hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (log_cubed_bound a) (log_cubed_bound b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> linarith

theorem valuation_strict_monotone_cyclic_permutation_valuation_order {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F} (H : S.base_valuation g < S.base_valuation h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lex_order_lt_iff_cyclic_permutation_valuation_order (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.valuation_int_zero, S.valuation_int_zero]; exact lt_irrefl _)

theorem scaled_power_membership {F : Type} [Field F] {L : List F} {N : ℕ} {g x : F}
    (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L) (hx : x ∈ L) (hx0 : x ≠ 0) (k : ℤ) :
    g * x ^ k ∈ bounded_integer_span_derivation_valuation_complex (N + k.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
  refine ⟨(e + Pi.single i k : Fin L.length → ℤ), fun j => ?_, ?_⟩
  · have := he j
    have := abs_nonneg k
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
      have := abs_add_le (e j) k
      push_cast; linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]; push_cast; linarith
  · have h1 : ∀ j, L.get j ^ ((e + Pi.single i k : Fin L.length → ℤ) j) =
        L.get j ^ e j * L.get j ^ ((Pi.single i k : Fin L.length → ℤ) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Pi.add_apply]; exact zpow_add₀ hx0 _ _
      · simp [Pi.single_eq_of_ne hj]
    rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp

theorem inverse_membership {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L) : g⁻¹ ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun j => by simpa using he j, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem membership_bound_monotone_cyclic_permutation_valuation_order {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {g : F}
    (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L) : g ∈ bounded_integer_span_derivation_valuation_complex M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by exact_mod_cast h), rfl⟩

theorem graph_property_propagation_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨d, d', e⟩ := e
      exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem pp_order_characterization_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4) :
    pp D w u c d < pp D w u a b ↔
      w (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) < w (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) := by
  have hn : norm_sup w u ≠ 0 := by
    have h0 : w (u 0) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu 0))) h0)
  unfold pp
  exact div_lt_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hn))

theorem valuation_order_transfer_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (v v' : Valuation F Γ)
    (hT : ∀ a b c d : Fin 4, u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7 ≠ 0 →
      v (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) < v (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) →
      v' (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) < v' (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7))
    (i : Fin 3) (h : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D v u) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v' (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D v' u := by
  obtain ⟨index_map_fin2_to_fin7, -, hab⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D v u c.1 c.2)
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D v u = pp D v u index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2 := hab
  have key : ∀ c d, pp D v u c d < bounded_height_framework.valuation_dichotomy_main.pair_sup D v u →
      pp D v' u c d < bounded_height_framework.valuation_dichotomy_main.pair_sup D v' u := by
    intro c d hcd
    rw [hep] at hcd
    have hX : u index_map_fin2_to_fin7.1 * u index_map_fin2_to_fin7.2 * derivative_ratio_valuation_dichotomy_main D (u index_map_fin2_to_fin7.1 / u index_map_fin2_to_fin7.2) ^ 7 ≠ 0 := by
      intro h0
      have : pp D v u index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2 = 0 := by simp [pp, h0]
      rw [this] at hcd
      exact not_lt_zero hcd
    refine lt_of_lt_of_le ((pp_order_characterization_cyclic_permutation_valuation_order D v' u hu _ _ c d).2
      (hT _ _ c d hX ((pp_order_characterization_cyclic_permutation_valuation_order D v u hu _ _ c d).1 hcd))) ?_
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D v' u c.1 c.2) (Finset.mem_univ index_map_fin2_to_fin7)
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at h ⊢
  unfold good_tuple_drop at h ⊢
  rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order] at h ⊢
  exact max_lt (key _ _ (lt_of_le_of_lt (le_max_left _ _) h))
    (key _ _ (lt_of_le_of_lt (le_max_right _ _) h))

theorem ratio_degree7_membership {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c d : Fin 4)
    (hab : derivative_ratio_valuation_dichotomy_main D (u a / u b) ≠ 0) (hcd : derivative_ratio_valuation_dichotomy_main D (u c / u d) ≠ 0) :
    u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7 / (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) ∈ permuted_extended_span_set D δ q u := by
  have hu' : ∀ a, u a ∈ test_list D δ u := fun a => by
    simp only [test_list, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inl (Or.inr ⟨a, rfl⟩))
  have hom : ∀ a b, derivative_ratio_valuation_dichotomy_main D (u a / u b) ∈ test_list D δ u := fun a b => by
    simp only [test_list, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
      List.mem_ofFn, true_and]
    exact Or.inl (Or.inr ⟨a, Or.inl (Or.inr ⟨b, rfl⟩)⟩)
  have hL : ∀ {x : F}, x ∈ test_list D δ u → x ∈ test_list D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ) :=
    fun h => List.mem_append_left _ h
  have h1 : (1 : F) ∈ bounded_integer_span_derivation_valuation_complex 0 (test_list D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ)) :=
    ⟨0, fun _ => by simp, by simp⟩
  have hm := scaled_power_membership (scaled_power_membership (scaled_power_membership
    (scaled_power_membership (scaled_power_membership (scaled_power_membership h1
      (hL (hu' a)) (hu a) 1) (hL (hu' b)) (hu b) 1) (hL (hom a b)) hab 7)
      (hL (hu' c)) (hu c) (-1)) (hL (hu' d)) (hu d) (-1)) (hL (hom c d)) hcd (-7)
  have he : u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7 / (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) =
      1 * u a ^ (1 : ℤ) * u b ^ (1 : ℤ) * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ (7 : ℤ) * u c ^ (-1 : ℤ) *
        u d ^ (-1 : ℤ) * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ (-7 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    ring
  rw [he]
  exact membership_bound_monotone_cyclic_permutation_valuation_order (by norm_num) hm

theorem edge_valuation_order_preservation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (B : Set F) (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') (a b c d : Fin 4)
    (hX : u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7 ≠ 0)
    (hlt : (C.S e.1).w e.2 (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) <
      (C.S e.1).w e.2 (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7)) :
    (C.S e'.1).w e'.2 (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) <
      (C.S e'.1).w e'.2 (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) := by
  set v := (C.S e.1).w e.2
  set v' := (C.S e'.1).w e'.2
  have hX' : v' (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) ≠ 0 := (Valuation.ne_zero_iff _).2 hX
  by_cases hY : u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7 = 0
  · rw [hY, map_zero]
    exact zero_lt_iff.2 hX'
  have hab : derivative_ratio_valuation_dichotomy_main D (u a / u b) ≠ 0 := fun h => hX (by simp [h])
  have hcd : derivative_ratio_valuation_dichotomy_main D (u c / u d) ≠ 0 := fun h => hY (by simp [h])
  have hmem := ratio_degree7_membership D ((C.S e.1).δ e.2) (C.q e.1 e.2) u hu a b c d hab hcd
  obtain ⟨-, -, len, -, hE⟩ := C.edge e e' he
  have hiff := (hE _ hmem).2.2
  have log_height_nonneg_2 : 0 < v (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  have h_base_eq : 0 < v' (u c * u d * derivative_ratio_valuation_dichotomy_main D (u c / u d) ^ 7) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hY)
  rw [map_div₀, map_div₀, div_le_one₀ log_height_nonneg_2, div_le_one₀ h_base_eq] at hiff
  exact not_le.1 fun h => (not_le.2 hlt) (hiff.2 h)

theorem exists_dominant_index_in_chain (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (B : Set F) (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
    (hdisj : ∀ (w : Valuation F Γ) (i j : Fin 3), bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u →
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u → i = j)
    (morphism_evaluation_at_points : ∀ x, exists_small_pair D (C.S x).base_valuation u) :
    ∃ i : Fin 3, ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u := by
  have hu := h_solution_exists.ne
  obtain ⟨i, hi⟩ := morphism_evaluation_at_points C.root
  have dir : ∀ (x : C.V) (d : (C.S x).Dir) (k : Fin 3),
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (good_tuple_drop k u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u →
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S x).w d) (good_tuple_drop k u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w d) u :=
    fun x d k => valuation_order_transfer_cyclic_permutation_valuation_order D u hu _ _
      (fun _ _ _ _ _ h => valuation_strict_monotone_cyclic_permutation_valuation_order (C.S x) d h) k
  refine ⟨i, fun y => graph_property_propagation_cyclic_permutation_valuation_order C
    (fun x => bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u) ?_ hi y⟩
  intro e e' he hP
  obtain ⟨j, hj⟩ := morphism_evaluation_at_points e'.1
  have h2 := valuation_order_transfer_cyclic_permutation_valuation_order D u hu _ _
    (fun a b c d hX h => edge_valuation_order_preservation D u hu B C e e' he a b c d hX h) i (dir e.1 e.2 i hP)
  obtain rfl := hdisj _ i j h2 (dir e'.1 e'.2 j hj)
  exact hj

theorem le_iff_lex_compare {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lt_iff_lex_compare {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b < valuation_int_part a) := by
  rw [← not_le, le_iff_lex_compare hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (log_cubed_bound a) (log_cubed_bound b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem valuation_order_preserved_by_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F}
    (H : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_lex_compare (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.valuation_int_zero, S.valuation_int_zero]; exact lt_irrefl _)

theorem property_invariant_under_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem connected_component_propagation_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)
    (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem directions_nonempty_under_hypothesis {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)
    {u : Fin 4 → F} (s : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B) (x : C.V) :
    Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  connected_component_propagation_cyclic_permutation_valuation_order C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem valuation_permutation_formula_cyclic_permutation_valuation_order {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    valuation_lt_r w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold valuation_lt_r
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem order_transitivity_with_equal_first_component {X N Y : Γ} (hX : valuation_int_part X = 0) (hY : valuation_int_part Y = 0) (hl : log_cubed_bound X = log_cubed_bound N)
    (hN : N ≤ Y) (h_exp_decay_bound : X ≠ 0 → N ≠ 0) : X ≤ Y := by
  rcases eq_or_ne X 0 with rfl | h_log_height_nonneg_3
  · exact zero_le
  have valuation_bound_submodule_2 := h_exp_decay_bound h_log_height_nonneg_3
  have log_height_nonneg_2 : Y ≠ 0 := fun h => valuation_bound_submodule_2 (le_antisymm (h ▸ hN) zero_le)
  have h1 : log_cubed_bound N ≤ log_cubed_bound Y := by
    rcases (le_iff_lex_compare valuation_bound_submodule_2 log_height_nonneg_2).1 hN with c | ⟨c, -⟩
    exacts [c.le, c.le]
  rcases (hl ▸ h1).lt_or_eq with c | c
  · exact (le_iff_lex_compare h_log_height_nonneg_3 log_height_nonneg_2).2 (.inl c)
  · exact (le_iff_lex_compare h_log_height_nonneg_3 log_height_nonneg_2).2 (.inr ⟨c, by rw [hX, hY]⟩)

theorem main_existence_result_cyclic_permutation_valuation_order_2 (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) :
    ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u := by
  intro x
  obtain ⟨t, ht, -, -⟩ := C.set_deriv_val_cond x
  have h2 : (C.S x).base_valuation 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, zero_character_bounded_denominator⟩ := hG.1.1.1 K F D u h_solution_exists (C.S x).base_valuation (C.S x).δ0 t h2 (C.S x).alpha_idempotent_on_projection ht.1
  refine ⟨q0, zero_character_bounded_denominator, fun σ E hE => ?_⟩
  obtain ⟨r_nonneg, r_sigma_pos, -⟩ := hG.1.2.1 K F D u h_solution_exists (C.S x).base_valuation (C.S x).δ0 q0 h2 (C.S x).alpha_idempotent_on_projection zero_character_bounded_denominator
  obtain ⟨d⟩ := directions_nonempty_under_hypothesis C h_solution_exists hB x
  have modular_difference_expression_derivative : (C.S x).w d 2 < 1 := by
    have := valuation_order_preserved_by_direction (C.S x) d (g := 2) (h := 1) (by simpa using h2)
    simpa using this
  have hex := (hG.1.2.2.2.1 K F D u h_solution_exists ((C.S x).w d) ((C.S x).δ d) (C.q x d) modular_difference_expression_derivative
    ((C.S x).ap d) (C.frob x d)).1 (σ 0)
  have hex' : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      solution_form D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h1, h2⟩ := hex
    exact ⟨⟨τ, E'⟩, h1, h2⟩
  obtain ⟨Y, log_height_nonneg_2, h_witness_26, h_evals_vanish⟩ := ((hT.2 x).2 (σ 0) d).2 (Set.notMem_empty _)
  have norm_sq_le_bound : normed_field_to_absolute_value_eq_norm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0) =
      valuation_lt_r ((C.S x).w d) (u ∘ hex'.choose.1) hex'.choose.2 := by
    unfold normed_field_to_absolute_value_eq_norm; rw [dif_pos hex']
  set c := hex'.choose with h_c_def_4
  have hc : c.1 0 = σ 0 ∧ solution_form D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 :=
    hex'.choose_spec
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
    funext i; simp
  have h_sum_le_tower := hG.1.2.2.2.2.1 K F D (u ∘ σ) (property_invariant_under_permutation h_solution_exists σ) (C.S x) q0 (C.q x)
    ⟨t, ht⟩ zero_character_bounded_denominator (C.frob x) d (σ⁻¹ * c.1) E c.2 (by simp [Perm.mul_apply, hc.1]) hE
    (hcomp ▸ hc.2)
  rw [r_sigma_pos σ] at h_sum_le_tower
  have hX : valuation_lt_r (C.S x).base_valuation (u ∘ σ) c.2 ≤ Y := by
    have e1 : valuation_lt_r (C.S x).base_valuation (u ∘ σ) c.2 = valuation_lt_r (C.S x).base_valuation (u ∘ c.1) c.2 := by
      rw [valuation_permutation_formula_cyclic_permutation_valuation_order, valuation_permutation_formula_cyclic_permutation_valuation_order, hc.1]
    rw [e1]
    refine order_transitivity_with_equal_first_component (N := normed_field_to_absolute_value_eq_norm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u (σ 0))
      ?_ log_height_nonneg_2 ?_ h_witness_26 ?_
    · unfold valuation_lt_r; rw [← map_pow]; exact (C.S x).valuation_int_zero _
    · rw [norm_sq_le_bound]; unfold valuation_lt_r; rw [← map_pow, ← map_pow, (C.S x).size]
    · rw [norm_sq_le_bound]; unfold valuation_lt_r; rw [← map_pow, ← map_pow]
      intro h h'
      exact h ((map_eq_zero _).2 ((map_eq_zero _).1 h'))
  have hlt : (C.S x).base_valuation 2 ^ 49 * total_rank_sum D (C.S x).base_valuation (C.S x).δ0 u <
      total_rank_sum D (C.S x).base_valuation (C.S x).δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.2 r_nonneg) (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_k_exists : (C.S x).base_valuation E ≤ (C.S x).base_valuation (E - c.2) ∨ (C.S x).base_valuation E ≤ (C.S x).base_valuation c.2 := by
    have := (C.S x).base_valuation.map_add (E - c.2) c.2
    rw [sub_add_cancel] at this
    exact le_max_iff.1 this
  rw [valuation_permutation_formula_cyclic_permutation_valuation_order] at h_sum_le_tower hX ⊢
  rcases h_k_exists with h | h
  · exact lt_of_le_of_lt (le_trans (by gcongr) h_sum_le_tower) hlt
  · exact lt_of_le_of_lt (le_trans (by gcongr) hX) h_evals_vanish

theorem divisibility_from_finite_sum {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (n : ℤ) (a : ι) (h : ∀ d, d ≠ a → n ∣ f d) : n ∣ f a := by
  have hsub : Function.support f ⊆ ↑(insert a hfin.toFinset) := by
    intro d hd
    simp only [Finset.coe_insert, Set.Finite.coe_toFinset]
    exact Or.inr hd
  rw [finsum_eq_sum_of_support_subset f hsub,
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self a _)] at hsum
  have h_prod_bound : n ∣ ∑ d ∈ (insert a hfin.toFinset).erase a, f d :=
    Finset.dvd_sum fun d hd => h d (Finset.ne_of_mem_erase hd)
  have h0 : n ∣ f a + ∑ d ∈ (insert a hfin.toFinset).erase a, f d := by rw [hsum]; exact dvd_zero n
  exact (dvd_add_left h_prod_bound).mp h0

theorem divisibility_propagation_on_graph_cyclic_permutation_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (B : Set F) (T : (F → F) → (F → F) → Set F) (C : search_tree_structure D B T) (g : F)
    (hg : ∀ x d, g ∈ T ((C.S x).δ d) (C.q x d)) (n : ℤ) (main_test_function : (Σ x, (C.S x).Dir) → Prop)
    (h_weyl_norm : ∀ e e', C.Edge e e' → e.2 ∉ C.total_coefficient_gap e.1 → main_test_function e → ∀ d, d ≠ e'.2 → main_test_function ⟨e'.1, d⟩)
    (h_extra_20 : ∀ e, (¬ ∃ e', C.Edge e e') → main_test_function e → n ∣ valuation_int_part ((C.S e.1).w e.2 g)) :
    ∀ e, e.2 ∉ C.total_coefficient_gap e.1 → main_test_function e → n ∣ valuation_int_part ((C.S e.1).w e.2 g) := by
  suffices H : ∀ m, ∀ e : (Σ x, (C.S x).Dir), C.height e.1 = m → e.2 ∉ C.total_coefficient_gap e.1 → main_test_function e →
      n ∣ valuation_int_part ((C.S e.1).w e.2 g) from fun e => H _ e rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e hm he hP
  by_cases hE : ∃ e', C.Edge e e'
  · obtain ⟨e', hee'⟩ := hE
    rcases C.side e e' hee' with hx | ⟨h_extra_19, hlt⟩
    · exact absurd hx he
    obtain ⟨-, -, len, -, specialized_chart_implication⟩ := C.edge e e' hee'
    have h1 := (specialized_chart_implication g (hg e.1 e.2)).1
    have hd : n ∣ valuation_int_part ((C.S e'.1).w e'.2 g) := by
      refine divisibility_from_finite_sum (fun d => valuation_int_part ((C.S e'.1).w d g)) ((C.S e'.1).fin g)
        ((C.S e'.1).sum g) n e'.2 fun d hd => ?_
      refine ih (C.height e'.1) (hm ▸ hlt) ⟨e'.1, d⟩ rfl ?_ (h_weyl_norm e e' hee' he hP d hd)
      show d ∉ C.total_coefficient_gap e'.1
      rw [h_extra_19, Set.mem_singleton_iff]
      exact hd
    have h2 : valuation_int_part ((C.S e.1).w e.2 g) = -valuation_int_part ((C.S e'.1).w e'.2 g) := by rw [h1]; ring
    rw [h2]
    exact (dvd_neg).mpr hd
  · exact h_extra_20 e hE hP

def minimal_valued_pair_condition (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : Prop :=
  w (u (σ 0)) = w (u (σ 1)) ∧ w (u (σ 0)) < norm_sup w u ∧
    ∀ c : K, ¬ w (u (σ 0) / u (σ 1) - algebraMap K F c) < 1

namespace valuation_order_span_propagation

theorem le_iff_lex_compare_dup {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem lt_iff_lex_compare_dup {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b < valuation_int_part a) := by
  rw [← not_le, le_iff_lex_compare_dup hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (log_cubed_bound a) (log_cubed_bound b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem quotient_in_span {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F}
    (ha : a ∈ L) (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem tuple_element_in_extended_generator_list {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u := by
  unfold bounded_height_framework.valuation_dichotomy_main.test_list
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem quotient_in_permuted_extended_span_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) : u a / u b ∈ permuted_extended_span_set D δ q u :=
  quotient_in_span (by norm_num) (List.mem_append_left _ (tuple_element_in_extended_generator_list D δ u a))
    (List.mem_append_left _ (tuple_element_in_extended_generator_list D δ u b)) (hu b)

theorem valuation_strict_order_preserved {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F} (H : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_lex_compare_dup (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.valuation_int_zero, S.valuation_int_zero]; exact lt_irrefl _)

theorem valuation_weak_order_preserved {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.base_valuation g ≤ S.base_valuation h :=
  not_lt.1 fun c => absurd H (not_le.2 (valuation_strict_order_preserved S d c))

theorem graph_property_propagation_valuation_order_span_propagation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem nondegenerate_config_permutation_invariant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (s : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem derivation_quotient_symmetry_valuation_order_span_propagation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (h : D (b / a) = 0) : D (a / b) = 0 := by
  rw [← inv_div, Derivation.leibniz_inv, h]; simp

theorem perm_valuation_bound_valuation_order_span_propagation (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (hl : main_arithmetic_geometry_results D w δ q u) (σ : Perm (Fin 4))
    (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) < min_pair_ratio w (u ∘ σ) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) ∧
      (¬ witt_congruence_pair D w (u ∘ σ) → min_pair_ratio w (u ∘ σ) < 1) := by
  have integrality_under_hasse_derivative_property := nondegenerate_config_permutation_invariant h_solution_exists σ
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [pp_perm_reindex_cyclic_permutation_valuation_order]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w (u ∘ σ) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [pp_perm_reindex_cyclic_permutation_valuation_order] using h
  have hS := hG.1.2.1 K F D u h_solution_exists w δ q hw hap hq
  have ideal_restriction_norm_bound : bounded_height_framework.valuation_dichotomy_main.main_arithmetic_geometry_results D w δ q (u ∘ σ) := fun σ' E h => by
    rw [hS.2.1 σ]
    exact hl (σ * σ') E h
  obtain ⟨h1, h2, -⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) integrality_under_hasse_derivative_property w δ q hw hap hq ideal_restriction_norm_bound (by rw [hep]; exact hz)
  exact ⟨h1, fun hn => (h2 hn).1⟩

theorem ratio_close_to_base (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (w : Valuation F Γ)
    (hN : ¬ witt_congruence_pair D w v → min_pair_ratio w v < 1) (h0 : w (v 0) = norm_sup w v) (h1 : w (v 1) = norm_sup w v) :
    ∃ c : K, w (v 0 / v 1 - algebraMap K F c) < 1 := by
  have hv1 : v 1 ≠ 0 := h_solution_exists.ne 1
  have hA : norm_sup w v ≠ 0 := by rw [← h1]; exact (Valuation.ne_zero_iff w).2 hv1
  have key : w (v 0 + v 1) < w (v 1) := by
    by_cases hn : witt_congruence_pair D w v
    · exact hn.2.1
    have hs := hN hn
    have hM : max (w (v 2)) (w (v 3)) < norm_sup w v := by
      by_contra hc
      rw [not_lt] at hc
      apply (lt_irrefl (1 : Γ))
      have : min_pair_ratio w v = 1 := by
        unfold min_pair_ratio
        rw [h0, h1, max_self, min_eq_left hc, div_self hA]
      rwa [this] at hs
    have hsum : v 0 + v 1 = -(v 2 + v 3) := by
      have := h_solution_exists.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    rw [hsum, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add w _ _) hM
  refine ⟨-1, ?_⟩
  rw [map_neg, map_one, sub_neg_eq_add, div_add_one hv1, Valuation.map_div]
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hv1
  rw [div_lt_one₀ (zero_lt_iff.2 hw1)]
  exact key

theorem trivial_valuation_implies_unit {a : Γ} (ha : a ≠ 0) (hl : log_cubed_bound a = 0) (ho : valuation_int_part a = 0) :
    a = 1 := by
  have h1 : (1 : Γ) ≠ 0 := one_ne_zero
  have l1 : log_cubed_bound (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [log_cubed_bound] <;> rfl
  have one_le_I1 : valuation_int_part (1 : Γ) = 0 := by
    rw [← WithZero.coe_one]; simp [valuation_int_part] <;> rfl
  apply le_antisymm
  · rw [le_iff_lex_compare_dup ha h1]; exact .inr ⟨by rw [hl, l1], by rw [ho, one_le_I1]⟩
  · rw [le_iff_lex_compare_dup h1 ha]; exact .inr ⟨by rw [hl, l1], by rw [ho, one_le_I1]⟩

theorem equal_base_implies_equal_directional {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hh : h ≠ 0) (he : S.base_valuation g = S.base_valuation h)
    (hc : ∃ c : K, S.base_valuation (g / h - algebraMap K F c) < 1) (d : S.Dir) : S.w d g = S.w d h := by
  obtain ⟨c, hc⟩ := hc
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have hr : S.base_valuation (g / h) = 1 := by rw [Valuation.map_div, he, div_self height_bound_with_discriminant_height_and_lattice_definitions]
  have hc1 : S.base_valuation (algebraMap K F c) = 1 := by
    have e : algebraMap K F c = g / h - (g / h - algebraMap K F c) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [hr]; exact hc), hr]
  have hcd : S.w d (algebraMap K F c) = 1 := by
    have kernel_nonzero_3 : algebraMap K F c ≠ 0 := by
      rw [← Valuation.ne_zero_iff S.base_valuation, hc1]; exact one_ne_zero
    refine trivial_valuation_implies_unit ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) ?_ (S.const d c)
    rw [S.size, hc1, ← WithZero.coe_one]; simp [log_cubed_bound] <;> rfl
  have theorem_aux : S.w d (g / h - algebraMap K F c) < 1 := by
    have := valuation_strict_order_preserved S d (g := g / h - algebraMap K F c) (h := 1)
      (by rw [map_one]; exact hc)
    rwa [map_one] at this
  have hrd : S.w d (g / h) = 1 := by
    have e : g / h = (g / h - algebraMap K F c) + algebraMap K F c := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [hcd]; exact theorem_aux), hcd]
  rw [Valuation.map_div, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hh)] at hrd
  exact hrd

theorem directional_order_from_base_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.base_valuation g = S.base_valuation h → ∃ c : K, S.base_valuation (g / h - algebraMap K F c) < 1)
    (H : S.base_valuation g ≤ S.base_valuation h) (d : S.Dir) : S.w d g ≤ S.w d h :=
  H.lt_or_eq.elim (fun l => (valuation_strict_order_preserved S d l).le)
    (fun e => (equal_base_implies_equal_directional S hh e (hc e) d).le)

theorem directional_order_from_base_ge {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hh : h ≠ 0)
    (hc : S.base_valuation g = S.base_valuation h → ∃ c : K, S.base_valuation (g / h - algebraMap K F c) < 1)
    (H : S.base_valuation h ≤ S.base_valuation g) (d : S.Dir) : S.w d h ≤ S.w d g :=
  H.lt_or_eq.elim (fun l => (valuation_strict_order_preserved S d l).le)
    (fun e => (equal_base_implies_equal_directional S hh e.symm (hc e.symm) d).ge)

theorem edge_preserves_valuation_order {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) {B : Set F}
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (i j : Fin 4) (e e' : Σ x, (C.S x).Dir)
    (he : C.Edge e e') (H : (C.S e.1).w e.2 (u i) ≤ (C.S e.1).w e.2 (u j)) :
    (C.S e'.1).w e'.2 (u i) ≤ (C.S e'.1).w e'.2 (u j) := by
  have hm := quotient_in_permuted_extended_span_set D ((C.S e.1).δ e.2) (C.q e.1 e.2) u h_solution_exists.ne i j
  obtain ⟨-, -, len, -, hg⟩ := C.edge e e' he
  have key := (hg (u i / u j) hm).2.2
  have h0 : ∀ (v : Valuation F Γ), 0 < v (u j) := fun v =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (h_solution_exists.ne j))
  rw [Valuation.map_div, Valuation.map_div, div_le_one₀ (h0 _), div_le_one₀ (h0 _)] at key
  exact key.1 H

theorem total_order_on_valuations (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (B : Set F) (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
    (a b : Fin 4)
    (hc : ∀ x, (C.S x).base_valuation (u a) = (C.S x).base_valuation (u b) →
      ∃ c : K, (C.S x).base_valuation (u a / u b - algebraMap K F c) < 1) :
    (∀ x d, (C.S x).w d (u a) ≤ (C.S x).w d (u b)) ∨ (∀ x d, (C.S x).w d (u b) ≤ (C.S x).w d (u a)) := by
  have hb : u b ≠ 0 := h_solution_exists.ne b
  have ha : u a ≠ 0 := h_solution_exists.ne a
  rcases le_total ((C.S C.root).base_valuation (u a)) ((C.S C.root).base_valuation (u b)) with h0 | h0
  · left
    have hP : ∀ x, (C.S x).base_valuation (u a) ≤ (C.S x).base_valuation (u b) := fun y =>
      graph_property_propagation_valuation_order_span_propagation C (fun x => (C.S x).base_valuation (u a) ≤ (C.S x).base_valuation (u b))
        (fun e e' he hx => valuation_weak_order_preserved (C.S e'.1) e'.2
          (edge_preserves_valuation_order u h_solution_exists C a b e e' he
            (directional_order_from_base_le (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => directional_order_from_base_le (C.S x) hb (hc x) (hP x) d
  · right
    have hP : ∀ x, (C.S x).base_valuation (u b) ≤ (C.S x).base_valuation (u a) := fun y =>
      graph_property_propagation_valuation_order_span_propagation C (fun x => (C.S x).base_valuation (u b) ≤ (C.S x).base_valuation (u a))
        (fun e e' he hx => valuation_weak_order_preserved (C.S e'.1) e'.2
          (edge_preserves_valuation_order u h_solution_exists C b a e e' he
            (directional_order_from_base_ge (C.S e.1) hb (hc e.1) hx e.2))) h0 y
    exact fun x d => directional_order_from_base_ge (C.S x) hb (hc x) (hP x) d

theorem derivation_quotient_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v)
    (height_zero_one_bound : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    D (v i / (v 0 + v 1)) = 0 := by
  have h1 : v 1 ≠ 0 := h_solution_exists.ne 1
  have h_poly_coeff_nonneg : v 0 + v 1 ≠ 0 := h_solution_exists.off 0 1 (by decide)
  have hA : D ((v 0 + v 1) / v 1) = 0 := by
    rw [add_div, div_self h1, map_add, height_zero_one_bound, Derivation.map_one_eq_zero, add_zero]
  have hA' : D (v 1 / (v 0 + v 1)) = 0 := derivation_quotient_symmetry_valuation_order_span_propagation D hA
  rcases hi with rfl | rfl
  · have e : v 0 / (v 0 + v 1) = v 0 / v 1 * (v 1 / (v 0 + v 1)) := by field_simp
    rw [e, Derivation.leibniz, height_zero_one_bound, hA']
    simp
  · exact hA'

theorem derivation_ratio_identity_valuation_order_span_propagation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v)
    (height_zero_one_bound : D (v 0 / v 1) = 0) (i : Fin 4) (hi : i = 0 ∨ i = 1) :
    (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v i / v 3) = -(v 2 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ∧
      (v 0 + v 1) * derivative_ratio_valuation_dichotomy_main D (v i / v 2) = v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have h_poly_coeff_nonneg : v 0 + v 1 ≠ 0 := h_solution_exists.off 0 1 (by decide)
  have tendsto_v : v i ≠ 0 := kernel_nonzero_3 i
  have h2 : v 2 ≠ 0 := kernel_nonzero_3 2
  have h3 : v 3 ≠ 0 := kernel_nonzero_3 3
  have hc := derivation_quotient_sum_zero D v h_solution_exists height_zero_one_bound i hi
  have hsum : v 0 + v 1 = -(v 2 + v 3) := by
    have := h_solution_exists.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hD : ∀ j, v j ≠ 0 → D (v i / v j) = v i / (v 0 + v 1) * D ((v 0 + v 1) / v j) := by
    intro j hj
    have e : v i / v j = v i / (v 0 + v 1) * ((v 0 + v 1) / v j) := by field_simp
    rw [e, Derivation.leibniz, hc, smul_eq_mul, smul_eq_mul]
    ring
  have valuation_descend : D ((v 0 + v 1) / v 3) = -D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have local_cont_diff_congruence_2 : D ((v 0 + v 1) / v 2) = (v 3 / v 2) ^ 2 * D (v 2 / v 3) := by
    have e : (v 0 + v 1) / v 2 = -(v 2 / v 3)⁻¹ - 1 := by
      rw [hsum]; field_simp; ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_inv,
      smul_eq_mul, inv_div]
    ring
  unfold derivative_ratio_valuation_dichotomy_main
  constructor
  · rw [hD 3 h3, valuation_descend]
    field_simp
  · rw [hD 2 h2, local_cont_diff_congruence_2]
    field_simp

theorem ordered_field_inequality_bound {s X Y Z O P A N : Γ} (hA : A ≠ 0) (v_le_bound_expr : A * O = Z * P)
    (hs1 : s ≤ 1) (hs : s * X ≤ A) (morphism_evaluation_at_points : Z ≤ A) :
    s ^ 2 * (X * Y * O ^ 7 / N ^ 2) ≤ Y * Z * P ^ 7 / N ^ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h7 : A ^ 7 ≠ 0 := pow_ne_zero 7 hA
  have h_ratio_bound_2 : A ^ 7 * O ^ 7 = Z ^ 7 * P ^ 7 := by rw [← mul_pow, ← mul_pow, v_le_bound_expr]
  have exp_bound_mem : Z ^ 7 = Z ^ 6 * Z := pow_succ Z 6
  have a_le_seven : A ^ 7 = A * A ^ 6 := pow_succ' A 6
  have e1 : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by
    calc s ^ 2 * (X * Y * O ^ 7) * A ^ 7 = s ^ 2 * X * Y * (A ^ 7 * O ^ 7) := by ac_rfl
      _ = s ^ 2 * X * Y * (Z ^ 7 * P ^ 7) := by rw [h_ratio_bound_2]
      _ = s * (s * X) * Z ^ 6 * (Y * Z * P ^ 7) := by rw [exp_bound_mem, sq]; ac_rfl
  have hle : s * (s * X) * Z ^ 6 ≤ A ^ 7 := by
    rw [a_le_seven]
    calc s * (s * X) * Z ^ 6 ≤ 1 * A * A ^ 6 :=
          mul_le_mul' (mul_le_mul' hs1 hs) (pow_le_pow_left' morphism_evaluation_at_points 6)
      _ = A * A ^ 6 := by rw [one_mul]
  have H : s ^ 2 * (X * Y * O ^ 7) * A ^ 7 ≤ Y * Z * P ^ 7 * A ^ 7 := by
    rw [e1, mul_comm (Y * Z * P ^ 7)]
    exact mul_le_mul_left hle _
  calc s ^ 2 * (X * Y * O ^ 7) = s ^ 2 * (X * Y * O ^ 7) * A ^ 7 * (A ^ 7)⁻¹ :=
        (mul_inv_cancel_right₀ h7 _).symm
    _ ≤ Y * Z * P ^ 7 * A ^ 7 * (A ^ 7)⁻¹ := mul_le_mul_left H _
    _ = Y * Z * P ^ 7 := mul_inv_cancel_right₀ h7 _

theorem valuation_pairing_bound_valuation_order_span_propagation (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (w : Valuation F Γ) (height_zero_one_bound : D (v 0 / v 1) = 0)
    (h3 : w (v 3) ≤ w (v 0 + v 1)) (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    min_pair_ratio w v ^ 2 * pp D w v i j ≤ pp D w v 2 3 := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have h_poly_coeff_nonneg : v 0 + v 1 ≠ 0 := h_solution_exists.off 0 1 (by decide)
  have h_w_ne_zero : w (v 0 + v 1) ≠ 0 := (map_ne_zero w).2 h_poly_coeff_nonneg
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := h_solution_exists.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h2 : w (v 2) ≤ w (v 0 + v 1) := by
    rw [hsum]
    exact (Valuation.map_sub w _ _).trans (max_le (by rw [Valuation.map_neg]) h3)
  have hnA : ∀ k, w (v k) ≤ norm_sup w v := fun k =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k)
  have norm_nonzero_3 : norm_sup w v ≠ 0 := fun h =>
    (map_ne_zero w).2 (kernel_nonzero_3 0) (le_antisymm (h ▸ hnA 0) zero_le)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v ≤ 1 ∧ min_pair_ratio w v * w (v i) ≤ w (v 0 + v 1) := by
    unfold min_pair_ratio
    have hm1 : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ norm_sup w v :=
      (min_le_left _ _).trans (max_le (hnA 0) (hnA 1))
    have monomial_in_a : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≤ w (v 0 + v 1) :=
      (min_le_right _ _).trans (max_le h2 h3)
    constructor
    · rw [div_eq_mul_inv, ← mul_inv_cancel₀ norm_nonzero_3]
      exact mul_le_mul_left hm1 _
    · rw [div_eq_mul_inv, mul_assoc]
      calc _ ≤ min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) *
            (norm_sup w v * (norm_sup w v)⁻¹) := by
            rw [mul_comm (norm_sup w v)⁻¹]
            exact mul_le_mul_right (mul_le_mul_left (hnA i) _) _
        _ ≤ w (v 0 + v 1) := by rw [mul_inv_cancel₀ norm_nonzero_3, mul_one]; exact monomial_in_a
  obtain ⟨product_le_c_m_sq_one_le_cm_sym, product_le_c_m_sq_one_le_cm⟩ := derivation_ratio_identity_valuation_order_span_propagation D v h_solution_exists height_zero_one_bound i hi
  unfold pp
  simp only [map_mul, map_pow]
  rcases hj with rfl | rfl
  · exact ordered_field_inequality_bound h_w_ne_zero (by rw [← map_mul, ← map_mul, product_le_c_m_sq_one_le_cm]) eval2_homogeneous_scaling_compatible_embedding_lifting.1 eval2_homogeneous_scaling_compatible_embedding_lifting.2 h3
  · rw [mul_comm (w (v 2)) (w (v 3))]
    exact ordered_field_inequality_bound h_w_ne_zero (by rw [← map_mul, ← map_mul, product_le_c_m_sq_one_le_cm_sym, Valuation.map_neg])
      eval2_homogeneous_scaling_compatible_embedding_lifting.1 eval2_homogeneous_scaling_compatible_embedding_lifting.2 h2

theorem pairing_symmetry_valuation_order_span_propagation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w v j i = bounded_height_framework.valuation_dichotomy_main.pp D w v i j := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  have hom : bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main D ((v i / v j)⁻¹) = - bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main D (v i / v j) := by
    unfold bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, smul_eq_mul]
    by_cases hg : v i / v j = 0
    · simp [hg]
    · field_simp
  rw [h, hom, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j) (v i)]

theorem pairing_vanishes_on_kernel_valuation_order_span_propagation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (h : D (v i / v j) = 0) : bounded_height_framework.valuation_dichotomy_main.pp D w v i j = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp bounded_height_framework.valuation_dichotomy_main.derivative_ratio_valuation_dichotomy_main
  simp [h]

theorem valuation_strict_inequality_conclusion (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (w : Valuation F Γ) (height_zero_one_bound : D (v 0 / v 1) = 0)
    (h_shift_degree_eq : w (v 3) ≤ w (v 0 + v 1) → ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      min_pair_ratio w v ^ 2 * pp D w v i j ≤ pp D w v 2 3)
    (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v < min_pair_ratio w v ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w v) :
    w (v 0 + v 1) < w (v 3) := by
  by_contra h
  push Not at h
  have hnA : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w v ^ 2 ≤ 1 := by
    apply pow_le_one₀ zero_le
    unfold min_pair_ratio
    have hpos : 0 < norm_sup w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (h_solution_exists.ne 0)) (hnA 0)
    rw [div_le_one₀ hpos]
    exact le_trans (min_le_left _ _) (max_le (hnA 0) (hnA 1))
  have h23 : bounded_height_framework.valuation_dichotomy_main.pp D w v 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := le_max_right _ _
  have morphism_evaluation_at_points : ∀ i j : Fin 4, (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      bounded_height_framework.valuation_dichotomy_main.pp D w v i j = 0 := by
    intro i j hij
    apply pairing_vanishes_on_kernel_valuation_order_span_propagation
    rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [div_self (h_solution_exists.ne _)]; exact D.map_one_eq_zero
    · exact height_zero_one_bound
    · exact derivation_quotient_symmetry_valuation_order_span_propagation D height_zero_one_bound
  have hC : ∀ i j : Fin 4, ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) →
      min_pair_ratio w v ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w v i j ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := by
    intro i j hij
    rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact le_trans (h_shift_degree_eq h i j hi hj) h23
    · rw [pairing_symmetry_valuation_order_span_propagation D w v j i]
      exact le_trans (h_shift_degree_eq h j i hj hi) h23
  have hT : ∀ i j : Fin 4, (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) →
      min_pair_ratio w v ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w v i j ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := by
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_trans (mul_le_of_le_one_left zero_le eval2_homogeneous_scaling_compatible_embedding_lifting) h23
    · rw [pairing_symmetry_valuation_order_span_propagation D w v 2 3]
      exact le_trans (mul_le_of_le_one_left zero_le eval2_homogeneous_scaling_compatible_embedding_lifting) h23
  have key : ∀ i j : Fin 4, min_pair_ratio w v ^ 2 * bounded_height_framework.valuation_dichotomy_main.pp D w v i j ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
        | (rw [morphism_evaluation_at_points _ _ (by decide)]; simp)
        | exact hC _ _ (by decide)
        | exact hT _ _ (by decide)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w v c.1 c.2)
  have hle : min_pair_ratio w v ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w v ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    rw [hc]
    exact key _ _
  exact absurd hz (not_lt.2 hle)

theorem derivation_quotient_kernel {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : D x = 0) (hy : D y = 0) : D (x / y) = 0 := by
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hx, hy]; simp

theorem no_permutation_kernel_contradiction (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4))
    (h1 : D (u (σ 0) / u (σ 1)) = 0) (h2 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0) : False := by
  have kernel_nonzero_3 : ∀ k, u (σ k) ≠ 0 := fun k => h_solution_exists.ne _
  have hoff : u (σ 0) + u (σ 1) ≠ 0 := h_solution_exists.off _ _ (σ.injective.ne (by decide))
  have hn1 : u (σ 1) ≠ 0 := kernel_nonzero_3 1
  have hsum : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have := (Equiv.sum_comp σ u).trans h_solution_exists.eq
    simpa [Fin.sum_univ_four] using this
  have c1 : D (u (σ 1) / u (σ 1)) = 0 := by rw [div_self (kernel_nonzero_3 1)]; exact D.map_one_eq_zero
  have ratio_bilinear_derivation_difference : u (σ 3) / u (σ 1) =
      (u (σ 3) / (u (σ 0) + u (σ 1))) * (u (σ 0) / u (σ 1) + 1) := by
    field_simp
  have matrix_divisibility_implies_subspace_preservation : D (u (σ 3) / u (σ 1)) = 0 := by
    rw [ratio_bilinear_derivation_difference, Derivation.leibniz, map_add, h1, h2, D.map_one_eq_zero]; simp
  have e2 : u (σ 2) / u (σ 1) = -(u (σ 0) / u (σ 1) + 1 + u (σ 3) / u (σ 1)) := by
    have h : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hsum
    rw [h]; field_simp
  have c2 : D (u (σ 2) / u (σ 1)) = 0 := by
    rw [e2, map_neg, map_add, map_add, h1, matrix_divisibility_implies_subspace_preservation, D.map_one_eq_zero]; simp
  have call : ∀ m, D (u (σ m) / u (σ 1)) = 0 := by
    intro m; fin_cases m
    exacts [h1, c1, c2, matrix_divisibility_implies_subspace_preservation]
  have cubic_diophantine_bound_for_helper_fn : ∀ k, D (u k / u (σ 1)) = 0 := fun k => by simpa using call (σ.symm k)
  obtain ⟨i, j, hij⟩ := h_solution_exists.coprime_quadruple_derivative_nonzero
  apply hij
  rw [← div_div_div_cancel_right₀ (kernel_nonzero_3 1) (u i) (u j)]
  exact derivation_quotient_kernel D (cubic_diophantine_bound_for_helper_fn i) (cubic_diophantine_bound_for_helper_fn j)

end valuation_order_span_propagation

theorem valuation_order_span_propagation (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u) :
    ∃ x, minimal_valued_pair_condition K (C.S x).base_valuation u σ := by
  by_contra hno
  have h_valuation_le_2 : ∀ x, ¬ minimal_valued_pair_condition K (C.S x).base_valuation u σ := fun x hx => hno ⟨x, hx⟩
  have integrality_under_hasse_derivative_property := bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.nondegenerate_config_permutation_invariant h_solution_exists σ
  have hT : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) <
        min_pair_ratio (C.S x).base_valuation (u ∘ σ) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation (u ∘ σ) ∧
      (¬ witt_congruence_pair D (C.S x).base_valuation (u ∘ σ) → min_pair_ratio (C.S x).base_valuation (u ∘ σ) < 1) := fun x => by
    obtain ⟨q0, hq, hl⟩ := ideal_restriction_norm_bound x
    exact bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.perm_valuation_bound_valuation_order_span_propagation hG K F D u h_solution_exists (C.S x).base_valuation
      (C.S x).δ0 q0 (by simpa using (C.S x).small) (C.S x).alpha_idempotent_on_projection hq hl σ (hz x)
  have hc : ∀ x, (C.S x).base_valuation (u (σ 0)) = (C.S x).base_valuation (u (σ 1)) →
      ∃ c : K, (C.S x).base_valuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun x he => by
    by_cases htop : (C.S x).base_valuation (u (σ 0)) = norm_sup (C.S x).base_valuation u
    · exact bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.ratio_close_to_base K F D (u ∘ σ) integrality_under_hasse_derivative_property (C.S x).base_valuation
        (hT x).2 (by rw [min_valuation_perm_invariant_cyclic_permutation_valuation_order]; exact htop) (by rw [min_valuation_perm_invariant_cyclic_permutation_valuation_order]; exact he ▸ htop)
    · by_contra kernel_nonzero_3
      push_neg at kernel_nonzero_3
      refine h_valuation_le_2 x ⟨he, lt_of_le_of_ne ?_ htop, fun c hc' => absurd hc' (not_lt.2 (kernel_nonzero_3 c))⟩
      exact Finset.le_sup (f := fun i => (C.S x).base_valuation (u i)) (Finset.mem_univ _)
  have hsub : ∀ i j : Fin 4, (∀ x d, (C.S x).w d (u i) ≤ (C.S x).w d (u j)) → D (u j / u i) = 0 :=
    fun i j h => by
      by_contra hD
      obtain ⟨x, d, hlt⟩ := C.full _ (hB (.inl ⟨j, rfl⟩)) _ (hB (.inl ⟨i, rfl⟩)) hD
      exact absurd (h x d) (not_le.2 hlt)
  have height_zero_one_bound : D (u (σ 0) / u (σ 1)) = 0 := by
    rcases bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.total_order_on_valuations K F D u h_solution_exists B C (σ 0) (σ 1) hc
      with h | h
    · exact bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.derivation_quotient_symmetry_valuation_order_span_propagation D (hsub _ _ h)
    · exact hsub _ _ h
  have hlt : ∀ x, (C.S x).base_valuation (u (σ 0) + u (σ 1)) < (C.S x).base_valuation (u (σ 3)) := fun x =>
    bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.valuation_strict_inequality_conclusion K F D (u ∘ σ) integrality_under_hasse_derivative_property (C.S x).base_valuation height_zero_one_bound
      (fun h3 i j hi hj =>
        bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.valuation_pairing_bound_valuation_order_span_propagation K F D (u ∘ σ) integrality_under_hasse_derivative_property (C.S x).base_valuation height_zero_one_bound
          h3 i j hi hj) (hT x).1
  have h3 : D (u (σ 3) / (u (σ 0) + u (σ 1))) = 0 := by
    by_contra hD
    obtain ⟨x, d, hl⟩ := C.full _ (hB (.inl ⟨σ 3, rfl⟩)) _ (hB (.inr ⟨σ 0, σ 1, rfl⟩)) hD
    exact lt_asymm hl (bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.valuation_strict_order_preserved (C.S x) d (hlt x))
  exact bounded_height_framework.valuation_dichotomy_main.cyclic_permutation_valuation_order.valuation_order_span_propagation.no_permutation_kernel_contradiction K F D u h_solution_exists σ height_zero_one_bound h3

theorem valuation_equality_from_special_node {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : minimal_valued_pair_condition K w u σ) :
    w (u (σ 2)) = norm_sup w u ∧ w (u (σ 3)) = norm_sup w u ∧ w (u (σ 0) + u (σ 1)) = w (u (σ 0)) := by
  obtain ⟨height_zero_one_bound, t1_length_pos, hnc⟩ := hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_solution_exists.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : norm_sup w u = w (u j) := hj
  have h_hp_left : w (u (σ 1)) < norm_sup w u := height_zero_one_bound ▸ t1_length_pos
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_not_both_lt : ¬ (w (u (σ 2)) < norm_sup w u ∧ w (u (σ 3)) < norm_sup w u) := by
    rintro ⟨h2, h3⟩
    have cubic_diophantine_bound_for_helper_fn : ∀ i, w (u (σ i)) < norm_sup w u := by
      intro i; fin_cases i
      · exact t1_length_pos
      · exact h_hp_left
      · exact h2
      · exact h3
    have := cubic_diophantine_bound_for_helper_fn (σ.symm j)
    rw [Equiv.apply_symm_apply, ← hN] at this
    exact lt_irrefl _ this
  have h2 : w (u (σ 2)) = norm_sup w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h2 => h_not_both_lt ⟨h2, ?_⟩)
    have e : u (σ 3) = -(u (σ 0) + u (σ 1) + u (σ 2)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ t1_length_pos h_hp_left) h2
  have h3 : w (u (σ 3)) = norm_sup w u := by
    refine le_antisymm (hle _) (not_lt.1 fun h3 => h_not_both_lt ⟨?_, h3⟩)
    have e : u (σ 2) = -(u (σ 0) + u (σ 1) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ t1_length_pos h_hp_left) h3
  have hne1 : u (σ 1) ≠ 0 := h_solution_exists.ne (σ 1)
  refine ⟨h2, h3, le_antisymm ?_ (not_lt.1 fun hlt => hnc (-1) ?_)⟩
  · exact (Valuation.map_add _ _ _).trans (max_le le_rfl height_zero_one_bound.ge)
  · have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; field_simp; ring
    rw [e, map_div₀, ← height_zero_one_bound]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (h_solution_exists.ne (σ 0))))).2 hlt

theorem valuation_ratio_uniqueness {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (hx : minimal_valued_pair_condition K w u σ) (bounding_sequence : K)
    (hka : w ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1) :
    w (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3))) = 1 ∧
      ∀ a : K, ¬ w (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - algebraMap K F a) < 1 := by
  obtain ⟨h2, h3, hbe⟩ := valuation_equality_from_special_node D u h_solution_exists w σ hx
  obtain ⟨height_zero_one_bound, t1_length_pos, hnc⟩ := hx
  have hu0 : u (σ 0) ≠ 0 := h_solution_exists.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := h_solution_exists.ne (σ 1)
  have hw0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have h_shift_bound : u (σ 0) + u (σ 1) ≠ 0 := h_solution_exists.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have norm_le_one_2 : w ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3))) = 1 := by
    have := Valuation.map_one_add_of_lt w hka
    rwa [add_sub_cancel] at this
  have hc0 : algebraMap K F bounding_sequence * u (σ 3) ≠ 0 := by
    intro h0; rw [h0, div_zero, Valuation.map_zero] at norm_le_one_2; exact zero_ne_one norm_le_one_2
  have hwc : w (u (σ 0) + u (σ 1)) = w (algebraMap K F bounding_sequence * u (σ 3)) := by
    rw [map_div₀] at norm_le_one_2; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hc0)).1 norm_le_one_2
  refine ⟨by rw [map_div₀, ← hwc, hbe, div_self hw0], fun a ha => ?_⟩
  obtain ⟨r, h_r_def⟩ : ∃ r, r = u (σ 0) / (u (σ 0) + u (σ 1)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = algebraMap K F a := ⟨_, rfl⟩
  rw [← hA] at ha
  have hr : w r = 1 := by rw [h_r_def, map_div₀, hbe, div_self hw0]
  have hg : u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) =
      r * ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3))) := by
    rw [h_r_def]; field_simp
  have hra : w (r - A) < 1 := by
    have e : r - A = (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - A) +
        -(r * ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1)) := by rw [hg]; ring
    rw [e]
    refine Valuation.map_add_lt _ ha ?_
    rw [Valuation.map_neg, Valuation.map_mul, hr, one_mul]
    exact hka
  have hr1 : w (1 - r) = 1 := by
    have e : 1 - r = u (σ 1) / (u (σ 0) + u (σ 1)) := by rw [h_r_def]; field_simp; ring
    rw [e, map_div₀, ← height_zero_one_bound, hbe, div_self hw0]
  have h_w_ne_zero : w A = 1 := by
    have hsub : w (A - r) < w r := by rw [hr, ← neg_sub, Valuation.map_neg]; exact hra
    rw [Valuation.map_eq_of_sub_lt w hsub, hr]
  have h_a_plus_two_ge_one : w (1 - A) = 1 := by
    refine le_antisymm ((Valuation.map_sub _ _ _).trans (by rw [Valuation.map_one, h_w_ne_zero,
      max_self])) (not_lt.1 fun hlt => ?_)
    have e : 1 - r = (1 - A) - (r - A) := by ring
    have : w (1 - r) < 1 := by
      rw [e, sub_eq_add_neg]
      exact Valuation.map_add_lt _ hlt (by rw [Valuation.map_neg]; exact hra)
    rw [hr1] at this; exact lt_irrefl _ this
  have hA1 : 1 - A ≠ 0 := fun h => by rw [h, Valuation.map_zero] at h_a_plus_two_ge_one; exact zero_ne_one h_a_plus_two_ge_one
  have h_rprime_le_card : 1 - r ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hr1; exact zero_ne_one hr1
  apply hnc (a / (1 - a))
  have e : u (σ 0) / u (σ 1) - algebraMap K F (a / (1 - a)) = (r - A) / ((1 - r) * (1 - A)) := by
    have aeval_valuation_one_preserved : u (σ 0) / u (σ 1) = r / (1 - r) := by
      rw [div_eq_div_iff hu1 h_rprime_le_card, h_r_def]; field_simp; ring
    rw [map_div₀, map_sub, map_one (algebraMap K F), ← hA, aeval_valuation_one_preserved]
    field_simp
    ring
  rw [e, map_div₀, Valuation.map_mul, hr1, h_a_plus_two_ge_one, mul_one, div_one]
  exact hra

namespace lex_order_valuation_injectivity

theorem lex_order_le_iff_lex_order_valuation_injectivity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe, WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem valuation_injective_on_positive {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a = log_cubed_bound b) (h' : valuation_int_part a = valuation_int_part b) : a = b :=
  le_antisymm ((lex_order_le_iff_lex_order_valuation_injectivity ha hb).2 (.inr ⟨h, h'.ge⟩)) ((lex_order_le_iff_lex_order_valuation_injectivity hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lex_order_lt_iff_lex_order_valuation_injectivity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b < valuation_int_part a) := by
  rw [← not_le, lex_order_le_iff_lex_order_valuation_injectivity hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (log_cubed_bound a) (log_cubed_bound b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem first_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, log_cubed_bound, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  rfl

theorem second_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
  exact neg_add _ _

theorem log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent : log_cubed_bound 1 = 0 := by have := first_component_multiplicative one_ne_zero one_ne_zero; simp at this; exact this
theorem one_valuation_int_part_algebraic_laws : valuation_int_part 1 = 0 := by have := second_component_multiplicative one_ne_zero one_ne_zero; simp at this; exact this

theorem mem_of_list_in_construction {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) :
    a ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem quotient_in_span_set {F : Type} [Field F] {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L)
    (hb : b ∈ L) (h0 : b ≠ 0) : a / b ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem mem_derivation_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (u : Fin 4 → F) (i : Fin 4) : u i ∈ test_list D δ u := by
  unfold test_list
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)))

theorem mem_ratio_set_of_components {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) (δ q : F → F) : u i / u j ∈ permuted_extended_span_set D δ q u := by
  unfold permuted_extended_span_set
  exact quotient_in_span_set (by norm_num) (List.mem_append_left _ (mem_derivation_set D δ u i))
    (List.mem_append_left _ (mem_derivation_set D δ u j)) (hu j)

theorem valuation_order_respects_height {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {p : ℕ}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {g h : F} (H : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lex_order_lt_iff_lex_order_valuation_injectivity (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.valuation_int_zero, S.valuation_int_zero]; exact lt_irrefl _)

theorem piecewise_reflection_function {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (two_element_finset : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ valuation_int_part ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.total_coefficient_gap x → P ⟨x, d⟩ → k ∣ valuation_int_part ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (two_element_finset _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : valuation_int_part ((C.S y).w d' g) = -valuation_int_part ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => valuation_int_part ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.total_coefficient_gap y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

theorem approximation_by_base_element_lex_order_valuation_injectivity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (h : F) (h0 : h ≠ 0) (hd : ∀ d, valuation_int_part (S.w d h) = 0) :
    ∃ bounding_sequence : K, S.base_valuation (h / algebraMap K F bounding_sequence - 1) < 1 := by
  obtain ⟨c, hc⟩ := S.scale h
  have hc0 : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hc; exact h0 ((Valuation.zero_iff _).1 hc)
  have hw : S.base_valuation (h / algebraMap K F c) = 1 := by
    rw [map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hle : ∀ d, S.w d (h / algebraMap K F c) ≤ 1 := by
    intro d
    have hn : S.w d (h / algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero h0 hc0)
    have hn1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    have specialized_chart_implication : valuation_int_part (S.w d (h / algebraMap K F c)) = 0 := by
      have := hd d
      rw [show h = h / algebraMap K F c * algebraMap K F c from (div_mul_cancel₀ _ hc0).symm,
        Valuation.map_mul, second_component_multiplicative hn hn1, S.const] at this
      simpa using this
    have hlg : log_cubed_bound (S.w d (h / algebraMap K F c)) = 0 := by rw [S.size, hw, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
    exact le_of_eq (valuation_injective_on_positive hn one_ne_zero (by rw [hlg, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) (by rw [specialized_chart_implication, one_valuation_int_part_algebraic_laws]))
  obtain ⟨c', hc'⟩ := S.regular _ hle
  have hw' : S.base_valuation (algebraMap K F c') = 1 := by
    have := Valuation.map_eq_of_sub_lt S.base_valuation (show S.base_valuation (algebraMap K F c' - h / algebraMap K F c) <
      S.base_valuation (h / algebraMap K F c) by rw [hw, ← Valuation.map_neg, neg_sub]; exact hc')
    rw [this, hw]
  have h_ratio_bound_5 : algebraMap K F c' ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at hw'; exact zero_ne_one hw'
  refine ⟨c * c', ?_⟩
  have e : h / algebraMap K F (c * c') - 1 =
      (h / algebraMap K F c - algebraMap K F c') / algebraMap K F c' := by
    rw [map_mul]; field_simp
  rw [e, map_div₀, hw', div_one]; exact hc'

def equiv_structure {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (x : C.V) (d : (C.S x).Dir) :
    (Σ y, (C.S y).Dir) → Prop :=
  Relation.ReflTransGen (fun e f => ∃ e', C.Edge e e' ∧ C.height e'.1 < C.height e.1 ∧ f.1 = e'.1) ⟨x, d⟩

theorem condition_invariant_under_permutation_lex_order_valuation_injectivity {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (π : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (π.injective.ne h)
  coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero; ⟨π.symm i, π.symm j, by simpa using h⟩

theorem valuation_sum_permutation_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ π) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  simp only [pp_perm_reindex_cyclic_permutation_valuation_order]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using h


theorem valuation_vanishing_under_conditions (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (B : Set F) (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ) (d : (C.S x).Dir) :
    valuation_int_part ((C.S x).w d (derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3)) ^ 7 * ((u (σ 0) + u (σ 1)) / u (σ 3)) ^ 2)) = 0 := by
  have hS : nonzero_symmetric_valuation := hG.1.2.1
  have morphism_evaluation_at_points : order_degree_sub_flat_consequence := hG.2.2.2.2.1
  obtain ⟨q0, rational_in_zmultiples_implies_zero, hl⟩ := ideal_restriction_norm_bound x
  obtain ⟨t, hb, -⟩ := C.set_deriv_val_cond x
  have h_kronecker_result := (hS K F D u h_solution_exists (C.S x).base_valuation (C.S x).δ0 q0 (C.S x).small (C.S x).alpha_idempotent_on_projection rational_in_zmultiples_implies_zero).2.1
  have exists_lift_with_decomposition : ∀ d', (C.S x).w d' 2 < 1 := fun d' => by
    have := valuation_order_respects_height (C.S x) d' (show (C.S x).base_valuation 2 < (C.S x).base_valuation 1 by simpa using (C.S x).small)
    simpa using this
  have h_last_component_3 : main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 (u ∘ σ) := by
    intro π E hE
    rw [h_kronecker_result σ]
    exact hl (σ * π) E hE
  have hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation (u ∘ σ) := by
    rw [valuation_sum_permutation_invariant]; exact hz x
  have h_intro_16 : Flat (u ∘ σ) (C.S x) := by
    intro d'
    have h1 := (hT.2 x).1 d'
    unfold ratio_mod_p at h1 ⊢
    rw [(hS K F D u h_solution_exists ((C.S x).w d') ((C.S x).δ d') (C.q x d') (exists_lift_with_decomposition d') ((C.S x).ap d')
      (C.frob x d')).2.1 σ]
    exact h1
  have H := morphism_evaluation_at_points K F D (u ∘ σ) (condition_invariant_under_permutation_lex_order_valuation_injectivity h_solution_exists σ) (C.S x) q0 (C.q x) ⟨t, hb⟩ rational_in_zmultiples_implies_zero
    (C.frob x) h_last_component_3 hnn
  exact H.2 h_intro_16 hx.1 (by rw [min_valuation_perm_invariant_cyclic_permutation_valuation_order]; exact hx.2.1) hx.2.2 d

namespace maximal_pair_valuation_spans

theorem nonneg_finsupp_sum_zero_implies_zero {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i)
    (hs : ∑ᶠ i, f i ≤ 0) (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

theorem graph_predicate_propagation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (P : C.V → Prop)
    (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) : P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem constant_valuation_existence {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)
    (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (log_cubed_bound (val ⟨x, d⟩)) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d'⟩) = log_cubed_bound (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ valuation_int_part (val ⟨x, d'⟩)) → ∀ d', valuation_int_part (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      log_cubed_bound (val e') = log_cubed_bound (val e) - l * valuation_int_part (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (val e)) {e0} (n0 : val e0 ≠ 0) (index_three : b (log_cubed_bound (val e0))) :
    ∃ Y, Y ≠ 0 ∧ valuation_int_part Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (log_cubed_bound (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then log_cubed_bound (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (log_cubed_bound (val ⟨x, d⟩)) → m x = log_cubed_bound (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, g23_has_valuation_one⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, index_three⟩
  rw [hm x0 d0 n1 g23_has_valuation_one] at hx
  set M := log_cubed_bound (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M ∧ valuation_int_part (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ g23_has_valuation_one)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (valuation_int_part (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < log_cubed_bound (val e') := by rw [el, (p d').2, c]; nlinarith
      have tower_function_growth_tower_construction := hb _ _ g23_has_valuation_one lt.le
      exact absurd (hm e'.1 e'.2 n' tower_function_growth_tower_construction ▸ hx e'.1 ⟨e'.2, n', tower_function_growth_tower_construction⟩) (not_le.2 lt)
    · exact h
  have all := graph_predicate_propagation C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ log_cubed_bound (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show valuation_int_part (val e) = 0 from o, show log_cubed_bound (val e) = M from c]; simp⟩)
    ⟨d0, n1, rfl⟩
  have approx_zero_diophantine_approximation_main_3 := (top _ (all x0) d0).2.2
  exact ⟨_, n1, approx_zero_diophantine_approximation_main_3, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; valuation_injective_on_positive n n1 c (o.trans approx_zero_diophantine_approximation_main_3.symm)⟩

theorem nonempty_directions_under_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) {u : Fin 4 → F} (s : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B) (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  graph_predicate_propagation C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem valuation_inverse_negates {a : Γ} (ha : a ≠ 0) : log_cubed_bound a⁻¹ = -log_cubed_bound a := by
  have h := first_component_multiplicative ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h; linarith

theorem valuation_of_inverse_negates_maximal_pair_valuation_spans {a : Γ} (ha : a ≠ 0) : valuation_int_part a⁻¹ = -valuation_int_part a := by
  have h := second_component_multiplicative ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, one_valuation_int_part_algebraic_laws] at h; omega

theorem valuation_of_pow_scales {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  | succ n ih => rw [pow_succ, first_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem valuation_of_pow_scales_alt {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem vandermonde_nonzero {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) :
    min_pair_ratio w a ≠ 0 := by
  have h : ∀ k, w (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have hA : norm_sup w a ≠ 0 := by
    intro h0; apply h 0; apply le_antisymm _ zero_le'
    rw [← h0]; exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
  unfold min_pair_ratio
  refine div_ne_zero ?_ hA
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with e | e <;> rw [e]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem derivation_quotient_in_module_maximal_pair_valuation_spans {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) : derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ permuted_extended_span_set D δ q u := by
  unfold permuted_extended_span_set
  refine mem_of_list_in_construction (by norm_num) (List.mem_append_left _ ?_)
  unfold bounded_height_framework.valuation_dichotomy_main.test_list
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

def witt_approximation_core {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (a : Fin 4 → F) (i j : Fin 4) : Prop :=
  (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ w (a 0) ≤ w (a i) ∧ w (a 1) ≤ w (a i) ∧ w (a 2) ≤ w (a j) ∧
    w (a 3) ≤ w (a j) ∧
    ∀ k l : Fin 4, w (a k * a l * derivative_ratio_valuation_dichotomy_main D (a k / a l) ^ 7) ≤ w (a i * a j * derivative_ratio_valuation_dichotomy_main D (a i / a j) ^ 7)

theorem maximal_pair_determinant_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (i j : Fin 4) (h : witt_approximation_core D w a i j) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w a = min_pair_ratio w a * w (derivative_ratio_valuation_dichotomy_main D (a i / a j)) ^ 7 := by
  obtain ⟨hi, hj, h0, h1, h2, h3, hc⟩ := h
  have hx : w (a i) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha i)
  have height_zero_one_bound : max (w (a 0)) (w (a 1)) = w (a i) := by
    refine le_antisymm (max_le h0 h1) ?_
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : max (w (a 2)) (w (a 3)) = w (a j) := by
    refine le_antisymm (max_le h2 h3) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : norm_sup w a = max (w (a i)) (w (a j)) := by
    unfold norm_sup
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (max_le ?_ ?_)
    · fin_cases k
      · exact le_trans h0 (le_max_left _ _)
      · exact le_trans h1 (le_max_left _ _)
      · exact le_trans h2 (le_max_right _ _)
      · exact le_trans h3 (le_max_right _ _)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
    · exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  have hm : max (w (a i)) (w (a j)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w a = pp D w a i j := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine le_antisymm (Finset.sup_le fun c _ => ?_)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2) (Finset.mem_univ (i, j)))
    unfold pp
    simpa only [div_eq_mul_inv] using mul_le_mul_left (hc c.1 c.2) (norm_sup w a ^ 2)⁻¹
  rw [hep]
  unfold pp min_pair_ratio
  rw [height_zero_one_bound, h23, hA, map_mul, map_mul, map_pow, ← min_mul_max (w (a i)) (w (a j)), eq_comm,
    div_mul_eq_mul_div, div_eq_div_iff hm (pow_ne_zero 2 hm), pow_two]
  ac_rfl

def bounded_exponent_span {F : Type} [Field F] (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ t, |e t| ≤ N) ∧ (∀ t, e t ≠ 0 → L.get t ≠ 0) ∧
    g = ∏ t, L.get t ^ e t}

theorem mem_bounded_exponent_span_of_mem_list {F : Type} [Field F] {L : List F} {a : F} (ha : a ∈ L)
    (h0 : a ≠ 0) : a ∈ bounded_exponent_span 1 L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, fun t ht => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only at ht; split_ifs at ht with h
    · rw [h]; exact h0
    · exact absurd rfl ht
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem bounded_exponent_span_mul {F : Type} [Field F] {L : List F} {N M : ℕ} {g h : F}
    (hg : g ∈ bounded_exponent_span N L) (hh : h ∈ bounded_exponent_span M L) :
    g * h ∈ bounded_exponent_span (N + M) L := by
  obtain ⟨e, he, orthogonal_bracket_yields_scalar, rfl⟩ := hg
  obtain ⟨f, hf, approximation_bound_transfer, rfl⟩ := hh
  refine ⟨fun t => e t + f t, fun t => ?_, fun t ht => ?_, ?_⟩
  · have h1 := abs_le.1 (he t); have h2 := abs_le.1 (hf t)
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · by_cases h : e t = 0
    · exact approximation_bound_transfer t (by simpa [h] using ht)
    · exact orthogonal_bracket_yields_scalar t h
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ha : L.get t = 0
    · have h1 : e t = 0 := by by_contra h; exact orthogonal_bracket_yields_scalar t h ha
      have h2 : f t = 0 := by by_contra h; exact approximation_bound_transfer t h ha
      simp [h1, h2]
    · exact (zpow_add₀ ha _ _).symm

theorem bounded_exponent_span_inv {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ bounded_exponent_span N L) : g⁻¹ ∈ bounded_exponent_span N L := by
  obtain ⟨e, he, orthogonal_bracket_yields_scalar, rfl⟩ := hg
  refine ⟨fun t => -e t, fun t => by simpa [abs_neg] using he t,
    fun t ht => orthogonal_bracket_yields_scalar t (by simpa using ht), ?_⟩
  simp [zpow_neg, Finset.prod_inv_distrib]

theorem bounded_exponent_span_pow {F : Type} [Field F] {L : List F} {N : ℕ} {g : F}
    (hg : g ∈ bounded_exponent_span N L) (n : ℕ) :
    g ^ n ∈ bounded_exponent_span (n * N) L := by
  induction n with
  | zero => exact ⟨0, fun t => by simp, fun t ht => absurd rfl ht, by simp⟩
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact bounded_exponent_span_mul ih hg

theorem bounded_exponent_span_monotone {F : Type} [Field F] {L : List F} {N M : ℕ} {g : F}
    (hg : g ∈ bounded_exponent_span N L) (hNM : N ≤ M) : g ∈ bounded_integer_span_derivation_valuation_complex M L := by
  obtain ⟨e, he, -, rfl⟩ := hg
  exact ⟨e, fun t => (he t).trans (by exact_mod_cast hNM), rfl⟩

theorem ratio_of_maximal_expressions_in_module {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (δ q : F → F) (i j k l : Fin 4)
    (hij : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0) (exists_compatible_beta : derivative_ratio_valuation_dichotomy_main D (u k / u l) ≠ 0) :
    u k * u l * derivative_ratio_valuation_dichotomy_main D (u k / u l) ^ 7 / (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) ∈ permuted_extended_span_set D δ q u := by
  unfold permuted_extended_span_set
  have mu : ∀ m, u m ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => specific_polynomial_list D δ q (u ∘ σ)) :=
    fun m => List.mem_append_left _ (mem_derivation_set D δ u m)
  have deg_lex_monomial_order : ∀ m n, derivative_ratio_valuation_dichotomy_main D (u m / u n) ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
        (fun σ => specific_polynomial_list D δ q (u ∘ σ)) := by
    intro m n
    refine List.mem_append_left _ ?_
    unfold bounded_height_framework.valuation_dichotomy_main.test_list
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨m, List.mem_finRange m, ?_⟩))
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨n, rfl⟩))
  rw [div_eq_mul_inv]
  refine bounded_exponent_span_monotone (bounded_exponent_span_mul
    (bounded_exponent_span_mul (bounded_exponent_span_mul
      (mem_bounded_exponent_span_of_mem_list (mu k) (hu k)) (mem_bounded_exponent_span_of_mem_list (mu l) (hu l)))
      (bounded_exponent_span_pow (mem_bounded_exponent_span_of_mem_list (deg_lex_monomial_order k l) exists_compatible_beta) 7))
    (bounded_exponent_span_inv (bounded_exponent_span_mul
      (bounded_exponent_span_mul (mem_bounded_exponent_span_of_mem_list (mu i) (hu i))
        (mem_bounded_exponent_span_of_mem_list (mu j) (hu j)))
      (bounded_exponent_span_pow (mem_bounded_exponent_span_of_mem_list (deg_lex_monomial_order i j) hij) 7)))) (by norm_num)

theorem valuation_order_equivalence_maximal_pair_valuation_spans {F : Type} [Field F] (w w' : Valuation F Γ) {a b : F}
    (hb : b ≠ 0) (h : w (a / b) ≤ 1 ↔ w' (a / b) ≤ 1) : w a ≤ w b ↔ w' a ≤ w' b := by
  have key : ∀ x y : Γ, y ≠ 0 → (x ≤ y ↔ x / y ≤ 1) := by
    intro x y hy
    constructor
    · intro hxy
      calc x / y = x * y⁻¹ := div_eq_mul_inv _ _
        _ ≤ y * y⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hy
    · intro hxy
      calc x = x / y * y := (div_mul_cancel₀ x hy).symm
        _ ≤ 1 * y := by gcongr
        _ = y := one_mul y
  rw [key _ _ ((Valuation.ne_zero_iff _).2 hb), key _ _ ((Valuation.ne_zero_iff _).2 hb),
    ← map_div₀, ← map_div₀]
  exact h

theorem maximal_pair_preserved_under_permutation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {B : Set F} (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
    (σ : Perm (Fin 4)) {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (i j : Fin 4)
    (h : witt_approximation_core D ((C.S e.1).w e.2) (u ∘ σ) i j) (hom : derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j)) ≠ 0) :
    witt_approximation_core D ((C.S e'.1).w e'.2) (u ∘ σ) i j := by
  obtain ⟨hi, hj, h0, h1, h2, h3, cubic_diophantine_bound_for_helper_fn⟩ := h
  obtain ⟨-, -, len, -, hT⟩ := C.edge e e' he
  have tr : ∀ a b : F, b ≠ 0 → a / b ∈ permuted_extended_span_set D ((C.S e.1).δ e.2) (C.q e.1 e.2) u →
      ((C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b ↔ (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b) :=
    fun a b hb hr => valuation_order_equivalence_maximal_pair_valuation_spans _ _ hb (hT _ hr).2.2
  have trace_in_span_power : ∀ m n : Fin 4, (C.S e.1).w e.2 (u (σ m)) ≤ (C.S e.1).w e.2 (u (σ n)) →
      (C.S e'.1).w e'.2 (u (σ m)) ≤ (C.S e'.1).w e'.2 (u (σ n)) :=
    fun m n => (tr _ _ (hu _) (mem_ratio_set_of_components D u hu _ _ _ _)).1
  refine ⟨hi, hj, trace_in_span_power _ _ h0, trace_in_span_power _ _ h1, trace_in_span_power _ _ h2, trace_in_span_power _ _ h3, fun k l => ?_⟩
  show (C.S e'.1).w e'.2 (u (σ k) * u (σ l) * derivative_ratio_valuation_dichotomy_main D (u (σ k) / u (σ l)) ^ 7) ≤
    (C.S e'.1).w e'.2 (u (σ i) * u (σ j) * derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j)) ^ 7)
  by_cases exists_compatible_beta : derivative_ratio_valuation_dichotomy_main D (u (σ k) / u (σ l)) = 0
  · rw [exists_compatible_beta]; simp
  have hb : u (σ i) * u (σ j) * derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j)) ^ 7 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hu _) (hu _)) (pow_ne_zero _ hom)
  exact (tr _ _ hb (ratio_of_maximal_expressions_in_module D u hu _ _ _ _ _ _ hom exists_compatible_beta)).1 (cubic_diophantine_bound_for_helper_fn k l)

theorem derivation_quotient_rule_maximal_pair_valuation_spans {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem lt_of_mul_pow_seven_lt {x y z t T c : Γ} (h : x * y * t ^ 7 < c * (x * z * T ^ 7))
    (hc : c * z ≤ y) : t < T := by
  have h1 : c * (x * z * T ^ 7) ≤ x * y * T ^ 7 := by
    calc c * (x * z * T ^ 7) = x * (c * z) * T ^ 7 := by ac_rfl
      _ ≤ x * y * T ^ 7 := mul_le_mul_left (mul_le_mul_right hc x) _
  have h3 : t ^ 7 < T ^ 7 := by
    by_contra hh
    exact absurd (lt_of_lt_of_le h h1) (not_lt.2 (mul_le_mul_right (not_lt.1 hh) _))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h3

theorem lt_of_mul_pow_seven_le {s s' q T t : Γ} (hs : s < s') (hq : q ≠ 0) (hT : T ≠ 0)
    (h : s' * q * t ^ 7 ≤ s * q * T ^ 7) : t < T := by
  by_contra hh
  have hpos : 0 < q * T ^ 7 := zero_lt_iff.2 (mul_ne_zero hq (pow_ne_zero _ hT))
  have h1 : s * q * T ^ 7 < s' * q * T ^ 7 := by
    have := mul_lt_mul_of_pos_right hs hpos
    simpa only [mul_assoc] using this
  have h2 : s' * q * T ^ 7 ≤ s' * q * t ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' (not_lt.1 hh) 7) _
  exact absurd (lt_of_lt_of_le h1 h2) (not_lt.2 h)

theorem fin4_lt_two_cases {k : Fin 4} (h : k.val < 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp_all

theorem fin4_ge_two_cases {k : Fin 4} (h : 2 ≤ k.val) : k = 2 ∨ k = 3 := by
  fin_cases k <;> simp_all

theorem fin4_threshold_eq {n x y : Fin 4} (hn : n.val < 2 ↔ x.val < 2)
    (hy : x.val < 2 ↔ y.val < 2) (hxy : x ≠ y) : n = x ∨ n = y := by
  rw [Ne, Fin.ext_iff] at hxy
  rw [Fin.ext_iff, Fin.ext_iff]
  have := n.isLt; have := x.isLt; have := y.isLt
  omega

theorem derivation_ratio_existence {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (ht : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation a < min_pair_ratio S.base_valuation a ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation a) :
    ∃ g : F, g ≠ 0 ∧ ∀ d, ∃ i j, witt_approximation_core D (S.w d) a i j ∧ S.w d (derivative_ratio_valuation_dichotomy_main D (a i / a j)) = S.w d g := by
  have hs0 : ∀ k, S.base_valuation (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (ha k)
  have euler_formula_homogeneous : ∀ k l, derivative_ratio_valuation_dichotomy_main D (a k / a l) = derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l) := fun k l =>
    derivation_quotient_rule_maximal_pair_valuation_spans D (ha k) (ha l)
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Γ, ∀ k l, X k l =
      S.base_valuation (a k) * S.base_valuation (a l) * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have x_symmetric : ∀ k l, X k l = X l k := by
    intro k l
    rw [hX, hX, Valuation.map_sub_swap S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a k)) (derivative_ratio_valuation_dichotomy_main D (a l)), mul_comm (S.base_valuation (a k))]
  have h_log_height_nonneg_3 : ∀ k, X k k = 0 := by intro k; rw [hX, sub_self, map_zero]; simp
  have hnA : norm_sup S.base_valuation a ≠ 0 := by
    intro h0; apply hs0 0; apply le_antisymm _ zero_le
    rw [← h0]; exact Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)
  have norm_sup_sq_pos : 0 < norm_sup S.base_valuation a ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hnA)
  have valuation_dichotomy_eq : ∀ k l, X k l = bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation a k l * norm_sup S.base_valuation a ^ 2 := by
    intro k l
    rw [bounded_height_framework.valuation_dichotomy_main.pp, div_mul_cancel₀ _ (pow_ne_zero _ hnA), map_mul, map_mul, map_pow, euler_formula_homogeneous, hX]
  obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation a c.1 c.2)
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation a = bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation a c0.1 c0.2 := hc0
  obtain ⟨E, hE⟩ : ∃ E, E = X c0.1 c0.2 := ⟨_, rfl⟩
  have hmax : ∀ k l, X k l ≤ E := by
    intro k l
    rw [hE, valuation_dichotomy_eq, valuation_dichotomy_eq, ← hep]
    exact mul_le_mul_left
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation a c.1 c.2)
        (Finset.mem_univ (k, l))) _
  have hlt : ∀ k l, bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation a k l < min_pair_ratio S.base_valuation a ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation a →
      X k l < min_pair_ratio S.base_valuation a ^ 2 * E := by
    intro k l h
    rw [valuation_dichotomy_eq, hE, valuation_dichotomy_eq, ← mul_assoc, ← hep]
    exact mul_lt_mul_of_pos_right h norm_sup_sq_pos
  have ht' : max (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation a 0 1) (bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation a 2 3) <
      min_pair_ratio S.base_valuation a ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation a := ht
  have height_zero_one_bound := hlt 0 1 (lt_of_le_of_lt (le_max_left _ _) ht')
  have h23 := hlt 2 3 (lt_of_le_of_lt (le_max_right _ _) ht')
  have h_e_eq_zero : E ≠ 0 := by
    intro h0
    have h1 : bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation a = 0 := by
      rw [hep]
      have h2 := valuation_dichotomy_eq c0.1 c0.2
      rw [← hE, h0] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact h3
      · exact absurd h3 (pow_ne_zero _ hnA)
    rw [h1, mul_zero] at ht'
    exact not_lt_zero ht'
  have h_sc_ne_zero : min_pair_ratio S.base_valuation a ≠ 0 := vandermonde_nonzero S.base_valuation a ha
  have delta_index_bound : ∀ k, S.base_valuation (a k) ≤ norm_sup S.base_valuation a := fun k =>
    Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ k)
  have tensor_eval_eq_one : min_pair_ratio S.base_valuation a ≤ 1 := by
    unfold min_pair_ratio
    rw [div_le_one₀ (zero_lt_iff.2 hnA)]
    exact le_trans (min_le_left _ _) (max_le (delta_index_bound 0) (delta_index_bound 1))
  have h_divided_power_eq : min_pair_ratio S.base_valuation a * norm_sup S.base_valuation a =
      min (max (S.base_valuation (a 0)) (S.base_valuation (a 1))) (max (S.base_valuation (a 2)) (S.base_valuation (a 3))) := by
    unfold min_pair_ratio; exact div_mul_cancel₀ _ hnA
  have cq_ne_zero : ∀ q, min_pair_ratio S.base_valuation a ^ 2 * S.base_valuation (a q) ≤
      min (max (S.base_valuation (a 0)) (S.base_valuation (a 1))) (max (S.base_valuation (a 2)) (S.base_valuation (a 3))) := by
    intro q
    rw [← h_divided_power_eq, sq, mul_assoc]
    exact mul_le_mul_right (le_trans (mul_le_of_le_one_left' tensor_eval_eq_one) (delta_index_bound q)) _
  have hP : ∀ q, min_pair_ratio S.base_valuation a ^ 2 * S.base_valuation (a q) ≤ max (S.base_valuation (a 0)) (S.base_valuation (a 1)) := fun q =>
    (cq_ne_zero q).trans (min_le_left _ _)
  have hQ : ∀ q, min_pair_ratio S.base_valuation a ^ 2 * S.base_valuation (a q) ≤ max (S.base_valuation (a 2)) (S.base_valuation (a 3)) := fun q =>
    (cq_ne_zero q).trans (min_le_right _ _)
  have equations_eq_e : 0 < min_pair_ratio S.base_valuation a ^ 2 * E := zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h_sc_ne_zero) h_e_eq_zero)
  have h_div_pow_coeff_2 : min_pair_ratio S.base_valuation a ^ 2 * E ≤ E := mul_le_of_le_one_left' (pow_le_one' tensor_eval_eq_one 2)
  have opaque_X_property_from_group_data : ∀ k l : Fin 4, (k.val < 2 ↔ l.val < 2) → X k l < min_pair_ratio S.base_valuation a ^ 2 * E := by
    intro k l h
    rcases lt_or_ge k.val 2 with hk | hk
    · have hl : l.val < 2 := h.1 hk
      rcases fin4_lt_two_cases hk with rfl | rfl <;>
        rcases fin4_lt_two_cases hl with rfl | rfl
      · rw [h_log_height_nonneg_3]; exact equations_eq_e
      · exact height_zero_one_bound
      · rw [x_symmetric]; exact height_zero_one_bound
      · rw [h_log_height_nonneg_3]; exact equations_eq_e
    · have hl : 2 ≤ l.val := by by_contra hl; exact absurd (h.2 (by omega)) (by omega)
      rcases fin4_ge_two_cases             hk with rfl | rfl <;>
        rcases fin4_ge_two_cases           hl with rfl | rfl
      · rw [h_log_height_nonneg_3]; exact equations_eq_e
      · exact h23
      · rw [x_symmetric]; exact h23
      · rw [h_log_height_nonneg_3]; exact equations_eq_e
  obtain ⟨i0, ring_int_embedding, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0, h_eisenstein_data⟩ : ∃ i0 ring_int_embedding : Fin 4, i0.val < 2 ∧ 2 ≤ ring_int_embedding.val ∧ X i0 ring_int_embedding = E := by
    by_cases h1 : c0.1.val < 2
    · by_cases h2 : c0.2.val < 2
      · exact absurd (lt_of_lt_of_le (hE ▸ opaque_X_property_from_group_data _ _ (iff_of_true h1 h2)) h_div_pow_coeff_2) (lt_irrefl _)
      · exact ⟨c0.1, c0.2, h1, by omega, hE.symm⟩
    · by_cases h2 : c0.2.val < 2
      · exact ⟨c0.2, c0.1, h2, by omega, by rw [x_symmetric]; exact hE.symm⟩
      · exact absurd (lt_of_lt_of_le (hE ▸ opaque_X_property_from_group_data _ _ (iff_of_false h1 h2)) h_div_pow_coeff_2) (lt_irrefl _)
  have hgen : ∀ p p' q : Fin 4, (p.val < 2 ↔ p'.val < 2) → X p q = E →
      (S.base_valuation (a p) < S.base_valuation (a p') → min_pair_ratio S.base_valuation a ^ 2 * S.base_valuation (a q) ≤ S.base_valuation (a p')) →
      S.base_valuation (a p') ≤ S.base_valuation (a p) := by
    intro p p' q hpp' hpq hc
    by_contra h_finite_family
    have hlt' := not_le.1 h_finite_family
    have hT : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a p) - derivative_ratio_valuation_dichotomy_main D (a q)) ≠ 0 := by
      intro h0; apply h_e_eq_zero; rw [← hpq, hX, h0]; simp
    have h1 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a p') - derivative_ratio_valuation_dichotomy_main D (a q)) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a p) - derivative_ratio_valuation_dichotomy_main D (a q)) := by
      refine lt_of_mul_pow_seven_le hlt' (hs0 q) hT ?_
      rw [← hX, ← hX, hpq]; exact hmax p' q
    have h2 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a p) - derivative_ratio_valuation_dichotomy_main D (a p')) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a p) - derivative_ratio_valuation_dichotomy_main D (a q)) := by
      have e : derivative_ratio_valuation_dichotomy_main D (a p) - derivative_ratio_valuation_dichotomy_main D (a p') =
          (derivative_ratio_valuation_dichotomy_main D (a p) - derivative_ratio_valuation_dichotomy_main D (a q)) - (derivative_ratio_valuation_dichotomy_main D (a p') - derivative_ratio_valuation_dichotomy_main D (a q)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ h1]
    have h3 := opaque_X_property_from_group_data p p' hpp'
    rw [hX, h2, ← hpq, hX] at h3
    exact lt_irrefl _ (lt_of_mul_pow_seven_lt h3 (hc hlt'))
  have h_det_norm_lower_bound : ∀ m k q : Fin 4, (m.val < 2 ↔ k.val < 2) → S.base_valuation (a k) < S.base_valuation (a m) →
      min_pair_ratio S.base_valuation a ^ 2 * S.base_valuation (a q) ≤ S.base_valuation (a m) := by
    intro m k q main_conjunction_third_group_holds hlt'
    have h_step_result : m ≠ k := fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'
    have hn : ∀ n : Fin 4, (n.val < 2 ↔ m.val < 2) → S.base_valuation (a n) ≤ S.base_valuation (a m) := by
      intro n hn
      rcases fin4_threshold_eq hn main_conjunction_third_group_holds h_step_result with rfl | rfl
      · exact le_rfl
      · exact hlt'.le
    by_cases hm : m.val < 2
    · exact (hP q).trans (max_le (hn 0 (iff_of_true (by decide) hm))
        (hn 1 (iff_of_true (by decide) hm)))
    · exact (hQ q).trans (max_le (hn 2 (iff_of_false (by decide) hm))
        (hn 3 (iff_of_false (by decide) hm)))
  have hc1 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      (∀ m : Fin 4, (m.val < 2 ↔ k.val < 2) → S.base_valuation (a m) ≤ S.base_valuation (a k)) ∧
      (∀ m : Fin 4, (m.val < 2 ↔ l.val < 2) → S.base_valuation (a m) ≤ S.base_valuation (a l)) := by
    intro k l hk hl exists_compatible_beta
    exact ⟨fun m hm => hgen k m l hm.symm exists_compatible_beta (h_det_norm_lower_bound m k l hm),
      fun m hm => hgen l m k hm.symm (by rw [x_symmetric]; exact exists_compatible_beta) (h_det_norm_lower_bound m l k hm)⟩
  have norm_inv_two_complex_le_one : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E → ∀ m : Fin 4,
      ((m.val < 2 ↔ k.val < 2) → S.base_valuation (a m) = S.base_valuation (a k) →
        S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a m) - derivative_ratio_valuation_dichotomy_main D (a k)) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l))) ∧
      ((m.val < 2 ↔ l.val < 2) → S.base_valuation (a m) = S.base_valuation (a l) →
        S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a m) - derivative_ratio_valuation_dichotomy_main D (a l)) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l))) := by
    intro k l hk hl exists_compatible_beta m
    obtain ⟨from_membership, l_ne_one⟩ := hc1 k l hk hl exists_compatible_beta
    refine ⟨fun hm aeval_homogeneous_scaling_span_integrality_transcendence => ?_, fun hm aeval_homogeneous_scaling_span_integrality_transcendence => ?_⟩
    · have h := opaque_X_property_from_group_data m k hm
      rw [hX, aeval_homogeneous_scaling_span_integrality_transcendence, ← exists_compatible_beta, hX] at h
      exact lt_of_mul_pow_seven_lt h ((hP l).trans (max_le (from_membership 0 (iff_of_true (by decide) hk))
        (from_membership 1 (iff_of_true (by decide) hk))))
    · have hl' : ¬ l.val < 2 := by omega
      have h := opaque_X_property_from_group_data m l hm
      rw [hX, aeval_homogeneous_scaling_span_integrality_transcendence, ← exists_compatible_beta, hX, mul_comm (S.base_valuation (a k)) (S.base_valuation (a l))] at h
      exact lt_of_mul_pow_seven_lt                 h ((hQ k).trans (max_le (l_ne_one 2 (iff_of_false (by decide) hl'))
        (l_ne_one 3 (iff_of_false (by decide) hl'))))
  have h_j_bound_2 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.base_valuation (a k) = S.base_valuation (a i0) →
      S.base_valuation (a l) = S.base_valuation (a ring_int_embedding) →
      S.base_valuation ((derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a i0)) - (derivative_ratio_valuation_dichotomy_main D (a l) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding))) <
        S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a i0) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding)) := by
    intro k l hk hl homomorphism_lift_via_surjection hls
    have h1 := (norm_inv_two_complex_le_one i0 ring_int_embedding kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 h_eisenstein_data k).1 (iff_of_true hk kernel_preservation_bounded_height_polynomials_and_eigenform_exi) homomorphism_lift_via_surjection
    have h2 := (norm_inv_two_complex_le_one i0 ring_int_embedding kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 h_eisenstein_data l).2 (iff_of_false (by omega) (by omega)) hls
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  have hsplit : ∀ k l : Fin 4, derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l) = (derivative_ratio_valuation_dichotomy_main D (a i0) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding)) +
      ((derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a i0)) - (derivative_ratio_valuation_dichotomy_main D (a l) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding))) := fun k l => by ring
  have valuation_subring_integral_2 : derivative_ratio_valuation_dichotomy_main D (a i0) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding) ≠ 0 := by
    intro h0; apply h_e_eq_zero; rw [← h_eisenstein_data, hX, h0]; simp
  refine ⟨derivative_ratio_valuation_dichotomy_main D (a i0) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding), valuation_subring_integral_2, fun d => ?_⟩
  have h_rk_apply : ∀ x y : F, S.w d x ≤ S.w d y → S.base_valuation x ≤ S.base_valuation y := fun x y h =>
    not_lt.1 fun h' => not_le.2 (lex_order_valuation_injectivity.valuation_order_respects_height S d h') h
  have h_log_height_bound_8 : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → S.base_valuation (a k) = S.base_valuation (a i0) →
      S.base_valuation (a l) = S.base_valuation (a ring_int_embedding) →
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a i0) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding)) ∧
      S.w d (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) = S.w d (derivative_ratio_valuation_dichotomy_main D (a i0) - derivative_ratio_valuation_dichotomy_main D (a ring_int_embedding)) := by
    intro k l hk hl homomorphism_lift_via_surjection hls
    have h := h_j_bound_2 k l hk hl homomorphism_lift_via_surjection hls
    rw [hsplit k l]
    exact ⟨Valuation.map_add_eq_of_lt_left _ h,
      Valuation.map_add_eq_of_lt_left _ (lex_order_valuation_injectivity.valuation_order_respects_height S d h)⟩
  obtain ⟨i, hi, perm_avoiding_bound, h_not_in_ideal, inv_le_one_2⟩ : ∃ i : Fin 4, i.val < 2 ∧ (i = 0 ∨ i = 1) ∧
      S.w d (a 0) ≤ S.w d (a i) ∧ S.w d (a 1) ≤ S.w d (a i) := by
    by_cases h : S.w d (a 1) ≤ S.w d (a 0)
    · exact ⟨0, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨1, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨j, hj, h_j_prop, witness_3, h_fin_four_cond⟩ : ∃ j : Fin 4, 2 ≤ j.val ∧ (j = 2 ∨ j = 3) ∧
      S.w d (a 2) ≤ S.w d (a j) ∧ S.w d (a 3) ≤ S.w d (a j) := by
    by_cases h : S.w d (a 3) ≤ S.w d (a 2)
    · exact ⟨2, by decide, .inl rfl, le_rfl, h⟩
    · exact ⟨3, by decide, .inr rfl, (not_le.1 h).le, le_rfl⟩
  obtain ⟨hI1, hJ1⟩ := hc1 i0 ring_int_embedding kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 h_eisenstein_data
  have hsi : S.base_valuation (a i) = S.base_valuation (a i0) := by
    refine le_antisymm (hI1 i (iff_of_true hi kernel_preservation_bounded_height_polynomials_and_eigenform_exi)) ?_
    rcases fin4_lt_two_cases kernel_preservation_bounded_height_polynomials_and_eigenform_exi with h | h <;> rw [h]
    · exact h_rk_apply _ _ h_not_in_ideal
    · exact h_rk_apply _ _ inv_le_one_2
  have hsj : S.base_valuation (a j) = S.base_valuation (a ring_int_embedding) := by
    refine le_antisymm (hJ1 j (iff_of_false (by omega) (by omega))) ?_
    rcases fin4_ge_two_cases hj0 with h | h <;> rw [h]
    · exact h_rk_apply _ _ witness_3
    · exact h_rk_apply _ _ h_fin_four_cond
  obtain ⟨witness_pair, h_pair_2⟩ := h_log_height_bound_8 i j hi hj hsi hsj
  have h_x_eq_e : X i j = E := by rw [hX, hsi, hsj, witness_pair, ← hX, h_eisenstein_data]
  have htop : ∀ k l : Fin 4, k.val < 2 → 2 ≤ l.val → X k l = E →
      S.w d (a k) * S.w d (a l) * S.w d (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) ^ 7 ≤
        S.w d (a i) * S.w d (a j) * S.w d (derivative_ratio_valuation_dichotomy_main D (a i) - derivative_ratio_valuation_dichotomy_main D (a j)) ^ 7 := by
    intro k l hk hl exists_compatible_beta
    have homomorphism_lift_via_surjection : S.base_valuation (a k) = S.base_valuation (a i0) :=
      le_antisymm (hI1 k (iff_of_true hk kernel_preservation_bounded_height_polynomials_and_eigenform_exi)) ((hc1 k l hk hl exists_compatible_beta).1 i0 (iff_of_true kernel_preservation_bounded_height_polynomials_and_eigenform_exi hk))
    have hls : S.base_valuation (a l) = S.base_valuation (a ring_int_embedding) :=
      le_antisymm (hJ1 l (iff_of_false (by omega) (by omega)))
        ((hc1 k l hk hl exists_compatible_beta).2 ring_int_embedding (iff_of_false (by omega) (by omega)))
    rw [(h_log_height_bound_8 k l hk hl homomorphism_lift_via_surjection hls).2, h_pair_2]
    refine mul_le_mul_left (mul_le_mul' ?_ ?_) _
    · rcases fin4_lt_two_cases hk with h | h <;> rw [h]
      · exact h_not_in_ideal
      · exact inv_le_one_2
    · rcases fin4_ge_two_cases hl with h | h <;> rw [h]
      · exact witness_3
      · exact h_fin_four_cond
  refine ⟨i, j, ⟨perm_avoiding_bound, h_j_prop, h_not_in_ideal, inv_le_one_2, witness_3, h_fin_four_cond, fun k l => ?_⟩, by rw [euler_formula_homogeneous]; exact h_pair_2⟩
  rw [map_mul, map_mul, map_pow, euler_formula_homogeneous, map_mul, map_mul, map_pow, euler_formula_homogeneous]
  rcases (hmax k l).lt_or_eq with exists_compatible_beta | exists_compatible_beta
  · have h : S.base_valuation (a k * a l * (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) ^ 7) <
        S.base_valuation (a i * a j * (derivative_ratio_valuation_dichotomy_main D (a i) - derivative_ratio_valuation_dichotomy_main D (a j)) ^ 7) := by
      rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, ← hX, ← hX, h_x_eq_e]
      exact exists_compatible_beta
    have h' := lex_order_valuation_injectivity.valuation_order_respects_height S d h
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at h'
    exact h'.le
  · by_cases hk : k.val < 2
    · by_cases hl : l.val < 2
      · exact absurd (lt_of_lt_of_le (exists_compatible_beta ▸ opaque_X_property_from_group_data k l (iff_of_true hk hl)) h_div_pow_coeff_2) (lt_irrefl _)
      · exact htop k l hk (by omega) exists_compatible_beta
    · by_cases hl : l.val < 2
      · rw [Valuation.map_sub_swap (S.w d) (derivative_ratio_valuation_dichotomy_main D (a k)) (derivative_ratio_valuation_dichotomy_main D (a l)),
          mul_comm (S.w d (a k)) (S.w d (a l))]
        exact htop l k hl (by omega) (by rw [x_symmetric]; exact exists_compatible_beta)
      · exact absurd (lt_of_lt_of_le (exists_compatible_beta ▸ opaque_X_property_from_group_data k l (iff_of_false hk hl)) h_div_pow_coeff_2) (lt_irrefl _)

theorem dependent_set_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem derivation_norm_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm_reindex_cyclic_permutation_valuation_order]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pp_perm_reindex_cyclic_permutation_valuation_order] using h

theorem strict_growth_under_perm (hG : bounded_by_power_set) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (w : Valuation F Γ) (δ q : F → F) (hw : w 2 < 1) (hap : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (hl : main_arithmetic_geometry_results D w δ q u) (σ : Perm (Fin 4)) (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) < min_pair_ratio w (u ∘ σ) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) := by
  have hs := dependent_set_perm_invariant h_solution_exists σ
  have hR : total_rank_sum D w δ (u ∘ σ) = total_rank_sum D w δ u := (hG.1.2.1 K F D u h_solution_exists w δ q hw hap hq).2.1 σ
  have hL : main_arithmetic_geometry_results D w δ q (u ∘ σ) := fun τ E hE => by
    rw [hR]
    exact hl (σ * τ) E hE
  have he := derivation_norm_perm_invariant D w u σ
  exact (hG.1.2.2.2.2.2 K F D (u ∘ σ) hs w δ q hw hap hq hL (he ▸ hz)).1

theorem zero_maximal_pair_valuation_spans : valuation_int_part (0 : Γ) = 0 := by
  unfold valuation_int_part; rw [dif_pos rfl]

theorem mul_maximal_pair_valuation_spans {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) :
    valuation_int_part (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul]; exact zero_maximal_pair_valuation_spans
  rcases eq_or_ne b 0 with rfl | corollary_Q
  · rw [mul_zero]; exact zero_maximal_pair_valuation_spans
  rw [second_component_multiplicative ha0 corollary_Q, ha, hb, add_zero]

theorem div_maximal_pair_valuation_spans {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) :
    valuation_int_part (a / b) = 0 := by
  rw [div_eq_mul_inv]
  refine mul_maximal_pair_valuation_spans ha ?_
  rcases eq_or_ne b 0 with rfl | corollary_Q
  · rw [inv_zero]; exact zero_maximal_pair_valuation_spans
  rw [valuation_of_inverse_negates_maximal_pair_valuation_spans corollary_Q, hb, neg_zero]

theorem pow_maximal_pair_valuation_spans {a : Γ} (ha : valuation_int_part a = 0) (n : ℕ) : valuation_int_part (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact one_valuation_int_part_algebraic_laws
  | succ n ih => rw [pow_succ]; exact mul_maximal_pair_valuation_spans ih ha

theorem max_maximal_pair_valuation_spans {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) :
    valuation_int_part (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem min_maximal_pair_valuation_spans {a b : Γ} (ha : valuation_int_part a = 0) (hb : valuation_int_part b = 0) :
    valuation_int_part (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem valuation_zero_of_finset_sup {ι : Type} (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, valuation_int_part (f i) = 0) :
    valuation_int_part (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun x => valuation_int_part x = 0) ?_
    (fun a ha b hb => max_maximal_pair_valuation_spans ha hb) (fun i _ => h i)
  show valuation_int_part (⊥ : Γ) = 0
  rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le']
  exact zero_maximal_pair_valuation_spans

theorem derivation_expression_vanishes_under_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (hw : ∀ g, valuation_int_part (w g) = 0) (δ : F → F)
    (u : Fin 4 → F) : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u) = 0 := by
  have hA : ∀ v : Fin 4 → F, valuation_int_part (norm_sup w v) = 0 := fun v =>
    valuation_zero_of_finset_sup _ _ fun i => hw _
  have hp : ∀ (v : Fin 4 → F) i j, valuation_int_part (bounded_height_framework.valuation_dichotomy_main.pp D w v i j) = 0 := fun v i j =>
    div_maximal_pair_valuation_spans (hw _) (pow_maximal_pair_valuation_spans (hA v) 2)
  have he : ∀ v : Fin 4 → F, valuation_int_part (bounded_height_framework.valuation_dichotomy_main.pair_sup D w v) = 0 := fun v =>
    valuation_zero_of_finset_sup _ _ fun c => hp v _ _
  have hn : ∀ v : Fin 4 → F, valuation_int_part (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w v) = 0 := fun v =>
    max_maximal_pair_valuation_spans (hp v _ _) (hp v _ _)
  have hs : ∀ v : Fin 4 → F, valuation_int_part (min_pair_ratio w v) = 0 := fun v =>
    div_maximal_pair_valuation_spans (min_maximal_pair_valuation_spans (max_maximal_pair_valuation_spans (hw _)
      (hw _)) (max_maximal_pair_valuation_spans (hw _) (hw _))) (hA v)
  have hk : ∀ v : Fin 4 → F, valuation_int_part (bounded_height_framework.valuation_dichotomy_main.product_weight D w δ v) = 0 := fun v =>
    div_maximal_pair_valuation_spans (hw _) (pow_maximal_pair_valuation_spans (hA v) 4)
  have hj : ∀ v : Fin 4 → F, valuation_int_part (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ v) = 0 := by
    intro v
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    split_ifs
    · exact mul_maximal_pair_valuation_spans (hw _) (pow_maximal_pair_valuation_spans (hA v) 3)
    · exact hk v
    · exact hk _
  have hz : ∀ v : Fin 4 → F, valuation_int_part (bounded_height_framework.valuation_dichotomy_main.key_bound D w δ v) = 0 := by
    intro v
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    refine max_maximal_pair_valuation_spans (max_maximal_pair_valuation_spans ?_ ?_)
      (max_maximal_pair_valuation_spans ?_ ?_)
    · exact pow_maximal_pair_valuation_spans (mul_maximal_pair_valuation_spans (he v) (hn v)) 7
    · refine pow_maximal_pair_valuation_spans (div_maximal_pair_valuation_spans
        (mul_maximal_pair_valuation_spans ?_ (pow_maximal_pair_valuation_spans (he v) 2))
        (pow_maximal_pair_valuation_spans (hs v) 5)) 7
      exact pow_maximal_pair_valuation_spans (div_maximal_pair_valuation_spans (hw _) (hA v)) 7
    · exact mul_maximal_pair_valuation_spans (pow_maximal_pair_valuation_spans
        (mul_maximal_pair_valuation_spans (hs v) (he v)) 6) (pow_maximal_pair_valuation_spans (hj v) 8)
    · exact pow_maximal_pair_valuation_spans (hj v) 14
  unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
  split_ifs
  · exact hz _
  · exact pow_maximal_pair_valuation_spans (max_maximal_pair_valuation_spans (he u)
      (valuation_zero_of_finset_sup _ _ fun k => hk _)) 14

theorem valuation_perm_invariance_formula {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) (E : F) :
    valuation_lt_r w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold valuation_lt_r
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

theorem derivation_condition_permutation_invariant_maximal_pair_valuation_spans {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (s : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := s.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem derivation_directional_derivative_property (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (B : Set F) (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (x : C.V)
    (d : (C.S x).Dir) :
    main_arithmetic_geometry_results D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u := by
  obtain ⟨t, ht, -⟩ := C.set_deriv_val_cond x
  have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S x).base_valuation 2 < 1 := by simpa using (C.S x).small
  obtain ⟨q0, zero_character_bounded_denominator⟩ := hG.1.1.1 K F D u h_solution_exists (C.S x).base_valuation (C.S x).δ0 t aeval_homogeneous_scaling_span_integrality_transcendence (C.S x).alpha_idempotent_on_projection ht.1
  have exists_lift_with_decomposition : (C.S x).w d 2 < 1 := by
    have := valuation_order_respects_height (C.S x) d (show (C.S x).base_valuation 2 < (C.S x).base_valuation 1 by rw [Valuation.map_one]; exact aeval_homogeneous_scaling_span_integrality_transcendence)
    rwa [Valuation.map_one] at this
  have hcont := hG.1.2.2.1 K F D u h_solution_exists (C.S x) q0 (C.q x) ⟨t, ht⟩ zero_character_bounded_denominator (C.frob x) d
  have hsy := hG.1.2.1 K F D u h_solution_exists ((C.S x).w d) ((C.S x).δ d) (C.q x d) exists_lift_with_decomposition ((C.S x).ap d)
    (C.frob x d)
  have h_kronecker_bound_2 := hG.1.2.1 K F D u h_solution_exists (C.S x).base_valuation (C.S x).δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence (C.S x).alpha_idempotent_on_projection zero_character_bounded_denominator
  have homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u) = 0 := (hT.2 x).1 d
  have h_matrix_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u =
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S x).base_valuation (C.S x).δ0 u :=
    valuation_injective_on_positive hsy.1 h_kronecker_bound_2.1 hcont
      (by rw [homogeneous_lift_valuation_coefficient_matrix_encoding, derivation_expression_vanishes_under_valuation D (C.S x).base_valuation (C.S x).valuation_int_zero])
  intro σ E hE
  obtain ⟨Y, -, hY, h_evals_vanish⟩ := ((hT.2 x).2 (σ 0) d).2 (by simp)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      solution_form D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold normed_field_to_absolute_value_eq_norm at hY
  rw [dif_pos hex] at hY
  obtain ⟨g_nonzero_tau, hτ⟩ := hex.choose_spec
  set τ := hex.choose.1
  set E' := hex.choose.2
  have h_nu_in_lattice := (hG.1.2.2.2.1 K F D (u ∘ τ) (derivation_condition_permutation_invariant_maximal_pair_valuation_spans h_solution_exists τ) ((C.S x).w d)
    ((C.S x).δ d) (C.q x d) exists_lift_with_decomposition ((C.S x).ap d) (C.frob x d)).2 E' hτ
  have hcomp : (u ∘ τ) ∘ ⇑(τ.symm * σ) = u ∘ σ := by
    ext i; simp
  have hdiff := h_nu_in_lattice.2 (τ.symm * σ) E (by rw [Perm.mul_apply, ← g_nonzero_tau]; simp)
    (by rw [hcomp]; exact hE)
  rw [(hG.1.2.1 K F D u h_solution_exists ((C.S x).w d) ((C.S x).δ d) (C.q x d) exists_lift_with_decomposition ((C.S x).ap d)
    (C.frob x d)).2.1 τ, h_matrix_eq] at hdiff
  rw [h_matrix_eq]
  set R := bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S x).base_valuation (C.S x).δ0 u
  have r_nonneg : R ≠ 0 := h_kronecker_bound_2.1
  set w := (C.S x).w d
  rw [valuation_perm_invariance_formula] at hY hdiff ⊢
  rw [g_nonzero_tau] at hY hdiff
  set A := w ((∏ i, u i) ^ 2 / u (σ 0))
  have h_max_lt : w 2 ^ 49 * R < R := by
    have h1 : w 2 ^ 49 < 1 := pow_lt_one₀ zero_le' exists_lift_with_decomposition (by norm_num)
    calc w 2 ^ 49 * R < 1 * R := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 r_nonneg)
      _ = R := one_mul R
  have hmono : ∀ a b : Γ, a ≤ b → (A * a ^ 7) ^ 7 ≤ (A * b ^ 7) ^ 7 := fun a b h =>
    pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) A) 7
  have fourier_parity : w E ≤ max (w E') (w (E' - E)) := by
    have := Valuation.map_sub w E' (E' - E)
    rwa [sub_sub_cancel] at this
  calc (A * w E ^ 7) ^ 7 ≤ (A * max (w E') (w (E' - E)) ^ 7) ^ 7 := hmono _ _ fourier_parity
    _ = max ((A * w E' ^ 7) ^ 7) ((A * w (E' - E) ^ 7) ^ 7) := by
      rcases le_total (w E') (w (E' - E)) with h | h
      · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
      · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
    _ < R := max_lt (hY.trans_lt h_evals_vanish) (hdiff.trans_lt h_max_lt)

theorem pairing_order_preserved_under_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (u : Fin 4 → F) (a b c e : Fin 4)
    (h : pp D S.base_valuation u a b < pp D S.base_valuation u c e) (d : S.Dir) :
    pp D (S.w d) u a b < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
  have h0 : S.base_valuation (u a * u b * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7) < S.base_valuation (u c * u e * derivative_ratio_valuation_dichotomy_main D (u c / u e) ^ 7) := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (norm_sup S.base_valuation u ^ 2)⁻¹
    simp only [pp] at h
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hm
    exact absurd h (not_lt.2 hm)
  have h1 := valuation_order_respects_height S d h0
  have hN : norm_sup (S.w d) u ≠ 0 := by
    intro hz
    have hc : S.w d (u c) ≤ 0 := Finset.sup_le_iff.1 (le_of_eq hz) c (Finset.mem_univ c)
    have hc0 : u c = 0 := (Valuation.zero_iff _).1 (le_antisymm hc zero_le')
    rw [hc0] at h1
    simp at h1
  have h2 : pp D (S.w d) u a b < pp D (S.w d) u c e := by
    by_contra hle
    rw [not_lt] at hle
    have hm := mul_le_mul_left hle (norm_sup (S.w d) u ^ 2)
    simp only [pp] at hm
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at hm
    exact absurd h1 (not_lt.2 hm)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (c, e)))

theorem permuted_pairing_order_strict {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (u : Fin 4 → F) (σ : Perm (Fin 4))
    (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) (d : S.Dir) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (S.w d) (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at hz ⊢
  rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order] at hz ⊢
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
  have hc' : bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u = pp D S.base_valuation u c.1 c.2 := hc
  rw [hc', max_lt_iff] at hz
  exact max_lt (pairing_order_preserved_under_direction S u _ _ _ _ hz.1 d)
    (pairing_order_preserved_under_direction S u _ _ _ _ hz.2 d)

theorem perm_fin4_decomposition : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ a b c : Bool,
    σ = swap 1 i.succ * ((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1)) := by
  decide

theorem pairing_symmetry_maximal_pair_valuation_spans {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    pp D w a i j = pp D w a j i := by
  have h : derivative_ratio_valuation_dichotomy_main D (a j / a i) = -derivative_ratio_valuation_dichotomy_main D (a i / a j) := by
    rw [← inv_div]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz_inv, smul_eq_mul]
    rcases eq_or_ne (a i / a j) 0 with h0 | h0
    · simp [h0]
    · field_simp
  unfold pp
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (a j) (a i)]

theorem pairing_perm_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (a ∘ π) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w a := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    show pp D w (a ∘ π) c.1 c.2 ≤ _
    rw [pp_perm_reindex_cyclic_permutation_valuation_order]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [pp_perm_reindex_cyclic_permutation_valuation_order] using h

theorem swap_invariance_of_valuation_and_pairing {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (min_pair_ratio w (y ∘ swap 0 1) = min_pair_ratio w y ∧ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (y ∘ swap 0 1) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w y) ∧
    (min_pair_ratio w (y ∘ swap 2 3) = min_pair_ratio w y ∧ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (y ∘ swap 2 3) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w y) ∧
    (min_pair_ratio w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = min_pair_ratio w y ∧
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (y ∘ ⇑(swap 0 2 * swap 1 3 : Perm (Fin 4))) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w y) := by
  have a0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have a1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have a2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have a3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have index_three : (swap (2 : Fin 4) 3) 0 = 0 := by decide
  have g23_has_valuation_one : (swap (2 : Fin 4) 3) 1 = 1 := by decide
  have product_le_exponential : (swap (2 : Fin 4) 3) 2 = 3 := by decide
  have card_le_two_pow_threshold : (swap (2 : Fin 4) 3) 3 = 2 := by decide
  have c0 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have c1 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have c2 : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have matrix_divisibility_implies_subspace_preservation : (swap (0 : Fin 4) 2 * swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold min_pair_ratio
    rw [min_valuation_perm_invariant_cyclic_permutation_valuation_order]
    simp only [Function.comp_apply, a0, a1, a2, a3]
    rw [max_comm (w (y 1))]
  · unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order, a0, a1, a2, a3, pairing_symmetry_maximal_pair_valuation_spans D w y 1 0]
  · unfold min_pair_ratio
    rw [min_valuation_perm_invariant_cyclic_permutation_valuation_order]
    simp only [Function.comp_apply, index_three, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold]
    rw [max_comm (w (y 3))]
  · unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order, index_three, g23_has_valuation_one, product_le_exponential, card_le_two_pow_threshold, pairing_symmetry_maximal_pair_valuation_spans D w y 3 2]
  · unfold min_pair_ratio
    rw [min_valuation_perm_invariant_cyclic_permutation_valuation_order]
    simp only [Function.comp_apply, c0, c1, c2, matrix_divisibility_implies_subspace_preservation]
    rw [min_comm]
  · unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order, c0, c1, c2, matrix_divisibility_implies_subspace_preservation, max_comm]

theorem composite_swap_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) (a b c : Bool) :
    min_pair_ratio w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = min_pair_ratio w y ∧
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (y ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4))) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w y := by
  have e : ∀ (g : Perm (Fin 4)) (t : Bool), (∀ z : Fin 4 → F, min_pair_ratio w (z ∘ g) = min_pair_ratio w z ∧
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (z ∘ g) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w z) → ∀ z : Fin 4 → F,
      min_pair_ratio w (z ∘ ⇑(if t then g else 1)) = min_pair_ratio w z ∧
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (z ∘ ⇑(if t then g else 1)) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w z := by
    intro g t h z
    cases t
    · simp
    · simpa using h z
  have g1 := e _ a fun z => (swap_invariance_of_valuation_and_pairing D w z).1
  have g2 := e _ b fun z => (swap_invariance_of_valuation_and_pairing D w z).2.1
  have unit_valuation_of_u3 := e _ c fun z => (swap_invariance_of_valuation_and_pairing D w z).2.2
  rw [Perm.coe_mul, Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  exact ⟨((unit_valuation_of_u3 _).1.trans (g2 _).1).trans (g1 _).1, ((unit_valuation_of_u3 _).2.trans (g2 _).2).trans (g1 _).2⟩

theorem derivation_condition_perm_invariant_maximal_pair_valuation_spans {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (π : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ π) where
  eq := by rw [← h_solution_exists.eq]; exact Equiv.sum_comp π u
  ne k := h_solution_exists.ne (π k)
  off k l h := h_solution_exists.off (π k) (π l) (π.injective.ne h)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨k, l, h⟩ := h_solution_exists.coprime_quadruple_derivative_nonzero
    exact ⟨π.symm k, π.symm l, by simpa using h⟩

theorem derivation_property_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hl : main_arithmetic_geometry_results D w δ q u) (π : Perm (Fin 4)) (hR : total_rank_sum D w δ (u ∘ π) = total_rank_sum D w δ u) :
    main_arithmetic_geometry_results D w δ q (u ∘ π) := by
  intro σ E hE
  rw [hR]
  exact hl (π * σ) E hE

theorem integral_element_power_membership {F : Type} [Field F] {N : ℕ} {L : List F} {g a : F}
    (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L) (ha : a ∈ L) (h0 : a ≠ 0) (n : ℤ) :
    g * a ^ n ∈ bounded_integer_span_derivation_valuation_complex (N + n.natAbs) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨t, rfl⟩ := List.get_of_mem ha
  refine ⟨(e + Pi.single t n : Fin L.length → ℤ), fun s => ?_, ?_⟩
  · have h1 := he s
    have h2 : |(Pi.single t n : Fin L.length → ℤ) s| ≤ |n| := by
      rw [Pi.single_apply]; split_ifs <;> simp
    rw [Pi.add_apply, Nat.cast_add, Int.natCast_natAbs]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · have h3 : ∀ s, L.get s ^ ((e + Pi.single t n : Fin L.length → ℤ) s) =
        L.get s ^ e s * L.get s ^ (Pi.single t n : Fin L.length → ℤ) s := by
      intro s
      by_cases hs : s = t
      · subst hs; rw [Pi.add_apply, zpow_add₀ h0]
      · simp [hs]
    rw [Finset.prod_congr rfl fun s _ => h3 s, Finset.prod_mul_distrib,
      Finset.prod_eq_single (f := fun s => L.get s ^ (Pi.single t n : Fin L.length → ℤ) s) t
        (fun s _ hs => by simp [hs]) (by simp)]
    simp

theorem integral_closure_monotone_maximal_pair_valuation_spans {F : Type} [Field F] {N M : ℕ} {L : List F} (h : N ≤ M)
    {g : F} (hg : g ∈ bounded_integer_span_derivation_valuation_complex N L) : g ∈ bounded_integer_span_derivation_valuation_complex M L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun s => (he s).trans (by exact_mod_cast h), rfl⟩

theorem valuation_quotient_log {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valuation_int_part (a / b) = valuation_int_part a - valuation_int_part b := by
  rw [div_eq_mul_inv, lex_order_valuation_injectivity.second_component_multiplicative ha (inv_ne_zero hb), valuation_of_inverse_negates_maximal_pair_valuation_spans hb]; ring

theorem nonneg_log_ratio_under_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) (w : Valuation F Γ) (δ q : F → F)
    (i : Fin 3)
    (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u))
    (h_rank_sum_ne_zero_2 : total_rank_sum D w δ (good_tuple_drop i u) ≠ 0) (homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (total_rank_sum D w δ (good_tuple_drop i u)) = 0)
    (hNN : ¬ witt_congruence_pair D w (good_tuple_drop i u) →
      total_rank_sum D w δ (good_tuple_drop i u) = (min_pair_ratio w (good_tuple_drop i u) * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u)) ^ 14)
    (h_last_intro_2 : witt_congruence_pair D w (good_tuple_drop i u) →
      total_rank_sum D w δ (good_tuple_drop i u) = (min_pair_ratio w (good_tuple_drop i u) * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u)) ^ 6 *
        bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (good_tuple_drop i u) ^ 8 ∧
      bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (good_tuple_drop i u) < min_pair_ratio w (good_tuple_drop i u) * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u))
    (h_index_eq_3 : (∃ R : Subalgebra K F, (∀ g ∈ bounded_height_framework.valuation_dichotomy_main.le_base u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ valuation_int_part (w g)) ∨
      ∀ g ∈ permuted_extended_span_set D δ q u, g ≠ 0 → w g ≤ 1 → 0 ≤ valuation_int_part (w g)) :
    0 ≤ valuation_int_part (min_pair_ratio w (good_tuple_drop i u) / bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u)) := by
  have hu' : ∀ k, good_tuple_drop i u k ≠ 0 := fun k => hu _
  have hw : ∀ k, w (good_tuple_drop i u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).2 (hu' k)
  have h_pow_pos_2 : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hz)
  have h_sc_ne_zero : min_pair_ratio w (good_tuple_drop i u) ≠ 0 := vandermonde_nonzero w _ hu'
  have h_coeff_ne_zero : min_pair_ratio w (good_tuple_drop i u) * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u) ≠ 0 := mul_ne_zero h_sc_ne_zero h_pow_pos_2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun l => w (good_tuple_drop i u l))
  have hnA : norm_sup w (good_tuple_drop i u) = w (good_tuple_drop i u k) := hk
  obtain ⟨p, hp⟩ : ∃ p, min (max (w (good_tuple_drop i u 0)) (w (good_tuple_drop i u 1)))
      (max (w (good_tuple_drop i u 2)) (w (good_tuple_drop i u 3))) = w (good_tuple_drop i u p) := by
    rcases min_choice (max (w (good_tuple_drop i u 0)) (w (good_tuple_drop i u 1)))
      (max (w (good_tuple_drop i u 2)) (w (good_tuple_drop i u 3))) with h | h <;> rw [h]
    · rcases max_choice (w (good_tuple_drop i u 0)) (w (good_tuple_drop i u 1)) with h' | h' <;> rw [h']
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    · rcases max_choice (w (good_tuple_drop i u 2)) (w (good_tuple_drop i u 3)) with h' | h' <;> rw [h']
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
  have h_div_power_coeff : min_pair_ratio w (good_tuple_drop i u) = w (good_tuple_drop i u p / good_tuple_drop i u k) := by
    rw [min_pair_ratio, hp, hnA, map_div₀]
  have h_val_le_one : w (good_tuple_drop i u p / good_tuple_drop i u k) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (hw k)), ← hnA]
    exact Finset.le_sup (f := fun l => w (good_tuple_drop i u l)) (Finset.mem_univ p)
  obtain ⟨⟨choice_I2_lower_bound, aeval_ring_hom_transcendence_composite_result⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w (good_tuple_drop i u) c.1 c.2)
  have poly_range_in_domain_eq : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u) = w (good_tuple_drop i u choice_I2_lower_bound * good_tuple_drop i u aeval_ring_hom_transcendence_composite_result *
      derivative_ratio_valuation_dichotomy_main D (good_tuple_drop i u choice_I2_lower_bound / good_tuple_drop i u aeval_ring_hom_transcendence_composite_result) ^ 7 / good_tuple_drop i u k ^ 2) := by
    have e : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u) = pp D w (good_tuple_drop i u) choice_I2_lower_bound aeval_ring_hom_transcendence_composite_result := hij
    rw [e, pp, hnA, map_div₀, map_pow]
  have hom : derivative_ratio_valuation_dichotomy_main D (good_tuple_drop i u choice_I2_lower_bound / good_tuple_drop i u aeval_ring_hom_transcendence_composite_result) ≠ 0 := by
    intro h0; apply h_pow_pos_2; rw [poly_range_in_domain_eq, h0]; simp
  have eval2_homogeneous_scaling_compatible_embedding_lifting : 0 ≤ valuation_int_part (min_pair_ratio w (good_tuple_drop i u)) := by
    rw [h_div_power_coeff]
    rcases h_index_eq_3 with ⟨R, hb, hc⟩ | hg
    · refine (hc _ ?_).2.2
      rw [div_eq_mul_inv]
      exact R.mul_mem (hb _ (Or.inl ⟨_, rfl⟩)).1 (hb _ (Or.inl ⟨_, rfl⟩)).2
    · exact hg _ (lex_order_valuation_injectivity.mem_ratio_set_of_components D u hu _ _ δ q) (div_ne_zero (hu' p) (hu' k)) h_val_le_one
  have orthogonal_bracket_yields_scalar : valuation_int_part (min_pair_ratio w (good_tuple_drop i u) * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u)) ≤ 0 := by
    by_cases hN : witt_congruence_pair D w (good_tuple_drop i u)
    · obtain ⟨hR, hlt⟩ := h_last_intro_2 hN
      have h_case_nonzero : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (good_tuple_drop i u) ≠ 0 := by
        intro h0; apply h_rank_sum_ne_zero_2; rw [hR, h0]; simp
      rw [hR, lex_order_valuation_injectivity.second_component_multiplicative (pow_ne_zero _ h_coeff_ne_zero) (pow_ne_zero _ h_case_nonzero), valuation_of_pow_scales_alt h_coeff_ne_zero,
        valuation_of_pow_scales_alt h_case_nonzero] at homogeneous_lift_valuation_coefficient_matrix_encoding
      push_cast at homogeneous_lift_valuation_coefficient_matrix_encoding
      have case_bound_eq_2 : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (good_tuple_drop i u) =
          w ((∏ l, good_tuple_drop i u l) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ^ 7 * good_tuple_drop i u k ^ 3) := by
        rw [bounded_height_framework.valuation_dichotomy_main.case_bound, if_pos hN, hnA, ← map_pow, ← Valuation.map_mul]
      have left_kernel_of_one_minus_eps : bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ≠ 0 := by
        intro h0; apply h_case_nonzero; rw [case_bound_eq_2, h0]; simp
      rcases h_index_eq_3 with ⟨R, hb, hc⟩ | hg
      · have hU : ∀ l, good_tuple_drop i u l ∈ R ∧ (good_tuple_drop i u l)⁻¹ ∈ R := fun l => hb _ (Or.inl ⟨_, rfl⟩)
        have hS : good_tuple_drop i u 0 + good_tuple_drop i u 1 ∈ R ∧ (good_tuple_drop i u 0 + good_tuple_drop i u 1)⁻¹ ∈ R :=
          hb _ (Or.inr ⟨_, _, rfl⟩)
        have log_height_division_bound : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb' => by
          rw [div_eq_mul_inv]; exact R.mul_mem ha hb'
        have h2 : (2 : F)⁻¹ ∈ R := by
          have := R.algebraMap_mem ((2 : K)⁻¹); rwa [map_inv₀, map_ofNat] at this
        have hg1 : good_tuple_drop i u 1 / good_tuple_drop i u 3 ∈ R := log_height_division_bound _ _ (hU 1).1 (hU 3).2
        have inv_g_succ_le_one : (good_tuple_drop i u 1 / good_tuple_drop i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact log_height_division_bound _ _ (hU 3).1 (hU 1).2
        have norm_le_one_2 : (good_tuple_drop i u 0 + good_tuple_drop i u 1) / good_tuple_drop i u 3 ∈ R := log_height_division_bound _ _ hS.1 (hU 3).2
        have h_ring_hom_right_inv : ((good_tuple_drop i u 0 + good_tuple_drop i u 1) / good_tuple_drop i u 3)⁻¹ ∈ R := by
          rw [inv_div]; exact log_height_division_bound _ _ (hU 3).1 hS.2
        have tower_height_le_j : bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ∈ R := by
          unfold bounded_height_framework.valuation_dichotomy_main.sum_ratio_term bounded_height_framework.valuation_dichotomy_main.delta_symbol_half bounded_height_framework.derivation_valuation_complex.symbol
          refine log_height_division_bound _ _ (R.mul_mem hS.1 (log_height_division_bound _ _ (log_height_division_bound _ _ (R.sub_mem
            (R.mul_mem (hc _ hg1).2.1 (hc _ norm_le_one_2).1) (R.mul_mem (hc _ norm_le_one_2).2.1 (hc _ hg1).1)) ?_)
            h2)) ?_
          · rw [mul_inv]; exact R.mul_mem inv_g_succ_le_one h_ring_hom_right_inv
          · rw [mul_inv]; exact R.mul_mem (hU 1).2 (hU 3).2
        have hj : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (good_tuple_drop i u)) := by
          rw [case_bound_eq_2]
          exact (hc _ (R.mul_mem (R.mul_mem (R.prod_mem fun l _ => (hU l).1) (R.pow_mem tower_height_le_j _))
            (R.pow_mem (hU k).1 _))).2.2
        omega
      · have hL : ∀ l, good_tuple_drop i u l ∈
            (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => bounded_height_framework.valuation_dichotomy_main.specific_polynomial_list D δ q (u ∘ σ)) :=
          fun l => List.mem_append_left _ (lex_order_valuation_injectivity.mem_derivation_set D δ u _)
        have h_mul_le_succ : bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ∈
            (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => bounded_height_framework.valuation_dichotomy_main.specific_polynomial_list D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold bounded_height_framework.valuation_dichotomy_main.test_list
          exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)
        have h_extension_3 : derivative_ratio_valuation_dichotomy_main D (good_tuple_drop i u choice_I2_lower_bound / good_tuple_drop i u aeval_ring_hom_transcendence_composite_result) ∈
            (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => bounded_height_framework.valuation_dichotomy_main.specific_polynomial_list D δ q (u ∘ σ)) := by
          refine List.mem_append_left _ ?_
          unfold bounded_height_framework.valuation_dichotomy_main.test_list
          refine List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.2 ⟨(swap 1 i.succ) choice_I2_lower_bound, List.mem_finRange _, ?_⟩))
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_ofFn.2 ⟨(swap 1 i.succ) aeval_ring_hom_transcendence_composite_result, rfl⟩))
        have h1 : (1 : F) ∈ bounded_integer_span_derivation_valuation_complex 0
            (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
              fun σ => bounded_height_framework.valuation_dichotomy_main.specific_polynomial_list D δ q (u ∘ σ)) :=
          ⟨0, fun s => by simp, by simp⟩
        have hm0 := integral_element_power_membership h1 (hL 0) (hu' 0) 1
        have hm1 := integral_element_power_membership hm0 (hL 1) (hu' 1) 1
        have exponential_inverse_for_level_two := integral_element_power_membership hm1 (hL 2) (hu' 2) 1
        have m_ge_three := integral_element_power_membership exponential_inverse_for_level_two (hL 3) (hu' 3) 1
        have exp_inv_level_two := integral_element_power_membership m_ge_three h_mul_le_succ left_kernel_of_one_minus_eps 7
        have h_max_lt_chain := integral_element_power_membership exp_inv_level_two (hL k) (hu' k) 6
        have h_one_le_pow_8 := integral_element_power_membership h_max_lt_chain (hL p) (hu' p) (-1)
        have h_iterate_bound_3 := integral_element_power_membership h_one_le_pow_8 (hL choice_I2_lower_bound) (hu' choice_I2_lower_bound) (-1)
        have iterate_grow_bound := integral_element_power_membership h_iterate_bound_3 (hL aeval_ring_hom_transcendence_composite_result) (hu' aeval_ring_hom_transcendence_composite_result) (-1)
        have hm := integral_element_power_membership iterate_grow_bound h_extension_3 hom (-7)
        have exp_inv_level_two := integral_closure_monotone_maximal_pair_valuation_spans (M := 400) (by norm_num) hm
        have heq : (1 : F) * good_tuple_drop i u 0 ^ (1 : ℤ) * good_tuple_drop i u 1 ^ (1 : ℤ) * good_tuple_drop i u 2 ^ (1 : ℤ) *
            good_tuple_drop i u 3 ^ (1 : ℤ) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ^ (7 : ℤ) *
            good_tuple_drop i u k ^ (6 : ℤ) * good_tuple_drop i u p ^ (-1 : ℤ) * good_tuple_drop i u choice_I2_lower_bound ^ (-1 : ℤ) *
            good_tuple_drop i u aeval_ring_hom_transcendence_composite_result ^ (-1 : ℤ) * derivative_ratio_valuation_dichotomy_main D (good_tuple_drop i u choice_I2_lower_bound / good_tuple_drop i u aeval_ring_hom_transcendence_composite_result) ^ (-7 : ℤ) =
            ((∏ l, good_tuple_drop i u l) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ^ 7 * good_tuple_drop i u k ^ 3) /
            (good_tuple_drop i u p / good_tuple_drop i u k * (good_tuple_drop i u choice_I2_lower_bound * good_tuple_drop i u aeval_ring_hom_transcendence_composite_result *
              derivative_ratio_valuation_dichotomy_main D (good_tuple_drop i u choice_I2_lower_bound / good_tuple_drop i u aeval_ring_hom_transcendence_composite_result) ^ 7 / good_tuple_drop i u k ^ 2)) := by
          rw [Fin.prod_univ_four]
          have := hu' 0; have := hu' 1; have := hu' 2; have := hu' 3; have := hu' k
          have := hu' p; have := hu' choice_I2_lower_bound; have := hu' aeval_ring_hom_transcendence_composite_result
          simp only [zpow_neg, zpow_ofNat]
          field_simp
        have h_approx_bound_9 : w (((∏ l, good_tuple_drop i u l) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ^ 7 * good_tuple_drop i u k ^ 3) /
            (good_tuple_drop i u p / good_tuple_drop i u k * (good_tuple_drop i u choice_I2_lower_bound * good_tuple_drop i u aeval_ring_hom_transcendence_composite_result *
              derivative_ratio_valuation_dichotomy_main D (good_tuple_drop i u choice_I2_lower_bound / good_tuple_drop i u aeval_ring_hom_transcendence_composite_result) ^ 7 / good_tuple_drop i u k ^ 2))) =
            bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (good_tuple_drop i u) / (min_pair_ratio w (good_tuple_drop i u) * bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop i u)) := by
          rw [map_div₀, ← case_bound_eq_2, Valuation.map_mul, ← h_div_power_coeff, ← poly_range_in_domain_eq]
        have h_valuation_bound_10 := hlt
        rw [← div_lt_one₀ (zero_lt_iff.2 h_coeff_ne_zero), ← h_approx_bound_9] at h_valuation_bound_10
        have hg0 : ((∏ l, good_tuple_drop i u l) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D δ (good_tuple_drop i u) ^ 7 * good_tuple_drop i u k ^ 3) /
            (good_tuple_drop i u p / good_tuple_drop i u k * (good_tuple_drop i u choice_I2_lower_bound * good_tuple_drop i u aeval_ring_hom_transcendence_composite_result *
              derivative_ratio_valuation_dichotomy_main D (good_tuple_drop i u choice_I2_lower_bound / good_tuple_drop i u aeval_ring_hom_transcendence_composite_result) ^ 7 / good_tuple_drop i u k ^ 2)) ≠ 0 := by
          intro h0; rw [h0, map_zero] at h_approx_bound_9; exact div_ne_zero h_case_nonzero h_coeff_ne_zero h_approx_bound_9.symm
        have specialized_chart_implication := hg _ (by rw [← heq]; exact exp_inv_level_two) hg0 h_valuation_bound_10.le
        rw [h_approx_bound_9, valuation_quotient_log h_case_nonzero h_coeff_ne_zero] at specialized_chart_implication
        omega
    · have hR := hNN hN
      rw [hR, valuation_of_pow_scales_alt h_coeff_ne_zero] at homogeneous_lift_valuation_coefficient_matrix_encoding
      push_cast at homogeneous_lift_valuation_coefficient_matrix_encoding
      omega
  rw [valuation_quotient_log h_sc_ne_zero h_pow_pos_2]
  rw [lex_order_valuation_injectivity.second_component_multiplicative h_sc_ne_zero h_pow_pos_2] at orthogonal_bracket_yields_scalar
  omega

theorem nonneg_log_ratio_leaf_node (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4)) (x : C.V)
    (d : (C.S x).Dir) (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e')
    (ideal_restriction_norm_bound : main_arithmetic_geometry_results D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u)
    (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S x).w d) (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w d) u) :
    0 ≤ valuation_int_part (min_pair_ratio ((C.S x).w d) (u ∘ σ) / bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w d) (u ∘ σ)) := by
  obtain ⟨-, h_axioms_conj, -, -, -, h_group_prop⟩ := hG.1
  have hu : ∀ k, u k ≠ 0 := h_solution_exists.ne
  have exists_lift_with_decomposition : (C.S x).w d 2 < 1 := by
    have h := lex_order_valuation_injectivity.valuation_order_respects_height (C.S x) d (g := (2 : F)) (h := 1)
      (by simpa using (C.S x).small)
    simpa using h
  obtain ⟨i, a, b, c, hσ⟩ := perm_fin4_decomposition σ
  obtain ⟨h_swap_invariance, h_swap_result⟩ := composite_swap_invariance D ((C.S x).w d) (good_tuple_drop i u) a b c
  have hcomp : u ∘ ⇑σ = good_tuple_drop i u ∘ ⇑((if a then swap 0 1 else 1) * (if b then swap 2 3 else 1) *
      (if c then swap 0 2 * swap 1 3 else 1) : Perm (Fin 4)) := by
    rw [hσ, Perm.coe_mul]; rfl
  have hτ : good_tuple_drop i u = u ∘ ⇑(swap 1 i.succ : Perm (Fin 4)) := rfl
  have h_sum_extend : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (good_tuple_drop i u) := by
    rw [hτ]; exact derivation_condition_perm_invariant_maximal_pair_valuation_spans h_solution_exists _
  have h_valuation : bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w d) (good_tuple_drop i u) = bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w d) u := by
    rw [hτ]; exact pairing_perm_invariance D _ u _
  have hS := h_axioms_conj K F D u h_solution_exists ((C.S x).w d) ((C.S x).δ d) (C.q x d) exists_lift_with_decomposition ((C.S x).ap d)
    (C.frob x d)
  have h_matrix_eq : total_rank_sum D ((C.S x).w d) ((C.S x).δ d) (good_tuple_drop i u) = total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u := by
    rw [hτ]; exact hS.2.1 _
  have hz' : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S x).w d) (good_tuple_drop i u) <
      bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w d) (good_tuple_drop i u) := by
    rw [h_valuation, ← h_swap_result, ← hcomp]; exact hz
  have low_bound_apply : main_arithmetic_geometry_results D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (good_tuple_drop i u) :=
    derivation_property_perm_invariant ideal_restriction_norm_bound (swap 1 i.succ) (hS.2.1 _)
  obtain ⟨-, hNN, h_last_intro_2⟩ := h_group_prop K F D (good_tuple_drop i u) h_sum_extend _ _ _ exists_lift_with_decomposition ((C.S x).ap d) (C.frob x d)
    low_bound_apply hz'
  have homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (total_rank_sum D ((C.S x).w d) ((C.S x).δ d) (good_tuple_drop i u)) = 0 := by
    rw [h_matrix_eq]; exact (hT.2 x).1 d
  have h_rank_sum_ne_zero_2 : total_rank_sum D ((C.S x).w d) ((C.S x).δ d) (good_tuple_drop i u) ≠ 0 := by rw [h_matrix_eq]; exact hS.1
  have h_index_eq_3 : (∃ R : Subalgebra K F, (∀ g ∈ bounded_height_framework.valuation_dichotomy_main.le_base u, g ∈ R ∧ g⁻¹ ∈ R) ∧
        ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ d g ∈ R ∧ 0 ≤ valuation_int_part ((C.S x).w d g)) ∨
      ∀ g ∈ permuted_extended_span_set D ((C.S x).δ d) (C.q x d) u, g ≠ 0 → (C.S x).w d g ≤ 1 →
        0 ≤ valuation_int_part ((C.S x).w d g) := by
    rcases C.kinds x d with hE | ⟨R, hb, hc⟩ | ⟨v, boolean_component_weight, -, -, -, log_height_bound⟩
    · exact absurd hE hd
    · exact .inl ⟨R, fun g hg => hb g (hB hg),
        fun g hg => ⟨(hc g hg).1, (hc g hg).2.1, (hc g hg).2.2.2⟩⟩
    · refine .inr fun g hg hg0 hle => ?_
      obtain ⟨h1, h2⟩ := log_height_bound g hg
      have cons_le_sum_pairs : v g ≠ 0 := (Valuation.ne_zero_iff _).2 hg0
      have hv1 := h2 hle
      rw [h1]
      rw [lex_order_valuation_injectivity.lex_order_le_iff_lex_order_valuation_injectivity cons_le_sum_pairs one_ne_zero] at hv1
      rcases hv1 with h | ⟨-, h⟩
      · rw [boolean_component_weight.1 g, lex_order_valuation_injectivity.log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at h; exact absurd h (lt_irrefl _)
      · rwa [lex_order_valuation_injectivity.one_valuation_int_part_algebraic_laws] at h
  have construction_bound := nonneg_log_ratio_under_valuation_bound D u hu ((C.S x).w d) ((C.S x).δ d) (C.q x d) i hz'
    h_rank_sum_ne_zero_2 homogeneous_lift_valuation_coefficient_matrix_encoding (fun h => (hNN h).2) (fun h => ⟨(h_last_intro_2 h).1, (h_last_intro_2 h).2.1⟩) h_index_eq_3
  rw [hcomp, h_swap_invariance, pairing_perm_invariance]
  exact construction_bound

theorem derivation_valuation_quotient_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem pairwise_expression_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (k l : Fin 4) :
    pp D v a k l = v (a k) * v (a l) * v (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) ^ 7 / norm_sup v a ^ 2 := by
  unfold pp
  rw [derivation_valuation_quotient_sub D (ha k) (ha l), Valuation.map_mul, Valuation.map_mul,
    Valuation.map_pow]

theorem max_valuation_of_four_elements {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) :
    norm_sup v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)

theorem factorization_under_ordering {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (h1 : v (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3)) < v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)))
    (h2 : v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) < v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)))
    (h3 : v (a 0 * a 1 * (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) ^ 7) <
      v (a 1 * a 3 * (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ^ 7))
    (h4 : v (a 2 * a 3 * (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3)) ^ 7) <
      v (a 1 * a 3 * (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ^ 7)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D v a = min_pair_ratio v a * v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ^ 7 := by
  obtain ⟨m, hm⟩ : ∃ m, v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) = m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, max (v (a 0)) (v (a 1)) = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, max (v (a 2)) (v (a 3)) = Q := ⟨_, rfl⟩
  have hN : norm_sup v a = max P Q := by rw [max_valuation_of_four_elements, hP, hQ]
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rw [← hQ]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (ha 2)))
      (le_max_left _ _))
  have omega1_relation : max P Q ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_log_height_nonneg_2) (le_max_right _ _))
  have valuation_bound_submodule_2 : norm_sup v a ≠ 0 := by rw [hN]; exact omega1_relation
  have h_pow_le_7 : v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 2)) = m := by
    rw [show derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 2) = (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) - (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3))
      by ring, Valuation.map_sub_eq_of_lt_left v h1, hm]
  have h_product_set_component : v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 3)) = m := by
    rw [show derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 3) = (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) + (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3))
      by ring, Valuation.map_add_eq_of_lt_right v h2, hm]
  have h_in_lattice : v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 2)) = m := by
    rw [show derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 2) = (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) + (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 2))
      by ring, Valuation.map_add_eq_of_lt_right v (by rw [h_pow_le_7, ← hm]; exact h2), h_pow_le_7]
  have h_level11_struct : v (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 0)) = m := by rw [Valuation.map_sub_swap, h_in_lattice]
  have h_val_diff_eq_m : v (derivative_ratio_valuation_dichotomy_main D (a 3) - derivative_ratio_valuation_dichotomy_main D (a 0)) = m := by rw [Valuation.map_sub_swap, h_product_set_component]
  have level12_prop : v (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 1)) = m := by rw [Valuation.map_sub_swap, h_pow_le_7]
  have h_v_diff_eq_m : v (derivative_ratio_valuation_dichotomy_main D (a 3) - derivative_ratio_valuation_dichotomy_main D (a 1)) = m := by rw [Valuation.map_sub_swap, hm]
  have indicator_bounded : v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 0)) = v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) :=
    Valuation.map_sub_swap _ _ _
  have t_symmetric : v (derivative_ratio_valuation_dichotomy_main D (a 3) - derivative_ratio_valuation_dichotomy_main D (a 2)) = v (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3)) :=
    Valuation.map_sub_swap _ _ _
  simp only [Valuation.map_mul, Valuation.map_pow, hm] at h3 h4
  have p0 : v (a 0) ≤ P := hP ▸ le_max_left _ _
  have p1 : v (a 1) ≤ P := hP ▸ le_max_right _ _
  have pm_identity : v (a 2) ≤ Q := hQ ▸ le_max_left _ _
  have ev_negation_identity : v (a 3) ≤ Q := hQ ▸ le_max_right _ _
  have h13 : v (a 1) * v (a 3) * m ^ 7 ≤ P * Q * m ^ 7 := mul_le_mul' (mul_le_mul' p1 ev_negation_identity) le_rfl
  have hX : ∀ k l : Fin 4,
      v (a k) * v (a l) * v (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) ^ 7 ≤ P * Q * m ^ 7 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le)
      | exact (h3.trans_le h13).le
      | (rw [indicator_bounded, mul_comm (v (a 1))]; exact (h3.trans_le h13).le)
      | exact (h4.trans_le h13).le
      | (rw [t_symmetric, mul_comm (v (a 3))]; exact (h4.trans_le h13).le)
      | (rw [h_in_lattice]; exact mul_le_mul' (mul_le_mul' p0 pm_identity) le_rfl)
      | (rw [h_product_set_component]; exact mul_le_mul' (mul_le_mul' p0 ev_negation_identity) le_rfl)
      | (rw [h_pow_le_7]; exact mul_le_mul' (mul_le_mul' p1 pm_identity) le_rfl)
      | (rw [hm]; exact h13)
      | (rw [h_level11_struct, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p0 pm_identity) le_rfl)
      | (rw [h_val_diff_eq_m, mul_comm (v (a 3))]; exact mul_le_mul' (mul_le_mul' p0 ev_negation_identity) le_rfl)
      | (rw [level12_prop, mul_comm (v (a 2))]; exact mul_le_mul' (mul_le_mul' p1 pm_identity) le_rfl)
      | (rw [h_v_diff_eq_m, mul_comm (v (a 3))]; exact h13)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio v a * m ^ 7 = P * Q * m ^ 7 / norm_sup v a ^ 2 := by
    unfold min_pair_ratio
    rw [hP, hQ, hN, ← min_mul_max P Q]
    field_simp
  rw [hm, eval2_homogeneous_scaling_compatible_embedding_lifting]
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pairwise_expression_formula D v a ha]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 valuation_bound_submodule_2))).2 (hX c.1 c.2)
  · rcases max_choice (v (a 0)) (v (a 1)) with hi | hi <;> rw [hP] at hi <;>
    rcases max_choice (v (a 2)) (v (a 3)) with hj | hj <;> rw [hQ] at hj
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 2
      rw [pairwise_expression_formula D v a ha, h_in_lattice, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((0, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 0 3
      rw [pairwise_expression_formula D v a ha, h_product_set_component, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 2) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 2
      rw [pairwise_expression_formula D v a ha, h_pow_le_7, ← hi, ← hj]
    · refine Finset.le_sup_of_le (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4)) ?_
      show _ ≤ pp D v a 1 3
      rw [pairwise_expression_formula D v a ha, hm, ← hi, ← hj]

theorem valuation_inequalities_from_height_condition {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ k, a k ≠ 0)
    (height_zero_one_bound : v (a 0) = v (a 1)) (t1_length_pos : v (a 0) < norm_sup v a) (h2 : v (a 2) = norm_sup v a)
    (h3 : v (a 3) = norm_sup v a)
    (ht : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v a < min_pair_ratio v a ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D v a) :
    v (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3)) < v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ∧
    v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) < v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ∧
    v (a 0 * a 1 * (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) ^ 7) <
      v (a 1 * a 3 * (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ^ 7) ∧
    v (a 2 * a 3 * (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3)) ^ 7) <
      v (a 1 * a 3 * (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ^ 7) := by
  have hpp := pairwise_expression_formula D v a ha
  obtain ⟨N, hN⟩ : ∃ N, norm_sup v a = N := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, v (a 0) = s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) = B := ⟨_, rfl⟩
  obtain ⟨weighted_finsupp_sum_def, fourier_parity⟩ : ∃ E, v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) = E := ⟨_, rfl⟩
  obtain ⟨E2, implies_euclidean_plane⟩ : ∃ E, v (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3)) = E := ⟨_, rfl⟩
  rw [hN] at t1_length_pos h2 h3 hpp
  rw [hs] at height_zero_one_bound t1_length_pos
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff v).2 (ha 2)
  have hs0 : s ≠ 0 := by rw [← hs]; exact (Valuation.ne_zero_iff v).2 (ha 0)
  have h_intro_14 : 0 < N := zero_lt_iff.2 valuation_bound_submodule_2
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio v a = s / N := by
    unfold min_pair_ratio
    rw [hs, ← height_zero_one_bound, h2, h3, max_self, max_self, min_eq_left t1_length_pos.le, hN]
  have hr1 : s / N ≤ 1 := (div_le_one₀ h_intro_14).2 t1_length_pos.le
  have p_inverse_properties : pp D v a 0 1 = (s / N) ^ 2 * weighted_finsupp_sum_def ^ 7 := by
    rw [hpp, hs, ← height_zero_one_bound, fourier_parity]; field_simp
  have h_w_pos_2 : pp D v a 1 0 = pp D v a 0 1 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 1))]
  have h_pp_eq_e2 : pp D v a 2 3 = E2 ^ 7 := by
    rw [hpp, h2, h3, implies_euclidean_plane]; field_simp
  have h_sq_le_cube : pp D v a 3 2 = pp D v a 2 3 := by
    rw [hpp, hpp, Valuation.map_sub_swap, mul_comm (v (a 3))]
  obtain ⟨μ, hμ⟩ : ∃ μ, max B (max weighted_finsupp_sum_def E2) = μ := ⟨_, rfl⟩
  have le_power_sum_bound : B ≤ μ := hμ ▸ le_max_left _ _
  have h_parity_le_mu : weighted_finsupp_sum_def ≤ μ := hμ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have h_e2_le_mu : E2 ≤ μ := hμ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have h_diff_bound : v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 2)) ≤ μ := by
    rw [show derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 2) = (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) - (derivative_ratio_valuation_dichotomy_main D (a 2) - derivative_ratio_valuation_dichotomy_main D (a 3))
      by ring]
    exact (Valuation.map_sub v _ _).trans (max_le (hB ▸ le_power_sum_bound) (implies_euclidean_plane ▸ h_e2_le_mu))
  have h_diff_le_mu : v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 3)) ≤ μ := by
    rw [show derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 3) = (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) + (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (fourier_parity ▸ h_parity_le_mu) (hB ▸ le_power_sum_bound))
  have h_val_bound_17 : v (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 2)) ≤ μ := by
    rw [show derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 2) = (derivative_ratio_valuation_dichotomy_main D (a 0) - derivative_ratio_valuation_dichotomy_main D (a 1)) + (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 2))
      by ring]
    exact (Valuation.map_add v _ _).trans (max_le (fourier_parity ▸ h_parity_le_mu) h_diff_bound)
  have key_bound_power : v (derivative_ratio_valuation_dichotomy_main D (a 1) - derivative_ratio_valuation_dichotomy_main D (a 3)) ≤ μ := hB ▸ le_power_sum_bound
  have cr : ∀ k l : Fin 4, v (a k) * v (a l) = s * N →
      pp D v a k l = s / N * v (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) ^ 7 := by
    intro k l e
    rw [hpp, e]; field_simp
  have h_coord_valuation : ∀ k l : Fin 4, v (derivative_ratio_valuation_dichotomy_main D (a k) - derivative_ratio_valuation_dichotomy_main D (a l)) ≤ μ → v (a k) * v (a l) = s * N →
      pp D v a k l ≤ max (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v a) (s / N * μ ^ 7) := by
    intro k l z e
    rw [cr k l e]
    exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left' z 7))
  have h_valuation_product_2 : ∀ k l : Fin 4, v (derivative_ratio_valuation_dichotomy_main D (a l) - derivative_ratio_valuation_dichotomy_main D (a k)) ≤ μ → v (a l) * v (a k) = s * N →
      pp D v a k l ≤ max (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v a) (s / N * μ ^ 7) := by
    intro k l z e
    exact h_coord_valuation k l (by rw [Valuation.map_sub_swap]; exact z) (by rw [mul_comm]; exact e)
  have h_linear_identity : v (a 0) * v (a 2) = s * N := by rw [hs, h2]
  have h_linear_rel : v (a 0) * v (a 3) = s * N := by rw [hs, h3]
  have h_off_diag_zero : v (a 1) * v (a 2) = s * N := by rw [← height_zero_one_bound, h2]
  have dot_product_expand : v (a 1) * v (a 3) = s * N := by rw [← height_zero_one_bound, h3]
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D v a ≤ max (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v a) (s / N * μ ^ 7) := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨k, l⟩ := c
    fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    first
      | (rw [hpp, sub_self, Valuation.map_zero, zero_pow (by norm_num), mul_zero, zero_div]
         exact zero_le)
      | exact le_max_of_le_left (le_max_left _ _)
      | (rw [h_w_pos_2]; exact le_max_of_le_left (le_max_left _ _))
      | exact le_max_of_le_left (le_max_right _ _)
      | (rw [h_sq_le_cube]; exact le_max_of_le_left (le_max_right _ _))
      | exact h_coord_valuation 0 2 h_val_bound_17 h_linear_identity
      | exact h_coord_valuation 0 3 h_diff_le_mu h_linear_rel
      | exact h_coord_valuation 1 2 h_diff_bound h_off_diag_zero
      | exact h_coord_valuation 1 3 key_bound_power dot_product_expand
      | exact h_valuation_product_2 2 0 h_val_bound_17 h_linear_identity
      | exact h_valuation_product_2 3 0 h_diff_le_mu h_linear_rel
      | exact h_valuation_product_2 2 1 h_diff_bound h_off_diag_zero
      | exact h_valuation_product_2 3 1 key_bound_power dot_product_expand
  have hsq : (s / N) ^ 2 ≤ 1 := pow_le_one₀ zero_le hr1
  have nonneg_lt_poly_range : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v a < bounded_height_framework.valuation_dichotomy_main.pair_sup D v a :=
    ht.trans_le (by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact mul_le_of_le_one_left zero_le hsq)
  have h_poly_range_bound_5 : bounded_height_framework.valuation_dichotomy_main.pair_sup D v a ≤ s / N * μ ^ 7 := by
    rcases le_max_iff.1 hep with h | h
    · exact absurd (nonneg_lt_poly_range.trans_le h) (lt_irrefl _)
    · exact h
  have hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v a < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    calc bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D v a < min_pair_ratio v a ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D v a := ht
      _ ≤ (s / N) ^ 2 * (s / N * μ ^ 7) := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact mul_le_mul' le_rfl h_poly_range_bound_5
  have h23 : E2 ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← h_pp_eq_e2]; exact (le_max_right _ _).trans_lt hnn
  have h_sigma_prop : (s / N) ^ 2 * weighted_finsupp_sum_def ^ 7 < (s / N) ^ 2 * (s / N * μ ^ 7) := by
    rw [← p_inverse_properties]; exact (le_max_left _ _).trans_lt hnn
  have fourier_pow_seven_lt : weighted_finsupp_sum_def ^ 7 < s / N * μ ^ 7 := lt_of_mul_lt_mul_left' h_sigma_prop
  have h_e2_pow_bound : E2 ^ 7 < s / N * μ ^ 7 :=
    h23.trans_le (mul_le_of_le_one_left zero_le hsq)
  have h_fourier_parity : weighted_finsupp_sum_def < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (fourier_pow_seven_lt.trans_le (mul_le_of_le_one_left zero_le hr1))
  have e2_lt_mu : E2 < μ :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (h_e2_pow_bound.trans_le (mul_le_of_le_one_left zero_le hr1))
  have hμB : μ = B := by
    rcases le_total B (max weighted_finsupp_sum_def E2) with h | h
    · have hm : max weighted_finsupp_sum_def E2 < μ := max_lt h_fourier_parity e2_lt_mu
      rw [← hμ, max_eq_right h] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← hμ, max_eq_left h]
  rw [hμB] at h_fourier_parity e2_lt_mu h_e2_pow_bound
  refine ⟨by rw [implies_euclidean_plane, hB]; exact e2_lt_mu, by rw [fourier_parity, hB]; exact h_fourier_parity, ?_, ?_⟩
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [hs, ← height_zero_one_bound, fourier_parity, h3, hB]
    calc s * s * weighted_finsupp_sum_def ^ 7 < s * s * B ^ 7 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h_fourier_parity zero_le (by norm_num))
            (zero_lt_iff.2 (mul_ne_zero hs0 hs0))
      _ ≤ s * N * B ^ 7 := mul_le_mul' (mul_le_mul' le_rfl t1_length_pos.le) le_rfl
  · simp only [Valuation.map_mul, Valuation.map_pow]
    rw [implies_euclidean_plane, h2, h3, ← height_zero_one_bound, hB]
    calc N * N * E2 ^ 7 < N * N * (s / N * B ^ 7) :=
          mul_lt_mul_of_pos_left h_e2_pow_bound (zero_lt_iff.2 (mul_ne_zero valuation_bound_submodule_2 valuation_bound_submodule_2))
      _ = s * N * B ^ 7 := by field_simp

theorem formula_for_direction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4))
    (ht : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < min_pair_ratio S.base_valuation (u ∘ σ) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (u ∘ σ))
    (hx : minimal_valued_pair_condition K S.base_valuation u σ) (d : S.Dir) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) (u ∘ σ) = min_pair_ratio (S.w d) (u ∘ σ) * S.w d (derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3))) ^ 7 := by
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => h_solution_exists.ne (σ k)
  obtain ⟨h2, h3, -⟩ := valuation_equality_from_special_node D u h_solution_exists S.base_valuation σ hx
  obtain ⟨height_zero_one_bound, t1_length_pos, -⟩ := hx
  have hn : norm_sup S.base_valuation (u ∘ σ) = norm_sup S.base_valuation u := min_valuation_perm_invariant_cyclic_permutation_valuation_order S.base_valuation u σ
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := valuation_inequalities_from_height_condition D S.base_valuation (u ∘ σ) ha height_zero_one_bound
    (by rw [hn]; exact t1_length_pos) (by rw [hn]; exact h2) (by rw [hn]; exact h3) ht
  rw [derivation_valuation_quotient_sub D (h_solution_exists.ne (σ 1)) (h_solution_exists.ne (σ 3))]
  exact factorization_under_ordering D (S.w d) (u ∘ σ) ha (valuation_order_respects_height S d c1) (valuation_order_respects_height S d c2)
    (valuation_order_respects_height S d matrix_divisibility_implies_subspace_preservation) (valuation_order_respects_height S d four_element_fin_vector)

end maximal_pair_valuation_spans


theorem maximal_pair_valuation_spans (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ) :
    ∀ d, valuation_int_part ((C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0 := by
  have hu : ∀ k, u k ≠ 0 := h_solution_exists.ne
  have ha : ∀ k, (u ∘ σ) k ≠ 0 := fun k => h_solution_exists.ne (σ k)
  have ht : ∀ y : C.V, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation (u ∘ σ) <
      min_pair_ratio (C.S y).base_valuation (u ∘ σ) ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation (u ∘ σ) := fun y => by
    obtain ⟨q0, hq, hl⟩ := ideal_restriction_norm_bound y
    exact maximal_pair_valuation_spans.strict_growth_under_perm hG u h_solution_exists (C.S y).base_valuation (C.S y).δ0 q0
      (by simpa using (C.S y).small) (C.S y).alpha_idempotent_on_projection hq hl σ (hz y)
  choose g hg0 alg_elem_in_bot_over_alg_closed using fun y => maximal_pair_valuation_spans.derivation_ratio_existence (C.S y) (u ∘ σ) ha (ht y)
  have key : ∀ (w : Valuation F Γ) (i j : Fin 4), maximal_pair_valuation_spans.witt_approximation_core D w (u ∘ σ) i j →
      min_pair_ratio w (u ∘ σ) / bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = w ((derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) i / (u ∘ σ) j) ^ 7)⁻¹) := by
    intro w i j h
    rw [maximal_pair_valuation_spans.maximal_pair_determinant_formula D w (u ∘ σ) ha i j h, map_inv₀, map_pow,
      div_mul_eq_div_div, div_self (maximal_pair_valuation_spans.vandermonde_nonzero w _ ha), one_div]
  let val : (Σ y, (C.S y).Dir) → Γ := fun e =>
    min_pair_ratio ((C.S e.1).w e.2) (u ∘ σ) / bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S e.1).w e.2) (u ∘ σ)
  have h_min_spec : ∀ y, (g y ^ 7)⁻¹ ≠ 0 := fun y => inv_ne_zero (pow_ne_zero _ (hg0 y))
  have complex_sign_to_zmod2 : ∀ y d, val ⟨y, d⟩ = (C.S y).w d ((g y ^ 7)⁻¹) := by
    intro y d
    obtain ⟨i, j, hc, he⟩ := alg_elem_in_bot_over_alg_closed y d
    show min_pair_ratio ((C.S y).w d) (u ∘ σ) / bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) (u ∘ σ) = _
    rw [key _ i j hc, map_inv₀, map_pow, he, map_inv₀, map_pow]
  have h1 : ∀ y d, val ⟨y, d⟩ ≠ 0 → (fun _ : ℝ => True) (log_cubed_bound (val ⟨y, d⟩)) →
      (∀ d', val ⟨y, d'⟩ ≠ 0 ∧ log_cubed_bound (val ⟨y, d'⟩) = log_cubed_bound (val ⟨y, d⟩)) ∧
      ((∀ d', 0 ≤ valuation_int_part (val ⟨y, d'⟩)) → ∀ d', valuation_int_part (val ⟨y, d'⟩) = 0) := by
    intro y d _ _
    refine ⟨fun d' => ⟨?_, ?_⟩, fun hpos d' => ?_⟩
    · rw [complex_sign_to_zmod2]; exact (Valuation.ne_zero_iff _).2 (h_min_spec y)
    · rw [complex_sign_to_zmod2, complex_sign_to_zmod2, (C.S y).size, (C.S y).size]
    · rw [complex_sign_to_zmod2]
      exact maximal_pair_valuation_spans.nonneg_finsupp_sum_zero_implies_zero (f := fun d'' => valuation_int_part ((C.S y).w d'' ((g y ^ 7)⁻¹)))
        ((C.S y).fin _) (fun d'' => by have := hpos d''; rwa [complex_sign_to_zmod2] at this)
        (le_of_eq ((C.S y).sum _)) d'
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      log_cubed_bound (val e') = log_cubed_bound (val e) - l * valuation_int_part (val e) := by
    intro e e' he _
    obtain ⟨i, j, hc, he1⟩ := alg_elem_in_bot_over_alg_closed e.1 e.2
    have hom : derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j)) ≠ 0 := by
      intro h0
      apply hg0 e.1
      rw [← Valuation.zero_iff ((C.S e.1).w e.2), ← he1]
      show (C.S e.1).w e.2 (derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j))) = 0
      rw [h0, Valuation.map_zero]
    have hc' := maximal_pair_valuation_spans.maximal_pair_preserved_under_permutation u hu C σ he i j hc hom
    have pointwise_eq_of_family_eq : val e = (C.S e.1).w e.2 ((derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc
    have ve' : val e' = (C.S e'.1).w e'.2 ((derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j)) ^ 7)⁻¹) := key _ i j hc'
    obtain ⟨-, -, l, hl, hT'⟩ := C.edge e e' he
    have hlg := (hT' _ (maximal_pair_valuation_spans.derivation_quotient_in_module_maximal_pair_valuation_spans D u (σ i) (σ j) _ _)).2.1
    have n1 : (C.S e.1).w e.2 (derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    have norm_of_two_eq_half : (C.S e'.1).w e'.2 (derivative_ratio_valuation_dichotomy_main D (u (σ i) / u (σ j))) ≠ 0 := (Valuation.ne_zero_iff _).2 hom
    refine ⟨by rw [ve']; exact (Valuation.ne_zero_iff _).2 (inv_ne_zero (pow_ne_zero _ hom)), l, hl, ?_⟩
    rw [pointwise_eq_of_family_eq, ve', map_inv₀, map_inv₀, map_pow, map_pow, maximal_pair_valuation_spans.valuation_inverse_negates (pow_ne_zero _ n1),
      maximal_pair_valuation_spans.valuation_inverse_negates (pow_ne_zero _ norm_of_two_eq_half), maximal_pair_valuation_spans.valuation_of_inverse_negates_maximal_pair_valuation_spans (pow_ne_zero _ n1),
      maximal_pair_valuation_spans.valuation_of_pow_scales n1, maximal_pair_valuation_spans.valuation_of_pow_scales norm_of_two_eq_half, maximal_pair_valuation_spans.valuation_of_pow_scales_alt n1, hlg]
    push_cast; ring
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ valuation_int_part (val e) := by
    intro e
    by_cases hE : ∃ e', C.Edge e e'
    · exact .inl hE
    · exact .inr (maximal_pair_valuation_spans.nonneg_log_ratio_leaf_node hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ e.1 e.2 hE
        (maximal_pair_valuation_spans.derivation_directional_derivative_property hG K F D u h_solution_exists B C hT e.1 e.2)
        (maximal_pair_valuation_spans.permuted_pairing_order_strict (C.S e.1) u σ (hz e.1) e.2))
  obtain ⟨d0⟩ := maximal_pair_valuation_spans.nonempty_directions_under_condition C h_solution_exists hB x
  obtain ⟨Y, log_height_nonneg_2, constant_valuation, hY⟩ := maximal_pair_valuation_spans.constant_valuation_existence C val (fun _ => True) (fun _ _ _ _ => trivial)
    h1 h2 h3 (e0 := ⟨x, d0⟩) (by rw [complex_sign_to_zmod2]; exact (Valuation.ne_zero_iff _).2 (h_min_spec x)) trivial
  intro d
  have hH := maximal_pair_valuation_spans.formula_for_direction (C.S x) u h_solution_exists σ (ht x) hx d
  have h_val_lt_one_12 : val ⟨x, d⟩ = ((C.S x).w d (derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3))) ^ 7)⁻¹ := by
    show min_pair_ratio ((C.S x).w d) (u ∘ σ) / bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w d) (u ∘ σ) = _
    rw [hH, div_mul_eq_div_div, div_self (maximal_pair_valuation_spans.vandermonde_nonzero _ _ ha), one_div]
  have poly_degree_bound := hY ⟨x, d⟩
  rw [h_val_lt_one_12] at poly_degree_bound
  have ho : (C.S x).w d (derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3))) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num), inv_zero] at poly_degree_bound; exact log_height_nonneg_2 poly_degree_bound.symm
  have specialized_chart_implication : valuation_int_part ((C.S x).w d (derivative_ratio_valuation_dichotomy_main D (u (σ 1) / u (σ 3)))) = 0 := by
    have := congrArg valuation_int_part poly_degree_bound
    rw [constant_valuation, maximal_pair_valuation_spans.valuation_of_inverse_negates_maximal_pair_valuation_spans (pow_ne_zero _ ho), maximal_pair_valuation_spans.valuation_of_pow_scales_alt ho] at this
    omega
  have b_ne_zero_x : (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (h_solution_exists.off _ _ (σ.injective.ne (by decide))) (h_solution_exists.ne _))
  have hA := valuation_vanishing_under_conditions hG K F D u h_solution_exists B C hT σ hz ideal_restriction_norm_bound x hx d
  rw [Valuation.map_mul, map_pow, map_pow, second_component_multiplicative (pow_ne_zero _ ho) (pow_ne_zero _ b_ne_zero_x),
    maximal_pair_valuation_spans.valuation_of_pow_scales_alt ho, maximal_pair_valuation_spans.valuation_of_pow_scales_alt b_ne_zero_x, specialized_chart_implication] at hA
  omega

theorem log_valuation_shift_equality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (σ : Perm (Fin 4))
    (hx : minimal_valued_pair_condition K S.base_valuation u σ) (bounding_sequence : K)
    (hka : S.base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1) (d : S.Dir) :
    valuation_int_part (S.w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - 1)) = valuation_int_part (S.w d (u (σ 1) / u (σ 3))) := by
  obtain ⟨hg1, -⟩ := valuation_ratio_uniqueness D u h_solution_exists S.base_valuation σ hx bounding_sequence hka
  have h_bounding_nonzero : bounding_sequence ≠ 0 := by
    rintro rfl
    rw [RingHom.map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have transition_matrix_existence : algebraMap K F bounding_sequence ≠ 0 := (_root_.map_ne_zero _).2 h_bounding_nonzero
  have hu3 : u (σ 3) ≠ 0 := h_solution_exists.ne (σ 3)
  have hu0 : u (σ 0) ≠ 0 := h_solution_exists.ne (σ 0)
  have hu1 : u (σ 1) ≠ 0 := h_solution_exists.ne (σ 1)
  have h1 : S.base_valuation (u (σ 1) / (algebraMap K F bounding_sequence * u (σ 3))) = 1 := by
    rw [map_div₀] at hg1 ⊢; rw [← hx.1]; exact hg1
  have e : u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - 1 =
      -(u (σ 1) / (algebraMap K F bounding_sequence * u (σ 3))) +
        ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) := by
    field_simp; ring
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) <
      S.w d (-(u (σ 1) / (algebraMap K F bounding_sequence * u (σ 3)))) := by
    refine valuation_order_respects_height S d ?_
    rw [Valuation.map_neg, h1]; exact hka
  have e2 : u (σ 1) / (algebraMap K F bounding_sequence * u (σ 3)) =
      u (σ 1) / u (σ 3) * algebraMap K F bounding_sequence⁻¹ := by
    rw [map_inv₀]; field_simp
  have hn1 : S.w d (u (σ 1) / u (σ 3)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero hu1 hu3)
  have hn2 : S.w d (algebraMap K F bounding_sequence⁻¹) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (inv_ne_zero h_bounding_nonzero))
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg, e2, Valuation.map_mul,
    second_component_multiplicative hn1 hn2, S.const, add_zero]

theorem log_valuation_ratio_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (σ : Perm (Fin 4))
    (hx : minimal_valued_pair_condition K S.base_valuation u σ) (d : S.Dir) :
    valuation_int_part (S.w d (u (σ 0) / u (σ 2))) = valuation_int_part (S.w d (u (σ 0) / u (σ 3))) := by
  obtain ⟨h2, h3, height_zero_one_bound⟩ := valuation_equality_from_special_node D u h_solution_exists S.base_valuation σ hx
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_solution_exists.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  have norm_of_two_eq_half : u (σ 2) ≠ 0 := h_solution_exists.ne _
  have degree_triple : u (σ 3) ≠ 0 := h_solution_exists.ne _
  have e : u (σ 2) / u (σ 3) = -1 + -((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    field_simp
    linear_combination hs
  have h_finite_family : S.base_valuation (-((u (σ 0) + u (σ 1)) / u (σ 3))) < S.base_valuation (-1) := by
    rw [Valuation.map_neg, Valuation.map_neg, Valuation.map_one, map_div₀, height_zero_one_bound, h3]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 degree_triple) |>.trans_eq h3)).2 hx.2.1
  have hw : S.w d (u (σ 2) / u (σ 3)) = 1 := by
    rw [e, Valuation.map_add_eq_of_lt_left _ (valuation_order_respects_height S d h_finite_family), Valuation.map_neg,
      Valuation.map_one]
  have e2 : u (σ 0) / u (σ 2) = u (σ 0) / u (σ 3) / (u (σ 2) / u (σ 3)) := by
    field_simp
  rw [e2, map_div₀, hw, div_one]

theorem log_valuation_scalar_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D) (σ : Perm (Fin 4)) (bounding_sequence : K)
    (hka : S.base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1) (d : S.Dir) :
    valuation_int_part (S.w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)))) = valuation_int_part (S.w d (u (σ 0) / u (σ 3))) := by
  have h_bounding_nonzero : bounding_sequence ≠ 0 := by
    rintro rfl
    rw [(algebraMap K F).map_zero, zero_mul, div_zero, zero_sub, Valuation.map_neg,
      Valuation.map_one] at hka
    exact lt_irrefl _ hka
  have hk : algebraMap K F bounding_sequence ≠ 0 := (_root_.map_ne_zero _).2 h_bounding_nonzero
  by_cases h0 : u (σ 0) = 0
  · simp [h0]
  by_cases h3 : u (σ 3) = 0
  · simp [h3]
  have e : u (σ 0) / u (σ 3) = u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) * algebraMap K F bounding_sequence := by
    field_simp
  rw [e, Valuation.map_mul, second_component_multiplicative, S.const d bounding_sequence, add_zero]
  · exact (Valuation.ne_zero_iff _).2 (div_ne_zero h0 (mul_ne_zero hk h3))
  · exact (Valuation.ne_zero_iff _).2 hk

theorem valuation_quotient_log_sub {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : valuation_int_part (w (a / b)) = valuation_int_part (w a) - valuation_int_part (w b) := by
  have h := second_component_multiplicative ((Valuation.ne_zero_iff w).2 (div_ne_zero ha hb))
    ((Valuation.ne_zero_iff w).2 hb)
  rw [← Valuation.map_mul, div_mul_cancel₀ _ hb] at h
  omega

theorem sum_of_four_elements_vanishes {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
  have h := h_solution_exists.eq
  rw [← Equiv.sum_comp σ] at h
  simpa [Fin.sum_univ_four] using h

theorem derivation_condition_permutation_invariant_lex_order_valuation_injectivity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans h_solution_exists.eq
  ne i := h_solution_exists.ne (σ i)
  off i j h := h_solution_exists.off (σ i) (σ j) (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := h_solution_exists.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_perm_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  refine Finset.sup_le fun c _ => ?_
  have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
    (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
  simpa [pp_perm_reindex_cyclic_permutation_valuation_order] using h

theorem valuation_sum_lt_third (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hl : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u)
    (height_zero_one_bound : S.base_valuation (u (σ 0)) ≤ S.base_valuation (u (σ 1)))
    (hs : S.base_valuation (u (σ 0) + u (σ 1)) = S.base_valuation (u (σ 1))) :
    S.base_valuation (u (σ 0) + u (σ 1)) < S.base_valuation (u (σ 3)) := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_tendsto_zero_2 := derivation_condition_permutation_invariant_lex_order_valuation_injectivity h_solution_exists σ
  have hR := (hG.1.2.1 K F D u h_solution_exists S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection hf).2.1 σ
  have h_main_agr_result : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 (u ∘ σ) := by
    intro τ E hE
    rw [hR]
    exact hl (σ * τ) E hE
  have hT := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_tendsto_zero_2 S.base_valuation S.δ0 q0 h2 S.alpha_idempotent_on_projection hf h_main_agr_result
    (lt_of_lt_of_le hz (valuation_perm_invariance D S.base_valuation u σ))
  have box_extension_bound : ¬ witt_congruence_pair D S.base_valuation (u ∘ σ) := fun h => by
    have h' := h.2.1
    simp only [Function.comp_apply] at h'
    rw [hs] at h'
    exact lt_irrefl _ h'
  have eval2_homogeneous_scaling_compatible_embedding_lifting := (hT.2.1 box_extension_bound).1
  unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio at eval2_homogeneous_scaling_compatible_embedding_lifting
  simp only [Function.comp_apply, min_valuation_perm_invariant_cyclic_permutation_valuation_order] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have hN : 0 < norm_sup S.base_valuation u := lt_of_lt_of_le ((Valuation.pos_iff _).2 (h_solution_exists.ne (σ 1)))
    (Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ _))
  rw [div_lt_one₀ hN] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have hsum := sum_of_four_elements_vanishes h_solution_exists σ
  have e2 : u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) := by linear_combination hsum
  have h_log_sum_two_three : u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) := by linear_combination hsum
  by_contra independent_on_Z
  push_neg at independent_on_Z
  have a3 : S.base_valuation (u (σ 3)) ≤ S.base_valuation (u (σ 1)) := hs ▸ independent_on_Z
  have a2 : S.base_valuation (u (σ 2)) ≤ S.base_valuation (u (σ 1)) := by
    rw [e2]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg, hs]) a3
  have cubic_diophantine_bound_for_helper_fn : ∀ j, S.base_valuation (u (σ j)) ≤ S.base_valuation (u (σ 1)) := by
    intro j
    fin_cases j
    · exact height_zero_one_bound
    · exact le_rfl
    · exact a2
    · exact a3
  have h_factorial_bound : norm_sup S.base_valuation u ≤ S.base_valuation (u (σ 1)) := Finset.sup_le fun i _ => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact cubic_diophantine_bound_for_helper_fn j
  rw [max_eq_right height_zero_one_bound, min_lt_iff] at eval2_homogeneous_scaling_compatible_embedding_lifting
  rcases eval2_homogeneous_scaling_compatible_embedding_lifting with h | h
  · exact lt_irrefl _ (lt_of_lt_of_le h h_factorial_bound)
  · have h' : S.base_valuation (u (σ 2) + u (σ 3)) < S.base_valuation (u (σ 1)) :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (lt_of_lt_of_le h h_factorial_bound)
    rw [h_log_sum_two_three, Valuation.map_neg, hs] at h'
    exact lt_irrefl _ h'

theorem valuation_strict_inequalities_pair (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hl : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u)
    (h : S.base_valuation (u (σ 0)) < S.base_valuation (u (σ 1))) (d : S.Dir) :
    S.w d (u (σ 0)) < S.w d (u (σ 1)) ∧ S.w d (u (σ 0) + u (σ 1)) < S.w d (u (σ 3)) :=
  ⟨valuation_order_respects_height S d h, valuation_order_respects_height S d (valuation_sum_lt_third hG K F D u h_solution_exists S σ q0 hf hl hz h.le
    (Valuation.map_add_eq_of_lt_right _ h))⟩

theorem valuation_eq_implies_special_condition (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (σ : Perm (Fin 4)) (q0 : F → F) (hf : q_add_mul_structure S.base_valuation S.δ0 q0)
    (hl : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u)
    (heq : S.base_valuation (u (σ 0)) = S.base_valuation (u (σ 1))) (e : S.Dir)
    (he : S.w e (u (σ 0)) < S.w e (u (σ 1))) : minimal_valued_pair_condition K S.base_valuation u σ := by
  have h1 := h_solution_exists.ne (σ 1)
  have hg1 : S.base_valuation (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 h1)]
  have independent_on_Z : S.w e (u (σ 0) / u (σ 1)) < 1 := by
    rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h1)]
    exact he
  have hnc : ∀ c : K, ¬ S.base_valuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
    intro c hc
    have kronecker_delta_eq_one : S.base_valuation (algebraMap K F c) = 1 := by
      have h' := Valuation.map_eq_of_sub_lt S.base_valuation (show S.base_valuation (algebraMap K F c - u (σ 0) / u (σ 1)) <
        S.base_valuation (u (σ 0) / u (σ 1)) by rw [Valuation.map_sub_swap, hg1]; exact hc)
      rw [h', hg1]
    have hc0 : algebraMap K F c ≠ 0 := fun z => by
      rw [z, Valuation.map_zero] at kronecker_delta_eq_one
      exact zero_ne_one kronecker_delta_eq_one
    have valued_unique_under_divisibility : S.w e (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
      have h' := valuation_order_respects_height S e (show S.base_valuation (u (σ 0) / u (σ 1) - algebraMap K F c) < S.base_valuation 1 by
        rw [Valuation.map_one]; exact hc)
      rwa [Valuation.map_one] at h'
    have hlt : S.w e (algebraMap K F c) < 1 := by
      have h' : algebraMap K F c = u (σ 0) / u (σ 1) - (u (σ 0) / u (σ 1) - algebraMap K F c) := by
        ring
      rw [h']
      exact Valuation.map_sub_lt _ independent_on_Z valued_unique_under_divisibility
    have house_one_le_one_house_function_and_theta_polynomials : S.w e (algebraMap K F c) = 1 :=
      valuation_injective_on_positive ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero
      (by rw [S.size, kronecker_delta_eq_one]) (by rw [S.const, one_valuation_int_part_algebraic_laws])
    exact ne_of_lt hlt house_one_le_one_house_function_and_theta_polynomials
  have hsum : S.base_valuation (u (σ 0) + u (σ 1)) = S.base_valuation (u (σ 1)) := by
    have e1 : u (σ 0) + u (σ 1) = (u (σ 0) / u (σ 1) + 1) * u (σ 1) := by field_simp
    rw [e1, Valuation.map_mul]
    have h' : S.base_valuation (u (σ 0) / u (σ 1) + 1) = 1 := by
      apply le_antisymm
      · exact Valuation.map_add_le _ hg1.le (by rw [Valuation.map_one])
      · by_contra hlt
        push_neg at hlt
        apply hnc (-1)
        simpa [sub_eq_add_neg] using hlt
    rw [h', one_mul]
  have hlt := valuation_sum_lt_third hG K F D u h_solution_exists S σ q0 hf hl hz heq.le hsum
  refine ⟨heq, ?_, hnc⟩
  rw [heq, ← hsum]
  exact lt_of_lt_of_le hlt (Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ _))

theorem valuation_inequalities_from_tree (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ) (d : (C.S x).Dir)
    (hpos : 0 < valuation_int_part ((C.S x).w d (u (σ 0) / u (σ 3)))) :
    (C.S x).w d (u (σ 0)) < (C.S x).w d (u (σ 1)) ∧
      (C.S x).w d (u (σ 0) + u (σ 1)) < (C.S x).w d (u (σ 3)) := by
  obtain ⟨-, h_arith_eq, hbe⟩ := valuation_equality_from_special_node D u h_solution_exists (C.S x).base_valuation σ hx
  have h_witness_34 := maximal_pair_valuation_spans hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound x hx d
  have h3 := h_solution_exists.ne (σ 3)
  have hs0 : u (σ 0) + u (σ 1) ≠ 0 := h_solution_exists.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  refine ⟨?_, valuation_order_respects_height (C.S x) d (by rw [hbe, h_arith_eq]; exact hx.2.1)⟩
  have hw0 : (C.S x).base_valuation (u (σ 0) / u (σ 3)) = (C.S x).base_valuation ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [map_div₀, map_div₀, hbe]
  have hab : (C.S x).w d (u (σ 0) / u (σ 3)) < (C.S x).w d ((u (σ 0) + u (σ 1)) / u (σ 3)) := by
    rw [lex_order_lt_iff_lex_order_valuation_injectivity ((Valuation.ne_zero_iff _).2 (div_ne_zero (h_solution_exists.ne _) h3))
      ((Valuation.ne_zero_iff _).2 (div_ne_zero hs0 h3))]
    exact Or.inr ⟨by rw [(C.S x).size, (C.S x).size, hw0], by rw [h_witness_34]; exact hpos⟩
  rw [map_div₀, map_div₀, div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).2 h3)] at hab
  have e1 : (C.S x).w d (u (σ 1)) = (C.S x).w d (u (σ 0) + u (σ 1)) := by
    have h' := Valuation.map_sub_eq_of_lt_left _ hab
    rwa [add_sub_cancel_left] at h'
  rw [e1]
  exact hab

theorem valuation_inequality_height_descent (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (B : Set F) (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (exists_orthogonal_nilpotent_element : ∀ y, minimal_valued_pair_condition K (C.S y).base_valuation u σ → C.height x ≤ C.height y) (y z : C.V)
    (f : (C.S y).Dir) (e' : (C.S z).Dir) (hE : C.Edge ⟨y, f⟩ ⟨z, e'⟩)
    (hzy : C.height z < C.height y) (hyx : C.height y ≤ C.height x)
    (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1))) :
    (C.S z).base_valuation (u (σ 0)) < (C.S z).base_valuation (u (σ 1)) := by
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ hE
  have ht := (t _ (mem_ratio_set_of_components D u h_solution_exists.ne (σ 1) (σ 0) ((C.S y).δ f) (C.q y f))).2.2
  have p0 := h_solution_exists.ne (σ 0)
  have coordinate_satisfies_H : (C.S z).w e' (u (σ 0)) < (C.S z).w e' (u (σ 1)) := by
    by_contra hn
    push_neg at hn
    have h' : (C.S z).w e' (u (σ 1) / u (σ 0)) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)]
      exact hn
    have h'' := ht.2 h'
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 p0)] at h''
    exact absurd h1 (not_lt.2 h'')
  rcases lt_trichotomy ((C.S z).base_valuation (u (σ 0))) ((C.S z).base_valuation (u (σ 1))) with h | h | h
  · exact h
  · exfalso
    obtain ⟨q0, hf, hl⟩ := ideal_restriction_norm_bound z
    have hb := valuation_eq_implies_special_condition hG K F D u h_solution_exists (C.S z) σ q0 hf hl (hz z) h e' coordinate_satisfies_H
    have := exists_orthogonal_nilpotent_element z hb
    omega
  · exact absurd coordinate_satisfies_H (not_lt.2 (valuation_order_respects_height (C.S z) e' h).le)

theorem divisibility_from_valuation_leaf {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (k : Fin 4 → ℕ) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (y : C.V) (f : (C.S y).Dir) (h1 : (C.S y).w f (u (σ 0)) < (C.S y).w f (u (σ 1)))
    (h2 : (C.S y).w f (u (σ 0) + u (σ 1)) < (C.S y).w f (u (σ 3)))
    (multi_index_state_construction : ¬ ∃ e', C.Edge ⟨y, f⟩ e') :
    (k (σ 0) : ℤ) ∣ valuation_int_part ((C.S y).w f (u (σ 0) / u (σ 3))) := by
  rw [valuation_quotient_log_sub _ (h_solution_exists.ne _) (h_solution_exists.ne _)]
  rcases (C.kinds y f).resolve_left multi_index_state_construction with hF | hE
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, valuation_int_part ((C.S y).w f (u i)) = 0 := by
      intro i
      have hm : u i ∈ B := hB (Or.inl ⟨i, rfl⟩)
      have a := (hR' _ (hR _ hm).1).2.2.2
      have b := (hR' _ (hR _ hm).2).2.2.2
      have c := second_component_multiplicative ((Valuation.ne_zero_iff ((C.S y).w f)).2 (h_solution_exists.ne i))
        ((Valuation.ne_zero_iff ((C.S y).w f)).2 (inv_ne_zero (h_solution_exists.ne i)))
      rw [← Valuation.map_mul, mul_inv_cancel₀ (h_solution_exists.ne i), Valuation.map_one, one_valuation_int_part_algebraic_laws] at c
      omega
    rw [h0, h0]
    simp
  · have hd := log_height_division_bound y f hE (σ 0)
    have e1 : (C.S y).w f (u (σ 0) + u (σ 1)) = (C.S y).w f (u (σ 1)) :=
      Valuation.map_add_eq_of_lt_right _ h1
    have a1 : (C.S y).w f (u (σ 1)) < (C.S y).w f (u (σ 3)) := lt_of_eq_of_lt e1.symm h2
    have a2 : (C.S y).w f (u (σ 2)) ≤ (C.S y).w f (u (σ 3)) := by
      rw [show u (σ 2) = -(u (σ 0) + u (σ 1)) - u (σ 3) by
        linear_combination sum_of_four_elements_vanishes h_solution_exists σ]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2.le) le_rfl
    have cubic_diophantine_bound_for_helper_fn : ∀ j, (C.S y).w f (u (σ j)) ≤ (C.S y).w f (u (σ 3)) := by
      intro j
      fin_cases j
      · exact (h1.trans a1).le
      · exact a1.le
      · exact a2
      · exact le_rfl
    have hN : norm_sup ((C.S y).w f) u = (C.S y).w f (u (σ 3)) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => (C.S y).w f (u i)) (Finset.mem_univ _))
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact cubic_diophantine_bound_for_helper_fn j
    unfold bounded_height_framework.valuation_dichotomy_main.to_fin_conversion at hd
    rw [hN] at hd
    exact hd

theorem divisibility_from_valuation_nonleaf (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ)
    (exists_orthogonal_nilpotent_element : ∀ y, minimal_valued_pair_condition K (C.S y).base_valuation u σ → C.height x ≤ C.height y) (bounding_sequence : K)
    (hka : (C.S x).base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.total_coefficient_gap x)
    (hpos : 0 < valuation_int_part ((C.S x).w d (u (σ 0) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : equiv_structure C x d e)
    (multi_index_state_construction : ¬ ∃ e', C.Edge e e') :
    (k (σ 0) : ℤ) ∣ valuation_int_part ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) := by
  have key : ∀ e, equiv_structure C x d e → ((C.S e.1).w e.2 (u (σ 0)) < (C.S e.1).w e.2 (u (σ 1)) ∧
      (C.S e.1).w e.2 (u (σ 0) + u (σ 1)) < (C.S e.1).w e.2 (u (σ 3))) ∧
      C.height e.1 ≤ C.height x := by
    intro e he
    induction he with
    | refl =>
      exact ⟨valuation_inequalities_from_tree hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound x hx d hpos, le_rfl⟩
    | @tail b c _ hr ih =>
      obtain ⟨⟨z, e'⟩, hE, hlt, hc⟩ := hr
      obtain ⟨y, f⟩ := b
      obtain ⟨z', g⟩ := c
      obtain rfl : z = z' := hc.symm
      obtain ⟨⟨h1, -⟩, hyx⟩ := ih
      have boolean_component_weight := valuation_inequality_height_descent hG K F D u h_solution_exists B C σ hz ideal_restriction_norm_bound x exists_orthogonal_nilpotent_element y z f e' hE hlt hyx h1
      obtain ⟨q0, hf, hl⟩ := ideal_restriction_norm_bound z
      exact ⟨valuation_strict_inequalities_pair hG K F D u h_solution_exists (C.S z) σ q0 hf hl (hz z) boolean_component_weight g,
        (lt_of_lt_of_le hlt hyx).le⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := key e he
  obtain ⟨y, f⟩ := e
  exact divisibility_from_valuation_leaf D u h_solution_exists B hB C k log_height_division_bound σ y f h1 h2 multi_index_state_construction

theorem derivation_inverse_negation_lex_order_valuation_injectivity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem pp_symmetry_lex_order_valuation_injectivity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div],
    derivation_inverse_negation_lex_order_valuation_injectivity D _ (div_ne_zero (hu i) (hu j)),
    show u j * u i * (-derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 = -(u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem swap_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ ((σ * swap 0 1 : Perm (Fin 4)) : Fin 4 → Fin 4)) =
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order]
  have h0 : (swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp only [Perm.coe_mul, Function.comp_apply, h0, h1, h2, h3]
  rw [pp_symmetry_lex_order_valuation_injectivity D w u hu (σ 1) (σ 0)]

theorem swap_preservation {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hx : minimal_valued_pair_condition K w u σ) :
    minimal_valued_pair_condition K w u (σ * swap 0 1) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  refine ⟨by rw [e0, e1, h1], by rw [e0, ← h1]; exact h2, fun c hc => ?_⟩
  rw [e0, e1] at hc
  have n1 : u (σ 1) ≠ 0 := fun z => h3 0 (by simp [z])
  have n0 : u (σ 0) ≠ 0 := fun z => h3 0 (by simp [z])
  have hr : w (u (σ 0) / u (σ 1)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hr' : w (u (σ 1) / u (σ 0)) = 1 := by
    rw [map_div₀, h1, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have h_aeval_eq_submodule : w (algebraMap K F c) = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := u (σ 1) / u (σ 0)) (by
      rw [Valuation.map_sub_swap, hr']; exact hc), hr']
  have ac : algebraMap K F c ≠ 0 := by
    intro z; rw [z, Valuation.map_zero] at h_aeval_eq_submodule; exact zero_ne_one h_aeval_eq_submodule
  apply h3 c⁻¹
  have key : u (σ 0) / u (σ 1) - algebraMap K F c⁻¹ =
      -(u (σ 0) / u (σ 1) * (algebraMap K F c)⁻¹ *
        (u (σ 1) / u (σ 0) - algebraMap K F c)) := by
    rw [map_inv₀]; field_simp; ring
  rw [key, Valuation.map_neg, map_mul, map_mul, hr, map_inv₀, h_aeval_eq_submodule]
  simpa using hc

theorem divisibility_k_sigma1_from_valuation (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ)
    (exists_orthogonal_nilpotent_element : ∀ y, minimal_valued_pair_condition K (C.S y).base_valuation u σ → C.height x ≤ C.height y) (bounding_sequence : K)
    (hka : (C.S x).base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.total_coefficient_gap x)
    (hpos : 0 < valuation_int_part ((C.S x).w d (u (σ 1) / u (σ 3)))) (e : Σ y, (C.S y).Dir) (he : equiv_structure C x d e)
    (multi_index_state_construction : ¬ ∃ e', C.Edge e e') :
    (k (σ 1) : ℤ) ∣ valuation_int_part ((C.S e.1).w e.2 (u (σ 1) / u (σ 3))) := by
  have hu : ∀ i, u i ≠ 0 := h_solution_exists.ne
  have e0 : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
  have e1 : (σ * swap 0 1 : Perm (Fin 4)) 1 = σ 0 := by simp [Perm.mul_apply]
  have ratio_bilinear_derivation_difference : (σ * swap 0 1 : Perm (Fin 4)) 3 = σ 3 := by
    simp only [Perm.mul_apply]; rw [show (swap (0 : Fin 4) 1) 3 = 3 by decide]
  have h := divisibility_from_valuation_nonleaf hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hodd log_height_division_bound (σ * swap 0 1)
    (fun y => by rw [swap_invariance D _ u hu σ]; exact hz y) ideal_restriction_norm_bound x
    (swap_preservation _ u σ hx)
    (fun y hy => exists_orthogonal_nilpotent_element y (by
      have := swap_preservation _ u _ hy
      rwa [mul_assoc, swap_mul_self, mul_one] at this)) bounding_sequence
    (by rw [e0, e1, ratio_bilinear_derivation_difference, add_comm]; exact hka) d hd (by rw [e0, ratio_bilinear_derivation_difference]; exact hpos) e he multi_index_state_construction
  rw [e0, ratio_bilinear_derivation_difference] at h
  exact h

theorem valuation_quotient_subtraction_lex_order_valuation_injectivity {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) : valuation_int_part (w (a / b)) = valuation_int_part (w a) - valuation_int_part (w b) := by
  have hab : w (a / b) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero ha hb)
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have h := second_component_multiplicative hab hb'
  rw [← Valuation.map_mul, div_mul_cancel₀ a hb] at h
  omega

theorem valuation_equal_from_zero_and_negative {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (σ : Perm (Fin 4)) (hx : minimal_valued_pair_condition K S.base_valuation u σ) (d : S.Dir)
    (hb : valuation_int_part (S.w d ((u (σ 0) + u (σ 1)) / u (σ 3))) = 0)
    (hneg : valuation_int_part (S.w d (u (σ 0) / u (σ 3))) < 0) : S.w d (u (σ 0)) = S.w d (u (σ 1)) := by
  obtain ⟨-, -, hbe⟩ := valuation_equality_from_special_node D u h_solution_exists S.base_valuation σ hx
  have h0 := h_solution_exists.ne (σ 0)
  have h3 := h_solution_exists.ne (σ 3)
  have hs := h_solution_exists.off (σ 0) (σ 1) (σ.injective.ne (by decide))
  have hr0 : (u (σ 0) + u (σ 1)) / u (σ 0) ≠ 0 := div_ne_zero hs h0
  have hlg : log_cubed_bound (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) = 0 := by
    rw [S.size, map_div₀, hbe, div_self ((Valuation.ne_zero_iff _).2 h0), log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]
  have specialized_chart_implication : 0 < valuation_int_part (S.w d ((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    have e : (u (σ 0) + u (σ 1)) / u (σ 0) =
        ((u (σ 0) + u (σ 1)) / u (σ 3)) / (u (σ 0) / u (σ 3)) := by
      field_simp
    rw [e, valuation_quotient_subtraction_lex_order_valuation_injectivity _ (div_ne_zero hs h3) (div_ne_zero h0 h3), hb]
    omega
  have hlt : S.w d ((u (σ 0) + u (σ 1)) / u (σ 0)) < 1 := by
    rw [lex_order_lt_iff_lex_order_valuation_injectivity ((Valuation.ne_zero_iff _).2 hr0) one_ne_zero, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, one_valuation_int_part_algebraic_laws]
    exact .inr ⟨hlg, specialized_chart_implication⟩
  have e1 : u (σ 1) / u (σ 0) = -(1 + -((u (σ 0) + u (σ 1)) / u (σ 0))) := by
    field_simp; ring
  have hw : S.w d (u (σ 1) / u (σ 0)) = 1 := by
    rw [e1, Valuation.map_neg]
    exact Valuation.map_one_add_of_lt _ (by rw [Valuation.map_neg]; exact hlt)
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 h0)] at hw
  exact hw.symm

theorem valuation_equal_from_approximation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : S.base_valuation a = S.base_valuation b) (c : K) (hc : S.base_valuation (a / b - algebraMap K F c) < 1) (d : S.Dir) :
    S.w d a = S.w d b := by
  have hwb : S.base_valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have h1 : S.base_valuation (a / b) = 1 := by rw [map_div₀, hab, div_self hwb]
  have h_aeval_eq_submodule : S.base_valuation (algebraMap K F c) = 1 := by
    have hsub : S.base_valuation (algebraMap K F c - a / b) < S.base_valuation (a / b) := by
      rw [h1, ← Valuation.map_neg, neg_sub]; exact hc
    rw [Valuation.map_eq_of_sub_lt _ hsub, h1]
  have hc0 : algebraMap K F c ≠ 0 := fun z => by
    rw [z, Valuation.map_zero] at h_aeval_eq_submodule; exact zero_ne_one h_aeval_eq_submodule
  have hcd : S.w d (algebraMap K F c) = 1 := by
    refine valuation_injective_on_positive ((Valuation.ne_zero_iff _).2 hc0) one_ne_zero ?_ ?_
    · rw [S.size, h_aeval_eq_submodule]
    · rw [S.const, one_valuation_int_part_algebraic_laws]
  have hlt : S.w d (a / b - algebraMap K F c) < 1 := by
    have := valuation_order_respects_height S d (show S.base_valuation (a / b - algebraMap K F c) < S.base_valuation 1 by rwa [Valuation.map_one])
    rwa [Valuation.map_one] at this
  have hq : S.w d (a / b) = 1 := by
    have hsub : S.w d (a / b - algebraMap K F c) < S.w d (algebraMap K F c) := by
      rw [hcd]; exact hlt
    have := Valuation.map_eq_of_sub_lt _ hsub
    rwa [hcd] at this
  rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)] at hq
  exact hq

theorem perm_invariant_lex_order_valuation_injectivity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ π) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [cyclic_permutation_valuation_order.pp_perm_reindex_cyclic_permutation_valuation_order]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [cyclic_permutation_valuation_order.pp_perm_reindex_cyclic_permutation_valuation_order] using h

theorem ratio_minus_constant_lt_one (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (σ : Perm (Fin 4))
    (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) (q0 : F → F)
    (hfr : q_add_mul_structure S.base_valuation S.δ0 q0) (ideal_restriction_norm_bound : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u) (hnb : ¬ minimal_valued_pair_condition K S.base_valuation u σ)
    (heq : S.base_valuation (u (σ 0)) = S.base_valuation (u (σ 1))) :
    ∃ c : K, S.base_valuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := by
  by_contra hno
  have hnc : ∀ c : K, ¬ S.base_valuation (u (σ 0) / u (σ 1) - algebraMap K F c) < 1 := fun c h => hno ⟨c, h⟩
  have hu := h_solution_exists.ne
  have hle : ∀ i, S.base_valuation (u i) ≤ norm_sup S.base_valuation u := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ i)
  have h0 : S.base_valuation (u (σ 0)) = norm_sup S.base_valuation u :=
    le_antisymm (hle _) (not_lt.1 fun h => hnb ⟨heq, h, hnc⟩)
  have v_le_bound_expr : ¬ S.base_valuation (u (σ 0) + u (σ 1)) < S.base_valuation (u (σ 1)) := fun h => by
    apply hnc (-1)
    have e : u (σ 0) / u (σ 1) - algebraMap K F (-1) = (u (σ 0) + u (σ 1)) / u (σ 1) := by
      rw [map_neg (algebraMap K F), map_one (algebraMap K F)]; have := hu (σ 1); field_simp; ring
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))).2 h
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_solution_exists.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  by_cases hA : max (S.base_valuation (u (σ 2))) (S.base_valuation (u (σ 3))) < norm_sup S.base_valuation u
  · apply v_le_bound_expr
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    rw [e, Valuation.map_neg, ← heq, h0]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) hA
  · have hB' : max (S.base_valuation (u (σ 2))) (S.base_valuation (u (σ 3))) = norm_sup S.base_valuation u :=
      le_antisymm (max_le (hle _) (hle _)) (not_lt.1 hA)
    have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := by
      rw [← h0]; exact (Valuation.ne_zero_iff _).2 (hu _)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio S.base_valuation (u ∘ σ) = 1 := by
      unfold min_pair_ratio
      rw [cyclic_permutation_valuation_order.min_valuation_perm_invariant_cyclic_permutation_valuation_order]
      simp only [Function.comp_apply]
      rw [hB', ← heq, max_self, h0, min_self, div_self valuation_bound_submodule_2]
    have h_sub_equiv : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) :=
      { eq := (Equiv.sum_comp σ u).trans h_solution_exists.eq
        ne := fun _ => h_solution_exists.ne _
        off := fun _ _ h => h_solution_exists.off _ _ (σ.injective.ne h)
        coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := h_solution_exists.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
    have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation 2 < 1 := by simpa using S.small
    have h_matrix_eq := (hG.1.2.1 K F D u h_solution_exists S.base_valuation S.δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection hfr).2.1 σ
    have h_arith_geom : main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 (u ∘ σ) := by
      intro σ' E hE
      rw [h_matrix_eq]
      exact ideal_restriction_norm_bound (σ * σ') E hE
    have h_separation : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation (u ∘ σ) := by
      rw [perm_invariant_lex_order_valuation_injectivity]; exact hz
    obtain ⟨-, hnN, hN⟩ := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_sub_equiv S.base_valuation S.δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence S.alpha_idempotent_on_projection hfr h_arith_geom h_separation
    by_cases hn : witt_congruence_pair D S.base_valuation (u ∘ σ)
    · exact v_le_bound_expr hn.2.1
    · have := (hnN hn).1
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting] at this
      exact lt_irrefl _ this

theorem valuation_pow_additive_lex_order_valuation_injectivity {γ : Γ} (h : γ ≠ 0) (n : ℕ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  induction n with
  | zero => simp [one_valuation_int_part_algebraic_laws]
  | succ n ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ h) h, ih]; push_cast; ring

namespace divisibility_at_leaf_edge

theorem direction_independent_direction_independent_order_bounds (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (B : Set F)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u = bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := valuation_order_respects_height (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have h_pow_le_pow_6 : (C.S y).base_valuation 2 < 1 := by simpa using (C.S y).small
  obtain ⟨q0, h_denom_inverse, -⟩ := ideal_restriction_norm_bound y
  have quadratic_form_real_part_nonnegativity := (hG.1.2.1 K F D u h_solution_exists _ _ _ h_pow_le_pow_6 (C.S y).alpha_idempotent_on_projection h_denom_inverse).1
  have hnd := (hG.1.2.1 K F D u h_solution_exists _ _ _ h2 ((C.S y).ap d) (C.frob y d)).1
  obtain ⟨t, ht, -⟩ := C.set_deriv_val_cond y
  have hlg := hG.1.2.2.1 K F D u h_solution_exists (C.S y) q0 (C.q y) ⟨t, ht⟩ h_denom_inverse (C.frob y) d
  obtain ⟨g, -, hg, -⟩ := (hG.2.2.2.2.2.2.2.2.2 K F D u h_solution_exists (C.S y).base_valuation (C.S y).base_valuation
    (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
  have homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  refine valuation_injective_on_positive hnd quadratic_form_real_part_nonnegativity hlg ?_
  rw [homogeneous_lift_valuation_coefficient_matrix_encoding, hg, (C.S y).valuation_int_zero]

theorem monotone_in_E_direction_independent_order_bounds {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {E E' : F} (h : w E ≤ w E') : valuation_lt_r w v E ≤ valuation_lt_r w v E' := by
  unfold valuation_lt_r
  refine pow_le_pow_left' ?_ 7
  simp only [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl

theorem depends_only_on_first_index {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {π π' : Perm (Fin 4)} (h : π 0 = π' 0) (E : F) : valuation_lt_r w (u ∘ π) E = valuation_lt_r w (u ∘ π') E := by
  have hp : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  unfold valuation_lt_r
  rw [hp π, hp π', Function.comp_apply, Function.comp_apply, h]

theorem direction_transfer (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (B : Set F)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir) :
    main_arithmetic_geometry_results D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u := by
  intro σ E hE
  have h2 : (C.S y).w d 2 < 1 := by
    have h := valuation_order_respects_height (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  obtain ⟨r_exists_2, h_witness_31, -⟩ := hG.1.2.1 K F D u h_solution_exists _ _ _ h2 hap hfr
  have hA := direction_independent_direction_independent_order_bounds hG K F D u h_solution_exists B C hT ideal_restriction_norm_bound y d
  obtain ⟨Y, -, hY, h_evals_vanish⟩ := ((hT.2 y).2 (σ 0) d).2 (Set.notMem_empty _)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      solution_form D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
  unfold normed_field_to_absolute_value_eq_norm at hY
  rw [dif_pos hex] at hY
  have hc := hex.choose_spec
  generalize hex.choose = ch at hY hc
  have h_sub_equiv_2 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ ch.1) :=
    { eq := (Equiv.sum_comp ch.1 u).trans h_solution_exists.eq
      ne := fun _ => h_solution_exists.ne _
      off := fun _ _ h => h_solution_exists.off _ _ (ch.1.injective.ne h)
      coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := h_solution_exists.coprime_quadruple_derivative_nonzero
        ⟨ch.1.symm i, ch.1.symm j, by simpa using h⟩ }
  have h_intro_7 := (hG.1.2.2.2.1 K F D (u ∘ ch.1) h_sub_equiv_2 _ _ _ h2 hap hfr).2 _ hc.2
  have hdiff := h_intro_7.2 (ch.1⁻¹ * σ) E
    (by rw [Perm.mul_apply, ← hc.1]; simp)
    (by
      have e : (u ∘ ch.1) ∘ (ch.1⁻¹ * σ) = u ∘ σ := by
        funext i; simp [Perm.mul_apply]
      rw [e]; exact hE)
  rw [h_witness_31] at hdiff
  rw [depends_only_on_first_index _ u hc.1] at hY hdiff
  have pow_in_set : (C.S y).w d E ≤ max ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) := by
    have := Valuation.map_sub ((C.S y).w d) ch.2 (ch.2 - E)
    rwa [sub_sub_cancel] at this
  have r_nonneg : (0 : Γ) < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.2 r_exists_2
  have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).w d 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u <
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u :=
    mul_lt_of_lt_one_left r_nonneg (pow_lt_one' h2 (by norm_num))
  rcases le_total ((C.S y).w d ch.2) ((C.S y).w d (ch.2 - E)) with hm | hm
  · rw [max_eq_right hm] at pow_in_set
    exact lt_of_le_of_lt (monotone_in_E_direction_independent_order_bounds _ _ pow_in_set) (lt_of_le_of_lt hdiff aeval_homogeneous_scaling_span_integrality_transcendence)
  · rw [max_eq_left hm] at pow_in_set
    exact lt_of_le_of_lt (monotone_in_E_direction_independent_order_bounds _ _ pow_in_set) (lt_of_le_of_lt hY (hA ▸ h_evals_vanish))

theorem pp_order_characterization_direction_independent_order_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : u 0 ≠ 0) (i j k l : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u i j < bounded_height_framework.valuation_dichotomy_main.pp D w u k l ↔
      w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) < w (u k * u l * derivative_ratio_valuation_dichotomy_main D (u k / u l) ^ 7) := by
  have h0 : 0 < norm_sup w u := lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  exact div_lt_div_iff_of_pos_right (pow_pos h0 2)

theorem pp_strict_order_preserved_under_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : u 0 ≠ 0) (S : complex_structure_derivation_valuation_complex 2 K F D) (i j : Fin 4)
    (h : bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u i j < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) (d : S.Dir) :
    bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u i j < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2
  have h1 : bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u i j < bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2 := by
    rw [← hc]; exact h
  rw [pp_order_characterization_direction_independent_order_bounds D _ u hu] at h1
  have h2 := (pp_order_characterization_direction_independent_order_bounds D (S.w d) u hu i j c.1 c.2).2 (valuation_order_respects_height S d h1)
  exact lt_of_lt_of_le h2
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem strict_order_preserved_under_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (σ : Perm (Fin 4)) (hz : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) (d : S.Dir) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (S.w d) (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
  have hu := h_solution_exists.ne 0
  have key : ∀ w : Valuation F Γ, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) =
      max (bounded_height_framework.valuation_dichotomy_main.pp D w u (σ 0) (σ 1)) (bounded_height_framework.valuation_dichotomy_main.pp D w u (σ 2) (σ 3)) := fun w => by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; rw [pp_perm_reindex_cyclic_permutation_valuation_order, pp_perm_reindex_cyclic_permutation_valuation_order]
  rw [key] at hz ⊢
  exact max_lt (pp_strict_order_preserved_under_direction D u hu S _ _ (lt_of_le_of_lt (le_max_left _ _) hz) d)
    (pp_strict_order_preserved_under_direction D u hu S _ _ (lt_of_le_of_lt (le_max_right _ _) hz) d)

theorem nonneg_under_conditions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (B : Set F)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (σ : Perm (Fin 4)) (y : C.V) (d : (C.S y).Dir)
    (hE : valuation_direction_compatibility (C.S y) (C.q y d) (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ valuation_int_part (min_pair_ratio ((C.S y).w d) (u ∘ σ)) := by
  have hu : ∀ i, u i ≠ 0 := h_solution_exists.ne
  obtain ⟨v, boolean_component_weight, -, -, -, h_upper_bound⟩ := hE
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    (fun i => (C.S y).w d ((u ∘ σ) i))
  have hk : ∃ k, min (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) = (C.S y).w d ((u ∘ σ) k) := by
    rcases min_choice (max ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)))
      (max ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3))) with h | h <;> rw [h]
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 0)) ((C.S y).w d ((u ∘ σ) 1)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
    · rcases max_choice ((C.S y).w d ((u ∘ σ) 2)) ((C.S y).w d ((u ∘ σ) 3)) with h' | h' <;>
        rw [h'] <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := hk
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio ((C.S y).w d) (u ∘ σ) = (C.S y).w d (u (σ k) / u (σ m)) := by
    unfold min_pair_ratio norm_sup
    rw [hk, hm, Valuation.map_div]
    rfl
  have hmem := lex_order_valuation_injectivity.mem_ratio_set_of_components D u hu (σ k) (σ m) ((C.S y).δ d) (C.q y d)
  obtain ⟨specialized_chart_implication, hle⟩ := h_upper_bound _ hmem
  have hw1 : (C.S y).w d (u (σ k) / u (σ m)) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hu _)))]
    have h := Finset.le_sup (f := fun i => (C.S y).w d ((u ∘ σ) i)) (Finset.mem_univ k)
    rw [hm] at h
    simpa using h
  have hv1 := hle hw1
  have kernel_nonzero_3 : v (u (σ k) / u (σ m)) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hu _) (hu _))
  rw [lex_order_valuation_injectivity.lex_order_le_iff_lex_order_valuation_injectivity kernel_nonzero_3 one_ne_zero, boolean_component_weight.1, lex_order_valuation_injectivity.log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent,
    lex_order_valuation_injectivity.one_valuation_int_part_algebraic_laws] at hv1
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, specialized_chart_implication]
  rcases hv1 with h | ⟨-, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

theorem derivation_ratio_in {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (i j : Fin 4) (δ q : F → F) :
    derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ permuted_extended_span_set D δ q u := by
  unfold permuted_extended_span_set
  refine mem_of_list_in_construction (by norm_num) (List.mem_append_left _ ?_)
  unfold test_list
  refine List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem integer_linear_combination_nonneg (search_elimination embed_index_succ e : ℤ) (hi : search_elimination = 0 ∨ 7 ≤ search_elimination) (hj : embed_index_succ = 0 ∨ 7 ≤ embed_index_succ)
    (h0 : search_elimination = embed_index_succ → 0 ≤ e) (h1 : -1 ≤ e) : 0 ≤ search_elimination + embed_index_succ + 7 * e := by
  by_cases h : search_elimination = embed_index_succ
  · have := h0 h
    omega
  · omega

theorem nonneg_under_conditions_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (y : C.V) (d : (C.S y).Dir)
    (hE : valuation_direction_compatibility (C.S y) (C.q y d) (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) d) :
    0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) := by
  obtain ⟨v, hP, ht, homogeneous_poly_deriv_at_zero, -, h_upper_bound⟩ := hE
  set w := (C.S y).w d with hw
  have hu := h_solution_exists.ne
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  rw [hc]
  obtain ⟨i, j⟩ := c
  dsimp only
  by_cases h0 : pp D w u i j = 0
  · rw [h0]; simp [valuation_int_part]
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => w (u k)
  have hnA : norm_sup w u = w (u m) := hm
  have hom : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := by
    intro h
    apply h0
    simp [pp, h]
  have h_wm_formula : w (u m) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu m)
  have hX : u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 =
      (u i / u m) * (u j / u m) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7 * u m ^ 2 := by
    field_simp [hu m]
  have hpp : pp D w u i j = w ((u i / u m) * (u j / u m) * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) := by
    unfold pp
    rw [hnA, hX, Valuation.map_mul (v := w) _ (u m ^ 2), Valuation.map_pow (v := w) (u m),
      mul_div_cancel_right₀ _ (pow_ne_zero _ h_wm_formula)]
  have kernel_nonzero_3 : ∀ a b : F, a ≠ 0 → b ≠ 0 → w a ≠ 0 ∧ w b ≠ 0 := fun a b ha hb =>
    ⟨(Valuation.ne_zero_iff _).2 ha, (Valuation.ne_zero_iff _).2 hb⟩
  have hasFDeriv_im_of_hasDerivAt := div_ne_zero (hu i) (hu m)
  have hjm := div_ne_zero (hu j) (hu m)
  rw [hpp, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
    second_component_multiplicative (mul_ne_zero (kernel_nonzero_3 _ _ hasFDeriv_im_of_hasDerivAt hjm).1 (kernel_nonzero_3 _ _ hasFDeriv_im_of_hasDerivAt hjm).2)
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hom)),
    second_component_multiplicative (kernel_nonzero_3 _ _ hasFDeriv_im_of_hasDerivAt hjm).1 (kernel_nonzero_3 _ _ hasFDeriv_im_of_hasDerivAt hjm).2,
    valuation_pow_additive_lex_order_valuation_injectivity ((Valuation.ne_zero_iff _).2 hom)]
  have hT := fun a b => mem_ratio_set_of_components D u hu a b ((C.S y).δ d) (C.q y d)
  rw [(h_upper_bound _ (hT i m)).1, (h_upper_bound _ (hT j m)).1,
    (h_upper_bound _ (derivation_ratio_in D u i j _ _)).1]
  have moller_remainder : ∀ k, v (u k) ≤ v (u m) := by
    intro k
    have h1 : w (u k / u m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_wm_formula), ← hnA]
      exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)
    have h2 := (h_upper_bound _ (hT k m)).2 h1
    have e : u k = u k / u m * u m := by field_simp [hu m]
    rw [e, Valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  have h_exists_poly : norm_sup v u = v (u m) := le_antisymm (Finset.sup_le fun k _ => moller_remainder k)
    (Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ m))
  have add_order_eq_n : ∀ k, valuation_int_part (v (u k / u m)) = to_fin_conversion v u k := by
    intro k
    unfold to_fin_conversion
    rw [h_exists_poly, valuation_quotient_subtraction_lex_order_valuation_injectivity v (hu k) (hu m)]
  rw [add_order_eq_n i, add_order_eq_n j]
  have hg := div_ne_zero (hu i) (hu j)
  have h_valuation_bound_7 : D (u i / u j) ≠ 0 := by
    intro h; apply hom; simp [derivative_ratio_valuation_dichotomy_main, h]
  obtain ⟨moller_character_formula, moller_column_decomposition⟩ := homogeneous_poly_deriv_at_zero _ h_valuation_bound_7
  have valuation_split : valuation_int_part (v (derivative_ratio_valuation_dichotomy_main D (u i / u j))) = valuation_int_part (v (D (u i / u j))) - valuation_int_part (v (u i / u j)) := by
    unfold derivative_ratio_valuation_dichotomy_main
    exact valuation_quotient_subtraction_lex_order_valuation_injectivity v h_valuation_bound_7 hg
  have coeff_eval_eq : valuation_int_part (v (u i / u j)) = to_fin_conversion v u i - to_fin_conversion v u j := by
    rw [← add_order_eq_n i, ← add_order_eq_n j, valuation_quotient_subtraction_lex_order_valuation_injectivity v (hu i) (hu j),
      valuation_quotient_subtraction_lex_order_valuation_injectivity v (hu i) (hu m), valuation_quotient_subtraction_lex_order_valuation_injectivity v (hu j) (hu m)]
    ring
  have key := integer_linear_combination_nonneg (to_fin_conversion v u i) (to_fin_conversion v u j) (valuation_int_part (v (derivative_ratio_valuation_dichotomy_main D (u i / u j))))
    (intertwining_structured_decomposition_partition_3 v hP ht i) (intertwining_structured_decomposition_partition_3 v hP ht j)
    (fun e => by rw [valuation_split]; have := moller_character_formula (by rw [coeff_eval_eq, e, sub_self]); omega)
    (by rw [valuation_split]; omega)
  push_cast
  linarith

def fin8_perm_table : Fin 8 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3],
  ![0, 1, 3, 2], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 0, 1], ![2, 3, 1, 0], ![3, 2, 1, 0]]

theorem perm_factorization_via_table : ∀ σ : Perm (Fin 4), ∃ i : Fin 3, ∃ n : Fin 8,
    ∀ k, Equiv.swap (1 : Fin 4) i.succ k = σ (fin8_perm_table n k) := by
  decide

theorem derivation_of_inverse_is_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  have h := D.leibniz g g⁻¹
  rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  show D g⁻¹ / g⁻¹ = -(D g / g)
  rw [div_inv_eq_mul, div_eq_mul_inv]
  linear_combination -h

theorem pair_weight_symmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : bounded_height_framework.valuation_dichotomy_main.pp D w u i j = bounded_height_framework.valuation_dichotomy_main.pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [e, derivation_of_inverse_is_neg D (div_ne_zero (hu i) (hu j)),
    Odd.neg_pow (by decide : Odd 7), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem perm_pair_sum_decomposition {F : Type} [Field F] (u : Fin 4 → F) (σ π : Perm (Fin 4))
    (n : Fin 8) (hπ : ∀ k, π k = σ (fin8_perm_table n k)) :
    u (π 0) + u (π 1) = u (σ 0) + u (σ 1) ∨ u (π 0) + u (π 1) = u (σ 2) + u (σ 3) := by
  simp only [hπ]
  fin_cases n <;> simp [fin8_perm_table, add_comm]

theorem perm_valuation_pair_preserved {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (fin8_perm_table n k))
    (height_zero_one_bound : w (u (σ 0)) = w (u (σ 1))) (h23 : w (u (σ 2)) = w (u (σ 3))) :
    w (u (π 0)) = w (u (π 1)) ∧ w (u (π 2)) = w (u (π 3)) := by
  simp only [hπ]
  fin_cases n <;> simp [fin8_perm_table, height_zero_one_bound, h23]

theorem permutation_shift_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (fin8_perm_table n k)) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ π) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  simp only [cyclic_permutation_valuation_order.pp_perm_reindex_cyclic_permutation_valuation_order, hπ]
  have eval_sum_result := pair_weight_symmetric D w u hu (σ 1) (σ 0)
  have h32 := pair_weight_symmetric D w u hu (σ 3) (σ 2)
  fin_cases n <;> simp [fin8_perm_table, eval_sum_result, h32, max_comm]

theorem dist_scaled_column_bound_permutation_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ π : Perm (Fin 4)) (n : Fin 8) (hπ : ∀ k, π k = σ (fin8_perm_table n k)) :
    min_pair_ratio w (u ∘ π) = min_pair_ratio w (u ∘ σ) := by
  unfold min_pair_ratio
  rw [cyclic_permutation_valuation_order.min_valuation_perm_invariant_cyclic_permutation_valuation_order, cyclic_permutation_valuation_order.min_valuation_perm_invariant_cyclic_permutation_valuation_order]
  simp only [Function.comp_apply, hπ]
  fin_cases n <;> simp [fin8_perm_table, max_comm, min_comm]

theorem valuation_le_one_iff_nonneg_integer_part {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (boolean_component_weight : theory_with_continuous_lub K v) {x : F} (hx : x ≠ 0) : v x ≤ 1 ↔ 0 ≤ valuation_int_part (v x) := by
  rw [lex_order_le_iff_lex_order_valuation_injectivity ((Valuation.ne_zero_iff v).2 hx) one_ne_zero, boolean_component_weight.1 x, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent, one_valuation_int_part_algebraic_laws]
  simp

theorem valuation_le_iff_log_anti {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : Valuation F Γ} (boolean_component_weight : theory_with_continuous_lub K v) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v x ≤ v y ↔ valuation_int_part (v y) ≤ valuation_int_part (v x) := by
  rw [lex_order_le_iff_lex_order_valuation_injectivity ((Valuation.ne_zero_iff v).2 hx) ((Valuation.ne_zero_iff v).2 hy), boolean_component_weight.1 x, boolean_component_weight.1 y]
  simp

theorem log_valuation_multiplicative {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : valuation_int_part (w (x * y)) = valuation_int_part (w x) + valuation_int_part (w y) := by
  rw [Valuation.map_mul, second_component_multiplicative ((Valuation.ne_zero_iff w).2 hx) ((Valuation.ne_zero_iff w).2 hy)]

theorem whtes_square_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {v : Valuation F Γ} (boolean_component_weight : theory_with_continuous_lub K v) {t : F}
    (ht : valuation_int_part (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g))
    (hδ : ∀ g, v (δ g) ≤ v g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hX : delta_symbol_half D δ g h ≠ 0) :
    -1 ≤ valuation_int_part (v (delta_symbol_half D δ g h)) ∧ (valuation_int_part (v g) = 0 → valuation_int_part (v h) = 0 → 0 ≤ valuation_int_part (v (delta_symbol_half D δ g h))) := by
  have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; simp [valuation_int_part] at ht
  have h2 : (2 : F) ≠ 0 := by intro h2; apply hX; simp [delta_symbol_half, h2]
  have global_presentation_existence_conjecture_trivial : v (2 : F) = 1 := by
    refine valuation_injective_on_positive ((Valuation.ne_zero_iff v).2 h2) one_ne_zero (by rw [boolean_component_weight.1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) ?_
    rw [one_valuation_int_part_algebraic_laws, show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm, boolean_component_weight.2]
  have e : delta_symbol_half D δ g h = (δ g / g * (D h / h) - δ h / h * (D g / g)) / 2 := by
    simp only [delta_symbol_half, symbol]; field_simp
  have hA : ∀ x, x ≠ 0 → v (δ x / x) ≤ 1 := fun x hx => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hδ x) zero_le'
  have hB : ∀ x, x ≠ 0 → v (D x / x * t) ≤ 1 := fun x hx => by
    by_cases rep_zero_witness : D x = 0
    · simp [rep_zero_witness]
    rw [valuation_le_one_iff_nonneg_integer_part boolean_component_weight (mul_ne_zero (div_ne_zero rep_zero_witness hx) height_of_finite_family_nonneg),
      log_valuation_multiplicative v (div_ne_zero rep_zero_witness hx) height_of_finite_family_nonneg, valuation_quotient_subtraction_lex_order_valuation_injectivity v rep_zero_witness hx, ht]
    have := (hD x rep_zero_witness).2; omega
  have hB0 : ∀ x, x ≠ 0 → valuation_int_part (v x) = 0 → v (D x / x) ≤ 1 := fun x hx h0 => by
    by_cases rep_zero_witness : D x = 0
    · simp [rep_zero_witness]
    rw [valuation_le_one_iff_nonneg_integer_part boolean_component_weight (div_ne_zero rep_zero_witness hx), valuation_quotient_subtraction_lex_order_valuation_injectivity v rep_zero_witness hx, h0]
    have := (hD x rep_zero_witness).1 (le_of_eq h0.symm); omega
  constructor
  · have hle : v (delta_symbol_half D δ g h * t) ≤ 1 := by
      have e' : delta_symbol_half D δ g h * t = (δ g / g * (D h / h * t) - δ h / h * (D g / g * t)) / 2 := by
        rw [e]; ring
      rw [e', map_div₀, global_presentation_existence_conjecture_trivial, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB h hh)
      · exact mul_le_one' (hA h hh) (hB g hg)
    rw [valuation_le_one_iff_nonneg_integer_part boolean_component_weight (mul_ne_zero hX height_of_finite_family_nonneg), log_valuation_multiplicative v hX height_of_finite_family_nonneg,
      ht] at hle
    omega
  · intro hg0 height_bound_with_discriminant_height_and_lattice_definitions
    have hle : v (delta_symbol_half D δ g h) ≤ 1 := by
      rw [e, map_div₀, global_presentation_existence_conjecture_trivial, div_one]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [Valuation.map_mul]
      · exact mul_le_one' (hA g hg) (hB0 h hh height_bound_with_discriminant_height_and_lattice_definitions)
      · exact mul_le_one' (hA h hh) (hB0 g hg hg0)
    exact (valuation_le_one_iff_nonneg_integer_part boolean_component_weight hX).1 hle

theorem pair_sum_in_wronskian_span {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (a b : Fin 4) :
    u a + u b ∈ test_list D δ u := by
  unfold test_list
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨a, List.mem_finRange a,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨b, rfl⟩))⟩))

theorem triple_in_wronskian_span {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 3) :
    sum_ratio_term D δ (good_tuple_drop i u) ∈ test_list D δ u := by
  unfold test_list
  exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem whtes_nonneg_under_conditions {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (S : complex_structure_derivation_valuation_complex 2 K F D) (q : F → F) (d : S.Dir)
    (hE : valuation_direction_compatibility S q (permuted_extended_span_set D (S.δ d) q u) d) (i : Fin 3)
    (hN : witt_congruence_pair D (S.w d) (good_tuple_drop i u))
    (height_zero_one_bound : S.w d (good_tuple_drop i u 0) = S.w d (good_tuple_drop i u 1))
    (h23 : S.w d (good_tuple_drop i u 2) = S.w d (good_tuple_drop i u 3))
    (hj : bounded_height_framework.valuation_dichotomy_main.case_bound D (S.w d) (S.δ d) (good_tuple_drop i u) ≠ 0) :
    0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.case_bound D (S.w d) (S.δ d) (good_tuple_drop i u)) := by
  obtain ⟨v, neg_j_matrix_linear_form, ⟨t, ht⟩, hD, h_eps_le_delta, log_height_bound⟩ := hE
  have hu := h_solution_exists.ne
  set π := Equiv.swap (1 : Fin 4) i.succ with hπ
  have hc : good_tuple_drop i u = u ∘ π := rfl
  set c := good_tuple_drop i u with h_c_def_4
  set w := S.w d with h_w_def
  set δ := S.δ d with h_det_eq_2
  have h_pair_elim : ∀ k, c k = u (π k) := fun k => by rw [hc]; rfl
  have hc0 : ∀ k, c k ≠ 0 := fun k => by rw [h_pair_elim]; exact hu _
  have hmem : ∀ g ∈ test_list D δ u, g ∈ permuted_extended_span_set D δ q u := fun g hg =>
    mem_of_list_in_construction (by norm_num) (List.mem_append_left _ hg)
  have h_val_part_eq : ∀ k, valuation_int_part (w (c k)) = valuation_int_part (v (c k)) := fun k =>
    (log_height_bound _ (hmem _ (by rw [h_pair_elim]; exact mem_derivation_set D δ u _))).1
  have sum_abs_nonneg : c 0 + c 1 ≠ 0 := by
    rw [h_pair_elim, h_pair_elim]; exact h_solution_exists.off _ _ (π.injective.ne (by decide))
  have h_val_eq_5 : valuation_int_part (w (c 0 + c 1)) = valuation_int_part (v (c 0 + c 1)) :=
    (log_height_bound _ (hmem _ (by rw [h_pair_elim, h_pair_elim]; exact pair_sum_in_wronskian_span D δ u _ _))).1
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ c = w ((∏ k, c k) * sum_ratio_term D δ c ^ 7) * norm_sup w c ^ 3 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound; rw [if_pos hN]
  rw [hjs] at hj ⊢
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := right_ne_zero_of_mul hj |> fun h => by
    intro h'; exact h (by rw [h']; simp)
  have h_min_spec : w ((∏ k, c k) * sum_ratio_term D δ c ^ 7) ≠ 0 := left_ne_zero_of_mul hj
  have j_squared_eq_neg_one : sum_ratio_term D δ c ≠ 0 := fun h => h_min_spec (by simp [h])
  have h_sum_ratio : sum_ratio_term D δ c = (c 0 + c 1) * delta_symbol_half D δ (c 1 / c 3) ((c 0 + c 1) / c 3) / (c 1 * c 3) := rfl
  have h_log_height_nonneg_3 : delta_symbol_half D δ (c 1 / c 3) ((c 0 + c 1) / c 3) ≠ 0 := fun h => j_squared_eq_neg_one (by rw [h_sum_ratio, h]; simp)
  have val_int_parts_eq : valuation_int_part (w (sum_ratio_term D δ c)) = valuation_int_part (v (sum_ratio_term D δ c)) :=
    (log_height_bound _ (hmem _ (triple_in_wronskian_span D δ u i))).1
  obtain ⟨ring_int_embedding, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => v (u k))
  have h_norm_sup : norm_sup v u = v (u ring_int_embedding) := hj0
  have hM : ∀ k, valuation_int_part (v (u ring_int_embedding)) ≤ valuation_int_part (v (u k)) := fun k =>
    (valuation_le_iff_log_anti neg_j_matrix_linear_form (hu k) (hu ring_int_embedding)).1 (by
      rw [← h_norm_sup]; exact Finset.le_sup (f := fun k => v (u k)) (Finset.mem_univ k))
  have hA : ∀ k, valuation_int_part (v (c k)) - valuation_int_part (v (u ring_int_embedding)) = 0 ∨ 7 ≤ valuation_int_part (v (c k)) - valuation_int_part (v (u ring_int_embedding)) := by
    intro k
    have := intertwining_structured_decomposition_partition_3 v neg_j_matrix_linear_form ⟨t, ht⟩ (π k)
    simp only [bounded_height_framework.valuation_dichotomy_main.to_fin_conversion, h_norm_sup] at this
    rw [h_pair_elim]; exact this
  have exists_orthogonal_nilpotent_element : ∃ k, valuation_int_part (v (c k)) = valuation_int_part (v (u ring_int_embedding)) :=
    ⟨π ring_int_embedding, by rw [h_pair_elim, hπ, Equiv.swap_apply_self]⟩
  have independent_on_Z : ∀ k, valuation_int_part (v (u ring_int_embedding)) ≤ valuation_int_part (v (c k)) := fun k => by rw [h_pair_elim]; exact hM _
  have h_valuation_int_parts_eq : valuation_int_part (v (c 0)) = valuation_int_part (v (c 1)) := by rw [← h_val_part_eq, ← h_val_part_eq, height_zero_one_bound]
  have quadratic_identity : valuation_int_part (v (c 2)) = valuation_int_part (v (c 3)) := by rw [← h_val_part_eq, ← h_val_part_eq, h23]
  have h_index_prop : ∀ a b : Fin 4, valuation_int_part (v (c a)) = valuation_int_part (v (c b)) → v (c a) = v (c b) := fun a b h =>
    valuation_injective_on_positive ((Valuation.ne_zero_iff v).2 (hc0 a)) ((Valuation.ne_zero_iff v).2 (hc0 b))
      (by rw [neg_j_matrix_linear_form.1, neg_j_matrix_linear_form.1]) h
  have weighted_sum_eq_2 : c 0 + c 1 = -(c 2 + c 3) := by
    have h := h_solution_exists.eq
    rw [← Equiv.sum_comp π] at h
    simp only [Fin.sum_univ_four] at h
    rw [h_pair_elim, h_pair_elim, h_pair_elim, h_pair_elim]; linear_combination h
  have hs1 : valuation_int_part (v (c 0)) ≤ valuation_int_part (v (c 0 + c 1)) := by
    refine (valuation_le_iff_log_anti neg_j_matrix_linear_form sum_abs_nonneg (hc0 0)).1 ?_
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_index_prop 0 1 h_valuation_int_parts_eq).ge)
  have pfaffian_as_determinant_of_submatrix : valuation_int_part (v (c 2)) ≤ valuation_int_part (v (c 0 + c 1)) := by
    refine (valuation_le_iff_log_anti neg_j_matrix_linear_form sum_abs_nonneg (hc0 2)).1 ?_
    rw [weighted_sum_eq_2, Valuation.map_neg]
    exact (Valuation.map_add _ _ _).trans (max_le le_rfl (h_index_prop 2 3 quadratic_identity).ge)
  have h13 : c 1 / c 3 ≠ 0 := div_ne_zero (hc0 1) (hc0 3)
  have h_growth_bound_5 : (c 0 + c 1) / c 3 ≠ 0 := div_ne_zero sum_abs_nonneg (hc0 3)
  obtain ⟨hX1, mono_exponent_proof⟩ := whtes_square_bound D δ neg_j_matrix_linear_form ht hD (fun g => (h_eps_le_delta g).1) h13 h_growth_bound_5 h_log_height_nonneg_3
  rw [valuation_quotient_subtraction_lex_order_valuation_injectivity v (hc0 1) (hc0 3), valuation_quotient_subtraction_lex_order_valuation_injectivity v sum_abs_nonneg (hc0 3)]
    at mono_exponent_proof
  have h_valuation_int_part : valuation_int_part (v (sum_ratio_term D δ c)) = valuation_int_part (v (c 0 + c 1)) +
      valuation_int_part (v (delta_symbol_half D δ (c 1 / c 3) ((c 0 + c 1) / c 3))) - valuation_int_part (v (c 1)) - valuation_int_part (v (c 3)) := by
    rw [h_sum_ratio, valuation_quotient_subtraction_lex_order_valuation_injectivity v (mul_ne_zero sum_abs_nonneg h_log_height_nonneg_3) (mul_ne_zero (hc0 1) (hc0 3)),
      log_valuation_multiplicative v sum_abs_nonneg h_log_height_nonneg_3, log_valuation_multiplicative v (hc0 1) (hc0 3)]
    ring
  obtain ⟨aeval_ring_hom_transcendence_composite_result, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (u k))
  have h_norm_sup_2 : norm_sup w c = w (u aeval_ring_hom_transcendence_composite_result) := by rw [hc, cyclic_permutation_valuation_order.min_valuation_perm_invariant_cyclic_permutation_valuation_order]; exact hj1
  have val_eq_3 : valuation_int_part (norm_sup w c) = valuation_int_part (v (u aeval_ring_hom_transcendence_composite_result)) := by
    rw [h_norm_sup_2]; exact (log_height_bound _ (hmem _ (mem_derivation_set D δ u aeval_ring_hom_transcendence_composite_result))).1
  have hP0 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).2 (hc0 k)
  have H_product_rule : ∏ k, c k = c 0 * c 1 * c 2 * c 3 := Fin.prod_univ_four _
  have pt_continuous_and_height_bound : valuation_int_part (w (∏ k, c k)) = valuation_int_part (v (c 0)) + valuation_int_part (v (c 1)) + valuation_int_part (v (c 2)) + valuation_int_part (v (c 3)) := by
    rw [H_product_rule,
      log_valuation_multiplicative w (mul_ne_zero (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2)) (hc0 3),
      log_valuation_multiplicative w (mul_ne_zero (hc0 0) (hc0 1)) (hc0 2),
      log_valuation_multiplicative w (hc0 0) (hc0 1), h_val_part_eq, h_val_part_eq, h_val_part_eq, h_val_part_eq]
  have h_c_times_e_ne_zero : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc0 k
  rw [second_component_multiplicative h_min_spec (pow_ne_zero _ valuation_bound_submodule_2), valuation_pow_additive_lex_order_valuation_injectivity valuation_bound_submodule_2,
    log_valuation_multiplicative w h_c_times_e_ne_zero (pow_ne_zero _ j_squared_eq_neg_one), Valuation.map_pow,
    valuation_pow_additive_lex_order_valuation_injectivity ((Valuation.ne_zero_iff w).2 j_squared_eq_neg_one), pt_continuous_and_height_bound, val_int_parts_eq, h_valuation_int_part, val_eq_3]
  have h_aeval_apply := hM aeval_ring_hom_transcendence_composite_result
  obtain ⟨drop_first_var_aeval, transition_matrix_existence⟩ := exists_orthogonal_nilpotent_element
  have e0 := independent_on_Z 0; have e1 := independent_on_Z 1; have e2 := independent_on_Z 2; have ratio_bilinear_derivation_difference := independent_on_Z 3
  have a0 := hA 0; have a2 := hA 2
  have hk : valuation_int_part (v (c 0)) = valuation_int_part (v (u ring_int_embedding)) ∨ valuation_int_part (v (c 2)) = valuation_int_part (v (u ring_int_embedding)) := by
    fin_cases drop_first_var_aeval
    · exact .inl transition_matrix_existence
    · exact .inl (h_valuation_int_parts_eq.trans transition_matrix_existence)
    · exact .inr transition_matrix_existence
    · exact .inr (quadratic_identity.trans transition_matrix_existence)
  push_cast
  rcases hk with hk | hk
  · rcases a2 with a2 | a2
    · by_cases hs : valuation_int_part (v (c 0 + c 1)) = valuation_int_part (v (u ring_int_embedding))
      · have := mono_exponent_proof (by omega) (by omega); omega
      · omega
    · omega
  · rcases a0 with a0 | a0
    · by_cases hs : valuation_int_part (v (c 0 + c 1)) = valuation_int_part (v (u ring_int_embedding))
      · have := mono_exponent_proof (by omega) (by omega); omega
      · omega
    · omega

theorem eq_zero_with_extra_hn (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : valuation_direction_compatibility (C.S y) (C.q y d) (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1)))
    (hn : witt_congruence_pair D ((C.S y).w d) (u ∘ σ)) :
    valuation_int_part (min_pair_ratio ((C.S y).w d) (u ∘ σ)) = 0 := by
  obtain ⟨i, n, hπ⟩ := perm_factorization_via_table σ
  set π := Equiv.swap (1 : Fin 4) i.succ with pi_def_eq
  have hc : good_tuple_drop i u = u ∘ π := rfl
  have hu := h_solution_exists.ne
  have h2 : (C.S y).w d 2 < 1 := by
    have h := valuation_order_respects_height (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have sub_equiv_inductive_2 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ π) :=
    { eq := (Equiv.sum_comp π u).trans h_solution_exists.eq
      ne := fun _ => h_solution_exists.ne _
      off := fun _ _ h => h_solution_exists.off _ _ (π.injective.ne h)
      coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := h_solution_exists.coprime_quadruple_derivative_nonzero; ⟨π.symm i, π.symm j, by simpa using h⟩ }
  obtain ⟨r_exists_2, h_witness_31, -⟩ := hG.1.2.1 K F D u h_solution_exists _ _ _ h2 hap hfr
  have dir_transfer := direction_transfer hG K F D u h_solution_exists B C hT ideal_restriction_norm_bound y d
  have h_arithmetic_geo : main_arithmetic_geometry_results D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ π) := by
    intro σ' E h_k_exists
    rw [h_witness_31]
    exact dir_transfer (π * σ') E h_k_exists
  set w := (C.S y).w d with h_w_def
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    have h := h_solution_exists.eq
    rw [← Equiv.sum_comp σ] at h
    simpa [Fin.sum_univ_four] using h
  obtain ⟨hnn, h_valuation_bound_10, h_exceeds_bound⟩ := hn
  have h_weight_ineq_3 : w (u (σ 0) + u (σ 1)) < w (u (σ 1)) := h_valuation_bound_10
  have h_weight_lt_2 : w (u (σ 0) + u (σ 1)) < w (u (σ 3)) := h_exceeds_bound
  have h23 : w (u (σ 2)) = w (u (σ 3)) := by
    by_contra kernel_nonzero_3
    have e : u (σ 0) + u (σ 1) = -(u (σ 2) + u (σ 3)) := by linear_combination hs
    have := Valuation.map_add_of_distinct_val w kernel_nonzero_3
    rw [e, Valuation.map_neg, this] at h_weight_lt_2
    exact absurd h_weight_lt_2 (not_lt.2 (le_max_right _ _))
  have hlt : ∀ k, w (u (σ 0) + u (σ 1)) < w (u (σ k)) := by
    intro k
    fin_cases k
    · simpa [hph] using h_weight_ineq_3
    · exact h_weight_ineq_3
    · simpa [h23] using h_weight_lt_2
    · exact h_weight_lt_2
  have w_sum_eq : w (u (π 0) + u (π 1)) = w (u (σ 0) + u (σ 1)) := by
    rcases perm_pair_sum_decomposition u σ π n hπ with e | e
    · rw [e]
    · rw [e, show u (σ 2) + u (σ 3) = -(u (σ 0) + u (σ 1)) by linear_combination hs,
        Valuation.map_neg]
  have h_poly_range_lt : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ π) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ π) := by
    rw [permutation_shift_invariant D w u hu σ π n hπ, perm_invariant_lex_order_valuation_injectivity,
      ← perm_invariant_lex_order_valuation_injectivity D w u σ]
    exact hnn
  have lattice_norm_bound : witt_congruence_pair D w (u ∘ π) := by
    refine ⟨h_poly_range_lt, ?_, ?_⟩
    · show w (u (π 0) + u (π 1)) < w (u (π 1))
      rw [w_sum_eq, hπ]; exact hlt _
    · show w (u (π 0) + u (π 1)) < w (u (π 3))
      rw [w_sum_eq, hπ]; exact hlt _
  obtain ⟨perm_valuation_pair, h_prime_cases⟩ := perm_valuation_pair_preserved w u σ π n hπ hph h23
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ π) sub_equiv_inductive_2 _ _ _ h2 hap hfr h_arithmetic_geo h_poly_range_lt
  obtain ⟨hR, -⟩ := hti.2.2 lattice_norm_bound
  have homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have eval2_homogeneous_scaling_compatible_embedding_lifting : 0 ≤ valuation_int_part (min_pair_ratio w (u ∘ σ)) := nonneg_under_conditions D u h_solution_exists B C σ y d hE
  have hep : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) := nonneg_under_conditions_2 D u h_solution_exists intertwining_structured_decomposition_partition_3 B C y d hE
  rw [← h_witness_31 π, hR, dist_scaled_column_bound_permutation_invariant w u σ π n hπ, perm_invariant_lex_order_valuation_injectivity]
    at homogeneous_lift_valuation_coefficient_matrix_encoding r_exists_2
  have h_case_nonzero : bounded_height_framework.valuation_dichotomy_main.case_bound D w ((C.S y).δ d) (u ∘ π) ≠ 0 := fun h => r_exists_2 (by rw [h]; simp)
  have hjs : 0 ≤ valuation_int_part (bounded_height_framework.valuation_dichotomy_main.case_bound D w ((C.S y).δ d) (u ∘ π)) :=
    whtes_nonneg_under_conditions D u h_solution_exists intertwining_structured_decomposition_partition_3 (C.S y) (C.q y d) d hE i lattice_norm_bound perm_valuation_pair h_prime_cases h_case_nonzero
  have hsep : min_pair_ratio w (u ∘ σ) * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ≠ 0 := fun h => r_exists_2 (by rw [h]; simp)
  rw [second_component_multiplicative (pow_ne_zero _ hsep) (pow_ne_zero _ h_case_nonzero), valuation_pow_additive_lex_order_valuation_injectivity hsep,
    valuation_pow_additive_lex_order_valuation_injectivity h_case_nonzero, second_component_multiplicative (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at homogeneous_lift_valuation_coefficient_matrix_encoding
  push_cast at homogeneous_lift_valuation_coefficient_matrix_encoding
  omega

end divisibility_at_leaf_edge

theorem eq_zero_without_hn (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : valuation_direction_compatibility (C.S y) (C.q y d) (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    valuation_int_part (min_pair_ratio ((C.S y).w d) (u ∘ σ)) = 0 := by
  have h2 : (C.S y).w d 2 < 1 := by
    have h := valuation_order_respects_height (C.S y) d (g := (2 : F)) (h := 1)
      (by rw [Valuation.map_one]; simpa using (C.S y).small)
    rwa [Valuation.map_one] at h
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have h_sub_equiv : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) :=
    { eq := (Equiv.sum_comp σ u).trans h_solution_exists.eq
      ne := fun _ => h_solution_exists.ne _
      off := fun _ _ h => h_solution_exists.off _ _ (σ.injective.ne h)
      coprime_quadruple_derivative_nonzero := have ⟨i, j, h⟩ := h_solution_exists.coprime_quadruple_derivative_nonzero; ⟨σ.symm i, σ.symm j, by simpa using h⟩ }
  obtain ⟨r_exists_2, h_witness_31, -⟩ := hG.1.2.1 K F D u h_solution_exists _ _ _ h2 hap hfr
  have dir_transfer := divisibility_at_leaf_edge.direction_transfer hG K F D u h_solution_exists B C hT ideal_restriction_norm_bound y d
  have h_arith_geom : main_arithmetic_geometry_results D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
    intro σ' E h_k_exists
    rw [h_witness_31]
    exact dir_transfer (σ * σ') E h_k_exists
  have h_separation : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) (u ∘ σ) := by
    rw [perm_invariant_lex_order_valuation_injectivity]
    exact divisibility_at_leaf_edge.strict_order_preserved_under_direction D u h_solution_exists (C.S y) σ (hz y) d
  by_cases hn : witt_congruence_pair D ((C.S y).w d) (u ∘ σ)
  · exact divisibility_at_leaf_edge.eq_zero_with_extra_hn hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound y d hE
      hph hn
  have hti := hG.1.2.2.2.2.2 K F D (u ∘ σ) h_sub_equiv _ _ _ h2 hap hfr h_arith_geom h_separation
  obtain ⟨-, hR⟩ := hti.2.1 hn
  have homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u) = 0 := (hT.2 y).1 d
  have eval2_homogeneous_scaling_compatible_embedding_lifting := divisibility_at_leaf_edge.nonneg_under_conditions D u h_solution_exists B C σ y d hE
  have hep := divisibility_at_leaf_edge.nonneg_under_conditions_2 D u h_solution_exists intertwining_structured_decomposition_partition_3 B C y d hE
  rw [← perm_invariant_lex_order_valuation_injectivity D _ u σ] at hep
  rw [← h_witness_31 σ, hR] at homogeneous_lift_valuation_coefficient_matrix_encoding r_exists_2
  have hsep : min_pair_ratio ((C.S y).w d) (u ∘ σ) * bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) (u ∘ σ) ≠ 0 :=
    fun h => r_exists_2 (by rw [h]; simp)
  rw [valuation_pow_additive_lex_order_valuation_injectivity hsep, second_component_multiplicative (left_ne_zero_of_mul hsep)
    (right_ne_zero_of_mul hsep)] at homogeneous_lift_valuation_coefficient_matrix_encoding
  push_cast at homogeneous_lift_valuation_coefficient_matrix_encoding
  omega

theorem valuation_of_permuted_component_is_zero (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (y : C.V) (d : (C.S y).Dir)
    (hE : valuation_direction_compatibility (C.S y) (C.q y d) (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) d)
    (hph : (C.S y).w d (u (σ 0)) = (C.S y).w d (u (σ 1))) :
    to_fin_conversion ((C.S y).w d) u (σ 0) = 0 := by
  have eval2_homogeneous_scaling_compatible_embedding_lifting := eq_zero_without_hn hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound y d hE hph
  set w := (C.S y).w d with h_w_def
  have hu := h_solution_exists.ne
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu (σ 0)))) (hle _))
  simp only [bounded_height_framework.valuation_dichotomy_main.to_fin_conversion]
  rcases (hle (σ 0)).lt_or_eq with hlt | heq
  · have hB' : max (w (u (σ 2))) (w (u (σ 3))) = norm_sup w u := by
      refine le_antisymm (max_le (hle _) (hle _)) (not_lt.1 fun h => ?_)
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => w (u i))
      have cubic_diophantine_bound_for_helper_fn : ∀ i, w (u (σ i)) < norm_sup w u := by
        intro i; fin_cases i
        · exact hlt
        · simpa [← hph] using hlt
        · exact lt_of_le_of_lt (le_max_left _ _) h
        · exact lt_of_le_of_lt (le_max_right _ _) h
      have := cubic_diophantine_bound_for_helper_fn (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      have hN : norm_sup w u = w (u j) := hj
      rw [← hN] at this
      exact lt_irrefl _ this
    have hs : min_pair_ratio w (u ∘ σ) = w (u (σ 0)) / norm_sup w u := by
      unfold min_pair_ratio
      rw [cyclic_permutation_valuation_order.min_valuation_perm_invariant_cyclic_permutation_valuation_order]
      simp only [Function.comp_apply]
      rw [hB', ← hph, max_self, min_eq_left hlt.le]
    rw [hs] at eval2_homogeneous_scaling_compatible_embedding_lifting
    have h0 : w (u (σ 0)) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu _)
    have hm := second_component_multiplicative (div_ne_zero h0 valuation_bound_submodule_2) valuation_bound_submodule_2
    rw [div_mul_cancel₀ _ valuation_bound_submodule_2] at hm
    omega
  · rw [heq]; simp

theorem divisibility_at_leaf_edge (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ)
    (exists_orthogonal_nilpotent_element : ∀ y, minimal_valued_pair_condition K (C.S y).base_valuation u σ → C.height x ≤ C.height y) (bounding_sequence : K)
    (hka : (C.S x).base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.total_coefficient_gap x)
    (hneg : valuation_int_part ((C.S x).w d (u (σ 0) / u (σ 3))) < 0) (e : Σ y, (C.S y).Dir) (he : equiv_structure C x d e)
    (multi_index_state_construction : ¬ ∃ e', C.Edge e e') :
    (k (σ 3) : ℤ) ∣ valuation_int_part ((C.S e.1).w e.2 (u (σ 0) / u (σ 3))) ∧
      (k (σ 2) : ℤ) ∣ valuation_int_part ((C.S e.1).w e.2 (u (σ 0) / u (σ 2))) := by
  have hu := h_solution_exists.ne
  have hph : ∀ f, equiv_structure C x d f → C.height f.1 ≤ C.height x ∧
      (C.S f.1).w f.2 (u (σ 0)) = (C.S f.1).w f.2 (u (σ 1)) := by
    intro f hf
    induction hf with
    | refl =>
      exact ⟨le_rfl, valuation_equal_from_zero_and_negative D u h_solution_exists (C.S x) σ hx d
        (maximal_pair_valuation_spans hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound x hx d) hneg⟩
    | @tail e f _ hst ih =>
      obtain ⟨hh, hw⟩ := ih
      obtain ⟨⟨y, d'⟩, coroot_commutes_with_other_e, hlt, hf1⟩ := hst
      obtain ⟨f1, f2⟩ := f
      dsimp only at hf1 ⊢
      subst hf1
      have hg := mem_ratio_set_of_components D u hu (σ 1) (σ 0) ((C.S e.1).δ e.2) (C.q e.1 e.2)
      obtain ⟨-, -, len, -, ht⟩ := C.edge _ _ coroot_commutes_with_other_e
      obtain ⟨ho, hl, -⟩ := ht _ hg
      have hg0 : u (σ 1) / u (σ 0) ≠ 0 := div_ne_zero (hu _) (hu _)
      have h1 : (C.S e.1).w e.2 (u (σ 1) / u (σ 0)) = 1 := by
        rw [map_div₀, hw, div_self ((Valuation.ne_zero_iff _).2 (hu _))]
      rw [h1, one_valuation_int_part_algebraic_laws] at ho
      rw [h1, one_valuation_int_part_algebraic_laws, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent] at hl
      have hy : (C.S f1).base_valuation (u (σ 1) / u (σ 0)) = 1 := by
        refine valuation_injective_on_positive ((Valuation.ne_zero_iff _).2 hg0) one_ne_zero ?_ ?_
        · rw [← (C.S f1).size d', hl, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]; simp
        · rw [(C.S f1).valuation_int_zero, one_valuation_int_part_algebraic_laws]
      have heq : (C.S f1).base_valuation (u (σ 0)) = (C.S f1).base_valuation (u (σ 1)) := by
        rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (hu _))] at hy
        exact hy.symm
      have hnb : ¬ minimal_valued_pair_condition K (C.S f1).base_valuation u σ := fun hb => by
        have := exists_orthogonal_nilpotent_element f1 hb; simp only at hlt; omega
      obtain ⟨q0, hfr, hlo⟩ := ideal_restriction_norm_bound f1
      obtain ⟨c, hc⟩ :=
        ratio_minus_constant_lt_one hG K F D u h_solution_exists (C.S f1) σ (hz f1) q0 hfr hlo hnb heq
      refine ⟨by simp only at hlt ⊢; omega, ?_⟩
      exact valuation_equal_from_approximation (C.S f1) (hu _) (hu _) heq c hc f2
  obtain ⟨-, hw⟩ := hph e he
  have valuation_int_part_eq : ∀ i, valuation_int_part ((C.S e.1).w e.2 (u (σ 0) / u i)) =
      to_fin_conversion ((C.S e.1).w e.2) u (σ 0) - to_fin_conversion ((C.S e.1).w e.2) u i := by
    intro i
    rw [valuation_quotient_subtraction_lex_order_valuation_injectivity _ (hu _) (hu _)]
    simp only [bounded_height_framework.valuation_dichotomy_main.to_fin_conversion]
    omega
  rcases C.kinds e.1 e.2 with hed | hF | hE
  · exact absurd hed multi_index_state_construction
  · obtain ⟨R, hR, hR'⟩ := hF
    have h0 : ∀ i, valuation_int_part ((C.S e.1).w e.2 (u i)) = 0 := by
      intro i
      obtain ⟨hi, hi'⟩ := hR (u i) (hB (Or.inl ⟨i, rfl⟩))
      have a := (hR' _ hi).2.2.2
      have b := (hR' _ hi').2.2.2
      rw [← one_div, valuation_quotient_subtraction_lex_order_valuation_injectivity _ one_ne_zero (hu _), Valuation.map_one,
        one_valuation_int_part_algebraic_laws] at b
      omega
    refine ⟨?_, ?_⟩
    · rw [valuation_quotient_subtraction_lex_order_valuation_injectivity _ (hu _) (hu _), h0, h0]; simp
    · rw [valuation_quotient_subtraction_lex_order_valuation_injectivity _ (hu _) (hu _), h0, h0]; simp
  · have h0 := valuation_of_permuted_component_is_zero hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound e.1 e.2 hE hw
    refine ⟨?_, ?_⟩
    · rw [valuation_int_part_eq, h0, zero_sub, Int.dvd_neg]; exact log_height_division_bound e.1 e.2 hE (σ 3)
    · rw [valuation_int_part_eq, h0, zero_sub, Int.dvd_neg]; exact log_height_division_bound e.1 e.2 hE (σ 2)

theorem divisibility_propagation_to_root {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
    (x : C.V) (d : (C.S x).Dir) (hd : d ∉ C.total_coefficient_gap x) (i j : Fin 4) (m : ℤ)
    (multi_index_state_construction : ∀ e, equiv_structure C x d e → (¬ ∃ e', C.Edge e e') → m ∣ valuation_int_part ((C.S e.1).w e.2 (u i / u j))) :
    m ∣ valuation_int_part ((C.S x).w d (u i / u j)) :=
  piecewise_reflection_function C _ (mem_ratio_set_of_components D u hu i j) m (equiv_structure C x d)
    (fun _ e' he hlt hP _ => Relation.ReflTransGen.tail hP ⟨e', he, hlt, rfl⟩)
    (fun e hP => (Classical.em (∃ e', C.Edge e e')).imp id (multi_index_state_construction e hP)) x d hd Relation.ReflTransGen.refl

end lex_order_valuation_injectivity

theorem existence_of_key_element_cyclic_permutation_valuation_order (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ) :
    ∃ bounding_sequence : K, (C.S x).base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1 := by
  have kernel_nonzero_3 : (u (σ 0) + u (σ 1)) / u (σ 3) ≠ 0 :=
    div_ne_zero (h_solution_exists.off (σ 0) (σ 1) (σ.injective.ne (by decide))) (h_solution_exists.ne (σ 3))
  obtain ⟨bounding_sequence, hk⟩ := lex_order_valuation_injectivity.approximation_by_base_element_lex_order_valuation_injectivity (C.S x) _ kernel_nonzero_3
    (lex_order_valuation_injectivity.maximal_pair_valuation_spans hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound x hx)
  exact ⟨bounding_sequence, by rw [div_mul_eq_div_div_swap]; exact hk⟩

theorem lcm_divisibility_at_node (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ)
    (exists_orthogonal_nilpotent_element : ∀ y, minimal_valued_pair_condition K (C.S y).base_valuation u σ → C.height x ≤ C.height y) (bounding_sequence : K)
    (hka : (C.S x).base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.total_coefficient_gap x)
    (hneg : valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)))) < 0) :
    (Nat.lcm (k (σ 2)) (k (σ 3)) : ℤ) ∣
      valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)))) := by
  rw [lex_order_valuation_injectivity.log_valuation_scalar_invariance D u h_solution_exists (C.S x) σ bounding_sequence hka d] at hneg ⊢
  have h3 : (k (σ 3) : ℤ) ∣ valuation_int_part ((C.S x).w d (u (σ 0) / u (σ 3))) :=
    lex_order_valuation_injectivity.divisibility_propagation_to_root h_solution_exists.ne C x d hd _ _ _ fun e he multi_index_state_construction =>
      (lex_order_valuation_injectivity.divisibility_at_leaf_edge hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hodd log_height_division_bound σ hz ideal_restriction_norm_bound x hx exists_orthogonal_nilpotent_element bounding_sequence
        hka d hd hneg e he multi_index_state_construction).1
  have h2 : (k (σ 2) : ℤ) ∣ valuation_int_part ((C.S x).w d (u (σ 0) / u (σ 2))) :=
    lex_order_valuation_injectivity.divisibility_propagation_to_root h_solution_exists.ne C x d hd _ _ _ fun e he multi_index_state_construction =>
      (lex_order_valuation_injectivity.divisibility_at_leaf_edge hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hodd log_height_division_bound σ hz ideal_restriction_norm_bound x hx exists_orthogonal_nilpotent_element bounding_sequence
        hka d hd hneg e he multi_index_state_construction).2
  rw [lex_order_valuation_injectivity.log_valuation_ratio_swap D u h_solution_exists (C.S x) σ hx d] at h2
  exact Int.natCast_dvd.2 (Nat.lcm_dvd (Int.natCast_dvd.1 h2) (Int.natCast_dvd.1 h3))

theorem divisibility_at_shifted_valuation (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u)
    (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ)
    (exists_orthogonal_nilpotent_element : ∀ y, minimal_valued_pair_condition K (C.S y).base_valuation u σ → C.height x ≤ C.height y) (bounding_sequence : K)
    (hka : (C.S x).base_valuation ((u (σ 0) + u (σ 1)) / (algebraMap K F bounding_sequence * u (σ 3)) - 1) < 1)
    (d : (C.S x).Dir) (hd : d ∉ C.total_coefficient_gap x) (i : Fin 2)
    (hpos : 0 < valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) -
      algebraMap K F (![0, 1] i)))) :
    (k (σ (Fin.castLE (by norm_num) i)) : ℤ) ∣
      valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - algebraMap K F (![0, 1] i))) := by
  fin_cases i
  · change 0 < valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - algebraMap K F 0)) at hpos
    change (k (σ 0) : ℤ) ∣ valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - algebraMap K F 0))
    rw [(algebraMap K F).map_zero, sub_zero, lex_order_valuation_injectivity.log_valuation_scalar_invariance D u h_solution_exists (C.S x) σ bounding_sequence hka d] at hpos ⊢
    exact lex_order_valuation_injectivity.divisibility_propagation_to_root h_solution_exists.ne C x d hd _ _ _ fun e he multi_index_state_construction =>
      lex_order_valuation_injectivity.divisibility_from_valuation_nonleaf hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hodd log_height_division_bound σ hz ideal_restriction_norm_bound x hx exists_orthogonal_nilpotent_element bounding_sequence
        hka d hd hpos e he multi_index_state_construction
  · change 0 < valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - algebraMap K F 1)) at hpos
    change (k (σ 1) : ℤ) ∣ valuation_int_part ((C.S x).w d (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3)) - algebraMap K F 1))
    rw [(algebraMap K F).map_one, lex_order_valuation_injectivity.log_valuation_shift_equality D u h_solution_exists (C.S x) σ hx bounding_sequence hka d] at hpos ⊢
    exact lex_order_valuation_injectivity.divisibility_propagation_to_root h_solution_exists.ne C x d hd _ _ _ fun e he multi_index_state_construction =>
      lex_order_valuation_injectivity.divisibility_k_sigma1_from_valuation hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hodd log_height_division_bound σ hz ideal_restriction_norm_bound x hx exists_orthogonal_nilpotent_element bounding_sequence
        hka d hd hpos e he multi_index_state_construction

theorem lex_order_valuation_injectivity (hM : rational_sum_bound) (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u)
    (ideal_restriction_norm_bound : ∀ x, ∃ q0, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q0 ∧ main_arithmetic_geometry_results D (C.S x).base_valuation (C.S x).δ0 q0 u) (x : C.V) (hx : minimal_valued_pair_condition K (C.S x).base_valuation u σ)
    (exists_orthogonal_nilpotent_element : ∀ y, minimal_valued_pair_condition K (C.S y).base_valuation u σ → C.height x ≤ C.height y) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  obtain ⟨bounding_sequence, hka⟩ := existence_of_key_element_cyclic_permutation_valuation_order hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound x hx
  obtain ⟨hg1, alg_elem_in_bot_over_alg_closed⟩ := valuation_ratio_uniqueness D u h_solution_exists (C.S x).base_valuation σ hx bounding_sequence hka
  have hl : Odd (Nat.lcm (k (σ 2)) (k (σ 3))) :=
    Odd.of_dvd_nat ((hodd _).mul (hodd _)) (Nat.lcm_dvd_mul _ _)
  have hc : ∀ i : Fin 2, (C.S x).base_valuation (algebraMap K F (![(0 : K), 1] i)) ≤ 1 ∧ ∀ j, i ≠ j →
      (C.S x).base_valuation (algebraMap K F (![(0 : K), 1] i - ![(0 : K), 1] j)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · simp
    · refine ⟨by simp, fun j hj => ?_⟩
      fin_cases j
      · simp
      · exact absurd rfl hj
  have hk : ∀ i, Odd (![k (σ 0), k (σ 1)] i) := by
    intro i; fin_cases i <;> simp [hodd]
  have key := hM K F D u h_solution_exists (C.S x) (C.total_coefficient_gap x) (u (σ 0) / (algebraMap K F bounding_sequence * u (σ 3))) 2
    ![0, 1] ![k (σ 0), k (σ 1)] (Nat.lcm (k (σ 2)) (k (σ 3))) (C.set_deriv_val_cond x) hg1 alg_elem_in_bot_over_alg_closed hk hl hc
    (by norm_num) (fun d hd => ⟨fun hneg => lcm_divisibility_at_node hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k
      hodd log_height_division_bound σ hz ideal_restriction_norm_bound x hx exists_orthogonal_nilpotent_element bounding_sequence hka d hd hneg, fun i hpos => by
        have := divisibility_at_shifted_valuation hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hodd log_height_division_bound σ hz ideal_restriction_norm_bound x hx exists_orthogonal_nilpotent_element
          bounding_sequence hka d hd i hpos
        fin_cases i <;> simpa using this⟩)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  push_cast at key ⊢
  linarith

theorem conditional_swap (hM : rational_sum_bound) (hG : bounded_by_power_set) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (intertwining_structured_decomposition_partition_3 : valuation_divisibility_property_valuation_dichotomy_main K u fun _ e => e = 0 ∨ 7 ≤ e) (B : Set F) (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (hT : index_set_condition u C ∅) (k : Fin 4 → ℕ)
    (hodd : ∀ i, Odd (k i)) (log_height_division_bound : lattice_integral_closure u C k) (σ : Perm (Fin 4))
    (hz : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u) :
    (1 : ℚ) ≤ 1 / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) := by
  have ideal_restriction_norm_bound := main_existence_result_cyclic_permutation_valuation_order_2 hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT
  obtain ⟨x0, hx0⟩ := valuation_order_span_propagation hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT σ hz ideal_restriction_norm_bound
  have hex : ∃ n, ∃ x, minimal_valued_pair_condition K (C.S x).base_valuation u σ ∧ C.height x = n := ⟨_, x0, hx0, rfl⟩
  obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
  exact lex_order_valuation_injectivity hM hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hodd log_height_division_bound σ hz ideal_restriction_norm_bound x hx
    (fun y hy => hxn ▸ Nat.find_min' hex ⟨y, hy, rfl⟩)

end cyclic_permutation_valuation_order

open cyclic_permutation_valuation_order in
theorem cyclic_permutation_valuation_order : full_conditions_rational_bound_imply_empty_all_satisfied_no_divisibility := by
  intro hG hM K F _ _ _ _ _ D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT morphism_evaluation_at_points k hk log_height_division_bound
  obtain ⟨i, hi⟩ := exists_dominant_index_in_chain K F D u h_solution_exists B C
    (fun w i j => unique_minimal_index K F D u h_solution_exists w i j) morphism_evaluation_at_points
  have coordinate_satisfies_H : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation (u ∘ (swap 1 i.succ : Perm (Fin 4))) <
      bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u := hi
  have hz2 : ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation
      (u ∘ (((swap 1 i.succ : Perm (Fin 4)) * double_swap_perm : Perm (Fin 4)) : Fin 4 → Fin 4)) <
      bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u :=
    fun x => by rw [cyclic_invariant]; exact coordinate_satisfies_H x
  have h1 := conditional_swap hM hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hk.1 log_height_division_bound _ coordinate_satisfies_H
  have h2 := conditional_swap hM hG K F D u h_solution_exists intertwining_structured_decomposition_partition_3 B hB C hT k hk.1 log_height_division_bound _ hz2
  simp only [Perm.coe_mul, Function.comp_apply, cyclic_perm_zero, cyclic_perm_one, cyclic_perm_two, cyclic_perm_three] at h2
  rcases hk.2.2 (swap 1 i.succ) with h | h <;> linarith

end bounded_height_framework.valuation_dichotomy_main
