module
public import Proofs.galois_height_averaging

@[expose] public section

namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

section
variable {L : Type} [Field L]

theorem neg_max_minus_max_eq_neg (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem absval_log_bound_large (index_map_fin2_to_fin7 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : 1 / 2 ≤ index_map_fin2_to_fin7 (1 - y)) :
    truncated_valuation_sum (fun z => -Real.log (index_map_fin2_to_fin7 z)) y + Real.log (index_map_fin2_to_fin7 y) ≤ Real.log 2 := by
  have hb : 0 < index_map_fin2_to_fin7 (1 - y) := index_map_fin2_to_fin7.pos (sub_ne_zero.mpr (Ne.symm h1))
  have nonvanishing_log_representation : -Real.log 2 ≤ Real.log (index_map_fin2_to_fin7 (1 - y)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [inv_eq_one_div]; exact h)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := neg_max_minus_max_eq_neg (Real.log (index_map_fin2_to_fin7 y))
  show max (-Real.log (index_map_fin2_to_fin7 y)) 0 + max (-Real.log (index_map_fin2_to_fin7 (1 - y))) 0 - max (- -Real.log (index_map_fin2_to_fin7 y)) 0 +
    Real.log (index_map_fin2_to_fin7 y) ≤ Real.log 2
  rw [neg_neg]
  have : max (-Real.log (index_map_fin2_to_fin7 (1 - y))) 0 ≤ Real.log 2 := max_le (by linarith) h2.le
  linarith

theorem absval_log_bound_small (index_map_fin2_to_fin7 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : index_map_fin2_to_fin7 (1 - y) < 1 / 2) :
    truncated_valuation_sum (fun z => -Real.log (index_map_fin2_to_fin7 z)) y + Real.log (index_map_fin2_to_fin7 (1 - y)) ≤ Real.log 2 := by
  have hb : 0 < index_map_fin2_to_fin7 (1 - y) := index_map_fin2_to_fin7.pos (sub_ne_zero.mpr (Ne.symm h1))
  have distance_triangle_ineq : (1 : ℝ) ≤ index_map_fin2_to_fin7 y + index_map_fin2_to_fin7 (1 - y) := by
    have e : y + (1 - y) = 1 := by ring
    have := index_map_fin2_to_fin7.add_le y (1 - y)
    rwa [e, index_map_fin2_to_fin7.map_one] at this
  have hlb : Real.log (index_map_fin2_to_fin7 (1 - y)) < 0 := Real.log_neg hb (by linarith)
  have hla : -Real.log 2 < Real.log (index_map_fin2_to_fin7 y) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by rw [inv_eq_one_div]; linarith)
  have hm := neg_max_minus_max_eq_neg (Real.log (index_map_fin2_to_fin7 y))
  show max (-Real.log (index_map_fin2_to_fin7 y)) 0 + max (-Real.log (index_map_fin2_to_fin7 (1 - y))) 0 - max (- -Real.log (index_map_fin2_to_fin7 y)) 0 +
    Real.log (index_map_fin2_to_fin7 (1 - y)) ≤ Real.log 2
  rw [neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ -Real.log (index_map_fin2_to_fin7 (1 - y)))]
  linarith

theorem exists_three_index_log_bound (index_map_fin2_to_fin7 : AbsoluteValue L ℝ) {N : L} (hN : N ≠ 0) {y : L} (hy : y ≠ 0)
    (h1 : y ≠ 1) :
    ∃ u : Fin 3, mobius_transforms u y ≠ 0 ∧ mobius_derivatives u y ≠ 0 ∧
      truncated_valuation_sum (fun z => -Real.log (index_map_fin2_to_fin7 z)) y - (Real.log 2 - Real.log (index_map_fin2_to_fin7 N)) ≤
        Real.log (index_map_fin2_to_fin7 (N * mobius_derivatives u y / mobius_transforms u y)) := by
  have ha : 0 < index_map_fin2_to_fin7 y := index_map_fin2_to_fin7.pos hy
  have hb' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn : 0 < index_map_fin2_to_fin7 N := index_map_fin2_to_fin7.pos hN
  have c0 : mobius_transforms (0 : Fin 3) y = y := rfl
  have d0 : mobius_derivatives (0 : Fin 3) y = 1 := rfl
  have c1 : mobius_transforms (1 : Fin 3) y = 1 - y := rfl
  have d1 : mobius_derivatives (1 : Fin 3) y = -1 := rfl
  by_cases h : 1 / 2 ≤ index_map_fin2_to_fin7 (1 - y)
  · refine ⟨0, by rw [c0]; exact hy, by rw [d0]; exact one_ne_zero, ?_⟩
    rw [c0, d0, mul_one, map_div₀, Real.log_div hn.ne' ha.ne']
    have := absval_log_bound_large index_map_fin2_to_fin7 h1 h
    linarith
  · push_neg at h
    refine ⟨1, by rw [c1]; exact hb', by rw [d1]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
    have e : N * -1 / (1 - y) = -(N / (1 - y)) := by ring
    rw [c1, d1, e, AbsoluteValue.map_neg, map_div₀, Real.log_div hn.ne' (index_map_fin2_to_fin7.pos hb').ne']
    have := absval_log_bound_small index_map_fin2_to_fin7 h1 h
    linarith

def branch_data_base_element {d : ℕ} (u : Fin 3) (i : Fin d) : branch_data d :=
  ⟨1, u, i, ⟨0, Nat.factorial_pos d⟩, false⟩

theorem eval_numerator_formula {d : ℕ} (ζ : L) (x : Fin d → L) (u : Fin 3) (i : Fin d) :
    (branch_data_base_element u i).pair_def ζ x = (d.factorial : L) * mobius_transforms u (x i) := by
  simp [branch_data_base_element, branch_data.pair_def]

theorem eval_denominator_formula {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) :
    (branch_data_base_element u i).braid_vector ζ x g = ((d.factorial : L) * mobius_derivatives u (x i)) • g i := by
  ext k
  simp [branch_data_base_element, branch_data.braid_vector, Finset.sum_apply, mul_assoc]

theorem ratio_simplification {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) (hN : (d.factorial : L) ≠ 0) (hu : mobius_transforms u (x i) ≠ 0) :
    ((d.factorial : L) / (branch_data_base_element u i).pair_def ζ x) • (branch_data_base_element u i).braid_vector ζ x g =
      ((d.factorial : L) * mobius_derivatives u (x i) / mobius_transforms u (x i)) • g i := by
  rw [eval_numerator_formula, eval_denominator_formula, smul_smul]
  congr 1
  field_simp

end

theorem absolute_value_height_bound_algebraic_height_bounds_5_3 : absolute_value_height_bound_algebraic_height_bounds_5_2 := by
  intro L _ _ d s ζ x g A index_map_fin2_to_fin7 hx det_bound_divisibility
  have hN : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  choose u hu0 hu1 hu using fun a : Fin s => exists_three_index_log_bound index_map_fin2_to_fin7 hN (hx (A a)).1 (hx (A a)).2
  set c : Fin s → L := fun a => (d.factorial : L) * mobius_derivatives (u a) (x (A a)) / mobius_transforms (u a) (x (A a))
    with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a => div_ne_zero (mul_ne_zero hN (hu1 a)) (hu0 a)
  have det_ratio_eq : matrix_determinant_algebraic_height_bounds_5 ζ x g (fun a => branch_data_base_element (u a) (A a)) =
      (∏ a, c a) * (Matrix.of fun a => g (A a)).det := by
    unfold matrix_determinant_algebraic_height_bounds_5
    have hM : (Matrix.of fun a => ((d.factorial : L) / (branch_data_base_element (u a) (A a)).pair_def ζ x) •
        (branch_data_base_element (u a) (A a)).braid_vector ζ x g) = Matrix.diagonal c * Matrix.of fun a => g (A a) := by
      ext a k
      rw [Matrix.of_apply, ratio_simplification ζ x g (u a) (A a) hN (hu0 a), Matrix.diagonal_mul]
      simp [hc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have H_product_rule : (∏ a, c a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 a
  refine ⟨fun a => branch_data_base_element (u a) (A a), fun a => ⟨rfl, fun h => by simp [branch_data_base_element] at h⟩, ?_, ?_⟩
  · rw [det_ratio_eq]; exact mul_ne_zero H_product_rule det_bound_divisibility
  · rw [det_ratio_eq, map_mul, map_prod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ => (index_map_fin2_to_fin7.pos (hc0 a)).ne') (index_map_fin2_to_fin7.pos det_bound_divisibility).ne',
      Real.log_prod fun a _ => (index_map_fin2_to_fin7.pos (hc0 a)).ne']
    have hs : ∑ a, (truncated_valuation_sum (fun y => -Real.log (index_map_fin2_to_fin7 y)) (x (A a)) -
        (Real.log 2 - Real.log (index_map_fin2_to_fin7 ((d.factorial : ℕ) : L)))) ≤ ∑ a, Real.log (index_map_fin2_to_fin7 (c a)) :=
      Finset.sum_le_sum fun a _ => hu a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
