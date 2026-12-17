module

public import Proofs.local_factor_height_decomp

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace integer_matrix_height_bounds
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem fromRows_additive_integer_matrix_height_bounds (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : row_support_log_sum (fromRows g g') = row_support_log_sum g + row_support_log_sum g' :=
  Fintype.sum_sum_type _

theorem fromRows_log_bound {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    row_support_log_sum g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [row_support_log_sum, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem mul_log_le_factorial_log {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ entropy_bound_m m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [entropy_bound_m]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem mul_log2_le_factorial_log (m : ℕ) : m * Real.log 2 ≤ entropy_bound_m m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [entropy_bound_m]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_log_le_factorial_log two_pos     (by linarith)

theorem log_abs_determinant_bound {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (matrix_max_abs_entry g) ≤ Real.log q := by
  rcases (matrix_max_abs_entry g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : adelic_structure} (d : entropy_structure A) {S S' : A.M.Sub ι}

theorem degree_upper_bound_with_inverse [DecidableEq ι] (hS : A.sub_module_closure_inductive S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.atom_2 S g ≤ finite_strict_complete_distance.log_cubed_bound S * Real.log q + row_support_log_sum g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • matrix_map_int_to_ring ℚ s) * matrix_map_int_to_ring ℚ g = 1 := by
    rw [Matrix.smul_mul, ← int_matrix_map_mul_gaussian_theta_transformations, hs, map_int_matrix_smul_integer_matrix_height_bounds_2, int_matrix_map_one_gaussian_theta_transformations, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.mapped_sub g S hS inj
  have := mul_le_mul_of_nonneg_left (log_abs_determinant_bound hq) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  rw [entropy_structure.atom_2, psi_bot_comap, sub_comap_bot_eq_bot hs', inf_bot_eq, degree_bot_eq_zero_height_and_prime_bounds_2]
  linarith

theorem degree_block_matrix_log2_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.sub_module_closure_inductive X) :
    d.atom_2 X (left_inclusion_matrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [entropy_structure.atom_2, sub_module_map_eq_bot_flat, d.Sub_sum _ _ bot_vanishing (vanishing_map_backward _ hX), degree_bot_eq_zero_height_and_prime_bounds_2]
  linarith

theorem degree_scalar_matrix (hS : A.sub_module_closure_inductive S) {q : ℤ} (hq : q ≠ 0) :
    d.atom_2 S (q • right_inclusion_matrix κ ι) = finite_strict_complete_distance.log_cubed_bound S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * right_inclusion_matrix κ ι = 1 := by
    ext i j
    simp [mul_apply, right_inclusion_matrix, one_apply]
  rw [degree_scalar_mult d hS hq, degree_of_right_inverse d split, sub_module_map_eq_bot, d.Sub_sum _ _ bot_vanishing hS, degree_bot_eq_zero_height_and_prime_bounds_2, finite_strict_complete_distance.entropy_of_sum_add, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
  ring

theorem lower_bound_on_limit (hS : A.sub_module_closure_inductive S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.atom_2 S t ≤ finite_strict_complete_distance.log_cubed_bound (mapped_sub t S) * Real.log q + 2 * entropy_bound_m (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : left_inclusion_matrix κ ι * g = t := by
    ext k i
    simp [g, mul_apply, left_inclusion_matrix]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have h_psi_bot_le : psi_bot_comap t S ≤ reindex_T (matrix_map_int_to_ring ℚ g - matrix_map_int_to_ring ℚ ((q : ℤ) • right_inclusion_matrix κ ι)) ⊥ := fun x hx => by
    rw [mem_sub_comap, mem_submodule_bot_iff, matrix_toLin_sub_apply, sub_eq_zero, map_int_matrix_from_rows_integer_matrix_height_bounds_2, matrix_toLin_fromRows, mem_submodule_bot_iff.1 (mem_sub_comap.1 hx.2),
      map_int_matrix_smul_integer_matrix_height_bounds_2, map_int_matrix_smul_integer_matrix_height_bounds_2, matrix_toLin_smul_apply, matrix_toLin_smul_apply, int_matrix_map_one_gaussian_theta_transformations, mulVec_one_x, sum_inr_reindex]
    ext (k | i) <;> simp
  have hmul := d_matrix_product_exchange d hS (left_inclusion_matrix κ ι) g
  rw [proj, eval_weight_scaling d h_psi_bot_le, degree_scalar_matrix d (vanishing_integer_map t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have h_zero_locus_prop := degree_upper_bound_with_inverse d hS hq' left norm
  have h_k_g_snd := degree_block_matrix_log2_bound d (vanishing_map_forward (matrix_map_int_to_ring ℚ g) hS)
  have hrows := fromRows_log_bound (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := mul_log_le_factorial_log (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := mul_log2_le_factorial_log (Fintype.card (κ ⊕ ι))
  rw [finite_strict_complete_distance.entropy_map_add_comap (matrix_map_int_to_ring ℚ t) S, add_mul] at h_zero_locus_prop
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem deg_submodular_inequality [DecidableEq ι] (hS : A.sub_module_closure_inductive S) (hS' : A.sub_module_closure_inductive S') :
    d.deg S + d.deg S' + A.galois_action_hom (fromCols (1 : Matrix ι ι ℤ) 1) (sub_equiv_congr S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := vanishing_product hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : left_inclusion_matrix ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, left_inclusion_matrix]
  have cast : matrix_map_int_to_ring ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have frame_condition : invariant_2 (mapped_sub g (sub_equiv_congr S S')) = S ⊔ S' := by
    rw [invariant_2, ← mapped_sub, ← minor_of_product, proj, mapped_sub, map_int_matrix_from_cols_integer_matrix_height_bounds_2, int_matrix_map_one_gaussian_theta_transformations, sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  have homogeneous_lift_valuation_coefficient_matrix_encoding : flat (mapped_sub g (sub_equiv_congr S S')) = S ⊓ S' := sub_ext_iff_mem fun y => by
    simp only [mem_sub_comap, mem_sub_map, mem_submodule_inf_iff, mem_sub_sup, sum_inr_reindex, cast, matrix_toLin_fromBlocks, mulVec_one_x, mulVec_zero_2, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : row_support_log_sum g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (fromRows_additive_integer_matrix_height_bounds (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (fromRows_log_bound fun k => ?_)
      (fromRows_log_bound fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have h_measure_bound_2 := height_product_formula_integer_matrix_height_bounds d hX (left_inclusion_matrix ι ι) g
  rw [proj, height_vanishes_for_right_inverse split, height_vanishes_for_right_inverse split] at h_measure_bound_2
  have h_zero_locus_prop := degree_upper_bound_with_inverse d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [degree_of_right_inverse d split, d.Sub_sum _ _ hS hS', Nat.cast_one, Real.log_one] at h_zero_locus_prop
  have h_k_g_snd := d.cut _ (vanishing_map_forward (matrix_map_int_to_ring ℚ g) hX)
  rw [frame_condition, homogeneous_lift_valuation_coefficient_matrix_encoding, Fintype.card_sum] at h_k_g_snd
  have log_three_n_bounds : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have log_deriv_ratio_identity := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at h_k_g_snd
  nlinarith

end integer_matrix_height_bounds
end entropy_decomposition_determinant
