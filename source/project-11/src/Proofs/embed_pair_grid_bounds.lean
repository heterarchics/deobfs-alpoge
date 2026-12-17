module

public import Proofs.tensor_balance_index

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects

noncomputable def embed_pair_at_index (i : Fin 2) (x y : ℝ) : euclidean_plane := WithLp.toLp 2 fun j => if j = i then x else y

theorem embed_pair_bounded_by_two (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |embed_pair_at_index i x y j| ≤ 2 := by
  simp only [embed_pair_at_index]
  split_ifs <;> assumption

theorem embed_pair_l1_difference (i : Fin 2) (x x' y : ℝ) :
    |embed_pair_at_index i x y 0 - embed_pair_at_index i x' y 0| + |embed_pair_at_index i x y 1 - embed_pair_at_index i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [embed_pair_at_index]

theorem embed_pair_l2_distance (i : Fin 2) (x y x' y' : ℝ) :
    dist (embed_pair_at_index i x y) (embed_pair_at_index i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [embed_pair_at_index, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem embed_pair_l2_geq_x_difference (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (embed_pair_at_index i x y) (embed_pair_at_index i x' y') := by
  rw [embed_pair_l2_distance]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem embed_pair_l2_leq_l1 (i : Fin 2) (x y x' y' : ℝ) : dist (embed_pair_at_index i x y) (embed_pair_at_index i x' y') ≤ |x - x'| + |y - y'| := by
  rw [embed_pair_l2_distance, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem embed_pair_l2_refined_bound (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (embed_pair_at_index i x y) (embed_pair_at_index i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [embed_pair_l2_distance, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def grid_point (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem grid_point_bounded {n : ℕ} (hn : n ≤ g) : |grid_point g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [grid_point, abs_le]
  constructor <;> linarith

theorem mid_bounded (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem mid_minus_grid_point (g n : ℕ) : mid g n - grid_point g n = 1 / g := by
  rw [mid, grid_point]; ring

theorem mid_minus_next_grid_point (g n : ℕ) : mid g n - grid_point g (n + 1) = -(1 / g) := by
  rw [mid, grid_point]; push_cast; ring

theorem grid_point_scaled (hh : 0 < h) (a : ℕ) : grid_point (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [grid_point]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem mid_minus_div_nat_in_unit_interval (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def product_construction_with_shift (i : Fin 2) (x r : Fin g) : dense_embedding_data g := fun j => if j = i then x else r

@[simp] theorem pair_update_at_index (i : Fin 2) (x r : Fin g) : product_construction_with_shift i x r i = x := ite_eq_left rfl

@[simp] theorem pair_update_at_other_index (i : Fin 2) (x r : Fin g) : product_construction_with_shift i x r i.rev = r := by
  fin_cases i <;> rfl

theorem pair_update_commutes_with_divNat {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : stab_sup_pi (product_construction_with_shift i x r) = product_construction_with_shift i x.divNat r.divNat := by
  funext j
  simp only [stab_sup_pi, product_construction_with_shift]
  split_ifs <;> rfl

theorem sum_decompose_by_pair_update (i : Fin 2) (f : dense_embedding_data g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (product_construction_with_shift i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => product_construction_with_shift i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem as_of_midpoints (s : dense_embedding_data g) (i : Fin 2) : map_fin2_to_l2_point s = embed_pair_at_index i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem as_grid_point_approximation_defects (e : joint_entropy_with_auxiliary g) : map_edge_to_l2_point e = embed_pair_at_index e.1 (grid_point g e.2.1) (mid g e.2.2) := rfl

theorem of_grid_point_approximation_defects (s : dense_embedding_data g) (i : Fin 2) (b : Bool) :
    map_edge_to_l2_point (expand_pair_to_triple s (i, b)) = embed_pair_at_index i (grid_point g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem map_to_l2_point_abs_bound_instance (s : dense_embedding_data g) (j : Fin 2) : |map_fin2_to_l2_point s j| ≤ 2 := mid_bounded (s j)

theorem map_edge_to_l2_point_abs_bound_instance (e : joint_entropy_with_auxiliary g) (j : Fin 2) : |map_edge_to_l2_point e j| ≤ 2 :=
  embed_pair_bounded_by_two _ (grid_point_bounded (Nat.lt_succ_iff.1 e.2.1.2)) (mid_bounded _) j

theorem target_formula (α : dense_embedding_data (2 * m)) (i : Fin 2) (b : Bool) : pair_to_l2_point (target α (i, b)) =
    embed_pair_at_index i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [pair_to_l2_point, target, embed_pair_at_index] <;> field_simp <;> ring

theorem formula_grid_point_approximation_defects_2 (e : weighted_family (2 * m)) :
    pair_to_l2_point (inverse_index_map e) = embed_pair_at_index e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [pair_to_l2_point, inverse_index_map, embed_pair_at_index] <;> field_simp <;> ring

theorem formula_grid_point_approximation_defects_3 (e : weighted_family g) : map_edge_to_l2_point (contract_triple_to_pair e) = embed_pair_at_index e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [as_grid_point_approximation_defects]
  cases b
  · simp [contract_triple_to_pair, grid_point]
  · simp only [contract_triple_to_pair, grid_point, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem dist_bound_grid_point_approximation_defects (e : weighted_family (2 * m * h)) : dist (map_edge_to_l2_point (contract_triple_to_pair e)) (pair_to_l2_point (inverse_index_map (edge_div_nat_map e))) ≤ 1 / m := by
  have boolean_component_weight := mid_minus_div_nat_in_unit_interval e.2.2
  have h_pair_to_l2_eq : pair_to_l2_point (inverse_index_map (edge_div_nat_map e)) = embed_pair_at_index e.1 (if e.2.1 then 1 else -1) ((e.2.2.divNat : ℕ) / m - 1) :=
    formula_grid_point_approximation_defects_2 _
  rw [formula_grid_point_approximation_defects_3, h_pair_to_l2_eq]
  refine (embed_pair_l2_leq_l1 ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg boolean_component_weight.1]
  exact boolean_component_weight.2

theorem dist_target_bound (s : dense_embedding_data (2 * m * h)) (l : augmented_label) :
    |dist (map_fin2_to_l2_point s) (pair_to_l2_point (target (stab_sup_pi s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := mid_minus_div_nat_in_unit_interval (s i)
  have boolean_component_weight := mid_minus_div_nat_in_unit_interval (s i.rev)
  rw [as_of_midpoints s i, target_formula]
  simp only [stab_sup_pi]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := embed_pair_l2_geq_x_difference i x y (a + σ) β
  have h2 := embed_pair_l2_leq_l1 i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg boolean_component_weight.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, boolean_component_weight.1, boolean_component_weight.2]

theorem distance_difference_lower_bound_m_ge_2 (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (embed_pair_at_index i (grid_point (2 * m * h) (a * h)) (mid (2 * m * h) r)) (pair_to_l2_point (target (product_construction_with_shift i a r.divNat) (i, b))) -
        dist (embed_pair_at_index i (grid_point (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (pair_to_l2_point (target (product_construction_with_shift i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have boolean_component_weight := mid_minus_div_nat_in_unit_interval r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have exponential_inverse_for_level_two : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [target_formula, grid_point_scaled hh, grid_point_scaled hh, pair_update_at_index, pair_update_at_other_index, Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ boolean_component_weight.1 boolean_component_weight.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := embed_pair_l2_refined_bound i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := embed_pair_l2_geq_x_difference i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := embed_pair_l2_geq_x_difference i (x - 1) y (x - 1 +    1) β
    have h₂ := embed_pair_l2_refined_bound i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects
