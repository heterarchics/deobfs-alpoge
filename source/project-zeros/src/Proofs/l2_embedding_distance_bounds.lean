module

public import Proofs.tensor_balance_index

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects

noncomputable def def_height_bounds_and_constructions_3 (i : Fin 2) (x y : ℝ) : euclidean_plane := WithLp.toLp 2 fun j => if j = i then x else y

theorem map_bounded_by_two (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |def_height_bounds_and_constructions_3 i x y j| ≤ 2 := by
  simp only [def_height_bounds_and_constructions_3, PiLp.toLp_apply]; split_ifs <;> assumption

theorem embed_pair_l1_difference (i : Fin 2) (x x' y : ℝ) :
    |def_height_bounds_and_constructions_3 i x y 0 - def_height_bounds_and_constructions_3 i x' y 0| + |def_height_bounds_and_constructions_3 i x y 1 - def_height_bounds_and_constructions_3 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [def_height_bounds_and_constructions_3]

theorem map_dist_formula (i : Fin 2) (x y x' y' : ℝ) :
    dist (def_height_bounds_and_constructions_3 i x y) (def_height_bounds_and_constructions_3 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [def_height_bounds_and_constructions_3, Real.dist_eq, sq_abs, add_comm]

theorem dist_geq_x_difference (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (def_height_bounds_and_constructions_3 i x y) (def_height_bounds_and_constructions_3 i x' y') := by
  rw [map_dist_formula]; exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_leq_l1_bound (i : Fin 2) (x y x' y' : ℝ) :
    dist (def_height_bounds_and_constructions_3 i x y) (def_height_bounds_and_constructions_3 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [map_dist_formula, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), sq_abs (y - y'), abs_nonneg (x - x'), abs_nonneg (y - y'),
    mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_bound_when_x_separated (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (def_height_bounds_and_constructions_3 i x y) (def_height_bounds_and_constructions_3 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [map_dist_formula, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
    sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def grid_point (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem bounded_by_two_grid_point_approximation_defects {n : ℕ} (hn : n ≤ g) : |grid_point g n| ≤ 2 := by
  have : (n : ℝ) ≤ g := by exact_mod_cast hn
  have : 2 * (n : ℝ) / g ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [grid_point, abs_le]; constructor <;> linarith [show 0 ≤ 2 * (n : ℝ) / g by positivity]

theorem mid_bounded_by_two (n : Fin g) : |mid g n| ≤ 2 := by
  have : ((n : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast n.isLt
  have : (2 * ((n : ℕ) : ℝ) + 1) / g ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [mid, abs_le]; constructor <;> linarith [show 0 ≤ (2 * ((n : ℕ) : ℝ) + 1) / g by positivity]

theorem mid_minus_eq_inv_g (g n : ℕ) : mid g n - grid_point g n = 1 / g := by
  simp only [mid, grid_point]; ring

theorem mid_minus_succ_eq_neg_inv_g (g n : ℕ) : mid g n - grid_point g (n + 1) = -(1 / g) := by
  simp only [mid, grid_point]; push_cast; ring

theorem scaled_formula (hh : 0 < h) (a : ℕ) : grid_point (2 * m * h) (a * h) = a / m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [grid_point]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  simp only [grid_point]; push_cast; field_simp; ring

theorem mid_minus_scaled_in_Icc (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hpos := n.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt _ hh
  have h_abs_m_eq : (0 : ℝ) < m := by exact_mod_cast hm
  have h_valuation_subring_2 : (0 : ℝ) < h := by exact_mod_cast hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) h_abs_m_eq]
  nlinarith [mul_le_mul_of_nonneg_left hr h_abs_m_eq.le]

def constructed_extension_data (i : Fin 2) (x r : Fin g) : dense_embedding_data g := fun j => if j = i then x else r

@[simp] theorem diag_eq_id (i : Fin 2) (x r : Fin g) : constructed_extension_data i x r i = x := by
  simp [constructed_extension_data]

@[simp] theorem pair_update_at_other_index (i : Fin 2) (x r : Fin g) : constructed_extension_data i x r i.rev = r := by
  fin_cases i <;> rfl

theorem commutes_divNat {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    div_nat_map (constructed_extension_data i x r) = constructed_extension_data i x.divNat r.divNat := by
  funext j; simp only [div_nat_map, constructed_extension_data]; split_ifs <;> rfl

theorem sum_decomposition_over_fin2 (i : Fin 2) (f : dense_embedding_data g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (constructed_extension_data i x r) := by
  have hs : ∀ s : dense_embedding_data g, constructed_extension_data i (s i) (s i.rev) = s := fun s => by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun s : dense_embedding_data g => (s i.rev, s i), fun p => constructed_extension_data i p.2 p.1, hs,
    fun p => by simp⟩ _ _ fun s => congrArg f (hs s).symm

theorem midpoint_decomposition_formula (s : dense_embedding_data g) (i : Fin 2) :
    map_fin2_to_l2_point s = def_height_bounds_and_constructions_3 i (mid g (s i)) (mid g (s i.rev)) := by
  simp only [map_fin2_to_l2_point, def_height_bounds_and_constructions_3, mid]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> simp

theorem as_grid_point_approximation_defects (e : joint_entropy_with_auxiliary g) : map_edge_to_l2_point e = def_height_bounds_and_constructions_3 e.1 (grid_point g e.2.1) (mid g e.2.2) := rfl

theorem flip_update_l2_point_formula (s : dense_embedding_data g) (i : Fin 2) (b : Bool) :
    map_edge_to_l2_point (expand_pair_to_triple s (i, b)) = def_height_bounds_and_constructions_3 i (grid_point g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [as_grid_point_approximation_defects, expand_pair_to_triple]

theorem l2_point_map_bounded_by_two (s : dense_embedding_data g) (j : Fin 2) : |map_fin2_to_l2_point s j| ≤ 2 :=
  mid_bounded_by_two (s j)

theorem edge_component_bounded_by_two (e : joint_entropy_with_auxiliary g) (j : Fin 2) : |map_edge_to_l2_point e j| ≤ 2 := by
  rw [as_grid_point_approximation_defects]
  exact map_bounded_by_two _ (bounded_by_two_grid_point_approximation_defects (Nat.lt_succ_iff.mp e.2.1.isLt)) (mid_bounded_by_two _) j

theorem target_embedding_formula (α : dense_embedding_data (2 * m)) (i : Fin 2) (b : Bool) : pair_to_l2_point (target α (i, b)) =
    def_height_bounds_and_constructions_3 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (α 0).pos; omega)
  simp only [pair_to_l2_point, def_height_bounds_and_constructions_3, target]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem edge_construction_maps_to_l2_point_formula (e : weighted_family (2 * m)) :
    pair_to_l2_point (inverse_index_map e) = def_height_bounds_and_constructions_3 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := r.pos; omega)
  simp only [pair_to_l2_point, def_height_bounds_and_constructions_3, inverse_index_map]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem contract_triple_maps_to_l2_point_formula (e : weighted_family g) :
    map_edge_to_l2_point (contract_triple_to_pair e) = def_height_bounds_and_constructions_3 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  rw [as_grid_point_approximation_defects]
  cases b <;> simp [contract_triple_to_pair, grid_point, mul_div_assoc, hg] <;> norm_num

theorem contracted_and_scaled_edge_points_close (e : weighted_family (2 * m * h)) :
    dist (map_edge_to_l2_point (contract_triple_to_pair e)) (pair_to_l2_point (inverse_index_map (reduce_scale e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [contract_triple_maps_to_l2_point_formula, edge_construction_maps_to_l2_point_formula]
  refine (dist_leq_l1_bound _ _ _ _ _).trans ?_
  have := mid_minus_scaled_in_Icc r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := by
    rw [abs_of_nonneg this.1]; exact this.2
  cases b <;> simpa [reduce_scale] using key

theorem target_point_distance_approximately_one (s : dense_embedding_data (2 * m * h)) (l : augmented_label) :
    |dist (map_fin2_to_l2_point s) (pair_to_l2_point (target (div_nat_map s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := mid_minus_scaled_in_Icc (s i)
  obtain ⟨cons_le_sum_pairs, hv1⟩ := mid_minus_scaled_in_Icc (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [midpoint_decomposition_formula s i, target_embedding_formula, abs_le]
  simp only [div_nat_map]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (dist_geq_x_difference ..) 1),
    (sub_le_sub_right (dist_leq_l1_bound ..) 1).trans ?_⟩ <;> try rw [abs_of_nonneg cons_le_sum_pairs]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

theorem dist_difference_lower_bound (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (def_height_bounds_and_constructions_3 i (grid_point (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (pair_to_l2_point (target (constructed_extension_data i a r.divNat) (i, b))) -
        dist (def_height_bounds_and_constructions_3 i (grid_point (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (pair_to_l2_point (target (constructed_extension_data i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by have := r.pos; simp [h0] at this
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
  obtain ⟨cons_le_sum_pairs, hv1⟩ := mid_minus_scaled_in_Icc r
  have hsq := pow_le_pow_left₀ cons_le_sum_pairs hv1 2
  rw [scaled_formula hh, scaled_formula hh, target_embedding_formula, diag_eq_id, pair_update_at_other_index, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b
  · rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    refine le_trans ?_ (sub_le_sub (dist_geq_x_difference ..) (dist_bound_when_x_separated _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, sub_neg_eq_add, neg_neg, abs_one,
        abs_of_nonneg (by linarith : 0 ≤ μ + 1)] <;> linarith
  · rw [if_pos rfl, one_mul]
    refine le_trans ?_ (sub_le_sub (dist_geq_x_difference ..) (dist_bound_when_x_separated _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_one, abs_sub_comm μ 1,
        abs_of_nonneg (by linarith : 0 ≤ 1 - μ)] <;> linarith

end entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects
