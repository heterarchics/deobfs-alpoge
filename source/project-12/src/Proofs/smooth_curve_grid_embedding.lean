module

public import Proofs.tensor_balance_index
public import Proofs.squared_distance_convexity

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding.field_valuation_submodule
variable {g m : ℕ}

theorem dist_le_l1_bound_instance (a b : euclidean_plane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem abs_neg_one_plus_x_over_g_le_two {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem two_j_plus_one_le_two_g (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem map_to_l2_point_abs_bound_instance (s : dense_embedding_data g) (i : Fin 2) : |map_fin2_to_l2_point s i| ≤ 2 :=
  abs_neg_one_plus_x_over_g_le_two (by positivity) (two_j_plus_one_le_two_g (s i))

theorem map_edge_to_l2_point_abs_bound_instance (e : joint_entropy_with_auxiliary g) (i : Fin 2) : |map_edge_to_l2_point e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [map_edge_to_l2_point]
  split_ifs
  · exact abs_neg_one_plus_x_over_g_le_two (by positivity) (by linarith)
  · exact abs_neg_one_plus_x_over_g_le_two (by positivity) (two_j_plus_one_le_two_g e.2.2)

theorem grid_edge_distance_eq_one_over_g (s : dense_embedding_data g) (l : augmented_label) :
    |map_fin2_to_l2_point s 0 - map_edge_to_l2_point (expand_pair_to_triple s l) 0| + |map_fin2_to_l2_point s 1 - map_edge_to_l2_point (expand_pair_to_triple s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [map_fin2_to_l2_point, map_edge_to_l2_point, expand_pair_to_triple, -one_div, fwd, bwd]

theorem path_point_coordinate_bounded_by_two (p : data_structure_valuation_approximation_graph m) (i : Fin 2) : |pair_to_l2_point p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [pair_to_l2_point]
  rw [abs_le]
  constructor <;> linarith

theorem embedding_pair_valuation_explicit (hm : 0 < m) (a b : Bool) :
    pair_to_l2_point (corner_pair m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [pair_to_l2_point, corner_pair, this] <;> norm_num

def sequence_term (m : ℕ) : data_structure_valuation_approximation_graph m := fun _ => ⟨2 * m, by omega⟩

theorem center_to_point_bounded (hm : 0 < m) {d : data_structure_valuation_approximation_graph m → data_structure_valuation_approximation_graph m → ℝ} (hd : metric_lower_bound_property d) (p : data_structure_valuation_approximation_graph m) : d (sequence_term m) p ≤ 4 := by
  have h0 : ∀ i, pair_to_l2_point (sequence_term m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [pair_to_l2_point, sequence_term, this]
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_l1_bound_instance _ _).trans ?_)
  · have := congrArg (fun matrix_entry_ratio => (matrix_entry_ratio.1 0 : ℕ)) h
    cases a <;> simp [sequence_term, corner_pair] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [path_point_coordinate_bounded_by_two p 0, path_point_coordinate_bounded_by_two p 1]

private theorem corner_injective (hm : 0 < m) {a b a' b' : Bool} (h : corner_pair m a b = corner_pair m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [corner_pair] at h0 h1 ⊢ <;> omega

private theorem embedding_pair_distance_bounded (hm : 0 < m) {d : data_structure_valuation_approximation_graph m → data_structure_valuation_approximation_graph m → ℝ} (hd : metric_lower_bound_property d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (corner_pair m a b) (corner_pair m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((dist_le_l1_bound_instance _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := corner_injective hm h1
    obtain ⟨rfl, rfl⟩ := corner_injective hm h2
    simp at h
  · rw [embedding_pair_valuation_explicit hm, embedding_pair_valuation_explicit hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem diameter_bound_8sqrt2 (hm : 0 < m) (F : valuation_class_entropy_decomposition_determinant_2 (data_structure_valuation_approximation_graph m)) (hd : metric_lower_bound_property F.d) : corner_pair_distance_sum F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (corner_pair m a b) (corner_pair m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.d_nonneg_cone_color_count ..) (embedding_pair_distance_bounded hm hd h) 2
  have hq := F.product_upper_set (corner_pair m true true) (corner_pair m true false) (corner_pair m false false) (corner_pair m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold corner_pair_distance_sum
  generalize F.d (corner_pair m true true) (corner_pair m false false) = x at hq ⊢
  generalize F.d (corner_pair m true false) (corner_pair m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end weierstrass_curve_lattice_embedding.field_valuation_submodule

end entropy_decomposition_determinant
