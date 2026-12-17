module

public import Proofs.tensor_balance_index
public import Proofs.convexity_distance
import Proofs.l2_embedding_distance_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding.field_bridge_data
variable {g m : ℕ}

theorem dist_le_l1_on_two_coords (a b : euclidean_plane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs (a 0 - b 0), sq_abs (a 1 - b 1),
    mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

theorem l2_point_map_bounded_by_two (s : dense_embedding_data g) (i : Fin 2) : |map_fin2_to_l2_point s i| ≤ 2 := grid_point_approximation_defects.l2_point_map_bounded_by_two s i

theorem edge_component_bounded_by_two (e : joint_entropy_with_auxiliary g) (i : Fin 2) : |map_edge_to_l2_point e i| ≤ 2 :=
  grid_point_approximation_defects.edge_component_bounded_by_two e i

theorem state_edge_step_distance_equals_one_over_g (s : dense_embedding_data g) (l : augmented_label) :
    |map_fin2_to_l2_point s 0 - map_edge_to_l2_point (expand_pair_to_triple s l) 0| + |map_fin2_to_l2_point s 1 - map_edge_to_l2_point (expand_pair_to_triple s l) 1| = 1 / g := by
  obtain ⟨i, b⟩ := l
  rw [grid_point_approximation_defects.midpoint_decomposition_formula s i, grid_point_approximation_defects.flip_update_l2_point_formula, grid_point_approximation_defects.embed_pair_l1_difference]
  cases b <;> simp [grid_point_approximation_defects.mid_minus_eq_inv_g, grid_point_approximation_defects.mid_minus_succ_eq_neg_inv_g]

theorem path_component_bounded_by_two (p : Parameters m) (i : Fin 2) : |pair_to_l2_point p i| ≤ 2 := by
  show |(p i : ℝ) / m - 2| ≤ 2
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast Nat.lt_succ_iff.1 (p i).2
  have h4 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (by positivity) (by norm_num) h
  exact abs_le.2 ⟨by linarith [show 0 ≤ (p i : ℝ) / m by positivity], by linarith⟩

theorem path_from_bools_has_explicit_components (hm : 0 < m) (a b : Bool) :
    pair_to_l2_point (corner_pair m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  ext i; fin_cases i <;> cases a <;> cases b <;> simp [pair_to_l2_point, corner_pair, hm'] <;> norm_num

def sequence_term (m : ℕ) : Parameters m := fun _ => ⟨2 * m, by omega⟩

theorem distance_from_base_path_bounded_by_four (hm : 0 < m) {d : Parameters m → Parameters m → ℝ} (hd : metric_lower_bound_property d) (p : Parameters m) :
    d (sequence_term m) p ≤ 4 := by
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_l1_on_two_coords _ _).trans ?_)
  · have h0 := congrFun (Prod.ext_iff.1 h).1 0
    cases a <;> simp [sequence_term, corner_pair, Fin.ext_iff] at h0 <;> omega
  · have hm' : (m : ℝ) ≠ 0 := by positivity
    have h0 : ∀ i, pair_to_l2_point (sequence_term m) i = 0 := fun i => by
      show (((2 * m : ℕ) : ℝ)) / m - 2 = 0
      field_simp; push_cast; ring
    rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [path_component_bounded_by_two p 0, path_component_bounded_by_two p 1]

private theorem corner_map_injective (hm : 0 < m) {a b a' b' : Bool} (h : corner_pair m a b = corner_pair m a' b') :
    a = a' ∧ b = b' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [corner_pair, Fin.ext_iff] at h0 h1 ⊢ <;> omega

private theorem distance_between_paths_sharing_a_bit_at_most_four (hm : 0 < m) {d : Parameters m → Parameters m → ℝ} (hd : metric_lower_bound_property d)
    {a b a' b' : Bool} (h : a = a' ∨ b = b') : d (corner_pair m a b) (corner_pair m a' b') ≤ 4 := by
  refine (hd _ _ fun c e h' => ?_).trans ((dist_le_l1_on_two_coords _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := corner_map_injective hm h1
    obtain ⟨rfl, rfl⟩ := corner_map_injective hm h2
    cases a <;> cases b <;> simp at h
  · rw [path_from_bools_has_explicit_components hm, path_from_bools_has_explicit_components hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h <;> norm_num

theorem diameter_bound_eight_sqrt_two (hm : 0 < m) (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) (hd : metric_lower_bound_property F.d) :
    corner_pair_distance_sum F.d ≤ 8 * √2 := by
  have q := F.product_upper_set (corner_pair m true true) (corner_pair m true false) (corner_pair m false false)
    (corner_pair m false true)
  have sq : ∀ {a b a' b' : Bool}, (a = a' ∨ b = b') →
      F.d (corner_pair m a b) (corner_pair m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.d_is_nonneg _ _) (distance_between_paths_sharing_a_bit_at_most_four hm hd h) 2
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  unfold corner_pair_distance_sum
  nlinarith [sq (a := true) (b := true) (a' := true) (b' := false) (Or.inl rfl),
    sq (a := true) (b := false) (a' := false) (b' := false) (Or.inr rfl),
    sq (a := false) (b := false) (a' := false) (b' := true) (Or.inl rfl),
    sq (a := false) (b := true) (a' := true) (b' := true) (Or.inr rfl),
    sq_nonneg (F.d (corner_pair m true true) (corner_pair m false false)
      - F.d (corner_pair m true false) (corner_pair m false true))]

end weierstrass_curve_lattice_embedding.field_bridge_data

end entropy_decomposition_determinant
