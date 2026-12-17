module

public import Proofs.l2_embedding_distance_bounds
public import Proofs.flow_val_entropy_growth

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects

theorem fin_mul_sum_reindexing {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P) {g m h : ℕ} {κ : ℝ} (ι : Parameters m → P) (Φ : euclidean_plane → P)

def noncontracting_embedding : Prop :=
  ∀ a a' : euclidean_plane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def corner_distance_structure (κ : ℝ) : Prop :=
  ∀ a : euclidean_plane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (pair_to_l2_point p)| ≤ κ

noncomputable def defect_term_definition (s : dense_embedding_data (2 * m * h)) (l : augmented_label) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (map_fin2_to_l2_point s)) (ι (target (div_nat_map s) l)) -
      F.d (Φ (map_edge_to_l2_point (expand_pair_to_triple s l))) (ι (target (div_nat_map s) l)))

variable {F Φ}

theorem noncontracting_embedding.embedding_distance_bound_grid_point_approximation_defects (hΦ : noncontracting_embedding F Φ) (s : dense_embedding_data g) (l : augmented_label) :
    F.d (Φ (map_fin2_to_l2_point s)) (Φ (map_edge_to_l2_point (expand_pair_to_triple s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (l2_point_map_bounded_by_two s) (edge_component_bounded_by_two _)).trans_eq ?_
  rw [midpoint_decomposition_formula s i, flip_update_l2_point_formula, embed_pair_l1_difference]
  cases b <;> simp [mid_minus_eq_inv_g, mid_minus_succ_eq_neg_inv_g]

theorem noncontracting_embedding.cost_function_difference_bound (hΦ : noncontracting_embedding F Φ) (s : dense_embedding_data (2 * m * h)) (i : Fin 2) (b : Bool) :
    defect_term_definition F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (def_height_bounds_and_constructions_3 i (grid_point (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (div_nat_map s) (i, b))) -
        F.d (Φ (def_height_bounds_and_constructions_3 i (grid_point (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (div_nat_map s) (i, b)))) := by
  have k (b' : Bool) := (F.distance_triangle_inequality_entropy_valuation_growth _ (Φ (map_fin2_to_l2_point s)) (ι (target (div_nat_map s) (i, b)))).trans
    (add_le_add ((F.distance_symmetric_cone_color_count _ _).trans_le (hΦ.embedding_distance_bound_grid_point_approximation_defects s (i, b'))) le_rfl)
  have drop_first_var_aeval := k false
  have ceiling_quotient_formula := k true
  unfold defect_term_definition
  cases b <;> simp only [flip_update_l2_point_formula, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at drop_first_var_aeval ceiling_quotient_formula ⊢ <;>
    linarith

variable {ι}

theorem noncontracting_embedding.cost_sum_over_fiber_bound (hΦ : noncontracting_embedding F Φ) (hι : corner_distance_structure F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, defect_term_definition F ι Φ (constructed_extension_data i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (def_height_bounds_and_constructions_3 i (grid_point (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (constructed_extension_data i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : defect_term_definition F ι Φ (constructed_extension_data i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [diag_eq_id, pair_update_at_other_index, commutes_divNat] using hΦ.cost_function_difference_bound ι (constructed_extension_data i x r) i b
  have fin_indexed_claim (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := dist_difference_lower_bound hm i b a r
    have galois_topology_filter {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (map_bounded_by_two i (bounded_by_two_grid_point_approximation_defects hn) (mid_bounded_by_two r)) (target (constructed_extension_data i a r.divNat) (i, b))
    have n0 := galois_topology_filter (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := galois_topology_filter (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, fin_mul_sum_reindexing, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => fin_indexed_claim a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have eval_rename_sum_inr_eq_aeval_map : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

theorem noncontracting_embedding.cost_double_sum_bound (hΦ : noncontracting_embedding F Φ) (hι : corner_distance_structure F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : dense_embedding_data (2 * m * h), ∑ l, defect_term_definition F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sum_decomposition_over_fin2 i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.cost_sum_over_fiber_bound hι hm i b r).trans_eq (by simp)

theorem corner_distance_structure.target_distance_approximation (hι : corner_distance_structure F ι Φ κ) (s : dense_embedding_data (2 * m * h)) (l : augmented_label) :
    |F.d (Φ (map_fin2_to_l2_point s)) (ι (target (div_nat_map s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (l2_point_map_bounded_by_two s) _) (target_point_distance_approximately_one s l))

theorem corner_distance_structure.edge_distance_bound (hι : corner_distance_structure F ι Φ κ) (e : weighted_family (2 * m * h)) :
    F.d (Φ (map_edge_to_l2_point (contract_triple_to_pair e))) (ι (inverse_index_map (reduce_scale e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (edge_component_bounded_by_two (contract_triple_to_pair e)) (inverse_index_map (reduce_scale e)))).1
  linarith [contracted_and_scaled_edge_points_close e]

end entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects
