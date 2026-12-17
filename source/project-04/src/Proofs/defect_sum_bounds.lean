module

public import Proofs.embed_pair_grid_bounds
public import Proofs.entropy_valuation_growth

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects

theorem fin_sum_reindex_grid_point_approximation_defects {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have log_height_division_bound : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [log_height_division_bound, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P) {g m h : ℕ} {κ : ℝ} (ι : bounded_by_Q m → P) (Φ : euclidean_plane → P)

def noncontracting_embedding : Prop :=
  ∀ a a' : euclidean_plane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def witt_congruence_pair (κ : ℝ) : Prop := ∀ a : euclidean_plane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (pair_to_l2_point p)| ≤ κ

noncomputable def defect_quantity (s : transcendence_data_transcendence_height_bounds_2 (2 * m * h)) (l : augmented_label) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (map_fin2_to_l2_point s)) (ι (target (stab_sup_pi s) l)) - F.d (Φ (map_edge_to_l2_point (expand_pair_to_triple s l))) (ι (target (stab_sup_pi s) l)))

variable {F Φ}

theorem noncontracting_embedding.defect_bounded_by_inverse_g (hΦ : noncontracting_embedding F Φ) (s : transcendence_data_transcendence_height_bounds_2 g) (l : augmented_label) :
    F.d (Φ (map_fin2_to_l2_point s)) (Φ (map_edge_to_l2_point (expand_pair_to_triple s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (map_to_l2_point_abs_bound_instance s) (map_edge_to_l2_point_abs_bound_instance _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [as_of_midpoints s i, of_grid_point_approximation_defects, embed_pair_l1_difference]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mid_minus_grid_point, abs_of_nonneg hg]
  · simp only [ite_true, mid_minus_next_grid_point, abs_neg, abs_of_nonneg hg]

theorem noncontracting_embedding.defect_upper_bound (hΦ : noncontracting_embedding F Φ) (s : transcendence_data_transcendence_height_bounds_2 (2 * m * h)) (i : Fin 2) (b : Bool) :
    defect_quantity F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (frame_point_map i (grid_point (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (stab_sup_pi s) (i, b))) -
        F.d (Φ (frame_point_map i (grid_point (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (stab_sup_pi s) (i, b)))) := by
  have h₁ := F.d_triangle_ineq (Φ (map_edge_to_l2_point (expand_pair_to_triple s (i, !b)))) (Φ (map_fin2_to_l2_point s)) (ι (target (stab_sup_pi s) (i, b)))
  have h₂ := hΦ.defect_bounded_by_inverse_g s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.d_symm] at h₂
  rw [defect_quantity]
  rw [of_grid_point_approximation_defects] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem noncontracting_embedding.defect_sum_bound (hΦ : noncontracting_embedding F Φ) (hι : witt_congruence_pair F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, defect_quantity F ι Φ (product_construction_with_shift i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (frame_point_map i (grid_point (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (product_construction_with_shift i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := distance_difference_lower_bound_m_ge_2 hm i b a r
    have h₁ := abs_le.1 (hι _ (embed_pair_bounded_by_two i (grid_point_bounded (Nat.mul_le_mul_right h a.2.le)) (mid_bounded r))
      (target (product_construction_with_shift i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (embed_pair_bounded_by_two i (grid_point_bounded (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (mid_bounded r)) (target (product_construction_with_shift i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, defect_quantity F ι Φ (product_construction_with_shift i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [pair_update_at_index, pair_update_at_other_index, pair_update_commutes_with_divNat] using hΦ.defect_upper_bound ι (product_construction_with_shift i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, fin_sum_reindex_grid_point_approximation_defects, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem noncontracting_embedding.double_defect_sum_bound (hΦ : noncontracting_embedding F Φ) (hι : witt_congruence_pair F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : transcendence_data_transcendence_height_bounds_2 (2 * m * h), ∑ l, defect_quantity F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_decompose_by_pair_update l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.defect_sum_bound hι hm l.1 l.2 r).trans_eq (by simp)

theorem witt_congruence_pair.iota_distance_near_one (hι : witt_congruence_pair F ι Φ κ) (s : transcendence_data_transcendence_height_bounds_2 (2 * m * h)) (l : augmented_label) :
    |F.d (Φ (map_fin2_to_l2_point s)) (ι (target (stab_sup_pi s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (map_to_l2_point_abs_bound_instance s) _) (dist_target_bound s l))

theorem witt_congruence_pair.iota_distance_upper_bound (hι : witt_congruence_pair F ι Φ κ) (e : weighted_family (2 * m * h)) :
    F.d (Φ (map_edge_to_l2_point (contract_triple_to_pair e))) (ι (inverse_index_map (edge_div_nat_map e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (map_edge_to_l2_point_abs_bound_instance (contract_triple_to_pair e)) (inverse_index_map (edge_div_nat_map e)))).2
  linarith [dist_bound_grid_point_approximation_defects e]

end entropy_decomposition_determinant.weierstrass_curve_lattice_embedding.grid_point_approximation_defects
