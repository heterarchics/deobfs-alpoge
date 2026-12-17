module

public import Proofs.decomposable_function_bounds
public import Proofs.weighted_cut_function

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds
open weierstrass_curve_lattice_embedding

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev off_diagonal_pairwise_distance_sum (pos : Λ → grid_pair) (u : ℕ) :=
  lift_is_valuation (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def routing_with_bounded_edges (pos : Λ → grid_pair) (hm : weighted_family κ → Λ) (h : ℕ) : Prop :=
  ∀ load : dense_embedding_data (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : joint_entropy_with_auxiliary (κ * h) → Λ,
    ∑ s, ∑ i, load s i *
        dist (pos (π (expand_pair_to_triple s (four_element_lookup i false)))) (pos (π (expand_pair_to_triple s (four_element_lookup i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (contract_triple_to_pair e))) (pos (hm (edge_div_nat_map e))) ≤ 3

theorem routing_implies_covering [Nontrivial Λ] {pos : Λ → grid_pair} (hpos : Function.Injective pos)
    {hm : weighted_family κ → Λ} (co_intertwining : routing_with_bounded_edges pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : dense_embedding_data (κ * h) → (augmented_label → Q) → ℚ) (sz : dense_embedding_data (κ * h) → Fin 4 → ℕ) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, bounded_approximation_entropy_decomposition_determinant H (R s) (edge_indicator four_element_lookup fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) +
      4 * (κ * h) * (3 * Real.log (Fintype.card Q)) + u * #(univ : Finset Λ).offDiag ≤ u * m) :
    bounded_approximation_entropy_decomposition_determinant (H ^ (κ * h) ^ 2) (push (hm ∘ edge_div_nat_map) (tensor_product_sum R)) (nat_poly_bound_growth_bound_predicates m (off_diagonal_pairwise_distance_sum pos u)) := by
  obtain ⟨π, hπ, h_valuation_eq_4⟩ := co_intertwining (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  have : ∀ w : dense_embedding_data (κ * h) × Fin 4 ⊕ weighted_family (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | e)
    exacts [⟨⟨0, log_height_upper_bound_height_bounds_and_monotonicity _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  have hab (a b : Λ) : a = b ∨ (a, b) ∈ (univ : Finset Λ).offDiag ∧
      dist (pos (a, b).1) (pos (a, b).2) ≤ dist (pos a) (pos b) :=
    (eq_or_ne a b).imp_right fun h => ⟨by simpa using h, le_rfl⟩
  refine (push_forward_bound R sz log_height_upper_bound_height_bounds_and_monotonicity hR π (hm ∘ edge_div_nat_map)).target_weakening (existence_of_covering_structure _ _
    (Sum.elim (fun w => dist (pos (π (expand_pair_to_triple w.1 (four_element_lookup w.2 false))))
      (pos (π (expand_pair_to_triple w.1 (four_element_lookup w.2 true)))))
      fun e => dist (pos (π (contract_triple_to_pair e))) (pos (hm (edge_div_nat_map e))))
    ?_ (by exact_mod_cast hu) ?_ (by rintro (w | e) <;> exact dist_nonneg)
    (by rintro (w | e) <;> exact hab _ _) ?_)
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Λ
    exact ⟨(a, b), by simpa using hab⟩
  · rintro ⟨a, b⟩ he
    exact dist_pos.2 (hpos.ne (by simpa using he))
  · refine le_trans (add_le_add ?_ le_rfl) hlen
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    refine add_le_add ((sum_le_sum fun s _ => sum_le_sum fun i _ => ?_).trans hπ) ?_
    · show dist (pos (π (expand_pair_to_triple s (four_element_lookup i false)))) (pos (π (expand_pair_to_triple s (four_element_lookup i true)))) *
        Real.log (Fintype.card (Fin (sz s i))) ≤ Real.log (sz s i) * _
      rw [Fintype.card_fin, mul_comm]
    · refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h_valuation_eq_4 e)
        (Real.log_natCast_nonneg _)).trans_eq ?_
      show ∑ _ : weighted_family (κ * h), 3 * Real.log (Fintype.card (Fin (Fintype.card Q))) = _
      simp only [Fintype.card_fin, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast; ring

theorem K_bound {g J : ℕ} (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → graph_size_condition g k} (hτ : τ ∈ phi_from_scaled g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : dense_embedding_data g → ℝ)
    (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  simp only [phi_from_scaled, Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one] at hτ
  obtain ⟨hs, h2, h1⟩ := hτ
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ' : Real.log J ≤ u / 100 * Real.log 2 := by
    refine (Real.log_le_log (by exact_mod_cast j_squared_eq_neg_one) left_kernel_of_one_minus_eps).trans_eq ?_
    rw [Real.log_rpow two_pos]; ring
  have hD : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ) ≤ 2 * (k * g ^ 2) := by
    have : 100 * ∑ s, ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by
      rw [sum_add_distrib]; generalize k * g ^ 2 = a at *; omega
    exact_mod_cast this
  calc ∑ s, x s ≤ ∑ s, ((2 * u * k + 3 * k) * Real.log 2 + 3 * k * Real.log J +
        2 * u * Real.log 2 * ((τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℝ)) := by
        refine sum_le_sum fun s _ => (hx s).trans_eq ?_
        have := hs 0 s
        simp only [Fin.sum_univ_three] at this
        rw [show (k : ℝ) = (τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) by
          exact_mod_cast this.symm]
        ring
    _ ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
      nlinarith [mul_le_mul_of_nonneg_left hJ' (by positivity : (0 : ℝ) ≤ (g : ℝ) ^ 2 * (3 * k)),
        mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ u * Real.log 2),
        mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ k * g ^ 2 * Real.log 2)]

end entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds
