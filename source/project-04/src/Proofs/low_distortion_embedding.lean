module

public import Proofs.decomposition_size_bound
public import Proofs.weighted_cut_and_ceil_exp

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds
open weierstrass_curve_lattice_embedding

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u : ℕ}

noncomputable abbrev off_diagonal_pairwise_distance_sum (pos : Λ → euclidean_plane) (u : ℕ) :=
  lift_monotone_x (univ : Finset Λ).offDiag (fun e => dist (pos e.1) (pos e.2)) u

def low_distortion_embedding_property (pos : Λ → euclidean_plane) (hm : weighted_family κ → Λ) (h : ℕ) : Prop :=
  ∀ load : transcendence_data_transcendence_height_bounds_2 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : joint_entropy_with_auxiliary (κ * h) → Λ,
    ∑ s, ∑ i, load s i * dist (pos (π (expand_pair_to_triple s (four_element_lookup i false)))) (pos (π (expand_pair_to_triple s (four_element_lookup i true)))) ≤
      √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
    ∀ e, dist (pos (π (contract_triple_to_pair e))) (pos (hm (edge_div_nat_map e))) ≤ 3

theorem embedding_lower_bound_on_separation [Nontrivial Λ] {pos : Λ → euclidean_plane} (hpos : Function.Injective pos) {hm : weighted_family κ → Λ}
    (co_intertwining : low_distortion_embedding_property pos hm h) {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (R : transcendence_data_transcendence_height_bounds_2 (κ * h) → (augmented_label → Q) → ℚ) (sz : transcendence_data_transcendence_height_bounds_2 (κ * h) → Fin 4 → ℕ) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ s i, 0 < sz s i) {H : ℝ}
    (hR : ∀ s, bounded_approximation_entropy_decomposition_determinant H (R s) (edge_indicator four_element_lookup fun i => Fin (sz s i))) (hu : 0 < u) {m : ℕ}
    (hlen : √2 / (2 * h) * ∑ s, ∑ i, Real.log (sz s i) + 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) +
      u * #(univ : Finset Λ).offDiag ≤ u * m) :
    bounded_approximation_entropy_decomposition_determinant (H ^ (κ * h) ^ 2) (push (hm ∘ edge_div_nat_map) (tensor_product_sum R)) (power_2 m (off_diagonal_pairwise_distance_sum pos u)) := by
  obtain ⟨π, opaque_X_property_from_group_data, multi_index_state_construction⟩ := co_intertwining (fun s i => Real.log (sz s i)) fun s i => Real.log_natCast_nonneg _
  refine (push_forward_size_bound R sz log_height_upper_bound_height_bounds_and_monotonicity hR π (hm ∘ edge_div_nat_map)).bounded_approx_right_compose ?_
  have kernel_nonzero : ∀ w : transcendence_data_transcendence_height_bounds_2 (κ * h) × Fin 4 ⊕ weighted_family (κ * h),
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | w)
    · exact ⟨⟨0, log_height_upper_bound_height_bounds_and_monotonicity _ _⟩⟩
    · exact ⟨⟨0, Fintype.card_pos⟩⟩
  set en : transcendence_data_transcendence_height_bounds_2 (κ * h) × Fin 4 ⊕ weighted_family (κ * h) → Bool → Λ :=
    Sum.elim (fun w b => π (expand_pair_to_triple w.1 (four_element_lookup w.2 b))) fun e b => cond b ((hm ∘ edge_div_nat_map) e) (π (contract_triple_to_pair e)) with lift_zeros_mod_nilpotent
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Λ
  refine main_probabilistic_flow_existence en _ (fun w => dist (pos (en w false)) (pos (en w true)))
    ⟨(p, q), by simp [hpq]⟩ (by exact_mod_cast hu) (fun e he => dist_pos.2 (hpos.ne (mem_offDiag.1 he).2.2))
    (fun _ => dist_nonneg) (fun w => ?_) (le_trans ?_ hlen)
  · by_cases hw : en w false = en w true
    · exact Or.inl hw
    · exact Or.inr ⟨by simp [hw], le_rfl⟩
  · simp only [Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [lift_zeros_mod_nilpotent, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, Function.comp]
    gcongr
    · simpa only [mul_comm] using opaque_X_property_from_group_data
    · have hQ : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
      calc _ ≤ ∑ _e : weighted_family (κ * h), 3 * Real.log (Fintype.card Q) :=
            sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (multi_index_state_construction e) hQ
        _ = 4 * (κ * h) * (3 * Real.log (Fintype.card Q)) := by
            have hc : (Fintype.card (weighted_family (κ * h)) : ℝ) = 4 * (κ * h) := by simp; ring
            rw [sum_const, card_univ, nsmul_eq_mul, hc]

theorem sum_weighted_bound {g J : ℕ} (hu : 300 ≤ u) (j_squared_eq_neg_one : 0 < J) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    {τ : Fin 1 → full_structural_bundle_height_bound_conjectures_3 g k} (hτ : τ ∈ eval_with_bound g k 1 (k * g ^ 2 / 100 + 1) (k * g ^ 2 / 100 + 1))
    (x : transcendence_data_transcendence_height_bounds_2 g → ℝ) (hx : ∀ s, x s ≤ (2 * u * k + 2 * u * (k - (τ 0 s 0 : ℕ)) + 3 * k) * Real.log 2 +
      3 * k * Real.log J) : ∑ s, x s ≤ 208 / 100 * u * (k * g ^ 2) * Real.log 2 := by
  have q_times_H1_times_exp_le_H1_pi : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  simp only [eval_with_bound, mem_filter, mem_univ, true_and, Fin.sum_univ_three, univ_unique, sum_singleton,
    Fin.default_eq_zero] at hτ
  obtain ⟨hsum, h2, h1⟩ := hτ
  have nonvanishing_log_representation : Real.log J ≤ 1 / 100 * u * Real.log 2 := by
    rw [← Real.log_rpow two_pos]; exact Real.log_le_log (by exact_mod_cast j_squared_eq_neg_one) left_kernel_of_one_minus_eps
  have h_prod_bound : 100 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) ≤ 2 * (k * g ^ 2) := by
    have e : ∀ s, (k : ℝ) - (τ 0 s 0 : ℕ) = (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) := fun s => by
      have : (((τ 0 s 0 : ℕ) + (τ 0 s 1 : ℕ) + (τ 0 s 2 : ℕ) : ℕ) : ℝ) = k := by rw [hsum 0 s]
      push_cast at this; linarith
    have : 100 * (∑ s, (τ 0 s 1 : ℕ) + ∑ s, (τ 0 s 2 : ℕ)) ≤ 2 * (k * g ^ 2) := by omega
    simp only [e, sum_add_distrib]
    exact_mod_cast this
  have hN : (0 : ℝ) ≤ k * g ^ 2 := by positivity
  calc ∑ s, x s ≤ ∑ s, (((2 * u * k + 3 * k + 3 / 100 * u * k) * Real.log 2) +
        2 * u * Real.log 2 * ((k : ℝ) - (τ 0 s 0 : ℕ))) := by
        refine sum_le_sum fun s _ => (hx s).trans ?_
        have := mul_le_mul_of_nonneg_left nonvanishing_log_representation (show (0 : ℝ) ≤ 3 * k by positivity)
        linarith
    _ = (2 * u + 3 + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * ∑ s, ((k : ℝ) - (τ 0 s 0 : ℕ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp [- sum_sub_distrib]; ring
    _ ≤ (2 * u + 1 / 100 * u + 3 / 100 * u) * (k * g ^ 2) * Real.log 2 +
        2 * u * Real.log 2 * (2 / 100 * (k * g ^ 2)) := by gcongr <;> linarith
    _ = _ := by ring

end entropy_decomposition_determinant.approximation_lower_bounds.embedding_distortion_bounds
