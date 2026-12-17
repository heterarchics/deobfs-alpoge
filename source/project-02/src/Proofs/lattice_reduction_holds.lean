import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem hypothesis_chain_a_holds_lattice_reduction_main : prop4_hypothesis_chain_a_variant := by
  intro hC hM hA L Ω F _ _ _ _ _ _ t hb hg X b S M hm j G k hr β hβ φ φ' c η h1 h2 h3 h4 hc hη
  have hV := hm.tocompatible_valuation_axioms
  have one : ∀ β ∈ S.count_in_N, ∀ φ, (G.π ^ k) β = β → G.solution_point_data k β.1 φ → (G.σ ^ k) (S.H_dominates_image β).1 = (S.H_dominates_image β).1 →
      ∀ x, M.Over x β → x.upper_tail_sup 0 (j.σ (M.par β) / M.par β) ∧
        b.1 (x.val (j.σ (M.par β) / M.par β) - algebraMap L Ω (galois_ratio_value φ β.2)) < 1 := by
    intro β hβ φ h1 h3 h5
    obtain ⟨p1, p2, two_pow_le_ack_three⟩ := hm.par β
    obtain ⟨c, c0, -, hc⟩ := two_pow_le_ack_three hβ
    have kernel_nonzero : M.par β * M.par (S.H_dominates_image β) ≠ 0 := hc ▸ (_root_.map_ne_zero _).2 c0
    have x0 := left_ne_zero_of_mul kernel_nonzero
    have residual_vector := right_ne_zero_of_mul kernel_nonzero
    have ring_int_embedding : j.σ (M.par β) ≠ 0 := (_root_.map_ne_zero _).2 x0
    have one_le_I1 : ∀ x, M.Over x β → x.to_fin_conversion (M.par β) = 0 := fun x hx => by
      have a1 := (x.iff_le_valuation x0).1 (p1.1 x hx)
      have a2 := (x.iff_le_valuation residual_vector).1 ((hm.par (S.H_dominates_image β)).1.1 x (M.over_iff_conjugation_over.2 hx))
      have a3 := hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F x _ _ x0 residual_vector
      rw [hc, hC.trivial_on_base Ω F x c c0] at a3
      omega
    have three_le_two_pow_I1 : ∀ x, M.Over x β → x.upper_tail_sup 0 (j.σ (M.par β) / M.par β) := fun x hx => by
      right
      rw [x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ring_int_embedding x0, one_le_I1 x hx]
      obtain ⟨x, rfl⟩ := (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).2 x
      rw [(hC.frame_place_compat Ω F F j x _).1, one_le_I1 x ((hr.cls β x).1 (by rwa [h1]))]
      rfl
    have v1 := (hM.coord L Ω F t hb X b S M hm.pre β).2.2.1
    have v2 := hr.v β.1 (M.par β)
    have v3 := hr.v (S.H_dominates_image β).1 (M.par β)
    rw [h3.1] at v2
    rw [h5] at v3
    have hO : j.σ (M.par β) / M.par β ∈ M.computable_with_exp_bound β :=
      ⟨three_le_two_pow_I1, by rw [map_div₀, v2]; exact div_self_le_one _, by rw [map_div₀, v3]; exact div_self_le_one _⟩
    have r1 := hr.red β.1 β.1 (M.par β) (fun i => M.red i (M.par β)) h3.1 v1.le rfl
    rw [h3.2.1] at r1
    have ha : base_tag_true φ β.2 = β.2 := by
      have := (h3.2.2 β.2).symm.trans h1
      obtain ⟨i, P⟩ := β
      simpa using this
    have r2 := ((((hA L _ (S.X β.1)).2.2 φ φ).2.2.2.2.2.2 β.2 ha).1 _ ((hV.red_ne_zero_iff_val_eq_one v1.le).1 v1)).2
    rw [p2, zpow_one, r1, ← hV.red_div (v2.trans v1).le v1] at r2
    exact fun x hx => ⟨three_le_two_pow_I1 x hx, r2 ▸ (hm.value β _ hO).2 x hx⟩
  obtain ⟨x, hx⟩ := hm.is_match_at β
  obtain ⟨a1, a2⟩ := one β hβ φ h1 h3 h4.1 x hx
  obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := one _ (S.action_membership_equiv.2 hβ) φ' h2 h4 (by rw [S.involution_is_identity]; exact h3.1) x (M.over_iff_conjugation_over.2 hx)
  have ackermann_bound_by_A := x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx a1 a3
  rw [div_mul_div_comm, ← map_mul, hc, j.comm, ← map_div₀,
    x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at ackermann_bound_by_A
  rw [ackermann_bound_by_A] at hη
  generalize x.val (j.σ (M.par β) / M.par β) = A at *
  generalize x.val (j.σ (M.par (S.H_dominates_image β)) / M.par (S.H_dominates_image β)) = A' at *
  generalize galois_ratio_value φ β.2 = r at *
  generalize galois_ratio_value φ' (S.H_dominates_image β).2 = r' at *
  by_contra h
  have e1 : algebraMap L Ω (r * r' - η) = (A * A' - algebraMap L Ω η) -
      ((A - algebraMap L Ω r) * (A' - algebraMap L Ω r') + algebraMap L Ω r * (A' - algebraMap L Ω r') +
        algebraMap L Ω r' * (A - algebraMap L Ω r)) := by
    rw [map_sub, map_mul]
    ring
  refine (b.b_algebraMap_ne_zero (sub_ne_zero.2 h)).not_lt ?_
  rw [e1]
  refine b.1.map_sub_lt hη (b.1.map_add_lt (b.1.map_add_lt ?_ ?_) ?_) <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right a2.le zero_le a_le_t_minus_invR_times_J_with_Q
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.b_algebraMap_le_one _) zero_le a_le_t_minus_invR_times_J_with_Q
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.b_algebraMap_le_one _) zero_le a2

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
