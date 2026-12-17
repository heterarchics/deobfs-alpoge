module
public import Proofs.zmod_lift_encoding
public import Proofs.mixed_radix_surjection
public import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {p n H N' : ℕ} {v : ℤ}

theorem nonneg_of_some_function_additive_combinatorics_sieve (x : coordinate_type H N') : 0 ≤ linear_combination_first_second x := by
  unfold linear_combination_first_second first_coordinate second_coordinate_additive_combinatorics_sieve
  positivity

theorem nonneg_sum_with_H_times_other (x : coordinate_type H N') : 0 ≤ linear_combination_first_second x + H * difference_of_second_and_third_coordinates x := by
  have e : linear_combination_first_second x + H * difference_of_second_and_third_coordinates x = first_coordinate x + H * third_coordinate x := by unfold linear_combination_first_second difference_of_second_and_third_coordinates; ring
  rw [e]
  unfold first_coordinate third_coordinate
  positivity

theorem abs_product_bound_additive_combinatorics_sieve (hN : 2 ≤ N') {w : ℤ} {K : ℕ} (hw : |w| ≤ K) (x : coordinate_type H N') :
    |w * difference_of_second_and_third_coordinates x| ≤ ((K * N' : ℕ) : ℤ) := by
  obtain ⟨a0, a1⟩ := second_coord_bounded (H := H) hN x
  obtain ⟨index_three, bound_iterated⟩ := third_coord_bounded (H := H) hN x
  have hY : |difference_of_second_and_third_coordinates x| ≤ N' := by
    unfold difference_of_second_and_third_coordinates
    rw [abs_le]
    constructor <;> omega
  rw [abs_mul]
  push_cast
  exact mul_le_mul hw hY (abs_nonneg _) (by positivity)

theorem density_bound_split_interval (hH : 2 ≤ H) (hN : 2 ≤ N') (K M : ℕ) :
    probability_x (fun o => weighted_index_function_def H N' o < K ∨ (M : ℤ) ≤ weighted_index_function_def H N' o) ≤
      ((K + (H * N' - M) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) := by
  classical
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨X, hX, h_x_le_u⟩ := mixed_radix_surjective hH hN
  have e : (fun o => weighted_index_function_def H N' o < K ∨ (M : ℤ) ≤ weighted_index_function_def H N' o) =
      fun o => (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val) (X o) := by
    funext o
    rw [← h_x_le_u]
    simp only [inv_apply_2]
    apply propext
    omega
  rw [e, independent_family_measure.probability_of_preimage hX (fun x : ZMod (H * N') => x.val < K ∨ M ≤ x.val)]
  unfold holomorphic_function.probability_x
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by convert card_filter_val_bound (N := H * N') K M)

theorem density_shift_invariance (hH : 2 ≤ H) (hN : 2 ≤ N') (P : ℤ → Prop) :
    probability_x (fun o => P (weighted_index_function_def H N' o + H * difference_index_function_def N' o)) = probability_x (fun o => P (weighted_index_function_def H N' o)) := by
  have : NeZero (H * N') := ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega))⟩
  obtain ⟨g, hg, -⟩ := group_element_shift_property hH hN
  obtain ⟨X, hX, h_x_le_u⟩ := mixed_radix_surjective hH hN
  have hloc : Loc (fun o => P (weighted_index_function_def H N' o)) := by
    rw [← h_x_le_u]
    exact hX.1.comp (fun x : ZMod (H * N') => P ((x.val : ℕ) : ℤ))
  rw [← prob_action_invariant g hloc]
  have e : ∀ o, weighted_index_function_def H N' o + H * difference_index_function_def N' o = weighted_index_function_def H N' (g.1.symm o) := fun o => (congrFun hg o).symm
  simp only [e]
  rfl

theorem exceptional_set_density_bound_additive_combinatorics_sieve_3 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') {H' : ℕ} (boolean_component_weight : |v| ≤ H')
    (hv' : |v + p - H| ≤ 2 * H') :
    probability_x (fun o => ¬ valid_range_condition p n H N' v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)) ≤
      6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
  have hQ : 0 < p ^ (n + 1) := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  have h_val_integrality : H * N' < H * N' / p ^ (n + 1) * p ^ (n + 1) + p ^ (n + 1) := Nat.lt_div_mul_add hQ
  have global_presentation_existence_conjecture_trivial : |v + p - H| ≤ ((2 * H' : ℕ) : ℤ) := by push_cast; exact hv'
  have bound_iterated : probability_x (fun o => ¬ (0 ≤ shifted_component_additive_combinatorics_sieve v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) ∧
      shifted_component_additive_combinatorics_sieve v (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 ?_)
      (density_bound_split_interval hH hN (H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))
    intro o ho
    rw [first_coord_via_embedding hH hN o]
    have hw := abs_le.mp (abs_product_bound_additive_combinatorics_sieve hN boolean_component_weight (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o))
    have hU := nonneg_of_some_function_additive_combinatorics_sieve (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)
    unfold shifted_component_additive_combinatorics_sieve at ho
    generalize v * difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) = w at ho hw
    generalize linear_combination_first_second (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) = U at ho hw hU ⊢
    generalize H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  have k_leq_R_bound : probability_x (fun o => ¬ (0 ≤ shifted_component_additive_combinatorics_sieve (v + p) (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) ∧
      shifted_component_additive_combinatorics_sieve (v + p) (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ))) ≤
      ((2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by
    have hs := density_shift_invariance hH hN (fun u : ℤ => u < ((2 * H' * N' : ℕ) : ℤ) ∨
      ((H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N' : ℕ) : ℤ) ≤ u)
    refine le_trans (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 ?_) (hs.trans_le
      (density_bound_split_interval hH hN (2 * H' * N') (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N')))
    intro o ho
    rw [first_coord_via_embedding hH hN o, third_coord_via_embedding (H := H) hN o]
    have e : shifted_component_additive_combinatorics_sieve (v + p) (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) = (linear_combination_first_second (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) +
        H * difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)) + (v + p - H) * difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) := by
      unfold shifted_component_additive_combinatorics_sieve
      ring
    rw [e] at ho
    have hw := abs_le.mp (abs_product_bound_additive_combinatorics_sieve hN global_presentation_existence_conjecture_trivial (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o))
    have hU := nonneg_sum_with_H_times_other (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o)
    generalize (v + p - H) * difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) = w at ho hw
    generalize linear_combination_first_second (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) + H * difference_of_second_and_third_coordinates (coordinate_projection_probabilistic_independence_bounds (index_finset_additive_combinatorics_sieve H N') o) = U at ho hw hU ⊢
    generalize 2 * H' * N' = K at ho hw ⊢
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at ho hw ⊢
    omega
  refine le_trans (modular_update_probability.measure_subadditivity_union ?_) ((add_le_add bound_iterated k_leq_R_bound).trans ?_)
  · intro o h1 h2 h3
    exact h3 ⟨(not_not.mp h1).1, (not_not.mp h1).2, (not_not.mp h2).1, (not_not.mp h2).2⟩
  have valuation_bound_submodule_2 : (0 : ℝ) < ((H * N' : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have ha : (H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) ≤
      6 * (H' * N') + 2 * p ^ (n + 1) := by
    rw [show 2 * H' * N' = 2 * (H' * N') by ring]
    generalize H' * N' = K
    generalize H * N' / p ^ (n + 1) * p ^ (n + 1) = C at h_val_integrality ⊢
    generalize H * N' = N at h_val_integrality ⊢
    generalize p ^ (n + 1) = Q at h_val_integrality ⊢
    omega
  have h_alg_indep_apply : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have h_n_pos_2 : (N' : ℝ) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by omega)
  calc _ = (((H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - H' * N'))) +
      (2 * H' * N' + (H * N' - (H * N' / p ^ (n + 1) * p ^ (n + 1) - 2 * H' * N'))) : ℕ) : ℝ) /
        ((H * N' : ℕ) : ℝ) := by rw [← add_div, ← Nat.cast_add]
    _ ≤ ((6 * (H' * N') + 2 * p ^ (n + 1) : ℕ) : ℝ) / ((H * N' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast ha) valuation_bound_submodule_2.le
    _ = 6 * (H' : ℝ) / H + 2 * (p : ℝ) ^ (n + 1) / (H * N') := by
        push_cast
        field_simp

end additive_combinatorics_sieve
