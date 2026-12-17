module
public import Proofs.bounded_index_compression
public import Proofs.scaled_threshold_indicator_defs
public import Proofs.index_compression_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve spectral_character_approximation.subexponential_matrix spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open Classical

theorem scale_invariance_bounded_index_compression {h η β : ℝ} {r : ℕ} (hh : 0 < h) (l : ℕ) : exponential_nilpotent h η β r l = exponential_nilpotent 1 η β r l :=
  scale_h_bounded_index_compression_3 hh η β r l

theorem bounded_by_r_bounded_index_compression (η β : ℝ) (r h₀ : ℕ) (x : Fin (ceiling_step_count β r + 1) × Fin (2 ^ h₀)) (k : ℤ) :
    count_valid_indices η β r h₀ x k ≤ r := by
  unfold count_valid_indices
  exact (Finset.card_filter_le _ _).trans (Finset.card_range r).le

theorem count_bounded_by_r (η β : ℝ) (r h₀ : ℕ) {Φ : Type} (α : product_with_bounded_index Φ β r h₀) (k : ℤ) :
    count_from_product_element η β r h₀ α k ≤ r :=
  bounded_by_r_bounded_index_compression η β r h₀ α.2.1 k

theorem eval_composition_identity_bounded_index_compression {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (φ : Φ)
    (i : Fin (r + 1))
    (x : bounded_index_subtype β r h₀) :
    binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      wrapped_shifted_frequency_grid r (count_from_product_element η β r h₀) (reverse_index_pairing φ i x) :=
  equals_bounded_index_compression hh (by linarith) φ i x

theorem holds_for_count {η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) :
    parameter_conditions η (count_from_product_element η β r h₀ (Φ := Φ)) := by
  intro ℓ k kernel_nonzero_2
  obtain ⟨h1, h2⟩ := exp_bounds_under hβ' (nonzero_index_implies kernel_nonzero_2)
  exact ⟨exp_gt_one_implies_nonneg_k hη (by norm_num at h1; linarith), by norm_num at h2 ⊢; linarith⟩

theorem for_small_eta {η : ℝ} {r h₀ : ℕ} {Φ : Type} (hη : 0 < η) (eta_bound : η ≤ 1 / 10 ^ 4) (hr : 1 ≤ r) :
    major_minor_arc_condition (1 / 500) r η (count_from_product_element η (1 / 20) r h₀ (Φ := Φ)) := by
  refine ⟨fun ℓ k from_membership transfer_prop_a => ?_, fun ℓ k kernel_nonzero_2 => exp_bounds_under (by norm_num) (nonzero_index_implies kernel_nonzero_2)⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : ((ℓ.2.1.1 : ℕ) : ℝ) ≤ 3 * r := by
    have := ℓ.2.2.1
    have hR : ((ceiling_step_count (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [at_one_twentieth]; push_cast; ring
    linarith
  have hlv : ((ℓ.2.1.2 : ℕ) : ℝ) + 1 ≤ 2 ^ h₀ / 1400 := by
    have := ℓ.2.2.2
    linarith
  have hsub : Finset.range ⌈(r : ℝ) / 500⌉₊ ⊆ (Finset.range r).filter fun ν =>
      ((ℓ.2.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * exponential_nilpotent 1 η (1 / 20) r (ℓ.2.1.1 : ℕ) ν k := by
    intro ν hν
    have h_nu_prop : (ν : ℝ) < r / 500 := Nat.lt_ceil.mp (Finset.mem_range.mp hν)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by have : (ν : ℝ) < r := by linarith
               exact_mod_cast this, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hP := lower_bound_on_normalized_expression hη hr hl h_nu_prop from_membership transfer_prop_a
    have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
    nlinarith
  show (1 / 500) * (r : ℝ) ≤ (count_valid_indices η (1 / 20) r h₀ ℓ.2.1 k : ℝ)
  unfold count_valid_indices
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  have := Nat.le_ceil ((r : ℝ) / 500)
  linarith

theorem property_via_bounded_index_compression_2 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β) (hβ' : β ≤ 1 / 20)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : integral_section_main Φ β r) :
    (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hl : (x.2 : ℕ) ≤ ceiling_step_count β r := Nat.lt_succ_iff.mp x.2.isLt
  have h_delta_lt : β ≤ 4 := by linarith
  unfold grid_function_type.valid_encoding_structure_conditional_midpoint_protocol compute_shifted_sequence
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · exact antitone_in_nu_bounded_index_compression hh η β r hl k (by omega)
  · exact upper_bound_one_bounded_index_compression_3 hh η h_delta_lt r hl _ k
  · exact vanishes_large_nu hh η h_delta_lt r _ (by omega) k
  · obtain ⟨h1, h2⟩ := exp_bounds_under hβ' ((scale_h_iff hh η β k).1 (nonzero_implies_bounded_index_compression kernel_nonzero_2))
    exact ⟨hk₀.trans (exp_gt_one_implies_nonneg_k hη (by norm_num at h1; linarith)),
      exp_bound_implies_k_lt_threshold hη (by norm_num at h2 ⊢; linarith)⟩

theorem property_via_bounded_index_compression_3 {η : ℝ} {r h₀ : ℕ} {Φ : Type} {k₀ : ℤ} (hη : 0 < η) (eta_bound : η ≤ 1 / 10 ^ 4)
    (hk₀ : k₀ ≤ 0) (α : product_with_bounded_index Φ (1 / 20) r h₀ × Fin (r + 1)) :
    (wrapped_shifted_frequency_grid r (count_from_product_element η (1 / 20) r h₀) α).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  obtain ⟨ℓ, s⟩ := α
  have hf := fun k => count_bounded_by_r η (1 / 20) r h₀ ℓ k
  have hs := s.isLt
  unfold grid_function_type.valid_encoding_structure_conditional_midpoint_protocol wrapped_shifted_frequency_grid grid_function_type.exists_J_prime_halved shifted_frequency_function
  dsimp only
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · split_ifs <;> simp
  · have := hf k
    split_ifs with h'
    · exfalso; omega
    · rfl
  · split_ifs at kernel_nonzero_2 with hj
    · have hne' : count_from_product_element η (1 / 20) r h₀ ℓ k ≠ 0 := by omega
      obtain ⟨h1, h2⟩ := holds_for_count hη (by norm_num) (by    norm_num) ℓ k hne'
      exact ⟨hk₀.trans h1, exp_bound_implies_k_lt_threshold hη (by norm_num       at h2 ⊢; linarith)⟩
    · exact absurd rfl kernel_nonzero_2

theorem card_bound_bounded_index_compression (Φ : Type) [Fintype Φ] (β : ℝ) (r h₀ : ℕ) :
    Fintype.card (product_with_bounded_index Φ β r h₀) ≤ Fintype.card Φ * ((ceiling_step_count β r + 1) * 2 ^ h₀) := by
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  have := Fintype.card_le_of_injective (fun x : bounded_index_subtype β r h₀ => x.1) (fun a b h => Subtype.ext h)
  simpa [Fintype.card_prod, Fintype.card_fin] using this


theorem card_lower_bound {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    ((ceiling_step_count (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ ≤ 640000 * Fintype.card (bounded_index_subtype (1 / 20) r h₀) := by
  have hR := at_one_twentieth r
  have q_ne_zero_4 : ((2 ^ h₀ / 1400 : ℕ) : ℝ) * 1400 ≤ (2 : ℝ) ^ h₀ := by
    exact_mod_cast Nat.div_mul_le_self (2 ^ h₀) 1400
  let f : Fin (3 * r + 1) × Fin (2 ^ h₀ / 1400) → bounded_index_subtype (1 / 20) r h₀ := fun y =>
    ⟨(⟨y.1, by have := y.1.isLt; rw [hR]; omega⟩,
      ⟨y.2, lt_of_lt_of_le y.2.isLt (Nat.div_le_self _ _)⟩), by
      constructor
      · show ((y.1 : ℕ) : ℝ) ≤ 1 / 20 * ((ceiling_step_count (1 / 20) r : ℕ) : ℝ) / 20
        rw [hR]; push_cast
        have : ((y.1 : ℕ) : ℝ) ≤ 3 * r := by exact_mod_cast Nat.lt_succ_iff.mp y.1.isLt
        linarith
      · show ((y.2 : ℕ) : ℝ) + 1 ≤ 1 / 20 * 2 ^ h₀ / 70
        have : ((y.2 : ℕ) : ℝ) + 1 ≤ ((2 ^ h₀ / 1400 : ℕ) : ℝ) := by exact_mod_cast y.2.isLt
        linarith⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun z : bounded_index_subtype (1 / 20) r h₀ => (z.1.1 : ℕ)) hab
    have h2 := congrArg (fun z : bounded_index_subtype (1 / 20) r h₀ => (z.1.2 : ℕ)) hab
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc' : ((3 * r + 1 : ℕ) : ℝ) * ((2 ^ h₀ / 1400 : ℕ) : ℝ) ≤ Fintype.card (bounded_index_subtype (1 / 20) r h₀) := by
    exact_mod_cast hc
  have infimum_related_value : 2 ^ h₀ ≤ 1400 * (2 ^ h₀ / 1400) + 1399 := by
    have := Nat.div_add_mod (2 ^ h₀) 1400
    have := Nat.mod_lt (2 ^ h₀) (show 0 < 1400 by norm_num)
    omega
  have h_r_lt_pow : (2 : ℝ) ^ h₀ ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 := by exact_mod_cast infimum_related_value
  rw [hR]
  push_cast at hc' ⊢
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hh),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ 1400 * ((2 ^ h₀ / 1400 : ℕ) : ℝ) + 1399 - 2 ^ h₀)]

theorem nonempty_bounded_index_compression {r h₀ : ℕ} (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) : Nonempty (bounded_index_subtype (1 / 20) r h₀) := by
  have h := card_lower_bound (r := r) hh
  have h0 : (0 : ℝ) < ((ceiling_step_count (1 / 20) r + 1 : ℕ) : ℝ) * 2 ^ h₀ := by positivity
  have : (0 : ℝ) < Fintype.card (bounded_index_subtype (1 / 20) r h₀) := by linarith
  exact Fintype.card_pos_iff.mp (by exact_mod_cast this)

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
