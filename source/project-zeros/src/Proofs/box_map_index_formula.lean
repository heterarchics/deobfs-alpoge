module
public import Proofs.box_coordinate_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

variable {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ) {N Q : σ → ℕ}

theorem box_map_on_non_exceptional (u : ℤ) (b : Box Q) (z : Box N) (α : σ) (hα : ¬ e.is_up α) :
    box_scaled_subtraction_mod e u b z α = b α := by
  unfold box_scaled_subtraction_mod
  rw [root_continuity_and_factorization.box_translation_fixes_unconstrained e u _ α hα, root_continuity_and_factorization.box_translation_fixes_unconstrained e u _ α hα]
  simp only [zmod_shift_add, add_sub_cancel_right]

theorem box_map_upper_index_formula [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ) (b : Box Q) (z : Box N) (π : Pl)
    (hu : |u| * (N (e.lo π) : ℤ) ≤ N (e.up π)) (h_val_integrality : N (e.lo π) ≤ Q (e.lo π)) :
    box_scaled_subtraction_mod e u b z (e.up π) = b (e.up π) + ((u * ((b (e.lo π)).val : ℤ) : ℤ) : ZMod (Q (e.up π))) +
      (((if box_overflow_check e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
      (((if box_lower_bound_check e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) := by
  have h_z_val_nonneg : (0 : ℤ) ≤ (z (e.lo π)).val := Nat.cast_nonneg _
  have h_eval_vanishes : ((z (e.lo π)).val : ℤ) < N (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have norm_ne_zero_x : (0 : ℤ) ≤ (z (e.up π)).val := Nat.cast_nonneg _
  have hzu : ((z (e.up π)).val : ℤ) < N (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h_pos_n : (0 : ℤ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hC : ((zmod_shift_add b z (e.lo π)).val : ℤ) = (b (e.lo π)).val + (z (e.lo π)).val -
      (if box_lower_bound_check e b z π then (Q (e.lo π) : ℤ) else 0) := by
    have h_zmod_val_lt_q : (z (e.lo π)).val < Q (e.lo π) := lt_of_lt_of_le (ZMod.val_lt _) h_val_integrality
    have hbl : (b (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
    have boolean_component_weight : (zmod_shift_add b z (e.lo π)).val = ((b (e.lo π)).val + (z (e.lo π)).val) % Q (e.lo π) := by
      simp only [zmod_shift_add]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_zmod_val_lt_q]
    rw [boolean_component_weight]
    unfold box_lower_bound_check
    by_cases h : Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val - Q (e.lo π) < Q (e.lo π) := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h2, if_pos (decide_eq_true h)]
      omega
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val < Q (e.lo π) := by omega
      rw [Nat.mod_eq_of_lt h2, if_neg (fun h' => h (of_decide_eq_true h'))]
      omega
  have habs : |u * ((z (e.lo π)).val : ℤ)| < N (e.up π) := by
    rw [abs_mul, abs_of_nonneg h_z_val_nonneg]
    rcases eq_or_ne u 0 with h0 | h0
    · subst h0; simpa using h_pos_n
    · have h1 : 1 ≤ |u| := Int.one_le_abs h0
      nlinarith [mul_nonneg (abs_nonneg u) (by linarith : (0 : ℤ) ≤ N (e.lo π) - 1 - (z (e.lo π)).val)]
  obtain ⟨l_ne_one, linear_le_tower⟩ := abs_lt.mp habs
  have hW : ((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℤ) =
      (z (e.up π)).val + u * (z (e.lo π)).val - (if box_overflow_check e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) := by
    have hcast : z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) =
        ((((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) := by
      simp
    rw [hcast]
    unfold box_overflow_check
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) := ⟨_, rfl⟩
    rw [← hs]
    rcases lt_or_ge s 0 with hneg | hnn
    · have hu0 : u < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hc h_z_val_nonneg
        linarith
      rw [if_pos (decide_eq_true (Or.inl hneg)), Int.sign_eq_neg_one_of_neg hu0]
      rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s + N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
        ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
      ring
    · rcases lt_or_ge s (N (e.up π)) with hlt | independent_on_Z
      · rw [if_neg (fun h' => by
          rcases of_decide_eq_true h' with h'' | h''
          · linarith
          · linarith), ZMod.val_intCast, Int.emod_eq_of_lt hnn hlt, sub_zero]
      · have hu0 : 0 < u := by
          by_contra hc
          push_neg at hc
          have := mul_nonpos_of_nonpos_of_nonneg hc h_z_val_nonneg
          linarith
        rw [if_pos (decide_eq_true (Or.inr independent_on_Z)), Int.sign_eq_one_of_pos hu0]
        rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s - N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
          ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
        ring
  have hW' : (((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℕ) :
      ZMod (Q (e.up π))) = ((((z (e.up π)).val + u * (z (e.lo π)).val -
        (if box_overflow_check e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ)) : ZMod (Q (e.up π))) := by
    rw [← hW, Int.cast_natCast]
  unfold box_scaled_subtraction_mod
  rw [root_continuity_and_factorization.box_translation_upper_bound_shift e u _ π, root_continuity_and_factorization.box_translation_upper_bound_shift e u _ π, hC, hW']
  simp only [zmod_shift_add]
  by_cases hcb : box_lower_bound_check e b z π = true <;> by_cases hwb : box_overflow_check e u z π = true <;>
    simp only [hcb, hwb, if_true, if_false, ↓reduceIte] <;> push_cast <;> ring

end spectral_character_approximation.global_zeta_properties.sieve_equidistribution_uniqueness.entropy_box_overflow_bounds
