module

public import Proofs.zmod_lift_equidistribution
public import Proofs.zmod_sieve_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.zmod_discrepancy_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem distributional_discrepancy_bound {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (P : product_finite_type → (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) (R : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
    (hPR : uniform_random_variable fun o => (P o, R o)) :
    probability_x (fun o => add_int_to_zmod (zmod_shift_add (P o).2 (R o).2) (apply_sieve_equidistribution v (lift (zmod_shift_add (P o).1 (R o).1))) ≠
                   zmod_shift_add (add_int_to_zmod (P o).2 (apply_sieve_equidistribution v (lift (P o).1))) (add_int_to_zmod (R o).2 (apply_sieve_equidistribution v (lift (R o).1)))) ≤
      sc.T ^ (-3 : ℝ) := by
  classical
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have cumulative_implication : 0 < sc.T ^ 4 := by positivity
  have extension_defect : ∀ α, uniform_random_variable (shifted_pair (fun o => (P o).1 α) (fun o => (R o).1 α)) := fun α => by
    refine composition_preserves_property_predicate_height_bounds (f := fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) ×
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.1.1 α, c.2.1 α)) ?_ _ hPR
    refine surjective_add_hom_is_measurable
      (AddMonoidHom.mk' (fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.1.1 α, c.2.1 α)) fun _ _ => rfl) ?_
    rintro ⟨a, b⟩
    exact ⟨((Pi.single α a, 0), (Pi.single α b, 0)), by simp⟩
  have threshold_bound_indexing_construction : ∀ α, uniform_random_variable (shifted_pair (fun o => (R o).2 α) (fun o => (R o).1)) := fun α => by
    refine composition_preserves_property_predicate_height_bounds (f := fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) ×
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.2.2 α, c.2.1)) ?_ _ hPR
    refine surjective_add_hom_is_measurable
      (AddMonoidHom.mk' (fun c : ((∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (c.2.2 α, c.2.1)) fun _ _ => rfl) ?_
    rintro ⟨a, z⟩
    exact ⟨((0, 0), (z, Pi.single α a)), by simp⟩
  let B₁ : Φ × Fin (r + 1) → product_finite_type → Prop := fun α ω =>
    ((((P ω).1 α + (((((R ω).1 α).val : ℕ) : ℤ) : ZMod (Q' α))).val : ℕ) : ℤ) ≠
      (((P ω).1 α).val : ℤ) + (((R ω).1 α).val : ℤ)
  let B₂ : Φ × Fin (r + 1) → product_finite_type → Prop := fun α ω =>
    ((((R ω).2 α + ((apply_sieve_equidistribution v (lift (R ω).1) α : ℤ) : ZMod (q α))).val : ℕ) : ℤ) ≠
      (((R ω).2 α).val : ℤ) + apply_sieve_equidistribution v (lift (R ω).1) α
  have hB₁ : ∀ α, probability_x (B₁ α) ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hu := indep_pair_iff_probabilistic_independence_bounds_3.1 (extension_defect α)
    have hi : Indep (fun o => (P o).1 α) (fun o => ((((R o).1 α).val : ℕ) : ℤ)) :=
      hu.2.2.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have hb : ∀ ω, |(((((R ω).1 α).val : ℕ) : ℤ) : ℝ)| ≤ q' α := fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
    refine (zmod_shift_discrepancy_bound hu.1 hi hb).trans ?_
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q' α)))]
    rw [inv_mul_eq_div, le_div_iff₀ cumulative_implication]
    exact hQ' α
  have hF : ∀ α ω, |(apply_sieve_equidistribution v (lift (R ω).1) α : ℝ)| ≤ q α / sc.T ^ 4 := fun α ω => by
    have h := weighted_sum_bound_measure_discrepancy_and_crt_bounds v boolean_component_weight (fun l => lift (R ω).1 (α.1, l)) (fun l => (q' (α.1, l) : ℝ))
      (fun l => ⟨Int.natCast_nonneg _, by
        show ((((R ω).1 (α.1, l)).val : ℤ) : ℝ) ≤ _
        rw [Int.cast_natCast]
        exact_mod_cast (ZMod.val_lt _).le⟩) α.2
    refine h.trans ?_
    have key : ∀ β, (3 : ℝ) ^ r * q' β ≤ q α / sc.T ^ 4 / (r + 1) := fun β => by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ cumulative_implication]
      calc (3 : ℝ) ^ r * q' β * (r + 1) * sc.T ^ 4 = 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 := by ring
        _ ≤ (q α : ℝ) := hq α β
    rw [Finset.mul_sum]
    calc ∑ l : Fin (r + 1), (3 : ℝ) ^ r * q' (α.1, l) ≤ ∑ _l : Fin (r + 1), q α / sc.T ^ 4 / (r + 1) :=
          Finset.sum_le_sum fun l _ => key _
      _ = q α / sc.T ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          push_cast
          ring
  have hB₂ : ∀ α, probability_x (B₂ α) ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hu := indep_pair_iff_probabilistic_independence_bounds_3.1 (threshold_bound_indexing_construction α)
    have hi : Indep (fun o => (R o).2 α) (fun o => apply_sieve_equidistribution v (lift (R o).1) α) :=
      hu.2.2.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    refine (zmod_shift_discrepancy_bound hu.1 hi (hF α)).trans ?_
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_div, mul_comm, ← div_div, div_self zero_character_bounded_denominator.ne', one_div]
  have hsub : ∀ o, add_int_to_zmod (zmod_shift_add (P o).2 (R o).2) (apply_sieve_equidistribution v (lift (zmod_shift_add (P o).1 (R o).1))) ≠
      zmod_shift_add (add_int_to_zmod (P o).2 (apply_sieve_equidistribution v (lift (P o).1))) (add_int_to_zmod (R o).2 (apply_sieve_equidistribution v (lift (R o).1))) →
      ∃ α, B₁ α o ∨ B₂ α o := fun o kernel_nonzero_2 => by
    by_contra hg
    push Not at hg
    apply kernel_nonzero_2
    have hl : lift (zmod_shift_add (P o).1 (R o).1) = lift (P o).1 + lift (R o).1 := by
      funext β
      have e := (hg β).1
      simp only [B₁, ne_eq, not_not, Int.cast_natCast] at e
      simpa [lift, zmod_shift_add] using e
    rw [hl, option_int_apply_is_additive]
    funext α
    have e := (hg α).2
    simp only [B₂, ne_eq, not_not] at e
    simp only [add_int_to_zmod, zmod_shift_add, Pi.add_apply]
    have e' : ((((R o).2 α + ((apply_sieve_equidistribution v (lift (R o).1) α : ℤ) : ZMod (q α))).val : ℕ) : ZMod (Q α)) =
        ((((R o).2 α).val : ℤ) + apply_sieve_equidistribution v (lift (R o).1) α : ℤ) := by
      rw [← e, Int.cast_natCast]
    rw [e']
    push_cast
    ring
  have hsum : ∑ α : Φ × Fin (r + 1), (probability_x (B₁ α) + probability_x (B₂ α)) ≤
      Fintype.card (Φ × Fin (r + 1)) * (2 * (sc.T ^ 4)⁻¹) := by
    calc ∑ α : Φ × Fin (r + 1), (probability_x (B₁ α) + probability_x (B₂ α)) ≤ ∑ _α : Φ × Fin (r + 1), 2 * (sc.T ^ 4)⁻¹ :=
          Finset.sum_le_sum fun α _ => by linarith [hB₁ α, hB₂ α]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
    norm_num
  have hs0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos h_t_pos_2 _
  have pfaffian_as_determinant_of_submatrix : 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) < 2 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hs0.le (by norm_num)
    rw [hs] at h1
    have h2 : (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ 5000 :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (not_lt.2 (h2.trans hT)) h1
  have h2s : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have h_pow_inv_mul : (2 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (999 : ℕ) :=
      pfaffian_as_determinant_of_submatrix.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (999 : ℕ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_pow_inv_mul hs0.le
      _ = sc.T := by rw [← pow_succ, hs]
  calc probability_x (fun o => _) ≤ probability_x (fun o => ∃ α, B₁ α o ∨ B₂ α o) := outer_measure_monotonicity_measure_discrepancy_and_crt_bounds hsub
    _ ≤ ∑ α, probability_x (fun o => B₁ α o ∨ B₂ α o) := outer_measure_subadditivity_measure_discrepancy_and_crt_bounds _
    _ ≤ ∑ α : Φ × Fin (r + 1), (probability_x (B₁ α) + probability_x (B₂ α)) :=
        Finset.sum_le_sum fun α _ => measure_union_bound_measure_discrepancy_and_crt_bounds _ _
    _ ≤ Fintype.card (Φ × Fin (r + 1)) * (2 * (sc.T ^ 4)⁻¹) := hsum
    _ ≤ sc.T ^ (1 / 1000 : ℝ) * (2 * (sc.T ^ 4)⁻¹) := by gcongr
    _ ≤ sc.T * (sc.T ^ 4)⁻¹ := by nlinarith [inv_pos.2 cumulative_implication]
    _ = sc.T ^ (-3 : ℝ) := by
        rw [Real.rpow_neg h_t_pos_2.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp

end spectral_character_approximation.sieve_equidistribution.measure_discrepancy_and_crt_bounds
