module
public import Proofs.measure_mod_p_existence
public import Proofs.galois_index_mod_p_subset
public import Proofs.automorphism_vector_independence
public import Proofs.domination_data
public import Proofs.house_bound_representation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace house_bound_automorphism
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_triangle_inequality_house_determinant_bounds (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  calc NumberField.house (a + -b) ≤ NumberField.house a + NumberField.house (-b) := NumberField.house_add_le _ _
    _ = NumberField.house a + NumberField.house b := by
        rw [show NumberField.house (-b) = NumberField.house b by simp [NumberField.house]]

theorem zmod_reduction_divisibility {m k : ℕ} (hd : m ∣ k) {a b : ℤ} {c : ℕ}
    (h : ((a : ℤ) : ZMod k) = ((b : ℤ) : ZMod k) + (c : ZMod k)) :
    ((a : ℤ) : ZMod m) = ((b : ℤ) : ZMod m) + (c : ZMod m) := by
  have := congrArg (ZMod.castHom hd (ZMod m)) h
  simpa [map_add, map_intCast, map_natCast] using this

theorem house_bound_indexed (w : main_construction_data_additive_combinatorics_sieve L) (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') :
    NumberField.house ((w.element_from_galois_index β j : 𝓞 L) : L) ≤ w.supported_by_K_only * Fintype.card w.D * ((H' + 1 : ℕ) : ℝ) := by
  have hx : w.element_from_galois_index β j = inv_apply_2 (w.ext_galois_basis β) (fun c => (((j c : ℕ) + 1 : ℕ) : ZMod (H' + 1))) := by
    unfold main_construction_data_additive_combinatorics_sieve.element_from_galois_index inv_apply_2
    refine Finset.sum_congr rfl fun c _ => ?_
    have hlt : (j c : ℕ) + 1 < H' + 1 := by have := (j c).isLt; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hx]
  exact w.house_bound_by_card_times_q β _

end house_bound_automorphism

namespace main_construction_data_additive_combinatorics_sieve.bounded_ideal_data
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)

theorem house_bound_for_field_elements (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc1 : 100 ≤ w.supported_by_K_only) (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only) (hζ : ζ ≤ S⁻¹ ^ 300) (h_apply_11 : 1 ≤ w.floor_scaled_power_field_sieve_construction Y S)
    (j : w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S)) :
    NumberField.house ((w.element_from_galois_index β j : 𝓞 L) : L) ≤ 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S ∧
      NumberField.house ((w.element_from_galois_index β j - T.u P : 𝓞 L) : L) ≤ 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S := by
  have hr : 0 ≤ w.root_threshold Y := by unfold main_construction_data_additive_combinatorics_sieve.root_threshold; positivity
  have hfl : w.root_threshold Y * S⁻¹ ^ 200 < (w.floor_scaled_power_field_sieve_construction Y S : ℝ) + 1 := by
    unfold main_construction_data_additive_combinatorics_sieve.floor_scaled_power_field_sieve_construction; exact Nat.lt_floor_add_one _
  have one_le_h : (1 : ℝ) ≤ w.floor_scaled_power_field_sieve_construction Y S := by exact_mod_cast h_apply_11
  have h_symm_zero : 0 ≤ S⁻¹ := inv_nonneg.mpr (by linarith)
  have integrable_sum : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_inv_submult : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 := pow_le_pow_of_le_one h_symm_zero integrable_sum (by norm_num)
  have hu : NumberField.house ((T.u P : 𝓞 L) : L) ≤ 2 * w.floor_scaled_power_field_sieve_construction Y S := by
    calc NumberField.house ((T.u P : 𝓞 L) : L) ≤ ζ * w.root_threshold Y := T.house_bound_4 P hP
      _ ≤ S⁻¹ ^ 300 * w.root_threshold Y := mul_le_mul_of_nonneg_right hζ hr
      _ ≤ S⁻¹ ^ 200 * w.root_threshold Y := mul_le_mul_of_nonneg_right h_inv_submult hr
      _ ≤ (w.floor_scaled_power_field_sieve_construction Y S : ℝ) + 1 := by rw [mul_comm]; exact hfl.le
      _ ≤ 2 * w.floor_scaled_power_field_sieve_construction Y S := by linarith
  have left_kernel_of_one_minus_eps := house_bound_automorphism.house_bound_indexed w β j
  push_cast at left_kernel_of_one_minus_eps
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  have hcd : w.supported_by_K_only * Fintype.card w.D ≤ w.supported_by_K_only * w.supported_by_K_only := mul_le_mul_of_nonneg_left hd hc0
  have hJ2 : NumberField.house ((w.element_from_galois_index β j : 𝓞 L) : L) ≤ 2 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S := by
    calc NumberField.house ((w.element_from_galois_index β j : 𝓞 L) : L) ≤ w.supported_by_K_only * Fintype.card w.D * ((w.floor_scaled_power_field_sieve_construction Y S : ℝ) + 1) := left_kernel_of_one_minus_eps
      _ ≤ (w.supported_by_K_only * w.supported_by_K_only) * (2 * w.floor_scaled_power_field_sieve_construction Y S) :=
          mul_le_mul hcd (by linarith) (by linarith) (by positivity)
      _ = 2 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S := by ring
  have norm_inv_two_complex_le_one : 2 ≤ w.supported_by_K_only ^ 2 := by nlinarith
  have h_card_mul_le : 2 * (w.floor_scaled_power_field_sieve_construction Y S : ℝ) ≤ w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S :=
    mul_le_mul_of_nonneg_right norm_inv_two_complex_le_one (by linarith)
  have h_exponent : 0 ≤ w.supported_by_K_only ^ 2 * (w.floor_scaled_power_field_sieve_construction Y S : ℝ) := by positivity
  refine ⟨by linarith, ?_⟩
  have hsub : ((w.element_from_galois_index β j - T.u P : 𝓞 L) : L) = ((w.element_from_galois_index β j : 𝓞 L) : L) - ((T.u P : 𝓞 L) : L) := by push_cast; rfl
  rw [hsub]
  have := house_bound_automorphism.house_triangle_inequality_house_determinant_bounds ((w.element_from_galois_index β j : 𝓞 L) : L) ((T.u P : 𝓞 L) : L)
  linarith

theorem main_construction_under_bounds (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n k : ℕ}
    (hIn : w.monotone_predicate_le ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (evals_vanish : Y < (P : ℕ))
    (h_diag : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.supported_by_K_only ^ 10 ≤ S)
    (hc1 : 100 ≤ w.supported_by_K_only) (hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only) (hζ : ζ ≤ S⁻¹ ^ 300)
    {E : Fin 2 → saturation_set → ZMod ((P : ℕ) ^ n)} (hE : w.valid_modular_assignment P n (entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime P n N') E (T.V β N'))
    (hτ : w.error_bound_expression_field_sieve_construction S P n Y N' ≤ 1) (h_apply_11 : 1 ≤ w.floor_scaled_power_field_sieve_construction Y S) (h3 : 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S ≤ w.root_threshold Y)
    (h_sum_bound_24 : (2 * w.supported_by_K_only ^ 3 * w.floor_scaled_power_field_sieve_construction Y S) ^ Fintype.card w.D < P)
    (hk : 2 * w.floor_scaled_power_field_sieve_construction Y S ^ Fintype.card w.D + k ≤ (P : ℕ))
    (h_red : Real.sqrt (2 * Real.log ((Y : ℝ) * w.scaled_count Y N')) ≤ S) :
    field_data.domination_data_structure (w.core P).W' n (E 0) (T.scaled_lift_zmod P n (E 1)) (w.bounded_finset_field_sieve_construction Y N') (T.def_complement_subset_mod_p β P n (w.floor_scaled_power_field_sieve_construction Y S) k)
      (w.log_weighted_bound_field_sieve_construction S P n Y N') (w.normalized_cardinality_ratio Y S) (1 / (w.floor_scaled_power_field_sieve_construction Y S : ℝ)) S
      (w.lipschitz_selection_map β (H' := w.floor_scaled_power_field_sieve_construction Y S)) (w.false_paired_element_from_galois β (H' := w.floor_scaled_power_field_sieve_construction Y S)) (T.def_pair_with_shifted_element β P (H' := w.floor_scaled_power_field_sieve_construction Y S))
      (T.fiber_set_bounded_dependence_structure P n) (T.OpSubgroupStructure β N') := by
  have h0 : 0 < w.floor_scaled_power_field_sieve_construction Y S := h_apply_11
  have hdP : (P : ℕ) ∣ (P : ℕ) ^ (n + 1) := dvd_pow_self _ (by omega)
  have const_in_ideal : (P : ℕ) ^ n ∣ (P : ℕ) ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ n)
  have h_edge_surj := fun (u : 𝓞 L) (hu : NumberField.house (u : L) ≤ 3 * w.supported_by_K_only ^ 2 * w.floor_scaled_power_field_sieve_construction Y S) =>
    T.main_existence_result_crt_twisted_module_construction β hIn hP hn hY hN evals_vanish h_diag hQ hS hc hζ hE hτ hu
  have group_action_jet_smoothness : ∀ u : 𝓞 L, ((T.fiber_set_bounded_dependence_structure P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.fiber_set_bounded_dependence_structure P n (false, u - T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro u
    have e := T.mod_shift_by_P hIn hP hn (u - T.u P)
    rwa [sub_add_cancel] at e
  have lift_mod_eq : ∀ u : 𝓞 L, ((T.fiber_set_bounded_dependence_structure P n (true, u) : ℤ) : ZMod (P : ℕ)) =
      ((T.fiber_set_bounded_dependence_structure P n (false, u - T.u P) : ℤ) : ZMod (P : ℕ)) := by
    intro u
    have e := house_bound_automorphism.zmod_reduction_divisibility hdP (group_action_jet_smoothness u)
    rwa [ZMod.natCast_self, add_zero] at e
  have lift_congruence_2 : ∀ u : 𝓞 L, ((T.fiber_set_bounded_dependence_structure P n (true, u) : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ((T.fiber_set_bounded_dependence_structure P n (false, u - T.u P) + (P : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro u
    have e := house_bound_automorphism.zmod_reduction_divisibility const_in_ideal (group_action_jet_smoothness u)
    push_cast
    exact e
  have nonempty_lift : ∀ j : w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S), Nonempty (lifting_data_additive_combinatorics_sieve (w.core P).W' n
      (T.fiber_set_bounded_dependence_structure P n (false, w.element_from_galois_index β j - T.u P)) (E 0) (T.scaled_lift_zmod P n (E 1)) (w.bounded_finset_field_sieve_construction Y N')
      (T.OpSubgroupStructure β N' (false, w.element_from_galois_index β j - T.u P)) (T.OpSubgroupStructure β N' (true, w.element_from_galois_index β j)) (w.log_weighted_bound_field_sieve_construction S P n Y N')) := by
    intro j
    have e := h_edge_surj _ (T.house_bound_for_field_elements β hP hS hc1 hd hζ h_apply_11 j).2
    rwa [sub_add_cancel] at e
  refine
    { theta_nonempty := ⟨(false, fun _ => ⟨0, h0⟩)⟩
      nonempty_j := ⟨fun _ => ⟨0, h0⟩⟩
      joint_condition_transfer := ?_, edge := ?_, two_element_finset := ?_, law := ?_, atom := ?_, off := ?_, h_norm_bound_12 := ?_, h_domination := ?_ }
  · intro j
    have e := lift_mod_eq (w.element_from_galois_index β j + T.u P)
    rw [add_sub_cancel_right] at e
    exact e
  · intro j
    exact h_edge_surj _ (T.house_bound_for_field_elements β hP hS hc1 hd hζ h_apply_11 j).1
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.fiber_set_bounded_dependence_structure P n (false, w.element_from_galois_index β j), T.OpSubgroupStructure β N' (true, w.element_from_galois_index β j + T.u P), rfl,
        Or.inl (h_edge_surj _ (T.house_bound_for_field_elements β hP hS hc1 hd hζ h_apply_11 j).1)⟩
    | true =>
      exact ⟨T.fiber_set_bounded_dependence_structure P n (false, w.element_from_galois_index β j - T.u P), T.OpSubgroupStructure β N' (false, w.element_from_galois_index β j - T.u P),
        (lift_mod_eq (w.element_from_galois_index β j)).symm, Or.inr (nonempty_lift j)⟩
  · intro f C hf
    exact T.expectation_symmetrization_bound β hIn hP hS hc hζ h_apply_11 f C hf
  · intro c
    exact T.fiber_cardinality_bound_crt_twisted_module_construction β hIn hP hn h_apply_11 (by linarith) h_sum_bound_24 c
  · intro θ
    exact (T.complement_avoids_image β P n (w.floor_scaled_power_field_sieve_construction Y S) k hk).2 θ
  · intro l
    exact (T.v_log_bound (w.core P).W' β hY hN l).trans h_red
  · rintro ⟨b, j⟩
    cases b with
    | false =>
      exact ⟨T.fiber_set_bounded_dependence_structure P n (false, w.element_from_galois_index β j), T.OpSubgroupStructure β N' (true, w.element_from_galois_index β j + T.u P),
        Or.inl ⟨rfl, h_edge_surj _ (T.house_bound_for_field_elements β hP hS hc1 hd hζ h_apply_11 j).1⟩⟩
    | true =>
      exact ⟨T.fiber_set_bounded_dependence_structure P n (false, w.element_from_galois_index β j - T.u P), T.OpSubgroupStructure β N' (false, w.element_from_galois_index β j - T.u P),
        Or.inr ⟨(lift_congruence_2 (w.element_from_galois_index β j)).symm, nonempty_lift j⟩⟩

end main_construction_data_additive_combinatorics_sieve.bounded_ideal_data

end additive_combinatorics_sieve.Field.field_galois_approximation
