module

public import Proofs.modular_correction_bounds
import Proofs.independent_family_props
import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters.Quot

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

namespace perm_agreeing_below

theorem zmod_val_div_eq_cast {P M N : ℕ} [NeZero N] (hP : 0 < P) (hN : N = P * M) {Y q : ℤ} (hY : Y / P = q) :
    ((((Y : ZMod N).val / P : ℕ)) : ZMod M) = (q : ZMod M) := by
  subst hN
  have h_poly_cond : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have boolean_component_weight : (((Y : ZMod (P * M)).val : ℕ) : ℤ) = Y % ((P * M : ℕ) : ℤ) := ZMod.val_intCast Y
  rw [← Int.cast_natCast, Int.natCast_div, boolean_component_weight, ← hY, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : Y / (P : ℤ) = Y % ((P * M : ℕ) : ℤ) / P + M * (Y / ((P * M : ℕ) : ℤ)) := by
    have e : Y = Y % ((P * M : ℕ) : ℤ) + (P : ℤ) * (M * (Y / ((P * M : ℕ) : ℤ))) := by
      rw [Int.emod_def]
      push_cast
      ring
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ h_poly_cond
  rw [h1]
  exact ⟨Y / ((P * M : ℕ) : ℤ), by ring⟩

theorem zmod_val_roundtrip_quot_zmod_val_bounds {n : ℕ} [NeZero n] {z : ℤ} (h0 : 0 ≤ z) (h1 : z < n) :
    (((z : ZMod n).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem outer_measure_subadditivity_2 {ι : Type} (s : Finset ι) (B : ι → product_finite_type → Prop) :
    probability_x (fun ω => ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, probability_x (B i) := by
  have h : {ω | ∃ i ∈ s, B i ω} = ⋃ i ∈ s, {ω | B i ω} := by
    ext ω
    simp
  unfold probability_x
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D] (L : local_data_modular_frame_parameters S D)

theorem l_function_nonneg (j : ℕ) (ω : product_finite_type) (c : D) : 0 ≤ L.local_coefficient j ω c := by
  unfold local_data_modular_frame_parameters.local_coefficient
  split_ifs <;> positivity

theorem l_function_succ_eq_val (j : ℕ) (hj : j < S.r) (ω : product_finite_type) (c : D) :
    L.local_coefficient (j + 1) ω c = ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by
  rw [local_data_modular_frame_parameters.local_coefficient, dif_neg (Nat.succ_ne_zero j), dif_pos (by omega)]
  rfl

theorem x_prime_eq_h_in_range (j : ℕ) (ω : product_finite_type) (c : D) (h0 : 0 ≤ L.local_coefficient (j + 1) ω c + prop_to_sign (j + 1) * L.T (j + 1) ω c)
    (h1 : L.local_coefficient (j + 1) ω c + prop_to_sign (j + 1) * L.T (j + 1) ω c < S.N (j + 1)) :
    reduce_div_mod_m S.P (S.scaled_N_def j) (L.X' j ω) c = L.H j ω c := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast submodule_matrix_relation.S_P_pos S
  obtain ⟨t, ht⟩ : ∃ t, t = slice_function S.P j (L.local_coefficient j ω c) (L.T j ω c) := ⟨_, rfl⟩
  have hdvd : (S.P : ℤ) ∣ L.T j ω c - t := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [ht, Int.sub_emod, submodule_matrix_relation.mod_P_independent_of_a, sub_self, Int.zero_emod]
  have hT' : L.T (j + 1) ω c = (L.T j ω c - t) / S.P := by
    rw [ht]
    rfl
  have h_tendsto_2 : L.T j ω c = t + S.P * L.T (j + 1) ω c := by
    rw [hT', Int.mul_ediv_cancel' hdvd]
    ring
  have hsg : prop_to_sign (j + 1) = - prop_to_sign j := by simp [prop_to_sign, pow_succ]
  have hcell : (L.local_coefficient j ω c + prop_to_sign j * t) / S.P = L.local_coefficient j ω c / S.P := by
    rw [ht]
    exact submodule_matrix_relation.quotient_invariance_under_remainder S j _ _
  have boolean_component_weight : (((L.X (j + 1) ω c).val : ℕ) : ℤ) = L.local_coefficient (j + 1) ω c + prop_to_sign (j + 1) * L.T (j + 1) ω c :=
    zmod_val_roundtrip_quot_zmod_val_bounds (n := S.N (j + 1)) h0 h1
  have hv' : (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) =
      ((L.local_coefficient (j + 1) ω c + prop_to_sign (j + 1) * L.T (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [← Int.cast_natCast, boolean_component_weight]
  have hY : L.local_coefficient j ω c + prop_to_sign j * L.T j ω c + (S.P : ℤ) * (L.local_coefficient (j + 1) ω c + prop_to_sign (j + 1) * L.T (j + 1) ω c) =
      L.local_coefficient j ω c + prop_to_sign j * t + S.P * L.local_coefficient (j + 1) ω c := by
    rw [h_tendsto_2, hsg]
    ring
  have hX' : L.X' j ω c = ((L.local_coefficient j ω c + prop_to_sign j * t + S.P * L.local_coefficient (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [show L.X' j ω c = L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) from rfl,
      hv', ← hY]
    show ((L.local_coefficient j ω c + prop_to_sign j * L.T j ω c : ℤ) : ZMod (S.N j)) + _ = _
    push_cast
    ring
  have hq : (L.local_coefficient j ω c + prop_to_sign j * t + S.P * L.local_coefficient (j + 1) ω c) / S.P = L.local_coefficient j ω c / S.P + L.local_coefficient (j + 1) ω c := by
    rw [Int.add_mul_ediv_left _ _ hP.ne', hcell]
  show ((((L.X' j ω c).val / S.P : ℕ)) : ZMod (S.scaled_N_def j)) =
    ((L.local_coefficient j ω c / S.P + L.local_coefficient (j + 1) ω c : ℤ) : ZMod (S.scaled_N_def j))
  rw [hX']
  exact zmod_val_div_eq_cast (submodule_matrix_relation.S_P_pos S) (submodule_matrix_relation.norm_recurrence S j) hq

theorem a_measurable (j : ℕ) (hj : j < S.r) (c : D) : uniform_random_variable fun ω => L.A ω ⟨j, hj⟩ c := by
  let f : (vec_mod_q D S.Ω × vec_mod_q D S.max_power_def × ((i : Fin S.r) → vec_mod_q D (S.N (i + 1))) × (Fin S.r → vec_mod_q D S.frame_determinant_bounded)) →+
      ZMod (S.N (j + 1)) :=
    { toFun := fun x => x.2.2.1 ⟨j, hj⟩ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨(0, 0, Pi.single (M := fun i : Fin S.r => vec_mod_q D (S.N (i + 1))) ⟨j, hj⟩ (Pi.single c y), 0), by simp [f]⟩
  exact uniform_random_variable.comp L.unit_interval_measure (surjective_add_hom_is_measurable f hf)

theorem a_val_tail_bound (j : ℕ) (hj : j < S.r) (c : D) :
    probability_x (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) ≤
      2 * (S.Ω : ℝ) / S.N (j + 1) := by
  rw [independent_family_measure.probability_of_preimage (a_measurable L j hj c)
    (fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω)]
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  have hN : (0 : ℝ) < S.N (j + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_le_div_iff_of_pos_right hN]
  have hcard : (Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card ≤
      2 * S.Ω := by
    calc _ ≤ (Finset.range S.Ω ∪ Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := by
          apply Finset.card_le_card_of_injOn ZMod.val
          · intro y hy
            have := ZMod.val_lt y
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
              Set.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          · intro y _ y' _ h
            exact ZMod.val_injective _ h
      _ ≤ (Finset.range S.Ω).card + (Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := Finset.card_union_le _ _
      _ ≤ 2 * S.Ω := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have h_card_bound_43 : ((Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card : ℝ) ≤
      2 * S.Ω := by exact_mod_cast hcard
  convert h_card_bound_43

end perm_agreeing_below

open perm_agreeing_below

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D] (L : local_data_modular_frame_parameters S D)

theorem x_prime_ne_h_bound (j : ℕ) (hj : j < S.r) :
    probability_x (fun ω => reduce_div_mod_m S.P (S.scaled_N_def j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
  have hsub : ∀ ω, reduce_div_mod_m S.P (S.scaled_N_def j) (L.X' j ω) ≠ L.H j ω → ∃ c ∈ (Finset.univ : Finset D),
      (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω := by
    intro ω kernel_nonzero_2
    by_contra hno
    simp only [Finset.mem_univ, true_and, not_exists, not_or, not_lt, not_le] at hno
    apply kernel_nonzero_2
    funext c
    obtain ⟨hA1, hA2⟩ := hno c
    have lift_seq_eq_upper : (S.Ω : ℤ) ≤ ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by exact_mod_cast hA1
    have h_sheaf_agree : ((L.A ω ⟨j, hj⟩ c).val : ℤ) + S.Ω < S.N (j + 1) := by exact_mod_cast hA2
    have hs : |prop_to_sign (j + 1) * L.T (j + 1) ω c| ≤ S.Ω := by
      rw [abs_mul, show |prop_to_sign (j + 1)| = 1 by simp [prop_to_sign], one_mul]
      exact submodule_matrix_relation.l_t_bounded_by_omega L (j + 1) ω c
    obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := abs_le.mp hs
    apply x_prime_eq_h_in_range L j ω c <;> rw [l_function_succ_eq_val L j hj ω c] <;> linarith
  calc probability_x (fun ω => reduce_div_mod_m S.P (S.scaled_N_def j) (L.X' j ω) ≠ L.H j ω)
      ≤ probability_x (fun ω => ∃ c ∈ (Finset.univ : Finset D),
          (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) := modular_update_probability.entropy_monotone_in_event hsub
    _ ≤ ∑ c : D, probability_x (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) :=
        outer_measure_subadditivity_2 _ (fun c ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω)
    _ ≤ ∑ _c : D, 2 * (S.Ω : ℝ) / S.N (j + 1) := Finset.sum_le_sum fun c _ => a_val_tail_bound L j hj c
    _ = 2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end spectral_character_approximation.modular_action_structure.modular_frame_parameters.Quot
