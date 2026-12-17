module

public import Proofs.spectral_approximation_main
public import Proofs.crt_zmod_function_equiv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_counting_bound_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem main_counting_bound_main_counting_bound_3 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (E.P ^ r))
      (H : ∀ i, product_finite_type → vec_mod_q E.w.D (E.complement_power r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      uniform_random_variable (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (shifted_pair (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω))) ∧
      uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
          (fun ω (i : ι) => E.add_mod_q (E.lift_mod_n r (D i) (H i) E.top)
            (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) ∧
      uniform_random_variable (shifted_pair (fun ω (i : ι) => E.lift_mod_n r (D i) (H i) E.top ω)
          (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) ∧
      (∀ i, probability_x (fun o => E.lift_to_power r (X i) o ≠ E.lift_to_power r (E.add_mod_q (E.lift_mod_n r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o) ≤ E.sc.τ / 8) ∧
      (∀ i, probability_x (fun o => E.w.twisted_module_map 1 (E.add_mod_q (E.lift_mod_n r (D i) (H i) E.top)
          (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i)))) o ≠
          1 * E.w.twisted_module_map 1 (E.lift_mod_n r (D i) (H i) E.top) o +
            lift_vec_to_O (E.w.basis_poly_term 1) (X i o - fun j => (((D i o j).val : ℕ) : ZMod (q i)))) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i : ι, vec_mod_q E.w.D (q i))) ≤ E.sc.T ^ 2 ∧
      Real.log (Fintype.card (ι → vec_mod_q E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  intro κ
  refine ⟨κ + 8, fun E intro_hypothesis ι _ _ m r q _ X D H hι hr depth_bound_hypothesis hq hU => ?_⟩
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hrc : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_iterate_product_bound_2 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ jac_det_field (by norm_num)
    exact_mod_cast le_trans (le_trans hr h_iterate_product_bound_2) (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.complement_power r := by
    simp only [main_structure_spectral_character_approximation.top, main_structure_spectral_character_approximation.complement_power, ← pow_add, Nat.add_sub_cancel' hrc]
  have h1 := crt_zmod_function_equivalences.independence_add_right X D H hU
  have h3 : uniform_random_variable (shifted_pair (fun ω (i : ι) => E.lift_mod_n r (D i) (H i) E.top ω)
      (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))) := by
    have key := independent_family_measure.indep_equiv_map h1 (crt_zmod_function_equivalences.crt_reindex_equiv (D := E.w.D) q hN)
    convert key using 1
    funext ω
    ext i j <;> simp [crt_zmod_function_equivalences.crt_reindex_equiv, crt_zmod_function_equivalences.zmod_pow_one_equiv_zmod,
      crt_zmod_function_equivalences.tensor_decomposition_constrained, main_structure_spectral_character_approximation.lift_mod_n, main_structure_spectral_character_approximation.lift_to_power, crt_zmod_function_equivalences.basis_repr_roundtrip_crt_zmod_function_equivalences]
  have h2 : uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
      (fun ω (i : ι) => E.add_mod_q (E.lift_mod_n r (D i) (H i) E.top)
        (fun ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ω)) := by
    have key := independent_family_measure.indep_equiv_map h3 (crt_zmod_function_equivalences.swap_zmod_function_equiv (D := E.w.D) q E.top)
    convert key using 1
    funext ω
    ext i j <;> simp [crt_zmod_function_equivalences.swap_zmod_function_equiv, main_structure_spectral_character_approximation.add_mod_q]
  obtain ⟨hcR, hZT, _⟩ := intro_hypothesis
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  have h_lower_bound_33 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_root_subfield : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have hp : ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    calc (Fintype.card E.w.D : ℝ) * Real.log E.P = Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) := by
          rw [Real.log_pow]
      _ ≤ Real.log E.Z := Real.log_le_log (pow_pos (by linarith) _) hp
      _ ≤ E.Z := by linarith [Real.log_le_sub_one_of_pos h_z_nonneg]
  have hT : E.Z ^ (κ + 8) ≤ E.sc.T := hZT
  have h_ez_le_et : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ jac_det_field (by omega)) hT
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
  have h_d_exists : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1l : 1 ≤ Real.log (E.P : ℝ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    nlinarith
  have card_bound_ineq_2 : 16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    obtain ⟨⟨⟨_, term_dkpmwk⟩, hW⟩, _⟩ := E.beta_T_bounds
    obtain ⟨_, _, h_bound_122, term_rcuemq, _⟩ := hW
    have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
    have h_one_le_entry : E.nat_matrix_to_real ≠ 0 := by omega
    have beta_in_t : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ analytic_approx h_one_le_entry) h_bound_122
    have one_le_exp_beta : (1 : ℝ) ≤ E.g.β := le_trans analytic_approx beta_in_t
    have h_product_ge_one : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ h_product_ge_one h_one_le_entry) term_rcuemq
    have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.sc_lo_sq_bound
      simpa [main_structure_spectral_character_approximation.Υ] using this
    have beta_ne_zero : 0 < E.g.β := by linarith
    have hτ : E.g.β⁻¹ ≤ E.sc.τ := term_dkpmwk
    have main_hypothesis_chain_two_unconditional : 0 < E.g.β⁻¹ := inv_pos.2 beta_ne_zero
    have hsq : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have key : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
    have iterated_tower_bounds_2 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by nlinarith [E.sc.sc_T_lower_bound]
    calc 16 * (Fintype.card E.w.D : ℝ) ≤ 16 * E.sc.T := by linarith
      _ ≤ E.sc.T ^ 2 := iterated_tower_bounds_2
      _ ≤ E.g.β * E.sc.T ^ 2 := by nlinarith
      _ = E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 := key.symm
      _ ≤ E.sc.τ * E.Υ := by
        apply mul_le_mul hτ (le_trans hsq lo_sq_bound) (by positivity) (le_trans main_hypothesis_chain_two_unconditional.le hτ)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · intro i
    have hXD : uniform_random_variable (shifted_pair (fun ω (i : ι) => X i ω - fun j => (((D i ω j).val : ℕ) : ZMod (q i)))
        (fun ω (i : ι) => D i ω)) := by
      obtain ⟨hA, hBC, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h1
      exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, independent_family_measure.indep_fst hBC,
        hI.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_left _ _)⟩
    have hw1 := crt_zmod_function_equivalences.crt_lift_discrepancy_bound (E.w.basis_poly_term 1) (q := fun _ => E.P ^ r) hXD i
    have exists_lift_with_decomposition := crt_zmod_function_equivalences.crt_lift_discrepancy_bound (E.w.basis_poly_term 1) (N := fun _ => E.top) h3 i
    have neg_low_s := crt_zmod_function_equivalences.outer_measure_union_le_add hw1 exists_lift_with_decomposition
    have hdvd : E.P ^ r ∣ E.top := ⟨E.complement_power r, hN⟩
    refine le_trans (crt_zmod_function_equivalences.outer_measure_monotone_crt_zmod_function_equivalences ?_) (le_trans neg_low_s ?_)
    · intro o kernel_nonzero_2
      by_contra hc
      push_neg at hc
      obtain ⟨e1, e2⟩ := hc
      apply kernel_nonzero_2
      funext j
      have c1 := congrArg (fun t => (E.w.basis_poly_term 1).repr t j) e1
      have c2 := congrArg (fun t => (E.w.basis_poly_term 1).repr t j) e2
      simp only [map_add, Finsupp.add_apply, additive_combinatorics_sieve.Field.basis_repr_rounding] at c1 c2
      simp only [Pi.sub_apply] at c1 c2
      have h_card_bound_27 : (((X i o j).val : ℕ) : ℤ) =
          ((X i o j - (((D i o j).val : ℕ) : ZMod (q i))).val : ℤ) + ((D i o j).val : ℤ) := by
        rw [← c1, sub_add_cancel]
      have size_l_bound : ((((E.lift_mod_n r (D i) (H i) E.top o j).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = D i o j := by
        simp only [main_structure_spectral_character_approximation.lift_mod_n]
        rw [crt_zmod_function_equivalences.zmod_val_cast_compat_crt_zmod_function_equivalences hdvd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
        simp only [main_structure_spectral_character_approximation.lift_to_power, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map]
        exact crt_zmod_function_equivalences.basis_repr_roundtrip_crt_zmod_function_equivalences _ _ _
      simp only [main_structure_spectral_character_approximation.lift_to_power, main_structure_spectral_character_approximation.add_mod_q, basis_repr_to_zmod, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.basis_repr_rounding, Pi.sub_apply]
      rw [h_card_bound_27, c2, Int.cast_add, Int.cast_add, size_l_bound]
      push_cast [ZMod.natCast_zmod_val]
      ring
    · have one_le_upsilon_2 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h_upsilon_nonneg : (0 : ℝ) < E.Υ := by linarith
      have zero_character_bounded_denominator : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have htop : (0 : ℝ) < E.top := by   exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hS : ((E.P ^ r : ℕ) : ℝ) *     (E.Υ : ℝ) ^ 2 ≤ q i := by exact_mod_cast (depth_bound_hypothesis i).2.1
      have h_upsilon_sq_bound : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
      have pow_pos_e : (0 : ℝ) ≤ ((E.P ^ r  : ℕ) : ℝ) := by positivity
      have ups_le_ups_sq : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
      have h_one_le_prod_3 : ((E.P ^ r : ℕ) : ℝ) * E.Υ ≤ q i := le_trans (mul_le_mul_of_nonneg_left ups_le_ups_sq pow_pos_e) hS
      have e1 : (Fintype.card E.w.D :     ℝ) * ((E.P ^ r : ℕ) : ℝ) / q i ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ zero_character_bounded_denominator h_upsilon_nonneg]
        nlinarith [mul_le_mul_of_nonneg_left h_one_le_prod_3 moller_character_formula]
      have e2 : (Fintype.card E.w.D :     ℝ) * q i / E.top ≤ Fintype.card E.w.D / E.Υ := by
        rw [div_le_div_iff₀ htop h_upsilon_nonneg]
        nlinarith [mul_le_mul_of_nonneg_left h_upsilon_sq_bound moller_character_formula]
      have eval_rename_sum_inr_eq_aeval_map : 2 * ((Fintype.card E.w.D : ℝ) / E.Υ) ≤ E.sc.τ / 8 := by
        rw [← mul_div_assoc, div_le_div_iff₀ h_upsilon_nonneg (by norm_num)]
        linarith
      push_cast at e1 e2 ⊢
      linarith
  · intro i
    have hw := crt_zmod_function_equivalences.crt_lift_discrepancy_bound (E.w.basis_poly_term 1) (N := fun _ => E.top) h3 i
    have htop : (0 : ℝ) < E.top := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_upsilon_sq_bound : (q i : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hq i
    have zero_character_bounded_denominator : (0 : ℝ) ≤ q i := by positivity
    have eval2_homogeneous_scaling_compatible_embedding_lifting : (Fintype.card E.w.D : ℝ) * q i / E.top ≤ E.sc.τ / 8 := by
      rw [div_le_div_iff₀ htop (by norm_num)]
      have g_nonzero_tau : 0 ≤ E.sc.τ := E.sc.tau_positive_2.le
      nlinarith [mul_le_mul_of_nonneg_left h_upsilon_sq_bound g_nonzero_tau, mul_le_mul_of_nonneg_left card_bound_ineq_2 zero_character_bounded_denominator]
    simp only [one_mul]
    exact le_trans hw eval2_homogeneous_scaling_compatible_embedding_lifting
  ·
    have hκ : E.Z ^ κ ≤ E.Z ^ (κ + 8) := pow_le_pow_right₀ jac_det_field (by omega)
    have h_det_unit : uniform_random_variable (fun o (i : ι) => X i o) :=
      independent_family_measure.indep_fst (E' := fun ω => ((fun i : ι => D i ω), fun i : ι => H i ω)) hU
    refine (additive_combinatorics_sieve.Field.matrix_split_data.entropy_and_log_card_bound h_det_unit (S := E.sc.T) (by linarith [E.sc.sc_T_lower_bound]) ?_ ?_).2
    · intro i
      have lo_sq_bound : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
      have hqt : q i ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ lo_sq_bound) (hq i)
      have zero_character_bounded_denominator : (0 : ℝ) < q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q i))
      have nonvanishing_log_representation : Real.log (q i) ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
        calc Real.log (q i) ≤ Real.log (E.top : ℝ) := Real.log_le_log zero_character_bounded_denominator (by exact_mod_cast hqt)
          _ = ⌈E.Z ^ 5⌉₊ * Real.log E.P := by simp [main_structure_spectral_character_approximation.top, Real.log_pow]
      have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h_pow_le_pow : E.Z ^ 5 + 1 ≤ 2 * E.Z ^ 5 := by nlinarith [one_le_pow₀ (n := 5) jac_det_field]
      calc (Fintype.card E.w.D : ℝ) * Real.log (q i)
          ≤ (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log E.P) := by gcongr
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
        _ ≤ (2 * E.Z ^ 5) * E.Z := by gcongr; linarith
        _ ≤ E.Z ^ (κ + 8) := by
          have : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 := by
            have : (2 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
            nlinarith [pow_pos h_z_nonneg 6]
          exact le_trans this (pow_le_pow_right₀ jac_det_field (by omega))
        _ ≤ E.sc.T := hT
    · exact le_trans hι (le_trans hκ hT)
  ·
    have hcard : Real.log (Fintype.card (ι → vec_mod_q E.w.D (E.P ^ r))) =
        Fintype.card ι * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P)) := by
      simp [Fintype.card_pi, ZMod.card, Real.log_pow]
      left
      ring
    rw [hcard]
    calc (Fintype.card ι : ℝ) * (r * ((Fintype.card E.w.D : ℝ) * Real.log E.P))
        ≤ E.Z ^ κ * (E.Z ^ 3 * E.Z) := by gcongr
      _ = E.Z ^ (κ + 4) := by ring
      _ ≤ E.Z ^ (κ + 5) := pow_le_pow_right₀ jac_det_field (by omega)

end spectral_character_approximation.main_structure_spectral_character_approximation.main_counting_bound_2

end
