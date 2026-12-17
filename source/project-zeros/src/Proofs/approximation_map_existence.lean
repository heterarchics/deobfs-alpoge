module
public import Proofs.index_pair_compatibility
public import Proofs.modular_truncation_map

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_map_existence_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_approximation_map_approximation_map_existence_3 : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'], E.good_norm_condition m r q → E.good_norm_condition m r q' →
      ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : vec_mod_q E.w.D q → Θ → vec_mod_q E.w.D q'),
        (∀ (X : product_finite_type → vec_mod_q E.w.D q) (W : product_finite_type → Θ) {Γ : Type} [Fintype Γ] (V : product_finite_type → Γ),
          uniform_random_variable (shifted_pair (shifted_pair X W) V) → uniform_random_variable (shifted_pair (fun o => f (X o) (W o)) V)) ∧
        ∀ (X : product_finite_type → vec_mod_q E.w.D q) (W : product_finite_type → Θ), uniform_random_variable (shifted_pair X W) →
          probability_x (fun o => E.lift_to_power r X o ≠ E.lift_to_power r (fun o => f (X o) (W o)) o) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, fun E hE m r q q' _ _ hq hq' => ?_⟩
  set a : ℕ := E.P ^ r with a_norm_sq
  have : NeZero a := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_upsilon_pos : 0 < E.Υ ^ 2 := pow_pos (NeZero.pos _) _
  have haq : a ≤ q := le_trans (Nat.le_mul_of_pos_right _ h_upsilon_pos) hq.2.1
  have a_le_q_prime : a ≤ q' := le_trans (Nat.le_mul_of_pos_right _ h_upsilon_pos) hq'.2.1
  have hn : 0 < q / a := Nat.div_pos haq (NeZero.pos a)
  have hn' : 0 < q' / a := Nat.div_pos a_le_q_prime (NeZero.pos a)
  refine ⟨(E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) × (E.w.D → ZMod q'), inferInstance,
    ⟨(fun _ => (0, ⟨0, hn⟩), fun _ => ⟨0, hn'⟩, fun _ => 0)⟩,
    fun x w => modular_truncation_maps.pointwise_truncation_map (q := q') (m := a)
      ((fun j => ((field_galois_approximation.crt_encoding_decoding.mod_projection (q := q) (m := a) (x j, w.1 j)).1, w.2.1 j)), w.2.2), ?_, ?_⟩
  · intro X W Γ _ V h
    have h1 : uniform_random_variable (fun o => ((X o, (W o).1), (((W o).2.1, (W o).2.2), V o))) :=
      h.comp (equiv_is_valid (Γ := (vec_mod_q E.w.D q × ((E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) ×
          (E.w.D → ZMod q'))) × Γ)
        (Δ := (vec_mod_q E.w.D q × (E.w.D → ZMod a × Fin (q / a))) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => ((p.1.1, p.1.2.1), ((p.1.2.2.1, p.1.2.2.2), p.2))
          invFun := fun p => ((p.1.1, (p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h2 : uniform_random_variable (fun o => (field_galois_approximation.crt_encoding_decoding.crt_decode_pi (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1),
        (((W o).2.1, (W o).2.2), V o))) :=
      h1.comp (field_galois_approximation.crt_encoding_decoding.surjection_prod_map (Y := ((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ)
        (field_galois_approximation.crt_encoding_decoding.crt_decode_pi_surjective (σ := E.w.D) (q := fun _ => q) (m := a)))
    have h3 : uniform_random_variable (fun o => ((fun j => (field_galois_approximation.crt_encoding_decoding.crt_decode_pi (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).2),
        ((fun j => ((field_galois_approximation.crt_encoding_decoding.crt_decode_pi (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).1, (W o).2.1 j),
          (W o).2.2), V o))) :=
      h2.comp (equiv_is_valid (Γ := (E.w.D → ZMod a × Fin (q / a)) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        (Δ := (E.w.D → Fin (q / a)) × (((E.w.D → ZMod a × Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => (fun j => (p.1 j).2, ((fun j => ((p.1 j).1, p.2.1.1 j), p.2.1.2), p.2.2))
          invFun := fun p => (fun j => ((p.2.1.1 j).1, p.1 j), ((fun j => (p.2.1.1 j).2, p.2.1.2), p.2.2))
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h4 := independent_family_measure.pair_independent_snd h3
    exact h4.comp (field_galois_approximation.crt_encoding_decoding.surjection_prod_map (Y := Γ)
      (modular_truncation_maps.pointwise_truncation_surjective (q := q') (m := a) (D := E.w.D)))
  · intro X W h_ratio_le
    have hX : uniform_random_variable X := independent_family_measure.indep_fst h_ratio_le
    have hW : uniform_random_variable W := independent_family_measure.pair_independent_snd h_ratio_le
    have hY : uniform_random_variable (fun o => (W o).2.2) :=
      independent_family_measure.pair_independent_snd (E := fun o => (W o).2.1)
        (independent_family_measure.pair_independent_snd (E := fun o => (W o).1) (E' := fun o => (W o).2) hW)
    have hres : ∀ {q₀ : ℕ} (Y : product_finite_type → vec_mod_q E.w.D q₀) (o : product_finite_type),
        E.lift_to_power r Y o = fun j => (((Y o j).val : ℕ) : ZMod a) :=
      fun Y o => modular_truncation_maps.basis_reduction_mod_a _ _ _
    have hsub : ∀ o, E.lift_to_power r X o ≠ E.lift_to_power r (fun o => modular_truncation_maps.pointwise_truncation_map (q := q') (m := a)
        ((fun j => ((field_galois_approximation.crt_encoding_decoding.mod_projection (q := q) (m := a) (X o j, (W o).1 j)).1, (W o).2.1 j)), (W o).2.2)) o →
        ∃ j ∈ (Finset.univ : Finset E.w.D),
          (¬ (X o j).val < q / a * a ∨ ¬ ((W o).2.2 j).val < q' / a * a) := by
      intro o kernel_nonzero_2
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply kernel_nonzero_2
      rw [hres, hres]
      funext j
      obtain ⟨l_ne_one, linear_le_tower⟩ := cubic_diophantine_bound_for_helper_fn j (Finset.mem_univ _)
      simp only [modular_truncation_maps.pointwise_truncation_map, modular_truncation_maps.box_to_zmod_up, linear_le_tower, ite_true, field_galois_approximation.crt_encoding_decoding.mod_projection, l_ne_one,
        dite_true]
      rw [field_galois_approximation.crt_encoding_decoding.chinese_remainder_val_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hmono : ∀ {A A' : product_finite_type → Prop}, (∀ o, A o → A' o) → probability_x A ≤ probability_x A' := by
      intro A A' h; unfold probability_x; exact measureReal_mono fun o ho => h o ho
    have neg_low_s : ∀ (A A' : product_finite_type → Prop), probability_x (fun o => A o ∨ A' o) ≤ probability_x A + probability_x A' := by
      intro A A'; unfold probability_x; exact (measureReal_mono fun o ho => ho).trans (measureReal_union_le _ _)
    have h_pow_bound_20 : ∀ {q₀ : ℕ} [NeZero q₀] (Z : product_finite_type → ZMod q₀), uniform_random_variable Z →
        probability_x (fun o => ¬ (Z o).val < q₀ / a * a) ≤ (a : ℝ) / q₀ := by
      intro q₀ _ Z one_point_weighted_sum_probabilistic_independence_bounds
      rw [independent_family_measure.probability_of_preimage one_point_weighted_sum_probabilistic_independence_bounds (fun x => ¬ x.val < q₀ / a * a), gl_index_type.probability_x, ZMod.card]
      have hlt := Nat.lt_div_mul_add (a := q₀) (NeZero.pos a)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := field_galois_approximation.crt_encoding_decoding.crt_complement_card (q := q₀) (m := a)
      refine Nat.cast_le.2 ?_
      calc _ = q₀ - q₀ / a * a := by convert hc
        _ ≤ a := by omega
    refine (hmono hsub).trans ((measure_basis_lift_bounds.outer_measure_subadditivity_2 _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (a : ℝ) / q + a / q') fun j _ => ?_).trans ?_
    · exact (neg_low_s _ _).trans (add_le_add (h_pow_bound_20 _ (measure_basis_lift_bounds.a_measurable hX j)) (h_pow_bound_20 _ (measure_basis_lift_bounds.a_measurable hY j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have upsilon_sq_pos_2 : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast h_upsilon_pos
    have integral_valued_implies_bounded_denominator : (a : ℝ) / q ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q) upsilon_sq_pos_2, one_mul]
      exact_mod_cast hq.2.1
    have h_deriv_ne_zero : (a : ℝ) / q' ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q') upsilon_sq_pos_2, one_mul]
      exact_mod_cast hq'.2.1
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D :=
        Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M)
      have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2
      exact h2.trans E.pow_le
    have h_sc_lo_sq_le : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.sc_lo_sq_bound
      simp only [main_structure_spectral_character_approximation.Υ]
      push_cast
      exact this
    have term_dkpmwk : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
    have hW' := E.beta_T_bounds.1.2
    have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := hW'.2.2.1
    have h_beta_t_le_lo : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := hW'.2.2.2.1
    have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
    have hcR : 1 ≤ E.nat_matrix_to_real := hE.1
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    have one_le_exp_beta : 1 ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_bound_122
    have h_product_ge_one : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta (by linarith)
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := (le_self_pow₀ h_product_ge_one (by omega)).trans h_beta_t_le_lo
    have beta_sc_t_pow4_bound : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
      calc (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
        _ = (E.sc.lo ^ 2) ^ 2 := by ring
        _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h_sc_lo_sq_le 2
    have implies_chain_step : 16 ≤ E.sc.T ^ 3 := by
      have : (100 : ℝ) ^ 3 ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      linarith
    have cumulative_implication : 16 * E.Z ≤ E.sc.T ^ 4 := by
      have e : E.sc.T ^ 4 = E.sc.T * E.sc.T ^ 3 := by ring
      have : E.sc.T * 16 ≤ E.sc.T * E.sc.T ^ 3 := mul_le_mul_of_nonneg_left implies_chain_step (by linarith)
      linarith
    have h_delta_lt : E.g.β ≤ E.g.β ^ 4 := le_self_pow₀ one_le_exp_beta (by norm_num)
    have key : E.g.β * (16 * E.Z) ≤ (E.Υ : ℝ) ^ 2 := by
      calc E.g.β * (16 * E.Z) ≤ E.g.β ^ 4 * E.sc.T ^ 4 :=
            mul_le_mul h_delta_lt cumulative_implication (by linarith) (by positivity)
        _ = (E.g.β * E.sc.T) ^ 4 := by ring
        _ ≤ _ := beta_sc_t_pow4_bound
    have beta_ne_zero : E.g.β ≠ 0 := by linarith
    have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
    calc (Fintype.card E.w.D : ℝ) * ((a : ℝ) / q + a / q')
        ≤ E.Z * (1 / (E.Υ : ℝ) ^ 2 + 1 / (E.Υ : ℝ) ^ 2) :=
          mul_le_mul hd (add_le_add integral_valued_implies_bounded_denominator h_deriv_ne_zero) (by positivity) h_z_nonneg
      _ = 2 * E.Z * 8 / (E.Υ : ℝ) ^ 2 / 8 := by ring
      _ ≤ E.g.β⁻¹ / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          rw [div_le_iff₀ upsilon_sq_pos_2]
          calc 2 * E.Z * 8 = E.g.β⁻¹ * (E.g.β * (16 * E.Z)) := by rw [inv_mul_cancel_left₀ beta_ne_zero]; ring
            _ ≤ E.g.β⁻¹ * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ E.sc.τ / 8 := by linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_map_existence_2

end
