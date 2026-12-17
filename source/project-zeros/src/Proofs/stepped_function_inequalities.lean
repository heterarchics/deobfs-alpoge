module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.stepped_function_inequalities

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

section Helpers

theorem nonneg_stepped_function_inequalities_3 (η : ℝ) (ψ : ℕ → ℕ) (s : ℕ) (u : ℝ) :
    0 ≤ stepped_function_value η (fun j => (ψ j : ℝ)) s u := by
  simp only [stepped_function_value]; split_ifs <;> positivity

theorem bounded_by_m {η : ℝ} {ψ : ℕ → ℕ} {m : ℕ} (h : ∀ j, ψ j ≤ m) (s : ℕ) (u : ℝ) :
    stepped_function_value η (fun j => (ψ j : ℝ)) s u ≤ m := by
  simp only [stepped_function_value]; split_ifs
  · exact_mod_cast h _
  · positivity

theorem nonzero_implies_interval {η β₀ : ℝ} (hη : 0 < η) {ψ : ℕ → ℕ} {s : ℕ}
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) {u : ℝ}
    (h : stepped_function_value η (fun j => (ψ j : ℝ)) s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  simp only [stepped_function_value] at h
  split_ifs at h with hs
  · have hj : ψ ⌊(u - s * η) / η⌋₊ ≠ 0 := by exact_mod_cast h
    refine ⟨hs, ?_, ⟨_, hj⟩⟩
    have h1 : ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η ≤ β₀ := by
      by_contra hc; exact hj (hz _ (not_le.1 hc))
    have h2 : (u - s * η) / η < ⌊(u - s * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hη] at h2
    linarith
  · exact absurd rfl h

theorem floor_dependent {η : ℝ} (hη : 0 < η) (ψ : ℕ → ℝ) (s : ℕ) {u u' : ℝ}
    (h : ⌊u / η⌋ = ⌊u' / η⌋) : stepped_function_value η ψ s u = stepped_function_value η ψ s u' := by
  have key : ∀ v : ℝ, stepped_function_value η ψ s v =
      if (s : ℤ) ≤ ⌊v / η⌋ then ψ (⌊v / η⌋ - s).toNat else 0 := by
    intro v
    have h1 : ((s : ℝ) * η ≤ v) ↔ (s : ℤ) ≤ ⌊v / η⌋ := by
      rw [Int.le_floor, le_div_iff₀ hη, Int.cast_natCast]
    simp only [stepped_function_value]
    by_cases boolean_component_weight : (s : ℝ) * η ≤ v
    · simp only [boolean_component_weight, h1.1 boolean_component_weight, ite_true]
      congr 1
      rw [show (v - s * η) / η = v / η - s by field_simp, ← Int.floor_toNat, Int.floor_sub_natCast]
    · have h2 : ¬ ((s : ℤ) ≤ ⌊v / η⌋) := fun h' => boolean_component_weight (h1.2 h')
      simp only [boolean_component_weight, h2, ite_false]
  rw [key u, key u', h]

theorem floor_div_nat_idempotent (y : ℝ) {M : ℕ} (hM : 0 < M) : ⌊y / M⌋ = ⌊(⌊y⌋ : ℝ) / M⌋ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((⌊(⌊y⌋ : ℝ) / M⌋ : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) / M := Int.floor_le _
  have h2 : (⌊y⌋ : ℝ) / M < ⌊(⌊y⌋ : ℝ) / M⌋ + 1 := Int.lt_floor_add_one _
  have h3 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have h4 : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  rw [le_div_iff₀ hM'] at h1
  rw [div_lt_iff₀ hM'] at h2
  have h5 : ⌊y⌋ < (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast h2
  have reduction_coordinate_height_dichotomy : ((⌊y⌋ : ℝ) + 1) ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * M := by
    exact_mod_cast (show ⌊y⌋ + 1 ≤ (⌊(⌊y⌋ : ℝ) / M⌋ + 1) * (M : ℤ) by omega)
  rw [Int.floor_eq_iff, le_div_iff₀ hM', div_lt_iff₀ hM']
  constructor <;> linarith

theorem floor_div_jump_implies_multiple {M : ℕ} (hM : 0 < M) {k : ℤ} (h : ⌊(k : ℝ) / M⌋ ≠ ⌊((k : ℝ) + 1) / M⌋) :
    k + 1 = ⌊((k : ℝ) + 1) / M⌋ * M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h_m_le_z : (0 : ℤ) < M := by exact_mod_cast hM
  have a := Int.floor_le ((k : ℝ) / M)
  have b := Int.lt_floor_add_one ((k : ℝ) / M)
  have c := Int.floor_le (((k : ℝ) + 1) / M)
  have d := Int.lt_floor_add_one (((k : ℝ) + 1) / M)
  rw [le_div_iff₀ hM'] at a c
  rw [div_lt_iff₀ hM'] at b d
  have a' : ⌊(k : ℝ) / M⌋ * (M : ℤ) ≤ k := by exact_mod_cast a
  have b' : k < (⌊(k : ℝ) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast b
  have c' : ⌊((k : ℝ) + 1) / M⌋ * (M : ℤ) ≤ k + 1 := by exact_mod_cast c
  have d' : k + 1 < (⌊((k : ℝ) + 1) / M⌋ + 1) * (M : ℤ) := by exact_mod_cast d
  rcases lt_trichotomy ⌊(k : ℝ) / M⌋ ⌊((k : ℝ) + 1) / M⌋ with hl | hl | hl
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊(k : ℝ) / M⌋ + 1 ≤ ⌊((k : ℝ) + 1) / M⌋ by omega) h_m_le_z.le
    linarith
  · exact absurd hl h
  · have := Int.mul_le_mul_of_nonneg_right (show ⌊((k : ℝ) + 1) / M⌋ + 1 ≤ ⌊(k : ℝ) / M⌋ by omega) h_m_le_z.le
    linarith

end Helpers

theorem properties_stepped_function_inequalities (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (hx : 1 ≤ tendsto_to_zero_transverse_tendsto.x) (b : Fin tendsto_to_zero_transverse_tendsto.I) :
    (∀ τ u, 0 ≤ tendsto_to_zero_transverse_tendsto.field_access b τ u) ∧ (∀ τ u, tendsto_to_zero_transverse_tendsto.field_access b τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n) ∧
      (∀ τ u, u < 0 ∨ Real.log tendsto_to_zero_transverse_tendsto.x ≤ u → tendsto_to_zero_transverse_tendsto.field_access b τ u = 0) ∧ (∀ τ, lift_extension_condition R.rescaled_eta (tendsto_to_zero_transverse_tendsto.field_access b τ)) ∧
      ∀ τ, step_function_discontinuity_count R.rescaled_eta (tendsto_to_zero_transverse_tendsto.field_access b τ) (-1) (⌈Real.log tendsto_to_zero_transverse_tendsto.x / R.rescaled_eta⌉ + 1) ≤ tendsto_to_zero_transverse_tendsto.K + 2 := by
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have hM : 0 < R.M₀ := R.h_m0_pos
  have hM' : (0 : ℝ) < R.M₀ := by exact_mod_cast hM
  have h_norm_bound_9 : ∀ τ u, tendsto_to_zero_transverse_tendsto.field_access b τ u = ∑ ν ∈ Finset.univ.filter (fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b),
      stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u := fun τ u => rfl
  have hpres : ∀ ν τ u, stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ≠ 0 →
      (tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η ≤ u ∧ u < tendsto_to_zero_transverse_tendsto.start ν * tendsto_to_zero_transverse_tendsto.η + β₀ ∧ ∃ j, tendsto_to_zero_transverse_tendsto.ψ ν τ j ≠ 0 :=
    fun ν τ u h => nonzero_implies_interval hη (tendsto_to_zero_transverse_tendsto.ψ_zero ν τ) h
  have hcong : ∀ τ u u', ⌊u / tendsto_to_zero_transverse_tendsto.η⌋ = ⌊u' / tendsto_to_zero_transverse_tendsto.η⌋ → tendsto_to_zero_transverse_tendsto.field_access b τ u = tendsto_to_zero_transverse_tendsto.field_access b τ u' := by
    intro τ u u' h
    rw [h_norm_bound_9, h_norm_bound_9]
    exact Finset.sum_congr rfl fun ν _ => floor_dependent hη _ _ h
  have h_move_eq_2 : R.rescaled_eta = tendsto_to_zero_transverse_tendsto.η / R.M₀ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ u
    rw [h_norm_bound_9]
    exact Finset.sum_nonneg fun ν _ => nonneg_stepped_function_inequalities_3 _ _ _ _
  · intro τ u
    rw [h_norm_bound_9]
    have hn : tendsto_to_zero_transverse_tendsto.x ≤ (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) := by rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]; exact Nat.le_ceil _
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ ν ∈ Finset.univ.filter (fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b),
        stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u = 0
    · rw [Finset.sum_eq_zero cubic_diophantine_bound_for_helper_fn]; positivity
    · push Not at cubic_diophantine_bound_for_helper_fn
      obtain ⟨w_measure, error_nonzero, h0⟩ := cubic_diophantine_bound_for_helper_fn
      rw [Finset.sum_eq_single_of_mem w_measure error_nonzero]
      · calc _ ≤ (tendsto_to_zero_transverse_tendsto.num w_measure : ℝ) := bounded_by_m (tendsto_to_zero_transverse_tendsto.psi_upper_bound w_measure τ) _ _
          _ ≤ tendsto_to_zero_transverse_tendsto.x := tendsto_to_zero_transverse_tendsto.num_le w_measure
          _ ≤ _ := hn
      · intro ν hν kernel_nonzero_2
        by_contra h1
        obtain ⟨a1, a2, a3⟩ := hpres ν τ u h1
        obtain ⟨choice_2_aI1_n1_le_k0_2T, choice_a_n1_bound, card_le_two_pow_T⟩ := hpres w_measure τ u h0
        have hb : tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure w_measure := by
          rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 error_nonzero).2]
        rcases tendsto_to_zero_transverse_tendsto.reduced_matrix_construction ν w_measure kernel_nonzero_2 hb τ a3 card_le_two_pow_T with h | h <;> linarith
  · intro τ u hu
    rw [h_norm_bound_9]
    refine Finset.sum_eq_zero fun ν _ => ?_
    by_contra h
    obtain ⟨a1, a2, -⟩ := hpres ν τ u h
    have h0 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.start ν * tendsto_to_zero_transverse_tendsto.η := by positivity
    have h2 := tendsto_to_zero_transverse_tendsto.sup_exp_bound_upper_bound ν
    rcases hu with hu | hu <;> linarith
  · intro τ u
    apply hcong
    rw [h_move_eq_2]
    have e1 : u / tendsto_to_zero_transverse_tendsto.η = u / (tendsto_to_zero_transverse_tendsto.η / R.M₀) / R.M₀ := by field_simp
    have e2 : tendsto_to_zero_transverse_tendsto.η / R.M₀ * ⌊u / (tendsto_to_zero_transverse_tendsto.η / R.M₀)⌋ / tendsto_to_zero_transverse_tendsto.η = (⌊u / (tendsto_to_zero_transverse_tendsto.η / R.M₀)⌋ : ℝ) / R.M₀ := by
      field_simp
    rw [e1, e2]
    exact floor_div_nat_idempotent _ hM
  · intro τ
    have boolean_component_weight : Real.log tendsto_to_zero_transverse_tendsto.x / R.rescaled_eta = ((tendsto_to_zero_transverse_tendsto.K * R.M₀ : ℕ) : ℝ) := by
      rw [h_move_eq_2, ← tendsto_to_zero_transverse_tendsto.frame_K_transformation]; push_cast; field_simp
    have he : ∀ t : ℝ, t * (tendsto_to_zero_transverse_tendsto.η / R.M₀) / tendsto_to_zero_transverse_tendsto.η = t / R.M₀ := fun t => by field_simp
    have h_m_le_z : (0 : ℤ) < R.M₀ := by exact_mod_cast hM
    rw [step_function_discontinuity_count, boolean_component_weight, Int.ceil_natCast]
    have v_le_bound_expr : ∀ k ∈ (Finset.Ico (-1 : ℤ) ((tendsto_to_zero_transverse_tendsto.K * R.M₀ : ℕ) + 1)).filter
        (fun k : ℤ => tendsto_to_zero_transverse_tendsto.field_access b τ (k * R.rescaled_eta) ≠ tendsto_to_zero_transverse_tendsto.field_access b τ ((k + 1) * R.rescaled_eta)),
        k + 1 = ⌊((k : ℝ) + 1) / R.M₀⌋ * R.M₀ := by
      intro k hk
      apply floor_div_jump_implies_multiple hM
      intro h
      apply (Finset.mem_filter.1 hk).2
      apply hcong
      rw [h_move_eq_2, he, he]
      exact h
    calc _ ≤ (Finset.Icc (0 : ℤ) (tendsto_to_zero_transverse_tendsto.K + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun k : ℤ => ⌊((k : ℝ) + 1) / R.M₀⌋)
          · intro k hk
            have h1 := v_le_bound_expr k hk
            have h2 := (Finset.mem_filter.1 hk).1
            rw [Finset.mem_Ico] at h2
            push_cast at h2
            simp only [Finset.mem_coe, Finset.mem_Icc]
            constructor
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show ⌊((k : ℝ) + 1) / R.M₀⌋ ≤ -1 by omega) h_m_le_z.le
              linarith
            · by_contra hc
              have := Int.mul_le_mul_of_nonneg_right
                (show (tendsto_to_zero_transverse_tendsto.K : ℤ) + 2 ≤ ⌊((k : ℝ) + 1) / R.M₀⌋ by omega) h_m_le_z.le
              linarith
          · intro k hk k' hk' coroot_commutes_with_other_e
            have h1 := v_le_bound_expr k hk
            have h2 := v_le_bound_expr k' hk'
            simp only at coroot_commutes_with_other_e
            rw [coroot_commutes_with_other_e] at h1
            linarith
      _ = tendsto_to_zero_transverse_tendsto.K + 2 := by rw [Int.card_Icc]; omega

end spectral_character_approximation.stepped_function_inequalities
