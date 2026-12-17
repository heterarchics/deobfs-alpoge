module

public import Proofs.spec_index_filtration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

theorem filtration_error_term_satisfies_bounded_automorphism_family (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) : bounded_measurable_function.is_pull_family E.g F.m' (F.e j) := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hη : 0 < E.g.η := E.g.h_eta_pos_4
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_num_ne_zero : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have reduce_polynomial_identity_to_S : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.alpha_gap_condition n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le reduce_polynomial_identity_to_S
  have norm_bound_2 : ∀ n, F.α n ≤ ((E.A : ℝ≥0) : ℝ) := fun n => by
    rw [hA]; exact (F.kappa_alpha_le_one n).trans (F.filtration_bound n)
  have bound_second : ∀ (t t' : ℕ) (μ : ℝ), μ ∈ E.g.pairing_map t → μ ∈ E.g.pairing_map t' → t ≤ t' := by
    intro t t' μ h h'
    by_contra hlt
    push Not at hlt
    have hc : ((t' : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast hlt
    have h1 : E.g.β * Real.exp (((t' : ℝ) + 1) * E.g.η) ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
      gcongr
    simp only [Parameters.pairing_map, Set.mem_Ioc] at h h'
    linarith [h.1, h'.2]
  have v_le_bound_expr : ∀ (t : ℕ) (μ : ℝ), μ ∈ E.g.pairing_map t → (μ ∈ E.union_of_sets_for_block F.i ↔ t ∈ E.index_block F.i) := by
    intro t μ hμ
    simp only [spectral_character_approximation.main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t', ht', hμ'⟩
      have : t' = t := le_antisymm (bound_second _ _ _ hμ' hμ) (bound_second _ _ _ hμ hμ')
      exact this ▸ ht'
    · intro ht; exact ⟨t, ht, hμ⟩
  have hK : (F.i + 1) * E.N₁ ≤ E.g.K := by
    rw [E.frame_K_transformation, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.relfinrank_bounded_by_prime
  have h_chain_lt : ∀ t ∈ E.index_block F.i, t < E.g.K := by
    intro t ht
    simp only [spectral_character_approximation.main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
    exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) hK
  have hmeas : MeasurableSet (E.union_of_sets_for_block F.i) := by
    unfold spectral_character_approximation.main_structure_spectral_character_approximation.union_of_sets_for_block
    exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)
  have hind : ∀ μ, (E.union_of_sets_for_block F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
    intro μ; unfold Set.indicator; split_ifs <;> simp
  intro τ'
  unfold spectral_character_approximation.main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e spectral_character_approximation.main_structure_spectral_character_approximation.single_automorphism_measure
  by_cases hτ : τ' = F.τ
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro k
      exact (measurable_one.indicator hmeas).const_mul _
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_num_ne_zero).mpr (norm_bound_2 _))) (hind μ)
    · intro k μ
      have : F.α (k + 1 + j) ≤ F.α (k + j) := hanti (by omega)
      try dsimp only
      exact mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (by gcongr)) zero_le
    · intro k hk
      funext μ
      have : F.α (k + j) = 0 := F.alpha_vanishes _ (by have := F.r_le; omega)
      simp [this]
    · intro k t _ μ hμ μ' hμ'
      try dsimp only
      by_cases h1 : t ∈ E.index_block F.i
      · rw [Set.indicator_of_mem ((v_le_bound_expr t μ hμ).mpr h1), Set.indicator_of_mem ((v_le_bound_expr t μ' hμ').mpr h1)]
        rfl
      · rw [Set.indicator_of_notMem (fun h => h1 ((v_le_bound_expr t μ hμ).mp h)),
          Set.indicator_of_notMem (fun h => h1 ((v_le_bound_expr t μ' hμ').mp h))]
    · intro k μ hμ
      have : μ ∉ E.union_of_sets_for_block F.i := by
        intro h
        simp only [spectral_character_approximation.main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at h
        obtain ⟨t, ht, hμt⟩ := h
        exact hμ t (h_chain_lt t ht) hμt
      try dsimp only
      simp [Set.indicator_of_notMem this]
    · intro k μ
      try dsimp only
      exact mul_le_one' (Real.toNNReal_le_one.mpr ((div_le_one h_num_ne_zero).mpr (norm_bound_2 _))) (hind μ)
  · simp only [hτ, ↓reduceIte]
    refine ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

theorem error_term_vanishes_beyond_rank (F : E.filtration_data_diophantine_approximation_main_10) {j : ℕ} (hj : F.r ≤ j) : F.e j = 0 := by
  funext τ' k μ
  have : F.α (k + j) = 0 := F.alpha_vanishes _ (by omega)
  simp [spectral_character_approximation.main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, spectral_character_approximation.main_structure_spectral_character_approximation.single_automorphism_measure, this]

theorem error_term_monotone (F : E.filtration_data_diophantine_approximation_main_10) (k m : ℕ) (μ : ℝ) :
    F.e (k + 1) F.τ m μ ≤ F.e k F.τ m μ ∧ F.e k F.τ (m + 1) μ ≤ F.e (k + 1) F.τ m μ := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_num_ne_zero : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have reduce_polynomial_identity_to_S : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.alpha_gap_condition n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le reduce_polynomial_identity_to_S
  simp only [spectral_character_approximation.main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, spectral_character_approximation.main_structure_spectral_character_approximation.single_automorphism_measure, ↓reduceIte]
  refine ⟨mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal ?_) zero_le, le_of_eq ?_⟩
  · exact div_le_div_of_nonneg_right (hanti (by omega)) h_num_ne_zero.le
  · rw [show m + 1 + k = m + (k + 1) by omega]

theorem error_term_stabilizes_off (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ) {τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ F.τ) : F.e k τ' = F.e (k + 1) τ' := by
  funext k' μ
  simp [spectral_character_approximation.main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, spectral_character_approximation.main_structure_spectral_character_approximation.single_automorphism_measure, h]

theorem error_difference_sandwich_bounds (F : E.filtration_data_diophantine_approximation_main_10) (k m : ℕ) (μ : ℝ) (hT : 1 ≤ E.sc.T)
    (h : (F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ ≠ 0) :
    E.g.β / E.sc.T ^ 2 ≤ (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ∧
      (E.A : ℝ) * ((F.e k F.τ m μ : ℝ) - F.e (k + 1) F.τ m μ) ≤ μ ∧
      E.exponential_threshold_diophantine_approximation_main_10 F.i ≤ μ ∧ μ ≤ growth_bound_term E F.i := by
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_num_ne_zero : 0 < ((E.A : ℝ≥0) : ℝ) := by rw [hA]; positivity
  have reduce_polynomial_identity_to_S : ∀ n, F.α (n + 1) ≤ F.α n := fun n => by
    rcases F.alpha_gap_condition n with h | ⟨h1, _⟩
    · linarith
    · have : 0 ≤ E.g.β / E.sc.T := div_nonneg hβ.le (by linarith)
      linarith
  have hanti : Antitone F.α := antitone_nat_of_succ_le reduce_polynomial_identity_to_S
  have hα0 : ∀ n, 0 ≤ F.α n := fun n => by
    have h1 := hanti (Nat.le_add_right n F.r)
    rw [F.alpha_vanishes (n + F.r) (by omega)] at h1
    exact h1
  simp only [spectral_character_approximation.main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, spectral_character_approximation.main_structure_spectral_character_approximation.single_automorphism_measure, ↓reduceIte,
    ← add_assoc] at h ⊢
  by_cases hμ : μ ∈ E.union_of_sets_for_block F.i
  · rw [Set.indicator_of_mem hμ] at h ⊢
    simp only [Pi.one_apply, mul_one] at h ⊢
    rw [Real.coe_toNNReal _ (div_nonneg (hα0 _) h_num_ne_zero.le),
      Real.coe_toNNReal _ (div_nonneg (hα0 _) h_num_ne_zero.le)] at h ⊢
    have heq : ((E.A : ℝ≥0) : ℝ) * (F.α (m + k) / ((E.A : ℝ≥0) : ℝ) - F.α (m + k + 1) / ((E.A : ℝ≥0) : ℝ)) =
        F.α (m + k) - F.α (m + k + 1) := by
      field_simp
    rw [heq]
    have kernel_nonzero_2 : F.α (m + k) - F.α (m + k + 1) ≠ 0 := by
      intro h0; apply h; rw [div_sub_div_same, h0, zero_div]
    obtain ⟨h1, h2⟩ : E.g.β / E.sc.T ≤ F.α (m + k) - F.α (m + k + 1) ∧
        F.α (m + k) - F.α (m + k + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 F.i := by
      rcases F.alpha_gap_condition (m + k) with h0 | h0
      · exact absurd h0 kernel_nonzero_2
      · exact h0
    simp only [spectral_character_approximation.main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at hμ
    obtain ⟨t, ht, hμt⟩ := hμ
    simp only [spectral_character_approximation.main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
    simp only [Parameters.pairing_map, Set.mem_Ioc] at hμt
    have hη : 0 < E.g.η := E.g.h_eta_pos_4
    have hc1 : (F.i : ℝ) * E.N₁ ≤ t := by exact_mod_cast ht.1
    have norm_inv_two_complex_le_one : (t : ℝ) + 1 ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht.2
    have ideal_restriction_norm_bound : E.exponential_threshold_diophantine_approximation_main_10 F.i ≤ μ := by
      have : E.exponential_threshold_diophantine_approximation_main_10 F.i ≤ E.g.β * Real.exp ((t : ℝ) * E.g.η) := by
        unfold spectral_character_approximation.main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10; gcongr
      linarith [hμt.1]
    have hhi : μ ≤ growth_bound_term E F.i := by
      have : E.g.β * Real.exp (((t : ℝ) + 1) * E.g.η) ≤ growth_bound_term E F.i := by
        unfold growth_bound_term; gcongr
      linarith [hμt.2]
    have h_indep_family_2 : E.g.β / E.sc.T ^ 2 ≤ E.g.β / E.sc.T := by
      gcongr
      · nlinarith
    exact ⟨h_indep_family_2.trans h1, h2.trans ideal_restriction_norm_bound, ideal_restriction_norm_bound, hhi⟩
  · rw [Set.indicator_of_notMem hμ] at h
    simp at h

theorem weight_formula_mid_range (F : E.filtration_data_diophantine_approximation_main_10) (hZT : E.Z ≤ E.sc.T) :
    E.g.β ≤ E.exponential_threshold_diophantine_approximation_main_10 F.i ∧ E.exponential_threshold_diophantine_approximation_main_10 F.i ≤ growth_bound_term E F.i ∧ growth_bound_term E F.i ≤ E.g.β * E.sc.T ^ 2 ∧
      growth_bound_term E F.i / E.exponential_threshold_diophantine_approximation_main_10 F.i ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hη : 0 < E.g.η := E.g.h_eta_pos_4
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have hN : 2 ≤ E.N₁ := E.h_n1_lower_bound
  have hn1 : F.i * E.N₁ ≤ (F.i + 1) * E.N₁ - 1 := by
    apply Nat.le_sub_of_add_le
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (by omega) _
  have hn2 : (F.i + 1) * E.N₁ - 1 ≤ E.g.K := by
    have : (F.i + 1) * E.N₁ ≤ E.g.K := by
      rw [E.frame_K_transformation, Nat.mul_comm E.N₁]; exact Nat.mul_le_mul_right _ F.relfinrank_bounded_by_prime
    omega
  have hc1 : (F.i : ℝ) * E.N₁ ≤ (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have norm_inv_two_complex_le_one : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ (E.g.K : ℝ) := by exact_mod_cast hn2
  have hc3 : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) ≤ ((F.i : ℝ) + 1) * E.N₁ := by
    have : ((F.i + 1) * E.N₁ - 1 : ℕ) ≤ (F.i + 1) * E.N₁ := Nat.sub_le _ _
    exact_mod_cast this
  have h_threshold_pos_2 : 0 < E.exponential_threshold_diophantine_approximation_main_10 F.i := by unfold spectral_character_approximation.main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spectral_character_approximation.main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
    exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (by positivity))
  · unfold spectral_character_approximation.main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10 growth_bound_term
    gcongr
  · unfold growth_bound_term
    have h1 : Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp ((E.g.K : ℝ) * E.g.η) :=
      Real.exp_le_exp.mpr (by gcongr)
    have h2 := E.exp_neg_keta_le_three_pow
    have h3 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    gcongr
    linarith
  · rw [div_le_iff₀ h_threshold_pos_2]
    have exp_nilpotent_intertiner : Real.exp (1 / 50) ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by
      have h1 : Real.exp (1 / 50) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      have h3 : 1 / E.sc.T ≤ 1 / 100 := by gcongr
      have h4 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
      nlinarith
    have hN1 : (E.N₁ : ℝ) * E.g.η ≤ 1 / 50 := E.eta_lower_bound
    have ha : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ (F.i : ℝ) * E.N₁ * E.g.η + 1 / 50 := by
      have : (((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ ((F.i : ℝ) + 1) * E.N₁ * E.g.η := by gcongr
      nlinarith
    unfold spectral_character_approximation.main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10 growth_bound_term
    calc E.g.β * Real.exp ((((F.i + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η)
        ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η + 1 / 50) := by gcongr
      _ = E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * Real.exp (1 / 50) := by
        rw [Real.exp_add]; ring
      _ ≤ E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η) * ((E.P : ℝ) * (1 - 1 / E.sc.T)) := by gcongr
      _ = (E.P : ℝ) * (1 - 1 / E.sc.T) * (E.g.β * Real.exp ((F.i : ℝ) * E.N₁ * E.g.η)) := by ring

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.spectral_index_splitting

end
