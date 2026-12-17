module
public import Proofs.flat_indicator_diophantine
public import Proofs.log_integral_indicator_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.log_interval_integral_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def log_interval_lower (E : main_structure_spectral_character_approximation L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one))) (Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j))

def log_interval_upper (E : main_structure_spectral_character_approximation L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) - (E.N₁ : ℝ) * E.g.η) (Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)))

open Classical in
def indices_covered_by_set (E : main_structure_spectral_character_approximation L) (a₀ : ℝ) (s : Finset ℝ) : Finset ℕ :=
  (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter fun j => ∃ v ∈ s,
    Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ≤ v ∧ v ≤ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j)

theorem card_le_card_of_covered_indices (E : main_structure_spectral_character_approximation L) {a₀ : ℝ} (ha : 0 < a₀) (s : Finset ℝ) : (indices_covered_by_set E a₀ s).card ≤ s.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s,
      Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ≤ v ∧ v ≤ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) then hj.choose else 0)
    ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [dif_pos hj']
    exact hj'.choose_spec.1
  · intro j hj j' hj' he
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hj').2
    simp only [dif_pos h1, dif_pos h2] at he
    have s1 := h1.choose_spec.2
    have s2 := h2.choose_spec.2
    rw [he] at s1
    exact log_integral_indicator_bounds.index_uniqueness_by_log_interval E ha s1.1 s1.2 s2.1 s2.2

theorem interval_integrable_bounded {F : ℝ → ℝ} {l M : ℝ} (hl : 0 ≤ l) (hF : Measurable F)
    (hM : ∀ u ∈ Set.Ioc 0 l, |F u| ≤ M) : IntervalIntegrable F MeasureTheory.volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hF.aestronglyMeasurable ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)

theorem interval_integrable_finite_sum_indicators {ι : Type} (t : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (c : ι → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable (fun u => ∑ i ∈ t, (A i).indicator (fun _ => c i) u) MeasureTheory.volume 0 l := by
  refine interval_integrable_bounded (M := ∑ i ∈ t, |c i|) hl
    (Finset.measurable_sum t fun i _ => measurable_const.indicator (hA i)) fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hu : u ∈ A i <;> simp [Set.indicator_apply, hu]

theorem indicator_integral_bound {a b c l : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..l, (Set.Ico a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  rw [intervalIntegral.integral_of_le hl, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const]
  have hmeas : (MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b) ≤ ENNReal.ofReal (b - a) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans Real.volume_Ico.le
  have h1 := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) hmeas
  calc _ = ((MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b)).toReal * c := rfl
    _ ≤ (b - a) * c := mul_le_mul_of_nonneg_right h1 hc
    _ = c * (b - a) := mul_comm _ _

theorem sum_indicator_integral_bound {ι : Type} (t : Finset ι) (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {l : ℝ} (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..l, ∑ i ∈ t, (Set.Ico (a i) (b i)).indicator (fun _ => c i) u ≤ ∑ i ∈ t, c i * (b i - a i) := by
  rw [intervalIntegral.integral_finset_sum fun i _ => interval_integrable_bounded (M := |c i|) hl
    (measurable_const.indicator measurableSet_Ico) fun u _ => by
      by_cases hu : u ∈ Set.Ico (a i) (b i) <;> simp [Set.indicator_apply, hu]]
  exact Finset.sum_le_sum fun i _ => indicator_integral_bound hl (hab i) (hc i)

set_option maxHeartbeats 400000 in
theorem interleave_point_eq_shift_inf {E : main_structure_spectral_character_approximation L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.flat_structure_diophantine_approximation_main_10 a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r : ℝ} (hnr : (n : ℝ) ≤ r) {s : Finset ℝ}
    (hs : ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u') {u : ℝ} (hu : 0 ≤ u) :
    a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_lower E a₀ j).indicator (fun _ => E.exponential_threshold_diophantine_approximation_main_10 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ indices_covered_by_set E a₀ s, (log_interval_lower E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_upper E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
  classical
  have ha := h.a_pos_2
  have rational_in_zmultiples_implies_zero : 0 ≤ S k τ u := h.nonneg k τ u
  have bilinear_form_neg_left : S k τ u ≤ n :=
    le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := quadratic_form_real_part_nonnegativity.trans hnr
  have phi_bound : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
    have : S k τ u / 2 ≤ r := by linarith
    linarith [mul_nonneg rational_in_zmultiples_implies_zero (sub_nonneg.2 this)]
  have phi_coeff_eq : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
    linarith [mul_le_mul_of_nonneg_left bilinear_form_neg_left hr0, sq_nonneg (S k τ u)]
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  have is_homogeneous : 0 < (E.N₁ : ℝ) * E.g.η := mul_pos (by linarith) hη
  have product_nonneg_2 : 0 ≤ r * n * a₀ := by positivity
  have ideal_restriction_norm_bound : ∀ j, 0 < E.exponential_threshold_diophantine_approximation_main_10 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hψ : ∀ j, 0 ≤ E.exponential_threshold_diophantine_approximation_main_10 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast main_structure_spectral_character_approximation.flat_bounded_by_n h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (ideal_restriction_norm_bound j).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have T1 : 0 ≤ ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_lower E a₀ j).indicator (fun _ => E.exponential_threshold_diophantine_approximation_main_10 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hψ j) _
  have iterated_tower_bounds : 0 ≤ ∑ j ∈ indices_covered_by_set E a₀ s, (log_interval_lower E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => product_nonneg_2) _
  have approximation_hypotheses_valuation_definitions : 0 ≤ ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_upper E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => product_nonneg_2) _
  have diophantine_approximation_and_covering : 0 ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by positivity
  have hL : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ r * n * a₀ :=
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul phi_coeff_eq he1 he0.le (by positivity)) ha.le
      _ = r * n * a₀ := by ring
  by_cases h0 : S k τ u = 0
  · have : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) = 0 := by rw [h0]; ring
    linarith
  obtain ⟨kernel_witness, h_support_bound_6⟩ := h.supp k τ u h0
  have hμ0 : 0 < a₀ * Real.exp (-u) := mul_pos ha he0
  have h_valuation_eq_2 : a₀ * Real.exp (-u) ≤ a₀ := mul_le_of_le_one_right ha.le he1
  have h_log_disc_identity : Real.log (a₀ / (a₀ * Real.exp (-u))) = u := by
    rw [show a₀ / (a₀ * Real.exp (-u)) = Real.exp u by rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hhi : ∀ j, Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η :=
    log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_3 E ha
  have hlo : ∀ j, Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.eta_times_n1_minus_one := log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_2 E ha
  have h_log_decomposition : Real.log (a₀ * Real.exp (-u)) = Real.log a₀ - u := by
    rw [Real.log_mul ha.ne' he0.ne', Real.log_exp]; ring
  have h1 : Real.log E.g.β < Real.log a₀ - u := h_log_decomposition ▸ Real.log_lt_log hβ kernel_witness
  have h3 : a₀ * Real.exp (-u) ≤ E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup := h_support_bound_6.trans (log_integral_indicator_bounds.sequence_E_monotone E (Nat.sub_le _ _))
  have h5 : Real.log (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup) = Real.log E.g.β + E.alg_closure_zmod_p_unitary_approximation_setup * E.N₁ * E.g.η := by
    unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
    rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log a₀ - u ≤ Real.log E.g.β + E.alg_closure_zmod_p_unitary_approximation_setup * E.N₁ * E.g.η := h_log_decomposition ▸ h5 ▸ Real.log_le_log hμ0 h3
  have height_of_finite_family_nonneg : 0 < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := div_pos (by linarith) is_homogeneous
  have weighted_sum_bound_sieve_approximation_implications : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by
    rw [div_le_iff₀ is_homogeneous]; linarith
  have hc1 : 1 ≤ ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 height_of_finite_family_nonneg).ne'
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ - 1 := ⟨_, rfl⟩
  have j_plus_one_le_t : (j : ℝ) < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := by
    have := Nat.ceil_lt_add_one height_of_finite_family_nonneg.le
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith
  have main_theorem_conjugation_vanishing : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ (j : ℝ) + 1 := by
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith [Nat.le_ceil ((Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η))]
  have j_not_in_k : j < E.alg_closure_zmod_p_unitary_approximation_setup := by
    have : ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ ≤ E.alg_closure_zmod_p_unitary_approximation_setup := Nat.ceil_le.2 weighted_sum_bound_sieve_approximation_implications
    omega
  have hu1 : u < Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) := by
    have := (lt_div_iff₀ is_homogeneous).1 j_plus_one_le_t
    rw [hhi]; linarith
  have hu2 : Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) - (E.N₁ : ℝ) * E.g.η ≤ u := by
    have := (div_le_iff₀ is_homogeneous).1 main_theorem_conjugation_vanishing
    rw [hhi]; linarith
  by_cases hlj : Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ≤ u
  · have hPc : u ∈ log_interval_lower E a₀ j := ⟨hlj, hu1⟩
    have h_height_bound_14 := ideal_restriction_norm_bound j
    have h_exp_threshold : E.exponential_threshold_diophantine_approximation_main_10 j < a₀ * Real.exp (-u) := by
      have reduction_coordinate_height_dichotomy := (Real.lt_log_iff_exp_lt (div_pos ha h_height_bound_14)).1 hu1
      rw [lt_div_iff₀ h_height_bound_14] at reduction_coordinate_height_dichotomy
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos u)]
      linarith
    have h_exp_bound_2 : a₀ * Real.exp (-u) ≤ E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one := by
      have reduction_coordinate_height_dichotomy := (Real.log_le_iff_le_exp (div_pos ha (by positivity))).1 hlj
      rw [div_le_iff₀ (by positivity)] at reduction_coordinate_height_dichotomy
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      linarith
    have hypothesis_intro : a₀ * Real.exp (-u) ∈ E.union_of_sets_for_block j := by
      rw [log_integral_indicator_bounds.set_index_unique E j]
      exact ⟨h_exp_threshold, h_exp_bound_2⟩
    by_cases hb : j ∈ indices_covered_by_set E a₀ s
    · have h7 : r * n * a₀ ≤ ∑ j ∈ indices_covered_by_set E a₀ s, (log_interval_lower E a₀ j).indicator (fun _ => r * n * a₀) u := by
        have := Finset.single_le_sum (f := fun j' => (log_interval_lower E a₀ j').indicator (fun _ => r * n * a₀) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => product_nonneg_2) _) hb
        rwa [Set.indicator_of_mem hPc] at this
      linarith
    · have boolean_component_weight : ∀ v ∈ s, v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v := by
        intro v hvs
        by_contra hc
        push_neg at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 j_not_in_k, v, hvs, hc.1, hc.2⟩)
      have hconst := log_integral_indicator_bounds.f_constant_on_log_interval E ha (hs k) boolean_component_weight hypothesis_intro
      have hF : (E.flat a₀ (S k) τ j : ℝ) = S k τ (Real.log (a₀ / (a₀ * Real.exp (-u)))) :=
        log_integral_indicator_bounds.block_sum_eq_f_value (fun τ' u' => h.nat k τ' u') hypothesis_intro hconst
      rw [h_log_disc_identity] at hF
      have hlen0 : 0 ≤ E.eta_times_n1_minus_one := by unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; exact mul_nonneg (by linarith) hη.le
      have h_eta_bound : E.eta_times_n1_minus_one ≤ (E.N₁ : ℝ) * E.g.η := by unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; linarith
      have sieve_nonzero_cond : a₀ * Real.exp (-u) - E.exponential_threshold_diophantine_approximation_main_10 j ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := by
        have hq : 0 < a₀ * Real.exp (-u) / E.exponential_threshold_diophantine_approximation_main_10 j := div_pos hμ0 h_height_bound_14
        have g1 := Real.one_sub_inv_le_log_of_pos hq
        have g2 : Real.log (a₀ * Real.exp (-u) / E.exponential_threshold_diophantine_approximation_main_10 j) ≤ E.eta_times_n1_minus_one := by
          rw [Real.log_le_iff_le_exp hq, div_le_iff₀ h_height_bound_14]
          linarith
        rw [inv_div] at g1
        have eta2_over_eta3_cubed : a₀ * Real.exp (-u) - E.exponential_threshold_diophantine_approximation_main_10 j = a₀ * Real.exp (-u) * (1 - E.exponential_threshold_diophantine_approximation_main_10 j / (a₀ * Real.exp (-u))) := by
          field_simp
        rw [eta2_over_eta3_cubed]
        calc a₀ * Real.exp (-u) * (1 - E.exponential_threshold_diophantine_approximation_main_10 j / (a₀ * Real.exp (-u))) ≤ a₀ * Real.exp (-u) * E.eta_times_n1_minus_one :=
              mul_le_mul_of_nonneg_left (by linarith) hμ0.le
          _ ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := mul_le_mul h_valuation_eq_2 h_eta_bound hlen0 ha.le
      have z_sub_x_ne_zero : E.exponential_threshold_diophantine_approximation_main_10 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
          ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_lower E a₀ j).indicator (fun _ =>
          E.exponential_threshold_diophantine_approximation_main_10 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
            ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u := by
        have := Finset.single_le_sum (f := fun j' => (log_interval_lower E a₀ j').indicator (fun _ => E.exponential_threshold_diophantine_approximation_main_10 j' *
          (r * (E.flat a₀ (S k) τ j' : ℝ) - (E.flat a₀ (S k) τ j' : ℝ) * ((E.flat a₀ (S k) τ j' : ℝ) - 1) / 2)) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hψ j') _) (Finset.mem_range.2 j_not_in_k)
        rwa [Set.indicator_of_mem hPc] at this
      rw [hF] at z_sub_x_ne_zero
      have h_sub_ne_zero : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) =
          E.exponential_threshold_diophantine_approximation_main_10 j * (r * S k τ u - S k τ u ^ 2 / 2) +
            (a₀ * Real.exp (-u) - E.exponential_threshold_diophantine_approximation_main_10 j) * (r * S k τ u - S k τ u ^ 2 / 2) := by ring
      have eval_sum_result : (a₀ * Real.exp (-u) - E.exponential_threshold_diophantine_approximation_main_10 j) * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) := mul_le_mul sieve_nonzero_cond phi_coeff_eq phi_bound (by positivity)
      have hd_one_one : E.exponential_threshold_diophantine_approximation_main_10 j * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          E.exponential_threshold_diophantine_approximation_main_10 j * (r * S k τ u - S k τ u * (S k τ u - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h_height_bound_14.le
      have h12 : a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
        have : 0 ≤ r * n * a₀ * ((E.N₁ : ℝ) * E.g.η) := by positivity
        linarith
      linarith
  · have hG : u ∈ log_interval_upper E a₀ j := by
      simp only [log_interval_upper, Set.mem_Ico]
      exact ⟨hu2, not_le.1 hlj⟩
    have h7 : r * n * a₀ ≤ ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_upper E a₀ j).indicator (fun _ => r * n * a₀) u := by
      have := Finset.single_le_sum (f := fun j' => (log_interval_upper E a₀ j').indicator (fun _ => r * n * a₀) u)
        (fun j' _ => Set.indicator_nonneg (fun _ _ => product_nonneg_2) _) (Finset.mem_range.2 j_not_in_k)
      rwa [Set.indicator_of_mem hG] at this
    linarith

theorem step_filter_upper_bound {E : main_structure_spectral_character_approximation L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.flat_structure_diophantine_approximation_main_10 a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r l : ℝ} (hnr : (n : ℝ) ≤ r) (hl : 0 ≤ l)
    (hmeas : Measurable (S k τ)) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) +
        r * n * a₀ * (2 * (E.N₁ * E.g.η) * l + J * E.eta_times_n1_minus_one + E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η) := by
  classical
  obtain ⟨s, witness_not_subset, hs⟩ := h.common_energy_set_of_element τ
  have ha := h.a_pos_2
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := quadratic_form_real_part_nonnegativity.trans hnr
  have product_nonneg_2 : 0 ≤ r * n * a₀ := by positivity
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have hη := E.g.h_eta_pos_4
  have hlen0 : 0 ≤ E.eta_times_n1_minus_one := by unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; exact mul_nonneg (by linarith) hη.le
  have hB : ((indices_covered_by_set E a₀ s).card : ℝ) ≤ J := by exact_mod_cast (card_le_card_of_covered_indices E ha s).trans witness_not_subset
  have hlo : ∀ j, Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) = Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) - E.eta_times_n1_minus_one := by
    intro j
    rw [log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_2 E ha, log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_3 E ha]
  have hψ : ∀ j, 0 ≤ E.exponential_threshold_diophantine_approximation_main_10 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast main_structure_spectral_character_approximation.flat_bounded_by_n h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (mul_pos E.g.beta_pos_x (Real.exp_pos _)).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have hint : IntervalIntegrable (fun u => a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)))
      MeasureTheory.volume 0 l := by
    refine interval_integrable_bounded (M := a₀ * (r * n)) hl (by fun_prop) fun u hu => ?_
    have rational_in_zmultiples_implies_zero : 0 ≤ S k τ u := h.nonneg k τ u
    have bilinear_form_neg_left : S k τ u ≤ n :=
      le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
    have phi_bound : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
      have : S k τ u / 2 ≤ r := by linarith
      linarith [mul_nonneg rational_in_zmultiples_implies_zero (sub_nonneg.2 this)]
    have phi_coeff_eq : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
      linarith [mul_le_mul_of_nonneg_left bilinear_form_neg_left hr0, sq_nonneg (S k τ u)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.1])
    rw [abs_of_nonneg (by positivity)]
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul phi_coeff_eq he1 (Real.exp_pos _).le (by positivity)) ha.le
      _ = a₀ * (r * n) := by ring
  have i_two_ge_one := interval_integrable_finite_sum_indicators (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup) (log_interval_lower E a₀) (fun _ => measurableSet_Ico)
    (fun j => E.exponential_threshold_diophantine_approximation_main_10 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
      ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) hl
  have alpha_plus_three_le_two_pow_i_two := interval_integrable_finite_sum_indicators (indices_covered_by_set E a₀ s) (log_interval_lower E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have index_type_d_lower_bound_one := interval_integrable_finite_sum_indicators (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup) (log_interval_upper E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have k_times_index_type_d_bounded_by : IntervalIntegrable (fun _ : ℝ => r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l :=
    intervalIntegrable_const
  have y2_lower_bound_by_one : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_lower E a₀ j).indicator (fun _ => E.exponential_threshold_diophantine_approximation_main_10 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ indices_covered_by_set E a₀ s, (log_interval_lower E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l := i_two_ge_one.add alpha_plus_three_le_two_pow_i_two
  have interval_integrable : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_lower E a₀ j).indicator (fun _ => E.exponential_threshold_diophantine_approximation_main_10 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ indices_covered_by_set E a₀ s, (log_interval_lower E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_upper E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l :=
    y2_lower_bound_by_one.add index_type_d_lower_bound_one
  have h_interval_integ : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_lower E a₀ j).indicator (fun _ => E.exponential_threshold_diophantine_approximation_main_10 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ indices_covered_by_set E a₀ s, (log_interval_lower E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_upper E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l := interval_integrable.add k_times_index_type_d_bounded_by
  have analytic_function_properties : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_lower E a₀ j).indicator (fun _ => E.exponential_threshold_diophantine_approximation_main_10 j *
                                    (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u ≤
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    refine (sum_indicator_integral_bound (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup) (fun j => Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)))
      (fun j => Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j)) (fun j => E.exponential_threshold_diophantine_approximation_main_10 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2))
      (fun j => by simp only [hlo]; linarith) hψ hl).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hlo]
    ring
  have majorant_and_smoothness : ∫ u in (0 : ℝ)..l, ∑ j ∈ indices_covered_by_set E a₀ s, (log_interval_lower E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      J * (r * n * a₀ * E.eta_times_n1_minus_one) := by
    refine (sum_indicator_integral_bound (indices_covered_by_set E a₀ s) (fun j => Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)))
      (fun j => Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j)) (fun _ => r * n * a₀) (fun j => by simp only [hlo]; linarith)
      (fun _ => product_nonneg_2) hl).trans ?_
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) -
      Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one))) = r * n * a₀ * E.eta_times_n1_minus_one by rw [hlo]; ring,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have modular_form_estimates : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (log_interval_upper E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      E.alg_closure_zmod_p_unitary_approximation_setup * (r * n * a₀ * E.g.η) := by
    refine (sum_indicator_integral_bound (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup) (fun j => Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) - (E.N₁ : ℝ) * E.g.η)
      (fun j => Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one))) (fun _ => r * n * a₀)
      (fun j => by simp only [hlo]; unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; linarith) (fun _ => product_nonneg_2) hl).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) -
      (Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) - (E.N₁ : ℝ) * E.g.η)) = r * n * a₀ * E.g.η by
        rw [hlo]; unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmono := intervalIntegral.integral_mono_on hl hint h_interval_integ fun u hu => interleave_point_eq_shift_inf h k τ hnr hs hu.1
  rw [intervalIntegral.integral_add interval_integrable k_times_index_type_d_bounded_by, intervalIntegral.integral_add y2_lower_bound_by_one index_type_d_lower_bound_one,
    intervalIntegral.integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, intervalIntegral.integral_const] at hmono
  rw [← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero] at hmono
  linarith [hmono, analytic_function_properties, majorant_and_smoothness, modular_form_estimates]

end spectral_character_approximation.log_interval_integral_bounds

end
