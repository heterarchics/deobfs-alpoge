module

public import Proofs.galois_triple_sum
public import Proofs.exponential_threshold_sequence

@[expose] public section

noncomputable section

open MeasureTheory

namespace spectral_character_approximation.log_integral_indicator_bounds

open exponential_threshold_sequence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integral_bilinear_bound_log_integral_indicator_bounds (E : main_structure_spectral_character_approximation L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : main_structure_spectral_character_approximation.quotient_valid_sections L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (energy_set_pos : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (cone_satisfaction : ∀ σ j, j < E.alg_closure_zmod_p_unitary_approximation_setup →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v) →
      ∀ μ ∈ E.union_of_sets_for_block j, g σ (Real.log (a₀ / μ)) = c σ j)
    {k : ℕ} (hk : 1 ≤ k) (τ : L ≃ₐ[ℚ] L) :
    ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) (Real.log (a₀ / μ)) ≤
      ∑ j ∈ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun j => j + k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup),
          E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (c (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) +
        4 * (n : ℝ) ^ 2 * (E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) / (E.P : ℝ) ^ k) *
          ((J + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1)) := by
  classical
  set F : L ≃ₐ[ℚ] L := E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k * τ with hF
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hη : 0 < E.g.η := E.g.h_eta_pos_4
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have hN1 : 0 < (E.N₁ : ℝ) - 1 := by linarith
  have lam_pow_bound : (5 : ℝ) ≤ E.P := by exact_mod_cast E.lower_bound_on_M
  have h_degree_bound_13 : 0 < (E.P : ℝ) ^ k := pow_pos (by linarith) k
  have hlen : E.g.η ≤ E.eta_times_n1_minus_one := by unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; nlinarith
  have h_eta_times_n1_bound : E.eta_times_n1_minus_one ≤ E.N₁ * E.g.η := by unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; nlinarith
  have take_length_eq : E.eta_times_n1_minus_one ≤ 1 := by have := E.eta_lower_bound; linarith
  have hlen0 : 0 < E.eta_times_n1_minus_one := lt_of_lt_of_le hη hlen
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ideal_restriction_norm_bound := sequence_positive E
  set f : ℝ → ℝ := fun μ => g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g F (Real.log (a₀ / μ)) with hf_def
  have bilinear_form_neg_left : ∀ μ, f μ ≤ (n : ℝ) ^ 2 := fun μ => by
    rw [sq]; exact mul_le_mul (hgn _ _) (hgn _ _) (hg0 _ _) quadratic_form_real_part_nonnegativity
  have hshift : ∀ μ, 0 < μ →
      Real.log (a₀ / μ) - k * Real.log E.P = Real.log (a₀ / ((E.P : ℝ) ^ k * μ)) := by
    intro μ hμ
    rw [Real.log_div ha.ne' hμ.ne', Real.log_div ha.ne' (mul_pos h_degree_bound_13 hμ).ne', Real.log_mul h_degree_bound_13.ne' hμ.ne',
      Real.log_pow]
    ring
  have hinv : ∀ x, 0 < x → a₀ * Real.exp (-Real.log (a₀ / x)) = x := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (div_pos ha hx)]
    field_simp
  have exists_f_2 : ∀ μ, 0 < μ → f μ ≠ 0 → E.g.β < μ ∧ (E.P : ℝ) ^ k * μ ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) := by
    intro μ hμ kernel_nonzero_2
    have h1 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) ≠ 0 := fun h => kernel_nonzero_2 (by simp only [hf_def, h, zero_mul])
    have h2 : g F (Real.log (a₀ / μ)) ≠ 0 := fun h => kernel_nonzero_2 (by simp only [hf_def, h, mul_zero])
    have s1 := (hsupp τ _ h1).2
    have s2 := (hsupp F _ h2).1
    rw [hshift μ hμ, hinv _ (by positivity)] at s1
    rw [hinv _ hμ] at s2
    exact ⟨s2, s1⟩
  have h_integral_nonneg_2 : 0 ≤ 4 * (n : ℝ) ^ 2 * (E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) / (E.P : ℝ) ^ k) *
      ((J + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (ideal_restriction_norm_bound _).le h_degree_bound_13.le))
      (add_nonneg (mul_nonneg (by positivity) hlen0.le) (one_div_nonneg.2 hN1.le))
  have sum_nonneg_3 : 0 ≤ ∑ j ∈ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun j => j + k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup),
      E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (c F j : ℝ) * c τ (j + k * E.m₁) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (ideal_restriction_norm_bound j).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have final_assembly_result : (k + 1) * E.m₁ = k * E.m₁ + E.m₁ := by ring
  have h_e_2 := E.m1_le_closure
  by_cases hM : (k + 1) * E.m₁ ≤ E.alg_closure_zmod_p_unitary_approximation_setup
  swap
  · have hz : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ = 0 := by
      intro μ hμ
      by_contra kernel_nonzero_2
      obtain ⟨h1, h2⟩ := exists_f_2 μ hμ kernel_nonzero_2
      have hlt : E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ < 0 + k * E.m₁ := by
        rw [final_assembly_result] at hM; rw [zero_add]
        generalize k * E.m₁ = t at hM ⊢
        omega
      have h3 := sequence_strictly_increasing E hlt
      rw [sequence_periodic_scaling_exponential_threshold_sequence, sequence_zero_eq_beta] at h3
      have := mul_lt_mul_of_pos_left h1 h_degree_bound_13
      linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    linarith

  set M := E.alg_closure_zmod_p_unitary_approximation_setup - (k + 1) * E.m₁ with matrix_def_proof
  have hMk : M + k * E.m₁ = E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ := by
    have h := hM
    rw [final_assembly_result] at h
    rw [matrix_def_proof, final_assembly_result]
    generalize k * E.m₁ = t at h ⊢
    omega
  have kt_bound : M ≤ E.alg_closure_zmod_p_unitary_approximation_setup := Nat.sub_le _ _
  set X := E.exponential_threshold_diophantine_approximation_main_10 M with hX
  have h_log_height_nonneg_4 : 0 < X := ideal_restriction_norm_bound M
  have norm_map_le_x : (E.P : ℝ) ^ k * X = E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) := by rw [← hMk, sequence_periodic_scaling_exponential_threshold_sequence]
  have h_mul_div_assoc : E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) / (E.P : ℝ) ^ k = X := by rw [← norm_map_le_x]; field_simp
  rw [h_mul_div_assoc]
  set set_prop : (L ≃ₐ[ℚ] L) → ℕ → Prop := fun σ i => ∀ v ∈ s σ,
    v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 i) < v with h_log_case
  set G := (Finset.range M).filter (fun j => set_prop F j ∧ set_prop τ (j + k * E.m₁)) with hG
  set tangent_cone_condition := (Finset.range M).filter (fun j => ¬(set_prop F j ∧ set_prop τ (j + k * E.m₁))) with h_l1_norm_height
  have j_not_in_k : ∀ j, j < M → j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ j + k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup := by
    intro j hj
    have := Nat.sub_le E.alg_closure_zmod_p_unitary_approximation_setup E.m₁
    have h2 := hMk
    generalize k * E.m₁ = t at h2 ⊢
    constructor <;> omega
  have h_exp_log_j : 1 < Real.exp E.eta_times_n1_minus_one := by linarith [Real.add_one_le_exp E.eta_times_n1_minus_one]
  have h_shift_bound_7 : (tangent_cone_condition.card : ℝ) ≤ 2 * J := by
    have hc : tangent_cone_condition.card ≤ J + J :=
      (crt_collision_bound E ha (s F) (s τ) (k * E.m₁) M).trans (add_le_add (hs F) (hs τ))
    have : (tangent_cone_condition.card : ℝ) ≤ ((J + J : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  have power_series_homogenized_eval : ∀ j ∈ G, (c F j : ℝ) ≤ n ∧ (c τ (j + k * E.m₁) : ℝ) ≤ n := by
    intro j hj
    obtain ⟨h_j_invariant, squared_polynomial_bound, h_mem_graded_ideal⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1, hj2⟩ := j_not_in_k j (Finset.mem_range.1 h_j_invariant)
    have hmem : ∀ i, E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one ∈ E.union_of_sets_for_block i := fun i => by
      rw [interval_is_Ioc]
      exact ⟨by have := mul_lt_mul_of_pos_left h_exp_log_j (ideal_restriction_norm_bound i); linarith, le_rfl⟩
    exact ⟨by rw [← cone_satisfaction F j hj1 squared_polynomial_bound _ (hmem j)]; exact hgn _ _,
      by rw [← cone_satisfaction τ _ hj2 h_mem_graded_ideal _ (hmem _)]; exact hgn _ _⟩

  have hind : ∀ a b C : ℝ, Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => C)) := fun a b C =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have h_indicator_integral : ∀ a b C : ℝ, a ≤ b → ∫ x, (Set.Ioc a b).indicator (fun _ : ℝ => C) x = (b - a) * C :=
    fun a b C hab => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hpe : ∀ j, E.exponential_threshold_diophantine_approximation_main_10 j ≤ E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one := fun j => by
    have := mul_le_mul_of_nonneg_left h_exp_log_j.le (ideal_restriction_norm_bound j).le
    linarith
  have independent_on_Z : ∀ j, E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one ≤ E.exponential_threshold_diophantine_approximation_main_10 (j + 1) := fun j => by
    rw [sequence_recurrence]
    have h3 : 1 ≤ Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η]
    have := mul_le_mul_of_nonneg_left h3 (mul_pos (ideal_restriction_norm_bound j) (Real.exp_pos E.eta_times_n1_minus_one)).le
    linarith
  set S1 : ℝ → ℝ := fun μ => ∑ j ∈ G, (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
    (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ with hS1
  set kth_power_subalgebra_galois_action : ℝ → ℝ := fun μ => ∑ j ∈ tangent_cone_condition, (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
    (fun _ => (n : ℝ) ^ 2) μ with hS2
  set sup_det_linear_independence : ℝ → ℝ := fun μ => ∑ j ∈ Finset.range M,
    (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) (E.exponential_threshold_diophantine_approximation_main_10 (j + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ with det_diophantine
  have h_s_ge_ten : ∀ μ, 0 ≤ S1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have s_pow_20_pos : ∀ μ, 0 ≤ kth_power_subalgebra_galois_action μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have h_self_pow : ∀ μ, 0 ≤ sup_det_linear_independence μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have integrable_sum : Integrable S1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have integrable_triangulation : Integrable kth_power_subalgebra_galois_action := integrable_finset_sum _ fun j _ => hind _ _ _
  have h_integrable_det : Integrable sup_det_linear_independence := integrable_finset_sum _ fun j _ => hind _ _ _
  have existence_special_eigenvector : ∀ μ, 0 < μ → f μ ≤ S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ := by
    intro μ hμ
    by_cases kernel_nonzero_2 : f μ = 0
    · rw [kernel_nonzero_2]; linarith [h_s_ge_ten μ, s_pow_20_pos μ, h_self_pow μ]
    obtain ⟨kernel_witness, ha_witness_2⟩ := exists_f_2 μ hμ kernel_nonzero_2
    have h_basic_bounds : μ ≤ X := by
      rw [← norm_map_le_x] at ha_witness_2
      exact le_of_mul_le_mul_left ha_witness_2 h_degree_bound_13
    have omega1_relation : M ≠ 0 := by
      intro h0
      have : X = E.g.β := by rw [hX, h0, sequence_zero_eq_beta]
      linarith
    have hex : ∃ i, μ ≤ E.exponential_threshold_diophantine_approximation_main_10 (i + 1) :=
      ⟨M - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero omega1_relation)]; exact h_basic_bounds⟩
    have hj1 : μ ≤ E.exponential_threshold_diophantine_approximation_main_10 (Nat.find hex + 1) := Nat.find_spec hex
    have hj0 : E.exponential_threshold_diophantine_approximation_main_10 (Nat.find hex) < μ := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, sequence_zero_eq_beta]; exact kernel_witness
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact lt_of_not_ge this
    have h_j_invariant : Nat.find hex < M := by
      have := Nat.find_min' hex (show μ ≤ E.exponential_threshold_diophantine_approximation_main_10 (M - 1 + 1) by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero omega1_relation)]; exact h_basic_bounds)
      omega
    set j := Nat.find hex with h_j_def_2
    have h_j_in_range : j ∈ Finset.range M := Finset.mem_range.2 h_j_invariant
    by_cases opaque_X_property_from_group_data : μ ≤ E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one
    · have hI : μ ∈ Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) := ⟨hj0, opaque_X_property_from_group_data⟩
      by_cases hgd : set_prop F j ∧ set_prop τ (j + k * E.m₁)
      · have h_j_le_g : j ∈ G := Finset.mem_filter.2 ⟨h_j_in_range, hgd⟩
        obtain ⟨h_pair_snd, h_exists_10⟩ := j_not_in_k j h_j_invariant
        have e1 : g F (Real.log (a₀ / μ)) = c F j :=
          cone_satisfaction F j h_pair_snd hgd.1 μ (by rw [interval_is_Ioc]; exact hI)
        have hI' : (E.P : ℝ) ^ k * μ ∈ E.union_of_sets_for_block (j + k * E.m₁) := by
          rw [interval_is_Ioc, sequence_periodic_scaling_exponential_threshold_sequence]
          exact ⟨mul_lt_mul_of_pos_left hj0 h_degree_bound_13, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_degree_bound_13.le⟩
        have e2 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) = c τ (j + k * E.m₁) := by
          rw [hshift μ hμ]; exact cone_satisfaction τ _ h_exists_10 hgd.2 _ hI'
        have hfμ : f μ = (c F j : ℝ) * c τ (j + k * E.m₁) := by
          simp only [hf_def, e1, e2]; ring
        have hle : f μ ≤ S1 μ := by
          rw [hfμ, hS1]
          calc (c F j : ℝ) * c τ (j + k * E.m₁)
              = (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
                  (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 i)
                  (E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one)).indicator (fun _ => (c F i : ℝ) * c τ (i + k * E.m₁)) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_j_le_g
        linarith [s_pow_20_pos μ, h_self_pow μ]
      · have h_valuation_bound_12 : j ∈ tangent_cone_condition := Finset.mem_filter.2 ⟨h_j_in_range, hgd⟩
        have hle : (n : ℝ) ^ 2 ≤ kth_power_subalgebra_galois_action μ := by
          rw [hS2]
          calc (n : ℝ) ^ 2 = (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
                  (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 i)
                  (E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one)).indicator (fun _ => (n : ℝ) ^ 2) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_valuation_bound_12
        linarith [bilinear_form_neg_left μ, h_s_ge_ten μ, h_self_pow μ]
    · have point_map_eval : μ ∈ Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) (E.exponential_threshold_diophantine_approximation_main_10 (j + 1)) := ⟨lt_of_not_ge opaque_X_property_from_group_data, hj1⟩
      have hle : (n : ℝ) ^ 2 ≤ sup_det_linear_independence μ := by
        rw [det_diophantine]
        calc (n : ℝ) ^ 2 = (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) (E.exponential_threshold_diophantine_approximation_main_10 (j + 1))).indicator
                (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem point_map_eval]
          _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one)
                (E.exponential_threshold_diophantine_approximation_main_10 (i + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ)
              (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) h_j_in_range
      linarith [bilinear_form_neg_left μ, h_s_ge_ten μ, s_pow_20_pos μ]

  have rational_in_zmultiples_implies_zero : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (hg0 _ _) (hg0 _ _)
  have term_nairsn : Integrable (fun μ => S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ) := (integrable_sum.add integrable_triangulation).add h_integrable_det
  have mixed_sub : ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ in Set.Ioi 0, (S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => rational_in_zmultiples_implies_zero μ) term_nairsn.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => existence_special_eigenvector μ hμ)
  have second_order_expansion_identity_derivation_extension : ∫ μ in Set.Ioi 0, (S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ) ≤ ∫ μ, (S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ) :=
    setIntegral_le_integral term_nairsn
      (Filter.Eventually.of_forall fun μ => by
        show (0 : ℝ) ≤ S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ
        linarith [h_s_ge_ten μ, s_pow_20_pos μ, h_self_pow μ])
  have hsplit : ∫ μ, (S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ) = (∫ μ, S1 μ) + (∫ μ, kth_power_subalgebra_galois_action μ) + ∫ μ, sup_det_linear_independence μ := by
    have e1 := integral_add (integrable_sum.add integrable_triangulation) h_integrable_det
    have e2 := integral_add integrable_sum integrable_triangulation
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  have hI1 : ∫ μ, S1 μ = ∑ j ∈ G, (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one - E.exponential_threshold_diophantine_approximation_main_10 j) *
      ((c F j : ℝ) * c τ (j + k * E.m₁)) := by
    simp only [hS1]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_indicator_integral _ _ _ (hpe j)
  have hI2 : ∫ μ, kth_power_subalgebra_galois_action μ = ∑ j ∈ tangent_cone_condition, (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one - E.exponential_threshold_diophantine_approximation_main_10 j) * (n : ℝ) ^ 2 := by
    simp only [hS2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_indicator_integral _ _ _ (hpe j)
  have I_cubed_eq_neg_I : ∫ μ, sup_det_linear_independence μ = ∑ j ∈ Finset.range M,
      (E.exponential_threshold_diophantine_approximation_main_10 (j + 1) - E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) * (n : ℝ) ^ 2 := by
    simp only [det_diophantine]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => h_indicator_integral _ _ _ (independent_on_Z j)
  set cost_structure := ∑ j ∈ Finset.range M, E.exponential_threshold_diophantine_approximation_main_10 j with local_smoothness
  have cost_structure_3 : 0 ≤ cost_structure := Finset.sum_nonneg fun j _ => (ideal_restriction_norm_bound j).le
  have h_sum_bound_22 : (Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η - 1) * cost_structure = X - E.g.β := telescoping_sum_identity_exponential_threshold_sequence E M
  have hr : E.N₁ * E.g.η ≤ Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η - 1 := by
    rw [← Real.exp_add]
    have e : E.eta_times_n1_minus_one + E.g.η = E.N₁ * E.g.η := by unfold main_structure_spectral_character_approximation.eta_times_n1_minus_one; ring
    have := Real.add_one_le_exp (E.eta_times_n1_minus_one + E.g.η)
    linarith
  have h_contradiction : (E.N₁ : ℝ) * E.g.η * cost_structure ≤ X := by
    have := mul_le_mul_of_nonneg_right hr cost_structure_3
    linarith
  have h_eta_in_set : E.g.η * cost_structure ≤ X / ((E.N₁ : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]
    have h0 := mul_nonneg hη.le cost_structure_3
    have e : E.g.η * cost_structure * ((E.N₁ : ℝ) - 1) = (E.N₁ : ℝ) * E.g.η * cost_structure - E.g.η * cost_structure := by ring
    rw [e]
    linarith
  have ball_integral_bound : Real.exp E.eta_times_n1_minus_one - 1 ≤ E.eta_times_n1_minus_one + E.eta_times_n1_minus_one ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := E.eta_times_n1_minus_one) (by rw [abs_of_pos hlen0]; exact take_length_eq)
    linarith [le_abs_self (Real.exp E.eta_times_n1_minus_one - 1 - E.eta_times_n1_minus_one)]

  have analytic_approx : ∑ j ∈ G, (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one - E.exponential_threshold_diophantine_approximation_main_10 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
      ∑ j ∈ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun j => j + k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup),
        E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (c F j : ℝ) * c τ (j + k * E.m₁) + (n : ℝ) ^ 2 * X * E.eta_times_n1_minus_one := by
    have hper : ∀ j ∈ G, (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one - E.exponential_threshold_diophantine_approximation_main_10 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
        E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (c F j : ℝ) * c τ (j + k * E.m₁) + E.eta_times_n1_minus_one ^ 2 * (n : ℝ) ^ 2 * E.exponential_threshold_diophantine_approximation_main_10 j := by
      intro j hj
      obtain ⟨h1, h2⟩ := power_series_homogenized_eval j hj
      have ha' := (ideal_restriction_norm_bound j).le
      have hcc : (c F j : ℝ) * c τ (j + k * E.m₁) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) quadratic_form_real_part_nonnegativity
      have h_const_rank : 0 ≤ (c F j : ℝ) * c τ (j + k * E.m₁) := by positivity
      have q_bracket_bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ball_integral_bound ha') h_const_rank
      have pm_identity := mul_le_mul_of_nonneg_left hcc (mul_nonneg (sq_nonneg E.eta_times_n1_minus_one) ha')
      linarith
    have hsub : G ⊆ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun j => j + k * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup) := by
      intro j hj
      obtain ⟨h_j_invariant, -⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := j_not_in_k j (Finset.mem_range.1 h_j_invariant)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (ideal_restriction_norm_bound j).le) (Nat.cast_nonneg (c F j)))
        (Nat.cast_nonneg (c τ (j + k * E.m₁))))
    have pfaffian_as_determinant_of_submatrix : ∑ j ∈ G, E.exponential_threshold_diophantine_approximation_main_10 j ≤ cost_structure :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (ideal_restriction_norm_bound j).le)
    have h_unit_valuation : E.eta_times_n1_minus_one ^ 2 * cost_structure ≤ E.eta_times_n1_minus_one * X := by
      have a0 := mul_le_mul_of_nonneg_right h_eta_times_n1_bound cost_structure_3
      have a1 := mul_le_mul_of_nonneg_left a0 hlen0.le
      have a2 := mul_le_mul_of_nonneg_left h_contradiction hlen0.le
      linarith
    have choice_2_aI1_n1_le_k0_2T := mul_le_mul_of_nonneg_left pfaffian_as_determinant_of_submatrix (mul_nonneg (sq_nonneg E.eta_times_n1_minus_one) (sq_nonneg (n : ℝ)))
    have choice_a_n1_bound := mul_le_mul_of_nonneg_left h_unit_valuation (sq_nonneg (n : ℝ))
    calc _ ≤ ∑ j ∈ G, (E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.eta_times_n1_minus_one ^ 2 * (n : ℝ) ^ 2 * E.exponential_threshold_diophantine_approximation_main_10 j) := Finset.sum_le_sum hper
      _ = ∑ j ∈ G, E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.eta_times_n1_minus_one ^ 2 * (n : ℝ) ^ 2 * ∑ j ∈ G, E.exponential_threshold_diophantine_approximation_main_10 j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have iterated_tower_bounds_2 : ∑ j ∈ tangent_cone_condition, (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one - E.exponential_threshold_diophantine_approximation_main_10 j) * (n : ℝ) ^ 2 ≤
      2 * J * (2 * E.eta_times_n1_minus_one * X * (n : ℝ) ^ 2) := by
    have zero_character_bounded_denominator : 0 ≤ 2 * E.eta_times_n1_minus_one * X * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlen0.le) h_log_height_nonneg_4.le) (sq_nonneg _)
    have hper : ∀ j ∈ tangent_cone_condition, (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one - E.exponential_threshold_diophantine_approximation_main_10 j) * (n : ℝ) ^ 2 ≤
        2 * E.eta_times_n1_minus_one * X * (n : ℝ) ^ 2 := by
      intro j hj
      have h_j_invariant := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have h_j_single : E.exponential_threshold_diophantine_approximation_main_10 j ≤ X := sequence_monotone_exponential_threshold_sequence E h_j_invariant.le
      have q_bracket_bound := mul_le_mul_of_nonneg_left ball_integral_bound (ideal_restriction_norm_bound j).le
      have hsq : E.eta_times_n1_minus_one ^ 2 ≤ E.eta_times_n1_minus_one := by
        have := mul_le_mul_of_nonneg_left take_length_eq hlen0.le
        linarith
      have pm_identity : E.exponential_threshold_diophantine_approximation_main_10 j * (E.eta_times_n1_minus_one + E.eta_times_n1_minus_one ^ 2) ≤ X * (2 * E.eta_times_n1_minus_one) :=
        mul_le_mul h_j_single (by linarith) (add_nonneg hlen0.le (sq_nonneg _)) h_log_height_nonneg_4.le
      have ev_negation_identity : E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one - E.exponential_threshold_diophantine_approximation_main_10 j ≤ 2 * E.eta_times_n1_minus_one * X := by linarith
      exact mul_le_mul_of_nonneg_right ev_negation_identity (sq_nonneg _)
    calc _ ≤ ∑ _j ∈ tangent_cone_condition, 2 * E.eta_times_n1_minus_one * X * (n : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = tangent_cone_condition.card * (2 * E.eta_times_n1_minus_one * X * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h_shift_bound_7 zero_character_bounded_denominator
  have implies_chain_step : ∑ j ∈ Finset.range M, (E.exponential_threshold_diophantine_approximation_main_10 (j + 1) - E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1) + E.eta_times_n1_minus_one * X) := by
    have hper : ∀ j ∈ Finset.range M, (E.exponential_threshold_diophantine_approximation_main_10 (j + 1) - E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) * (n : ℝ) ^ 2 ≤
        E.g.η * (Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.exponential_threshold_diophantine_approximation_main_10 j := by
      intro j _
      have h4 : 0 < E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one := mul_pos (ideal_restriction_norm_bound j) (Real.exp_pos _)
      have q := mul_le_mul_of_nonneg_left (exp_minus_one_le_x_exp E.g.η) h4.le
      have q' : E.exponential_threshold_diophantine_approximation_main_10 (j + 1) - E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one ≤
          E.g.η * (Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η) * E.exponential_threshold_diophantine_approximation_main_10 j := by
        rw [sequence_recurrence]; linarith
      have := mul_le_mul_of_nonneg_right q' (sq_nonneg (n : ℝ))
      linarith
    have hsum : ∑ j ∈ Finset.range M, E.g.η * (Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.exponential_threshold_diophantine_approximation_main_10 j =
        E.g.η * (Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η) * (n : ℝ) ^ 2 * cost_structure := by
      rw [local_smoothness, Finset.mul_sum]
    have hrS : (Real.exp E.eta_times_n1_minus_one * Real.exp E.g.η) * cost_structure ≤ cost_structure + X := by linarith
    have h_eta_eq : E.g.η * X ≤ E.eta_times_n1_minus_one * X := mul_le_mul_of_nonneg_right hlen h_log_height_nonneg_4.le
    have c1 := mul_le_mul_of_nonneg_left hrS (mul_nonneg hη.le (sq_nonneg (n : ℝ)))
    have c2 := mul_le_mul_of_nonneg_left (add_le_add h_eta_in_set h_eta_eq) (sq_nonneg (n : ℝ))
    calc _ ≤ _ := Finset.sum_le_sum hper
      _ = _ := hsum
      _ ≤ _ := by linarith
  have integral_valued_implies_bounded_denominator : 0 ≤ (n : ℝ) ^ 2 * X * E.eta_times_n1_minus_one := mul_nonneg (mul_nonneg (sq_nonneg _) h_log_height_nonneg_4.le) hlen0.le
  have norm_inv_two_rat_le_one : 0 ≤ (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg h_log_height_nonneg_4.le hN1.le)
  have hq3 : X / ((E.N₁ : ℝ) - 1) = X * (1 / ((E.N₁ : ℝ) - 1)) := by ring
  calc ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ, (S1 μ + kth_power_subalgebra_galois_action μ + sup_det_linear_independence μ) := mixed_sub.trans second_order_expansion_identity_derivation_extension
    _ = _ := by rw [hsplit, hI1, hI2, I_cubed_eq_neg_I]
    _ ≤ _ := by rw [hq3] at implies_chain_step norm_inv_two_rat_le_one; linarith

end spectral_character_approximation.log_integral_indicator_bounds
