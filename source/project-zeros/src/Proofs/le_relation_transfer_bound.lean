module

public import Proofs.zmod_tuple_bijections
public import Proofs.free_lattice_independence
public import Proofs.fiber_partition_decomp
public import Proofs.evaluation_coefficient_linearity
public import Proofs.group_action_distance
public import Proofs.zmod_shift_decomposition
public import Proofs.sieve_sum_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_main_bound.le_relation_transfer

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition

theorem le_act_transfer {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ xi_coe : approximation_data_field_sieve_construction w Γ} {y point_y_coordinate : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act xi_coe point_y_coordinate δ) (h₁ : corner_distance_structure ξ xi_coe 0) (h₂ : corner_distance_structure y point_y_coordinate 0) :
    Le act ξ y δ := by
  have h₁' : corner_distance_structure xi_coe ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : corner_distance_structure point_y_coordinate y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := le_approximate_triangle_y (le_approximate_triangle h h₁') h₂'
  simpa using this

theorem injective_family_le_bound : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ) (C : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ∀ v : option_int_type,
      Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (make_filter_object (w := w) m v (lifted_eval 𝓔 N)) (approximation_data_field_sieve_construction.scaled_cycle (m : ℝ≥0)) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨3000, fun c hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound C hS 𝓔 _ pairwise_ord_bounded _ _ N₁ _ hN₁ v => ?_⟩
  have hT := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.hundred_le_Theta
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have h_card_le_m : (κ : ℝ) * (m + 1) ≤ Θ ^ 3 := by
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    have hm1 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith [hS.hundred_le_Theta]
    calc (κ : ℝ) * (m + 1) ≤ Θ * Θ ^ 2 := mul_le_mul hS.kappa_le_theta_3 hm1 (by positivity) h_cast_nonneg_4
      _ = Θ ^ 3 := by ring
  have h_scaled_bound_le_threshold : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound hc) hS.theta_power_le_threshold
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast Θ 3000, ← Real.rpow_mul h_cast_nonneg_4, ← Real.rpow_natCast Θ 3]
      norm_num
    rw [h3] at h2
    exact h2
  have hκ := h_card_le_m.trans h_scaled_bound_le_threshold
  have t_pow_le_n : (N₁ : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) hN₁
  have h_divides : N₁ ≤ N := by
    have : (N₁ : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) t_pow_le_n
    exact_mod_cast this
  have hsum := sieve_sum_bound.sum_bound_for_sieve_constants hT valuation_bound_submodule_2 (Nat.cast_nonneg N₁) t_pow_le_n hκ
  have hact : ∀ D : is_norm_on_R2 κ m → ZMod N₁, Function.Bijective fun x : lifted_state 𝓔 N => shift_modular x D :=
    fun D => zmod_shift_decomposition.shift_bijective 𝓔 D
  have h_tau0_nonneg : 0 ≤ (κ : ℝ) * (m + 1) * N₁ / N := by positivity
  have hτ := zmod_shift_decomposition.nonzero_correction_count_bound (𝓔 := 𝓔) (N := N) (N₁ := N₁)
  have hh : Real.log (Fintype.piFinset fun _ : is_norm_on_R2 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have log_height_bound : ∀ i : ℕ, Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁))
      (fiber_indicator_fiber_partition_decomposition (w := w) 1 fun a => filter_truncation v i (lifted_eval 𝓔 N a))
      (fiber_indicator_fiber_partition_decomposition 1 (id : (is_norm_on_R2 κ m → ZMod N₁) → is_norm_on_R2 κ m → ZMod N₁))
      (2 * sqrt_three_tau_power_plus_tau_h ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro i
    refine ⟨hact, fun A X h_mul_le_16 => ?_⟩
    simp only [fiber_indicator_y_eval, one_smul]
    refine spectral_character_approximation.pairing_pattern_structure.group_action_distance.group_action_distance_bound_group_action_distance hact (fun a => filter_truncation v i (lifted_eval 𝓔 N a)) id
      (zmod_shift_decomposition.lifted_discrete_value 𝓔 N)
      (fun e u x => x + filter_truncation v i (fun α => ((e α).val : ℤ)) - filter_truncation v i ((N : ℤ) • u))
      (fun e u x y hxy => by simpa using hxy) (fun a d => ?_) 0 _
      (fun a d => zmod_shift_decomposition.correction_term_bounded h_divides a d) h_tau0_nonneg hτ hh A X h_mul_le_16
    simp only [zmod_shift_decomposition.shift_decomposition_zmod_shift_decomposition, spectral_character_approximation.pairing_pattern_structure.evaluation_coefficient_linearity.coefficient_extraction_subtractive, spectral_character_approximation.pairing_pattern_structure.evaluation_coefficient_linearity.coefficient_extraction_additive, id]
  have hright : corner_distance_structure (approximation_data_field_sieve_construction.scaled_cycle (w := w) (m : ℝ≥0) : approximation_data_field_sieve_construction w (is_norm_on_R2 κ m → ZMod N₁))
      (Z_F_property (fun _ => fiber_indicator_fiber_partition_decomposition (w := w) 1 (id : (is_norm_on_R2 κ m → ZMod N₁) → is_norm_on_R2 κ m → ZMod N₁)) m) 0 := by
    intro X hX
    have h := extended_decomposition_with_shift (w := w) (Nat.zero_le m) (0 : ℤ)
      (fun (_ : is_norm_on_R2 κ m → ZMod N₁) (_ : Unit × Fin (0 + 1)) => (0 : ℤ)) X hX
    simp only [Nat.not_lt_zero, ↓reduceIte] at h
    convert h using 2
    simp [approximation_data_field_sieve_construction.scaled_cycle, perturbed_element_construction, make_filter_object, filter_family_construction]
  refine le_monotone_in_delta (le_act_transfer (le_composition_bound hact m
    (t := fun i => fiber_indicator_fiber_partition_decomposition (w := w) 1 fun a => filter_truncation v i (lifted_eval 𝓔 N a))
    (y := fun _ => fiber_indicator_fiber_partition_decomposition (w := w) 1 (id : (is_norm_on_R2 κ m → ZMod N₁) → is_norm_on_R2 κ m → ZMod N₁))
    (δ := fun _ => 2 * sqrt_three_tau_power_plus_tau_h ((κ : ℝ) * (m + 1) * N₁ / N) ((κ : ℝ) * (m + 1) * Real.log 3))
    (fun i _ => log_height_bound i)) (main_decomposition_m m v _) hright) hsum

end spectral_character_approximation.Filter.filter_main_bound.le_relation_transfer

end
