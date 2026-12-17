module
public import Proofs.residue_sieve_approximation
public import Proofs.group_action_distance
public import Proofs.carry_lattice_counting
public import Proofs.evaluation_coefficient_linearity
public import Proofs.fiber_partition_decomp
public import Proofs.entropy_sum_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.action_closeness_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem le_act_transitivity {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ xi_coe : approximation_data_field_sieve_construction w Γ}
    {y point_y_coordinate : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act xi_coe point_y_coordinate δ) (h₁ : corner_distance_structure ξ xi_coe 0) (h₂ : corner_distance_structure y point_y_coordinate 0) : Le act ξ y δ := by
  have h₁' : corner_distance_structure xi_coe ξ 0 := fun X hX => by rw [dist_comm]; exact h₁ X hX
  have h₂' : corner_distance_structure point_y_coordinate y 0 := fun X hX => by rw [dist_comm]; exact h₂ X hX
  have := le_approximate_triangle_y (le_approximate_triangle h h₁') h₂'
  simpa using this

theorem le_act_trivial_zero {Δ : Type} [Fintype Δ] :
    corner_distance_structure (zero_2 : approximation_data_field_sieve_construction w Δ) (fiber_indicator_fiber_partition_decomposition 1 fun _ : Δ => ()) 0 := by
  intro X _
  have e : (zero_2 : approximation_data_field_sieve_construction w Δ).Y X = 0 := rfl
  rw [e, fiber_indicator_y_eval, one_smul]
  have e' : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (fun _ : Δ => ()) (X o)) = 0 := W_const_eq_zero ()
  rw [e', dist_self]

theorem le_act_cocycle_bound {Γ Δ Θ tiling_type Ω : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Θ] [DecidableEq Ω]
    {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → tiling_type)
    (V : Γ → Δ → Ω) (c : tiling_type → Θ) (L : Ω → Θ) (hφ : ∀ a d, φ (act a d) = φ a + c (ψ d) - L (V a d))
    (omega_singleton : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t) {τ h : ℝ} (h_tau0_nonneg : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ omega_singleton).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) :
    Le act (fiber_indicator_fiber_partition_decomposition (w := w) 1 φ) (fiber_indicator_fiber_partition_decomposition 1 ψ) (2 * sqrt_three_tau_power_plus_tau_h τ h) := by
  refine ⟨hact, fun A X h_mul_le_16 => ?_⟩
  simp only [fiber_indicator_y_eval, one_smul]
  exact group_action_distance.group_action_distance_bound_group_action_distance hact φ ψ V (fun e u x => x + c e - L u)
    (fun e u x y hxy => by simpa using hxy) hφ omega_singleton t ht h_tau0_nonneg hτ hh A X h_mul_le_16

theorem bijection_from_gamma {κ m k N modulus_exponent_shifted : ℕ} (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) (finset_input : Finset (is_norm_on_R2 κ k → ℤ))
    (γ : lifted_state finset_input modulus_exponent_shifted) : Function.Bijective fun x : lifted_state 𝓔 N => add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted x γ := by
  constructor
  · intro x y hxy
    simp only [add_residue_contribution, Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (funext fun α => add_right_cancel (congrFun hxy.2 α))
  · intro x
    refine ⟨(x.1, fun α => x.2 α - (extend_index_set k (lifted_eval finset_input modulus_exponent_shifted γ) α : ZMod N)), ?_⟩
    simp only [add_residue_contribution, sub_add_cancel]

end spectral_character_approximation.pairing_pattern_structure.action_closeness_properties

namespace spectral_character_approximation.pairing_pattern_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.pairing_pattern_structure.fiber_partition_decomposition

theorem le_act_composition_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {κ m k N modulus_exponent_shifted : ℕ} [NeZero N] [NeZero modulus_exponent_shifted]
    {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {finset_input : Finset (is_norm_on_R2 κ k → ℤ)} {B : ℝ} (hT : zmod_equidistribution_main.sieve_condition sc) (final_assembly_result : k < m)
    (hinj : Function.Injective (lifted_eval 𝓔 N)) (kernel_nonzero : Function.Injective (lifted_eval finset_input modulus_exponent_shifted))
    (hB : ∀ x α, |(lifted_eval finset_input modulus_exponent_shifted x α : ℝ)| ≤ B) (hBN : B * sc.T ^ 4 ≤ N)
    (hN : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ)) (hκ : ((κ : ℝ) * (m + 1)) ≤ sc.T ^ (1 / 1000 : ℝ)) (v : option_int_type) :
    Le (add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))
      (matrix_word_data.perturbed_element_construction (dimension_gap m k v) id (make_filter_object (w := w) k v (lifted_eval finset_input modulus_exponent_shifted))) (zmod_equidistribution_main.sieve_decay_power sc 7) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have eval_sum_result : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_trivial_outside : (1 : ℝ) < sc.T ^ 4 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (eval_sum_result.trans hT.1)) (by norm_num)
  set B' : ℝ := max B 0 with abs_value_witness
  have b_nonneg : 0 ≤ B' := le_max_right _ _
  have h_pow_le_n : B' * sc.T ^ 4 ≤ N := by
    rcases le_total B 0 with hb | hb
    · rw [abs_value_witness, max_eq_right hb, zero_mul]
      exact valuation_bound_submodule_2.le
    · rw [abs_value_witness, max_eq_left hb]
      exact hBN
  have b_le_n : B' ≤ N := le_trans (le_mul_of_one_le_right b_nonneg cumulative_implication) h_pow_le_n
  have h_lt_two_pow : B < N := by
    rcases le_or_gt B 0 with hb | hb
    · linarith
    · calc B = B * 1 := (mul_one B).symm
        _ < B * sc.T ^ 4 := mul_lt_mul_of_pos_left h_trivial_outside hb
        _ ≤ N := hBN
  have h_lin_form_bound : ∀ γ α, |(lifted_eval finset_input modulus_exponent_shifted γ α : ℝ)| ≤ B' := fun γ α => (hB γ α).trans (le_max_left _ _)
  have h_tau0_nonneg : 0 ≤ (κ : ℝ) * (m + 1) * B' / N := by positivity
  have ht : ∀ x γ, carry_lattice_counting.increment_at 𝓔 N finset_input modulus_exponent_shifted x γ ∈
      Fintype.piFinset fun _ : is_norm_on_R2 κ m => ({-1, 0, 1} : Finset ℤ) :=
    fun x γ => carry_lattice_counting.carry_bounded_by_one hB h_lt_two_pow x γ
  have hh : Real.log (Fintype.piFinset fun _ : is_norm_on_R2 κ m => ({-1, 0, 1} : Finset ℤ)).card ≤
      (κ : ℝ) * (m + 1) * Real.log 3 := by
    have h3 : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h3, Nat.cast_pow, Real.log_pow]
    push_cast
    exact le_of_eq (by ring)
  have hτ := carry_lattice_counting.counting_bound_nonvanishing_pairs (𝓔 := 𝓔) (finset_input := finset_input) h_lin_form_bound b_nonneg b_le_n
  have hact : ∀ γ, Function.Bijective fun x => add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted x γ := fun γ =>
    action_closeness_properties.bijection_from_gamma 𝓔 finset_input γ
  have hsum := entropy_sum_bound.sum_bound_by_entropy hT valuation_bound_submodule_2 b_nonneg h_pow_le_n hκ
  have log_height_bound : ∀ (v : option_int_type) (i : ℕ) {tiling_type : Type} (ψ : lifted_state finset_input modulus_exponent_shifted → tiling_type)
      (c : tiling_type → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ)),
      (∀ γ, filter_truncation v i (extend_index_set (m := m) k (lifted_eval finset_input modulus_exponent_shifted γ)) = c (ψ γ)) →
      Le (add_residue_contribution 𝓔 N finset_input modulus_exponent_shifted) (fiber_indicator_fiber_partition_decomposition (w := w) 1 fun a => filter_truncation v i (lifted_eval 𝓔 N a)) (fiber_indicator_fiber_partition_decomposition 1 ψ)
        (2 * sqrt_three_tau_power_plus_tau_h ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) := by
    intro v i tiling_type ψ c hc
    refine action_closeness_properties.le_act_cocycle_bound hact (fun a => filter_truncation v i (lifted_eval 𝓔 N a)) ψ (carry_lattice_counting.increment_at 𝓔 N finset_input modulus_exponent_shifted) c
      (fun u => filter_truncation v i ((N : ℤ) • u)) (fun a d => ?_) 0 _ ht h_tau0_nonneg hτ hh
    beta_reduce
    rw [carry_lattice_counting.lattice_decomposition_identity, evaluation_coefficient_linearity.coefficient_extraction_subtractive, evaluation_coefficient_linearity.coefficient_extraction_additive, hc]
  cases v with
  | none =>
    refine le_monotone_in_delta (action_closeness_properties.le_act_transitivity (le_composition_bound hact m
      (δ := fun _ => 2 * sqrt_three_tau_power_plus_tau_h ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (main_decomposition_m m none _) (zero_scaled_decomposition final_assembly_result.le _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i + k < m
    · rw [if_pos hik]
      have h0 := log_height_bound none i (fun _ => ()) (fun _ => 0)
        (fun γ => evaluation_coefficient_linearity.coefficient_extraction_of_extension_none_vanishes hik _)
      exact action_closeness_properties.le_act_transitivity h0 (fun X _ => by simp) action_closeness_properties.le_act_trivial_zero
    · rw [if_neg hik]
      refine log_height_bound none i (fun γ => filter_truncation none (i + k - m) (lifted_eval finset_input modulus_exponent_shifted γ))
        (fun e => if hx : ∃ γ, filter_truncation none (i + k - m) (lifted_eval finset_input modulus_exponent_shifted γ) = e then
          filter_truncation none i (extend_index_set (m := m) k (lifted_eval finset_input modulus_exponent_shifted hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', filter_truncation none (i + k - m) (lifted_eval finset_input modulus_exponent_shifted γ') = filter_truncation none (i + k - m) (lifted_eval finset_input modulus_exponent_shifted γ) :=
        ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact evaluation_coefficient_linearity.coefficient_extraction_of_extension_congruent_none (by omega) final_assembly_result.le hx.choose_spec.symm
  | some s =>
    refine le_monotone_in_delta (action_closeness_properties.le_act_transitivity (le_composition_bound hact m
      (δ := fun _ => 2 * sqrt_three_tau_power_plus_tau_h ((κ : ℝ) * (m + 1) * B' / N) ((κ : ℝ) * (m + 1) * Real.log 3)) ?_)
      (main_decomposition_m m (some s) _) (extended_decomposition_with_shift final_assembly_result.le s _)) hsum
    intro i hi
    beta_reduce
    by_cases hik : i < k
    · rw [if_pos hik]
      refine log_height_bound (some s) i (fun γ => filter_truncation (some s) i (lifted_eval finset_input modulus_exponent_shifted γ))
        (fun e => if hx : ∃ γ, filter_truncation (some s) i (lifted_eval finset_input modulus_exponent_shifted γ) = e then
          filter_truncation (some s) i (extend_index_set (m := m) k (lifted_eval finset_input modulus_exponent_shifted hx.choose)) else 0) ?_
      intro γ
      have hx : ∃ γ', filter_truncation (some s) i (lifted_eval finset_input modulus_exponent_shifted γ') = filter_truncation (some s) i (lifted_eval finset_input modulus_exponent_shifted γ) := ⟨γ, rfl⟩
      beta_reduce
      rw [dif_pos hx]
      exact evaluation_coefficient_linearity.coefficient_extraction_of_extension_congruent_some s hik.le final_assembly_result.le hx.choose_spec.symm
    · rw [if_neg hik]
      exact log_height_bound (some s) i id (fun γ => filter_truncation (some s) i (extend_index_set (m := m) k (lifted_eval finset_input modulus_exponent_shifted γ)))
        (fun _ => rfl)

end spectral_character_approximation.pairing_pattern_structure
