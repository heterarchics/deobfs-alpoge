module

public import Proofs.weight_function_defs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ}

private theorem cast_succ_index_decrements_by_one {r : ℕ} (i : Fin r) : spectral_character_approximation.cone_evaluation_bounds.density_x r i.castSucc = spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ + 1 := by
  simp only [spectral_character_approximation.cone_evaluation_bounds.density_x]
  rw [show ((i.castSucc : Fin (r + 1)) : ℕ) = (i : ℕ) from rfl,
    show ((i.succ : Fin (r + 1)) : ℕ) = (i : ℕ) + 1 from rfl]
  push_cast
  ring

private theorem nnreal_bound_monotone_in_k {r : ℕ} {k : ℝ} (transition_matrix_existence : 0 ≤ k) (i : Fin r) :
    ((r : ℝ) / 2 + k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ).toNNReal ≤ ((r : ℝ) / 2 + k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.castSucc).toNNReal := by
  apply Real.toNNReal_le_toNNReal
  rw [cast_succ_index_decrements_by_one]
  have : k * (spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ + 1) = k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ + k := by ring
  linarith

private theorem nnreal_bound_upper_k {r : ℕ} {k : ℝ} (from_membership : k ≤ 1) (i : Fin r) :
    ((r : ℝ) / 2 + k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.castSucc).toNNReal ≤ ((r : ℝ) / 2 + k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ).toNNReal + 1 := by
  rw [cast_succ_index_decrements_by_one]
  have e : k * (spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ + 1) = k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ + k := by ring
  calc ((r : ℝ) / 2 + k * (spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ + 1)).toNNReal
      ≤ ((r : ℝ) / 2 + k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ + 1).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    _ ≤ ((r : ℝ) / 2 + k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ).toNNReal + (1 : ℝ).toNNReal := Real.toNNReal_add_le
    _ = ((r : ℝ) / 2 + k * spectral_character_approximation.cone_evaluation_bounds.density_x r i.succ).toNNReal + 1 := by rw [Real.toNNReal_one]

theorem scaled_construction_satisfies_property_p (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : modulus_growth_condition_sieve_constructions p (a • weight_function_linear r b c) := by
  intro i j μ _
  simp only [Pi.smul_apply, smul_eq_mul, weight_function_linear]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h' zero_le) le_rfl) zero_le

theorem scaled_construction_succ_bound (r : ℕ) (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ) (i : Fin r) (l : ℕ) (μ : ℝ) :
    (a • weight_function_linear r b c) i.castSucc l μ ≤ (a • weight_function_linear r b c) i.succ l μ + μ.toNNReal := by
  simp only [Pi.smul_apply, smul_eq_mul, weight_function_linear]
  have e : ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) =
      ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1 := by
    have : r - (i : ℕ) = r - ((i : ℕ) + 1) + 1 := by have := i.2; omega
    exact_mod_cast this
  rw [e]
  rcases hb01 l μ with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    have h_a_le_mu : a ≤ μ.toNNReal :=
      calc a = (a : ℝ).toNNReal := (Real.toNNReal_coe).symm
        _ ≤ μ.toNNReal := Real.toNNReal_le_toNNReal (hbs l μ (by rw [h1]; exact one_ne_zero))
    calc a * ((((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1) * 1 + c l μ)
        = a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + a := by ring
      _ ≤ a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + μ.toNNReal :=
        add_le_add le_rfl h_a_le_mu

theorem scaled_triple_construction_property (r : ℕ) {n : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1) (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ) : nondecreasing_with_shifted_j p ((3 * a) • weight_function_adjusted r a b c) := by
  have ha' : (0 : ℝ) < a := ha
  have hk : ∀ j μ, b j μ ≠ 0 → 0 ≤ 1 - 2 * μ / (3 * (a : ℝ)) ∧ 1 - 2 * μ / (3 * (a : ℝ)) ≤ 1 := by
    intro j μ kernel_nonzero_2
    obtain ⟨h1, h2⟩ := hbs j μ kernel_nonzero_2
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 2 * μ / (3 * (a : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
  have key : ∀ x y z w : ℝ≥0, 1 + x ≤ z → y ≤ w + 1 → x + y ≤ z + w := fun x y z w h1 h2 =>
    calc x + y ≤ x + (w + 1) := add_le_add le_rfl h2
      _ = (1 + x) + w := by ring
      _ ≤ z + w := add_le_add h1 le_rfl
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, weight_function_adjusted]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    rcases hb01 j μ with h0 | h1
    · rw [h0, mul_zero, mul_zero]
    · rw [h1, mul_one, mul_one]
      exact nnreal_bound_monotone_in_k (hk j μ (by rw [h1]; exact one_ne_zero)).1 i
  · simp only [Pi.smul_apply, smul_eq_mul, weight_function_adjusted]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases hb01 (j + 1) μ with h0 | h1
    · rw [h0, mul_zero, add_zero]
      exact (le_add_self.trans (hcb j μ)).trans le_self_add
    · have hbj : b j μ = 1 := by
        rcases hb01 j μ with h | h
        · have := hb.2.2.1 j μ
          rw [h1, h] at this
          exact absurd this (by norm_num)
        · exact h
      have hc' := hcb j μ
      rw [hbj] at hc'
      rw [h1, hbj, mul_one, mul_one]
      exact key _ _ _ _ hc' (nnreal_bound_upper_k (hk (j + 1) μ (by rw [h1]; exact one_ne_zero)).2 i)

theorem zero_function_satisfies_property (n r : ℕ) : all_satisfy_predicate n (0 : mono_data r) :=
  fun _ => ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem zero_satisfies_modulus_growth_condition (r : ℕ) : modulus_growth_condition_sieve_constructions p (0 : mono_data r) := fun _ _ _ _ => le_rfl

theorem cone_pairing_sum_reversed_at_zero_is_zero [Fact p.Prime] (n : ℕ) {r : ℕ} (σ : mono_data r) : cone_pairing_sum_reversed p n 0 σ = 0 := by
  simp [cone_pairing_sum_reversed, cone_pairing_sum, additive_combinatorics_sieve.Cone.cross_sum_p_adic, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, inner_product_module_map_teichmuller]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation

