module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.torsion_free_submodule_injectivity
public import Proofs.sieve_weight_lower_bound
public import Proofs.modular_form_convolution_2
public import Proofs.measurable_cone_equivalence
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_family_props
public import Proofs.gaussian_factor_summation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem exists_approximation_map : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ∃ u₀ : (product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F,
        Eqv u₀ ∧ ∀ E, uniform_random_variable E → is_nonpositive_on_special_set (u₀ E) ∧ stabilizer_of_coloring E (u₀ E) ∧
          dist (scaled_vandermonde_construction h η β r k₀ w sc.n i P E) (u₀ E) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
  obtain ⟨c₁, h₁⟩ := torsion_free_submodule_injectivity.main_existence_bound_torsion_free_submodule_injectivity
  obtain ⟨c₂, h₂⟩ := sieve_weight_lower_bound_2.sieve_weight_lower_bound
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc h_root_intro parameter_constraints_main P hP i
  obtain ⟨h7, L, B, N, ℓ, s, hn, hrp, h_n_ne_zero, hℓ, hB, last_component_7⟩ :=
    h₁ h_root_intro (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) parameter_constraints_main) P hP i
  have h_sum_bound_3 := h₂ h_root_intro (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_right _ _) parameter_constraints_main) P hP
  haveI : (w.core P).W'.IsDense := (w.core P).dense
  obtain ⟨u, hu⟩ := spectral_character_approximation.lattice_approximation_constructions.approximation_bound_existence_lattice_approximation_constructions (w.sys P h7) w.rational_linear_map_integrality hn h7 hrp L h_n_ne_zero ℓ hℓ hB s
  have hT := spectral_character_approximation.lattice_approximation_constructions.equiv_construction_satisfies_both_properties (w.sys P h7) w.rational_linear_map_integrality hn h7 hrp L hB s u
  let inverse_complexity_factor : (Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
    Equiv.arrowCongr (Equiv.punitProd (Fin (ceiling_step_count β r + 1))) (Equiv.refl _)
  set t : ℝ≥0 := (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ with ht
  refine ⟨fun E => t • spectral_character_approximation.lattice_approximation_constructions.mf_triple_convolution (w.sys P h7) L B (fun o l => E o ((), l)) s u, ?_, fun E hE => ?_⟩
  · intro g E hE
    have h1 := Eqv.comp hT.2 (probabilistic_independence_bounds.equiv_is_valid inverse_complexity_factor) g E hE
    rw [smul_comm]
    exact congrArg (t • ·) h1
  · have h_k_exists_2 : uniform_random_variable fun o l => E o ((), l) := uniform_random_variable.comp hE (probabilistic_independence_bounds.equiv_is_valid inverse_complexity_factor)
    obtain ⟨hIn, h_intro_var_23⟩ := hT.1 _ h_k_exists_2
    have hF : stabilizer_of_coloring E (spectral_character_approximation.lattice_approximation_constructions.mf_triple_convolution (w.sys P h7) L B (fun o l => E o ((), l)) s u) :=
      stabilizer_of_coloring.mono h_intro_var_23 fun ω ω' hω => by simp only [hω]
    refine ⟨hIn.smul t, fun g hg => ?_, ?_⟩
    · rw [smul_comm, hF g hg]
    · rw [last_component_7 E hE, normed_smul_metric_space.dist_smul_nnreal]
      have hd : dist (spectral_character_approximation.lattice_approximation_constructions.convolution_mixture (w.sys P h7) L (ceiling_step_count β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s)
          (spectral_character_approximation.lattice_approximation_constructions.mf_triple_convolution (w.sys P h7) L B (fun o l => E o ((), l)) s u) ≤
            Real.sqrt (spectral_character_approximation.lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) := by
        have h2 := hu _ h_k_exists_2
        rw [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, op_zero_right] at h2
        exact Real.le_sqrt_of_sq_le h2
      calc (t : ℝ) * dist _ _ ≤ t * Real.sqrt (spectral_character_approximation.lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) :=
            mul_le_mul_of_nonneg_left hd t.coe_nonneg
        _ ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := h_sum_bound_3

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
