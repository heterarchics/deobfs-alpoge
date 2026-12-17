module
public import Proofs.weight_function_defs
public import Proofs.mollifier_step_functions
public import Proofs.modular_approximation_bounds
public import Proofs.cone_module_rational_approx
public import Proofs.cone_algebra_closure
public import Proofs.cone_construction_properties
public import Proofs.binomial_triangular_matrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem scaled_convex_hull_membership {n r : ℕ} (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) (hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n c) :
    all_satisfy_predicate n (a • weight_function_linear r b c) := by
  intro i
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨B₁, hB₁⟩, hba, hbz⟩ := hb
  obtain ⟨preservation, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨a * (r * B₁ + B₂), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have h1 := main_result_assembled_ultrametric_germ_davenport m
    have h2 := preservation m
    show Measurable fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, weight_function_linear]
    have hr : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
    gcongr
    · exact hB₁ m μ
    · exact hB₂ m μ
  · simp only [Pi.smul_apply, smul_eq_mul, weight_function_linear]
    gcongr
    · exact hba m μ
    · exact hca m μ
  · funext μ
    simp [weight_function_linear, hbz m hm, hcz m hm]

theorem ternary_scaled_combination_property {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b)
    (hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    all_satisfy_predicate n ((3 * a) • weight_function_adjusted r a b c) := by
  intro i
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, -, hba, hbz⟩ := hb
  obtain ⟨preservation, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨3 * a * (B₂ + ((r : ℝ) / 2 + |density_x r i|).toNNReal), fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · have h1 := main_result_assembled_ultrametric_germ_davenport m
    have h2 := preservation m
    show Measurable fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * (a : ℝ))) * density_x r i).toNNReal * b m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, weight_function_adjusted]
    gcongr
    · exact hB₂ m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        obtain ⟨hl, hu⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        apply Real.toNNReal_le_toNNReal
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have hx0 : 0 ≤ 1 - 2 * μ / (3 * a) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hx1 : 1 - 2 * μ / (3 * a) ≤ 1 := by
          have : 0 ≤ 2 * μ / (3 * a) := by
            apply div_nonneg <;> linarith
          linarith
        have : (1 - 2 * μ / (3 * a)) * density_x r i ≤ |density_x r i| := by
          calc (1 - 2 * μ / (3 * a)) * density_x r i ≤ |(1 - 2 * μ / (3 * a)) * density_x r i| := le_abs_self _
            _ = |1 - 2 * μ / (3 * a)| * |density_x r i| := abs_mul _ _
            _ ≤ 1 * |density_x r i| := by
              gcongr
              rw [abs_of_nonneg hx0]
              exact hx1
            _ = |density_x r i| := one_mul _
        linarith
  · simp only [Pi.smul_apply, smul_eq_mul, weight_function_adjusted]
    gcongr
    · exact hca m μ
    · exact hba m μ
  · funext μ
    simp [weight_function_adjusted, hbz m hm, hcz m hm]

theorem core_operator_decomposition (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : product_finite_type → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (T : 𝔅 → mono_data r) (hT : ∀ β, all_satisfy_predicate n (T β)) (t : ℤ) :
    w.cone_module_from_family P n (fun x : 𝔅 × Fin (r + 1) => T x.1 x.2)
        (fun x ω => binomial_power_matrix ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) =
      (w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ fun β => cone_with_integer_shift (w.sys P h7) n (T β) (fun ω => Z ω β) t) := by
  classical
  rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.unfold_core w P h7]
  congr 1
  set F : product_finite_type → 𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n) :=
    fun ω x => binomial_power_matrix ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 with hF
  have h_im_pos : uniform_random_variable F := by
    let f : (𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+ (𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun g x => binomial_power_matrix ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (g x.1) x.2
        map_zero' := by
          funext x
          simp [binomial_power_matrix]
        map_add' := fun g g' => by
          funext x
          simp [binomial_power_matrix, Matrix.mulVec_add] }
    have hf : Function.Surjective f := fun g =>
      ⟨fun β => binomial_power_matrix (-((t : ℤ) : ZMod ((P : ℕ) ^ n))) (fun i => g (β, i)), by
        funext x
        show binomial_power_matrix _ (binomial_power_matrix _ _) x.2 = g x
        rw [binomial_power_matrix, binomial_power_matrix, Matrix.mulVec_mulVec, multiplicative_cone_evaluation_bounds_3, add_neg_cancel, at_zero_is_one, Matrix.one_mulVec]⟩
    exact one_point_weighted_sum_probabilistic_independence_bounds.comp (probabilistic_independence_bounds.surjective_add_hom_is_measurable f hf)
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.sys P h7).existence_orthogonal_cone_family (n := n) (E := fun x ω => F ω x) h_im_pos
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family cone_with_integer_shift additive_combinatorics_sieve.Cone.cone_module_from_family
  rw [← Finset.univ_product_univ, additive_combinatorics_sieve.Cone.sub_4.cone_finset_sum_product hfl]
  intro x
  exact hmem x _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone _ (hT x.1 x.2))

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_convex_hull_decomposition
