module

public import Proofs.cone_evaluation_bounds_2
public import Proofs.cone_relation_decomposition
public import Proofs.additive_combinatorics_sieve_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

theorem sieve_decomposition_identity_admissible_function_sieve (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (t : ℝ≥0) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, t * a m μ = t * c m μ ∨
      (2 * μ / N.card ≤ ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ∧
        ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ≤ μ))
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Indep (shifted_pair E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, stabilizer_of_coloring Z (y v)) (s : OnePoint (ZMod p)) :
    fibonacci_map_zmod_p p N (fun v => cone_construction_cone_evaluation_decomposition_2 S n (t • a) (t • c) E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • cone_construction_cone_evaluation_decomposition_2 S n (t • a - cone_correction_term N.card (t • a) (t • c))
          (t • c + cone_correction_term N.card (t • a) (t • c)) E₁ E₂ s ⊞₂ fibonacci_map_zmod_p p N y s := by
  have a_le_c : ∀ i, ∀ μ ∈ open_interval_one_to_p p, (t • c) i μ ≤ (t • a) i μ ∧ (t • a) (i + 1) μ ≤ (t • c) i μ := by
    intro i μ hμ
    obtain ⟨h1, h2⟩ := hac i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left h1 t.2, mul_le_mul_of_nonneg_left h2 t.2⟩
  exact cone_averaging_identity S hW (ha.smul t) (hc.smul t) a_le_c hk hd hE one_point_weighted_sum_probabilistic_independence_bounds hy s

theorem exponential_sum_shift_identity {b e : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hint : ∀ m, ∀ μ ∈ open_interval_one_to_p p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) (hE : uniform_random_variable (shifted_pair E₁ E₂)) (wi : ℤ)
    (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ (((wi : ZMod p) + (a : ZMod p)⁻¹ : ZMod p) : OnePoint (ZMod p)) =
      mollifier_function_construction S n b (fun ω => (a : ZMod (p ^ n)) * (E₁ ω + (wi : ZMod (p ^ n)) * E₂ ω) + E₂ ω) ⊞₂
        mollifier_function_construction S n e E₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : product_finite_type → ZMod (p ^ 0)), mollifier_function_construction S 0 c F = 0 := by
      intro c F
      simp [mollifier_function_construction, span_of_finset_pairwise]
    simp only [cone_construction_cone_evaluation_decomposition_2, approximation_step_frobenius_approximation_convergence, h0]
  have hdvd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  have hc : ∀ x : ZMod (p ^ n), tensor_decomposition_constrained p 0 x = ZMod.castHom hdvd (ZMod p) x := by
    intro x
    rw [additive_combinatorics_sieve.Cone.reduction_mod_p, ZMod.castHom_apply, ZMod.cast_eq_val]
  apply cone_decomposition_additive S hb he hint hE
  refine ⟨!![(a : ZMod (p ^ n)), (a : ZMod (p ^ n)) * (wi : ZMod (p ^ n)) + 1; 0, 1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero]
    apply additive_combinatorics_sieve.Cone.nonzero_mod_p_implies_unit
    rw [hc, map_natCast]
    exact ha
  · funext ω
    simp [integral_step_def, Fin.sum_univ_two]
    ring
  · funext ω
    simp [integral_step_def, Fin.sum_univ_two]
  · refine ⟨Units.mk0 (a : ZMod p) ha, fun ω => ?_⟩
    have hai : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [one_point_linear_combo, hc, map_add, map_mul, map_natCast, map_intCast, Units.val_mk0, ZMod.natCast_zmod_val]
    linear_combination (-(ZMod.castHom hdvd (ZMod p) (E₂ ω))) * hai

end spectral_character_approximation.canonical_submodule_pair
