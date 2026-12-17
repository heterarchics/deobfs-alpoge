module
public import Proofs.cone_evaluation_bounds_2
public import Proofs.probabilistic_independence_bounds
import Proofs.pair_cone_evaluation_properties
import Proofs.convolution_shift_compat
import Proofs.equidistribution_relabeling
import Proofs.product_mmf_pairing
import Proofs.finset_sum_pairing_identities
public import Proofs.cone_convolution_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : product_finite_type → σ → ZMod (p ^ n)}

theorem cone_entropy_shift_identity (hW : prime_interval_and_condition_prop) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) {Δ : Type} {Z : product_finite_type → Δ} (h_char_eval : Indep (shifted_pair E₁ E₂) Z) {y : Fin k → W.M.F}
    (hy : ∀ i, stabilizer_of_coloring Z (y i)) (s : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p u (fun i => (mollifier_function_construction S n a (fun ω => E₁ ω + (u i : ZMod (p ^ n)) * E₂ ω) ⊞₂ mollifier_function_construction S n c E₂) ⊞₂ y i) s =
      (k : ℝ≥0) • (mollifier_function_construction S n (a - cone_correction_term k a c) (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂
        mollifier_function_construction S n (c + cone_correction_term k a c) E₂) ⊞₂ one_point_weighted_sum_probabilistic_independence_bounds p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := canonical_submodule_pair.fin_to_rat_injective (p := p) hu
  have hcard : (canonical_submodule_pair.threshold_Y_S p u).card = k := canonical_submodule_pair.three_elements_card hu
  have hw : ∀ i, y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) (canonical_submodule_pair.slope_at_prime p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a (m + 1) μ ≤ c m μ := fun m μ hμ => (hac m μ hμ).2
  rw [canonical_submodule_pair.eval_eq_image_sum_mod_p (w := fun v => cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v ⊞₂
    y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) v)) (fun i => by rw [hw i, cone_projective_convolution_identity S ha hc hint hE]) s]
  have hk' : 3 ≤ (canonical_submodule_pair.threshold_Y_S p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ open_interval_one_to_p p, a m μ = c m μ ∨
      (2 * μ / (canonical_submodule_pair.threshold_Y_S p u).card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ canonical_submodule_pair.threshold_Y_S p u, stabilizer_of_coloring Z (y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) v)) := by
    intro v boolean_component_weight
    simp only [canonical_submodule_pair.threshold_Y_S, Finset.mem_image, Finset.mem_univ, true_and] at boolean_component_weight
    obtain ⟨i, rfl⟩ := boolean_component_weight
    rw [hw i]
    exact hy i
  have hcs := cone_averaging_identity S hW ha hc hac hk' hd' hE h_char_eval hyw (canonical_submodule_pair.slope_at_prime p s)
  obtain ⟨ha', hc', hi'⟩ := cone_symmetric_reduction_cone (N := canonical_submodule_pair.threshold_Y_S p u) hW ha hc hac hk' hd'
  rw [hcard] at hcs ha' hc' hi'
  rw [hcs, ← canonical_submodule_pair.eval_eq_image_sum_mod_p (w := fun v => y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) v)) hw s]
  congr 2
  unfold cone_construction_cone_evaluation_decomposition_2 approximation_step_frobenius_approximation_convergence
  rw [cone_expansion_nat_to_nnnnreal S (a - _), cone_expansion_nat_to_nnnnreal S (c + _)]
  change cone_construction_cone_evaluation_decomposition_2 S n (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - cone_correction_term k a c m)) (fun m => additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m + cone_correction_term k a c m))
    E₁ E₂ (canonical_submodule_pair.slope_at_prime p s) = _
  rw [cone_projective_convolution_identity S ha' hc' (fun m μ hμ => (hi' m μ hμ).2) hE s, cone_expansion_nat_to_nnnnreal S (a - _), cone_expansion_nat_to_nnnnreal S (c + _)]
  rfl

theorem cone_entropy_shift_identity_two_variables (hW : prime_interval_and_condition_prop) (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ)
    (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ) {k : ℕ} (hk : 3 ≤ k) {u : Fin k → ℤ}
    (hu : Function.Injective fun i => (u i : ZMod p))
    (hd : ∀ m, ∀ μ ∈ open_interval_one_to_p p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ))
    (hF : uniform_random_variable F) {Δ : Type} {Z : product_finite_type → Δ} (h_char_eval : Indep F Z) {y : Fin k → W.M.F} (hy : ∀ i, stabilizer_of_coloring Z (y i)) (s : ℤ) :
    one_point_weighted_sum_probabilistic_independence_bounds p u (fun i => cone_module_from_family S n A (fun ω => Function.update (F ω) α (F ω α + (u i : ZMod (p ^ n)) * F ω γ)) ⊞₂ y i) s =
      (k : ℝ≥0) • cone_module_from_family S n (Function.update (Function.update A α (A α - cone_correction_term k (A α) (A γ))) γ
          (A γ + cone_correction_term k (A α) (A γ))) (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)) ⊞₂
        one_point_weighted_sum_probabilistic_independence_bounds p u y s := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hinj := canonical_submodule_pair.fin_to_rat_injective (p := p) hu
  have hcard : (canonical_submodule_pair.threshold_Y_S p u).card = k := canonical_submodule_pair.three_elements_card hu
  have hw : ∀ i, y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) (canonical_submodule_pair.slope_at_prime p (u i))) = y i :=
    fun i => by simp only [Function.leftInverse_invFun hinj i]
  have hint : ∀ m, ∀ μ ∈ open_interval_one_to_p p, A α (m + 1) μ ≤ A γ m μ := fun m μ hμ => (hac m μ hμ).2
  rw [canonical_submodule_pair.eval_eq_image_sum_mod_p (w := fun v => cone_module_from_family S n A (fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) v ω)) ⊞₂ y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) v))
    (fun i => by rw [hw i, cone_update_projective_eq_onepoint S hA hF hαγ hint]) s]
  have hk' : 3 ≤ (canonical_submodule_pair.threshold_Y_S p u).card := by rw [hcard]; exact hk
  have hd' : ∀ m, ∀ μ ∈ open_interval_one_to_p p, A α m μ = A γ m μ ∨
      (2 * μ / (canonical_submodule_pair.threshold_Y_S p u).card ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ) := by
    rw [hcard]; exact hd
  have hyw : ∀ v ∈ canonical_submodule_pair.threshold_Y_S p u, stabilizer_of_coloring Z (y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) v)) := by
    intro v boolean_component_weight
    simp only [canonical_submodule_pair.threshold_Y_S, Finset.mem_image, Finset.mem_univ, true_and] at boolean_component_weight
    obtain ⟨i, rfl⟩ := boolean_component_weight
    rw [hw i]
    exact hy i
  have hN : ∀ v ∈ canonical_submodule_pair.threshold_Y_S p u, v ≠ OnePoint.infty := by
    intro v boolean_component_weight
    simp only [canonical_submodule_pair.threshold_Y_S, Finset.mem_image, Finset.mem_univ, true_and] at boolean_component_weight
    obtain ⟨i, rfl⟩ := boolean_component_weight
    exact OnePoint.coe_ne_infty _
  obtain ⟨ha', hc', hi'⟩ := cone_symmetric_reduction_cone (N := canonical_submodule_pair.threshold_Y_S p u) hW (hA α) (hA γ) hac hk' hd'
  rw [cone_main_convolution_average_identity S hW hA hαγ hac hk' hd' hN hF h_char_eval hyw (s : ZMod p),
    ← canonical_submodule_pair.eval_eq_image_sum_mod_p (w := fun v => y (Function.invFun (fun i => canonical_submodule_pair.slope_at_prime p (u i)) v)) hw s]
  rw [hcard] at ha' hc' hi'
  rw [hcard]
  have hB := cone_truncated_update_cone_condition (a' := A α - cone_correction_term k (A α) (A γ))
    (c' := A γ + cone_correction_term k (A α) (A γ)) hA hαγ ha' hc'
  congr 2
  rw [cone_update_commutes S hαγ _ _ (fun ω => Function.update (F ω) α
      (one_point_linear_combo (fun ω' => F ω' α) (fun ω' => F ω' γ) ((s : ZMod p) : OnePoint (ZMod p)) ω)),
    cone_update_commutes S hαγ _ _ (fun ω => Function.update (F ω) α (F ω α + (s : ZMod (p ^ n)) * F ω γ)),
    cone_update_projective_eq_onepoint S hB hF hαγ (fun m μ hμ => by simpa [Function.update_of_ne hαγ] using (hi' m μ hμ).2) s]

end additive_combinatorics_sieve.Cone
