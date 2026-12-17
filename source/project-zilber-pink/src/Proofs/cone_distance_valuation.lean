module
public import Proofs.cone_update_independence
import Proofs.cone_update_bound
import Proofs.cone_column_operations
import Proofs.gaussian_factor_summation
import Proofs.event_probability_bounds
import Proofs.good_regime_eventual_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D)
  {n : ℕ} {T poly_bounded_at lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem cone_distance_bound_field_valuation_galois (hW : prime_interval_and_condition_prop) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) (b_le_approximation : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (infty_not_in_good_set : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (sieve_nonzero_cond : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ poly_bounded_at)
    (E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod (p ^ n)) (hE : proper_analytic_action_data fun ω α => E α ω) :
    dist (fibonacci_map_zmod_p p N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) OnePoint.infty)
      ((N.card : ℝ≥0) • Cone.cone_module_from_family S n b fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) ≤ 2 * poly_bounded_at * T := by
  have kernel_nonzero : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)) s = Cone.cone_module_from_family S n b (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro s
    unfold cone_construction_additive_combinatorics_sieve update_add_multiple_additive_combinatorics_sieve
    congr 1
    funext ω α
    by_cases h : α = none
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hac : ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (sieve_nonzero_cond m μ h0).2
  have n_sum_formula : ∀ v ∈ N, v ≠ OnePoint.infty := fun v boolean_component_weight h => infty_not_in_good_set (h ▸ boolean_component_weight)
  have one_point_weighted_sum_probabilistic_independence_bounds : Indep (fun ω α => E α ω) (fun _ : saturation_set => ()) := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.loc_implies_indep_trivial hE.1
  have hy : ∀ v ∈ N, stabilizer_of_coloring (fun _ : saturation_set => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes.holds_for_zero_good_regime_eventual_bounds _
  have hL : ∀ r, fibonacci_map_zmod_p p N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) r =
      fibonacci_map_zmod_p p N (fun v => Cone.cone_module_from_family S n b (fun ω => Function.update
        (fun α => E α ω) none (one_point_linear_combo (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
          (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.sum_map_congruence N r fun v boolean_component_weight => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd boolean_component_weight infty_not_in_good_set
    | coe w =>
      rw [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]
      show cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)) (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.cone_correction_term N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t)
    with hA'
  have last_component_5 : fibonacci_map_zmod_p p N (one_point_elim_weight (cone_construction_additive_combinatorics_sieve S n b E none (some (.inr j)))) OnePoint.infty =
      (N.card : ℝ≥0) • Cone.cone_module_from_family S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω) := by
    rw [hL]
    refine (Cone.cone_column_entropy.cone_main_entropy_identity S hW hb kernel_nonzero hac hk hd n_sum_formula hE one_point_weighted_sum_probabilistic_independence_bounds hy).trans ?_
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function.vanishing_of_constant_function, entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right]
  have hA : ∀ β, decreasing_truncated_sequence_prop n (A' β) := cone_update_preserves_condition hW hb kernel_nonzero hk hsupp hac hd
  have hU : proper_analytic_action_data fun ω α => E (Equiv.swap none (some (.inr j)) α) ω :=
    Cone.cone_column_entropy.cone_swap_columns_preserves_property hE _ _
  have key := Cone.transform_distance_formula_cone_evaluation_decomposition S hA hb hU
  have h_approx_cond_3 := cone_difference_bound hW hT hn hb kernel_nonzero hk hhi hac sieve_nonzero_cond hlo hlh
  rw [last_component_5, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, NNReal.coe_natCast]
  have hX := dist_nonneg (x := Cone.cone_module_from_family S n A' (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
    (y := Cone.cone_module_from_family S n b (fun ω α => E (Equiv.swap none (some (.inr j)) α) ω))
  rw [← key, Real.sqrt_sq hX] at h_approx_cond_3
  exact h_approx_cond_3

end additive_combinatorics_sieve.Field
