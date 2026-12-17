module

public import Proofs.diagram_dual_map_bounds
public import Proofs.trilinear_energy_bounds
import Proofs.comb_function_inequalities

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem weighted_sum_bound_measure_minkowski_constructions (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4)
    (hl : ∀ x ∈ Λ, 0 < x ∧ probabilistic_independence_bounds.hi_expand η x ≤ l) :
    minkowski_functional_axioms (scaled_indicator 𝒥) (∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.log_ratio_expr η)
      (∑ x ∈ Λ, probabilistic_independence_bounds.lo η x * probabilistic_independence_bounds.log_ratio_expr η) l :=
  row_ops_weighted_comb.property_row_ops_weighted_comb 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem prime_modulus_variance_bound {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (kernel_nonzero : α ≠ γ)
    (a : σ × Fin n → ℝ≥0)
    (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (η : ℝ) (Λ : Finset ℝ)
      (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) (l : ℝ),
      𝒥.variance_bound_property → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ probabilistic_independence_bounds.hi_expand η x ≤ l) →
      2 * k + 8 ≤ p →
      minkowski_lower_bound_condition (scaled_indicator 𝒥) (∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.log_ratio_expr η) α γ a k
        (η * (n * ∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.log_ratio_expr η) +
          c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := open row_ops_weighted_comb in by
  obtain ⟨b, c, hc, hb, hm, hs⟩ := decomposition_with_swap_vectors kernel_nonzero ha
  refine ⟨2 * n * k * (2 + 2 * n + n * (∑ q, a q : ℝ)), ?_⟩
  intro p _ _ W η Λ 𝒥 l hK hη eta_bound hl hk E N β χ s hE hN hβ support_subset_s
  have h_pos_zero_two : ∀ x m, tag_of (fun j => lift_to_QD η Λ a (α, x, j)) (m + 1) ≤
      tag_of (fun j => lift_to_QD η Λ a (γ, x, j)) m := fun x m => by
    simp only [factorization_row_ops_weighted_comb]
    exact mul_le_mul_of_nonneg_right (ha m).2.2 (by positivity)
  have key v : 𝒥.comb (Function.update E α fun ω => E α ω + N v * E γ ω) (lift_to_QD η Λ a) =
      𝒥.comb (row_update_single E α γ (reduce_mod_p_measure_minkowski_constructions (N v))) (lift_to_QD η Λ a) := by
    obtain ⟨χ', h'⟩ := zmod_unit_lift (N v)
    simpa using decomposed_coefficient_update_eq_single hE kernel_nonzero 𝒥 isUnit_one h' h_pos_zero_two
  obtain ⟨χ', h'⟩ := zmod_lift_decomposition support_subset_s
  set T := Finset.univ.map ⟨fun v => reduce_mod_p_measure_minkowski_constructions (N v), hN⟩
  have hT : T.card = k := by simp [T]
  have bounded_quadratic_form_condition_main_reduction_assembly := cone_quadratic_inequality 𝒥 hE kernel_nonzero hK hη eta_bound hl
    (fun x m => by simp only [val_power_bound, factorization_row_ops_weighted_comb, hb, sub_self]) hc (hs η Λ) (T := T) (hT ▸ hk) s
  simp only [hT] at bounded_quadratic_form_condition_main_reduction_assembly
  have := rational_sqrt_t_bound (n := n) (k := k) (p := p) (by positivity : (0 : ℝ) ≤ ∑ q, (a q : ℝ))
    (card_epsilon_nonneg hη eta_bound hl) ((norm_of_sum_le_sum_norm T _ s).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      comb_norm_upper_bound_row_ops_weighted_comb_3 𝒥 (single_update_comb_eq hE kernel_nonzero t) hη eta_bound hl a).trans_eq (by rw [nsmul_eq_mul, hT])))
  have derivation_valuation_transfer_from_hypotheses : ∑ j, (c j : ℝ) ≤ n :=
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by exact_mod_cast hc j).trans_eq (by simp)
  have := mul_le_mul_of_nonneg_right derivation_valuation_transfer_from_hypotheses (mul_nonneg hη.le
    (Finset.sum_nonneg (s := Λ) fun x _ =>
      mul_nonneg (sq_nonneg (probabilistic_independence_bounds.lo η x)) (nonneg_on_zero_three hη eta_bound)))
  simp only [eq_comb_weighted_eval, key]
  refine le_of_le_of_eq ?_ (congrArg₂ normed_smul_metric_space.fin_sum_inclusion (sum_equiv_under_embedding hN
    (fun t => 𝒥.comb (row_update_single E α γ t) (lift_to_QD η Λ a)) s) (decomposed_coefficient_update_eq_single hE kernel_nonzero 𝒥 hβ h' h_pos_zero_two)).symm
  rw [combined_vector_norm_squared_formula 𝒥 hE, hm]
  linarith
end entropy_decomposition_determinant.measure_minkowski_constructions
