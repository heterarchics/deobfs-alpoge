module
public import Proofs.modular_gauss_sum_operations
public import Proofs.distance_height_bounds_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

theorem probabilistic_shift_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → bounded_measurable_function L) (s : bounded_measurable_function L) (le_self_pow_one h_preirreducible bounded_rat_expr : ι → ℕ)
      [∀ i, NeZero (le_self_pow_one i)] [∀ i, NeZero (h_preirreducible i)] [∀ i, NeZero (bounded_rat_expr i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (le_self_pow_one i))
      (W : ∀ i, product_finite_type → vec_mod_q E.w.D (h_preirreducible i)) (D : ∀ i, product_finite_type → vec_mod_q E.w.D (bounded_rat_expr i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (le_self_pow_one i)) →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (h_preirreducible i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (bounded_rat_expr i)) → E.closeness_condition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) → (∀ i, E.good_norm_condition m r (bounded_rat_expr i)) → (∀ i, E.good_norm_condition m r (h_preirreducible i)) →
      E.family_independence X → E.family_independence W → E.family_independence D → uniform_random_variable (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (fun ω => ((fun i => X i ω), (fun i => W i ω))) (fun ω i => D i ω) →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c h_preirreducible W)) ≤
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 a le_self_pow_one X ⊞₂ E.product_construction_diophantine_approximation_main_10 (fun _ => s) bounded_rat_expr D)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c h_preirreducible W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₀, h⟩ := distance_and_height_bounds.triangle_inequality_distance_and_height_bounds (L := L) κ k
  refine ⟨k', c₀, ?_⟩
  intro E hE ι _ _ m r a c s le_self_pow_one h_preirreducible bounded_rat_expr _ _ _ X W D hcard hr hFa hFc hFs hRs _ h_weighted_bound_4 _ hX hW hD hXD _
  exact h E hE m r a c s le_self_pow_one h_preirreducible bounded_rat_expr X W D hcard hr hFa hFc hFs hRs h_weighted_bound_4 hX hW hD hXD

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
