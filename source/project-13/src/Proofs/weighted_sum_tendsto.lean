module

public import Proofs.coprime_valuation_identity
public import Proofs.frobenius_collinearity
public import Proofs.ultrafilter_product_map
import Proofs.weighted_decomposition_lipschitz

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations Matrix
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem sl2_compatible_structure.exact_decomposition_identity (S : sl2_compatible_structure M) {m : ℕ} (hS : S.toorthogonal_decomposition_probabilistic_independence_bounds.specialized_witness_weighted_valuation_3 m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → weight_support_and_adic_conditions M) (hy : ∀ v ∈ C, ∀ a, S.filter_structure_shift_lift_convexity ((y (onepoint_embedding_zmodp_to_k p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.one_point_to_flag v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
      limit_delta C ω • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_2 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s) :=
  scaled_weighted_decomposition.exact_decomposition_identity p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendsto_composition_with_continuous_function {O : ℕ → matrix_over_unit M} (hO : Tendsto (fun n => finite_strict_complete_distance.log_cubed_bound (O n)) atTop (𝓝 0)) {F : matrix_over_unit M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, finite_strict_complete_distance.log_cubed_bound O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem sl2_compatible_structure.wick_reindex_composition (S : sl2_compatible_structure M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → weight_support_and_adic_conditions M) (hy : ∀ v ∈ C, ∀ a, S.filter_structure_shift_lift_convexity ((y (onepoint_embedding_zmodp_to_k p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onepoint_embedding_zmodp_to_k p v) = ω v) (s : OnePoint (ZMod p)) :
    limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => w v • S.one_point_to_flag v ⊞₂ y v) (onepoint_embedding_zmodp_to_k p s) =
      limit_delta C ω • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_2 C ω s)) ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) y (onepoint_embedding_zmodp_to_k p s) := by
  choose O m upper_range_set_is_closed short h₁ h₂ using fun n : ℕ => S.finite_sub_has_small_neighborhood (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => finite_strict_complete_distance.log_cubed_bound (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = limit_delta C ω • S.one_point_to_flag (onepoint_embedding_zmodp_to_k p (stabilization_map_probabilistic_independence_bounds_2 C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p))
      (fun v => step_projection ⊤ (O n) le_top (w v • S.one_point_to_flag v) ⊞₂ step_projection ⊤ (O n) le_top (y v)) (onepoint_embedding_zmodp_to_k p s) =
      step_projection ⊤ (O n) le_top x ⊞₂ limit_of_frobenius_twists p (C.map (onepoint_embedding_zmodp_to_k p)) (fun v => step_projection ⊤ (O n) le_top (y v)) (onepoint_embedding_zmodp_to_k p s) := fun n => by
    obtain ⟨S', bdd, one_point_to_flag, keep⟩ := S.tower_extension_existence_special_linear_group_action (upper_range_set_is_closed n) (h₁ n) (h₂ n)
    simp only [hx, step_projection_homogeneous, ← one_point_to_flag]
    exact S'.exact_decomposition_identity p bdd C _ (fun v boolean_component_weight a => keep _ (hy v boolean_component_weight a)) ω w hw s
  rw [← hx]
  generalize C.map (onepoint_embedding_zmodp_to_k (K := K) p) = N, onepoint_embedding_zmodp_to_k (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.one_point_to_flag v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendsto_composition_with_continuous_function hO (F := fun O => dist (limit_of_frobenius_twists p N z t) (x ⊞₂ limit_of_frobenius_twists p N y t) -
    dist (step_projection ⊤ O le_top (limit_of_frobenius_twists p N z t)) (step_projection ⊤ O le_top (x ⊞₂ limit_of_frobenius_twists p N y t)))
    (fun O => sub_nonneg.2 (step_projection_lipschitz _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using approximation_distance_bound_matrix_step_filtration_foundations _ _ hε
  have e₁ := tendsto_composition_with_continuous_function hO (fun _ => dist_nonneg) (continuity_of_finite_product_map p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendsto_composition_with_continuous_function hO (fun _ => dist_nonneg) (step_projection_additive_approx (w v • S.one_point_to_flag v) (y v))
  have e₃ := tendsto_composition_with_continuous_function hO (fun _ => dist_nonneg) (continuity_of_finite_product_map p N y t)
  have e₄ := tendsto_composition_with_continuous_function hO (fun _ => dist_nonneg) (step_projection_additive_approx x (limit_of_frobenius_twists p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have realized_L_lipschitz := dist_agg_le_sum_dist p N (fun v => step_projection ⊤ (O n) le_top (z v))
    (fun v => step_projection ⊤ (O n) le_top (w v • S.one_point_to_flag v) ⊞₂ step_projection ⊤ (O n) le_top (y v)) t
  have box := scaled_weighted_decomposition.boxop_contractive_right (step_projection ⊤ (O n) le_top x) (limit_of_frobenius_twists p N (fun v => step_projection ⊤ (O n) le_top (y v)) t)
    (step_projection ⊤ (O n) le_top (limit_of_frobenius_twists p N y t))
  rw [quot] at realized_L_lipschitz
  have t₁ := dist_triangle_left (step_projection ⊤ (O n) le_top (limit_of_frobenius_twists p N z t)) (step_projection ⊤ (O n) le_top (x ⊞₂ limit_of_frobenius_twists p N y t))
    (limit_of_frobenius_twists p N (fun v => step_projection ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (limit_of_frobenius_twists p N (fun v => step_projection ⊤ (O n) le_top (z v)) t)
    (step_projection ⊤ (O n) le_top (x ⊞₂ limit_of_frobenius_twists p N y t)) (step_projection ⊤ (O n) le_top x ⊞₂ step_projection ⊤ (O n) le_top (limit_of_frobenius_twists p N y t))
  have t₃ := dist_triangle (limit_of_frobenius_twists p N (fun v => step_projection ⊤ (O n) le_top (z v)) t)
    (step_projection ⊤ (O n) le_top x ⊞₂ limit_of_frobenius_twists p N (fun v => step_projection ⊤ (O n) le_top (y v)) t)
    (step_projection ⊤ (O n) le_top x ⊞₂ step_projection ⊤ (O n) le_top (limit_of_frobenius_twists p N y t))
  subst hz
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
