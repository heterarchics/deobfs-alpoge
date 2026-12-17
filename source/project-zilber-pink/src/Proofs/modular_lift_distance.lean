module
public import Proofs.field_sieve_construction
public import Proofs.field_sieve_reduction_map
public import Proofs.projection_module_properties
public import Proofs.covering_contraction_bounds
public import Proofs.sieve_pairing_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context}

theorem main_construction_data_additive_combinatorics_sieve.nonneg_modular (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    0 ≤ fin_sum_inclusion (w.omega_is_good.span_membership_set P n a E) (gamma_condition (w.A.res P) Z) := by
  exact w.omega_is_good.nonneg_modular P ha hE one_point_weighted_sum_probabilistic_independence_bounds

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.existence_modular_lift {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.v_mod_p_reduction (J.omega_is_valid hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec_3 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_diag _
  have height_product_bound_height_invariance_and_dependence := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  rw [div_le_iff₀ hq]
  have log_height_nonneg_2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec_3
  push_cast at h_find_spec_3 ⊢
  nlinarith

theorem main_construction_data_additive_combinatorics_sieve.pairing_lower_bound_via_distance {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) (h : ω.weight_exception_sum_bound ε fun P => dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.supported_by_K_only * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (p_adic_norm_formula x ^ 2 + p_adic_norm_formula x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ fin_sum_inclusion x x' := by
  have hd := w.dist_bound_via_covering hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (p_adic_norm_formula x ^ 2 + p_adic_norm_formula x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.distance_bound_under_section {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q a) {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    sc.ω.weight_exception_sum_bound sc.e fun P => dist (w.truncated_composition_in_kernel P (J.Y X)) (w.truncated_composition_in_kernel P (gamma_condition w.W Z)) ≤
      sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid hP
  obtain ⟨E, hE⟩ := J.existence_modular_lift w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.truncated_composition_in_kernel P (J.Y X)) c ≤ sc.e ∧ 0 ≤ fin_sum_inclusion c (gamma_condition (w.A.res P) Z) :=
    ⟨w.omega_is_good.span_membership_set P sc.n a E, hQ E hE, w.nonneg_modular P J.iterative_join hE.equiv_extension_preserves_injectivity one_point_weighted_sum_probabilistic_independence_bounds⟩
  rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
  have log_lead_exists : p_adic_norm_formula (gamma_condition (w.A.res P) Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  have hr : p_adic_norm_formula (w.truncated_composition_in_kernel P (J.Y X)) = p_adic_norm_formula (J.Y X) := (w.projection_preserves_norm_and_component hSp (J.Y X)).2
  have hnc : p_adic_norm_formula c ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle c (w.truncated_composition_in_kernel P (J.Y X)) 0
    have h_coeff_eq_15 : dist c (w.truncated_composition_in_kernel P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : p_adic_norm_formula c = dist c 0 := rfl
    have hr0 : p_adic_norm_formula (w.truncated_composition_in_kernel P (J.Y X)) = dist (w.truncated_composition_in_kernel P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (gamma_condition (w.A.res P) Z) ≤ √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure]
    have h0 := norm_nonneg_normed_cone_structure_3 c
    nlinarith
  calc dist (w.truncated_composition_in_kernel P (J.Y X)) (gamma_condition (w.A.res P) Z)
      ≤ dist (w.truncated_composition_in_kernel P (J.Y X)) c + dist c (gamma_condition (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end additive_combinatorics_sieve.Field.field_galois_approximation
