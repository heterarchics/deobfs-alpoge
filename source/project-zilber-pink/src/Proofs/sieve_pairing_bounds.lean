module
public import Proofs.weighted_integral_cone
public import Proofs.rational_approximation_predicate
public import Proofs.entropy_sieve_bound
public import Proofs.cone_mollifier_construction
public import Proofs.exceptional_set_density_sieve

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

variable (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context}

theorem main_construction_data_additive_combinatorics_sieve.nonneg_modular (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    0 ≤ fin_sum_inclusion (w.span_membership_set P n a E) (gamma_condition (w.A.res P) Z) := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  split_ifs with h
  · rw [← (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
    exact additive_combinatorics_sieve.Cone.cone_inner_product_nonneg (w.sys P h) ha hE ((W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer one_point_weighted_sum_probabilistic_independence_bounds)
  · simp

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.existence_modular_lift {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) {X : saturation_set → ZMod q}
    (hX : proper_analytic_action_data X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (inv_apply_2 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := v_mod_p_reduction (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec_3 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_diag _
  have height_product_bound_height_invariance_and_dependence := J.hat
  have hτ := sc.tau_positive
  rw [div_le_iff₀ hq]
  have log_height_nonneg_2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec_3
  push_cast at h_find_spec_3 ⊢
  nlinarith

theorem main_construction_data_additive_combinatorics_sieve.pairing_lower_bound_via_distance {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : prime_weight_structure) (h : ω.weight_exception_sum_bound ε fun P => dist (w.A.field_map P x) (w.A.field_map P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (p_adic_norm_formula x ^ 2 + p_adic_norm_formula x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ fin_sum_inclusion x x' := by
  have hd := w.dist_bound_via_covering hx hx' hδ hS hS' hK ω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (p_adic_norm_formula x ^ 2 + p_adic_norm_formula x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.distance_bound_under_section {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : saturation_set → ZMod q} (hX : proper_analytic_action_data X) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    sc.ω.weight_exception_sum_bound sc.e fun P => dist (w.A.field_map P (J.Y X)) (w.A.field_map P (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z)) ≤
      sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono _ hN le_rfl ?_
  intro P hP hQ
  obtain ⟨E, hE⟩ := J.existence_modular_lift w hX hP
  have h1 := hQ E hE
  rw [projection_commutes_with_local_section P one_point_weighted_sum_probabilistic_independence_bounds]
  have hpos := w.nonneg_modular P J.iterative_join hE.equiv_extension_preserves_injectivity one_point_weighted_sum_probabilistic_independence_bounds
  have log_lead_exists : p_adic_norm_formula (gamma_condition (w.A.res P) Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  have hr : p_adic_norm_formula (w.A.field_map P (J.Y X)) = p_adic_norm_formula (J.Y X) := matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P _
  have hnc : p_adic_norm_formula (w.span_membership_set P sc.n a E) ≤ p_adic_norm_formula (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle (w.span_membership_set P sc.n a E) (w.A.field_map P (J.Y X)) 0
    have h_coeff_eq_15 : dist (w.span_membership_set P sc.n a E) (w.A.field_map P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : p_adic_norm_formula (w.span_membership_set P sc.n a E) = dist (w.span_membership_set P sc.n a E) 0 := rfl
    have hr0 : p_adic_norm_formula (w.A.field_map P (J.Y X)) = dist (w.A.field_map P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist (w.span_membership_set P sc.n a E) (gamma_condition (w.A.res P) Z) ≤ √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure]
    have h0 := norm_nonneg_normed_cone_structure_3 (w.span_membership_set P sc.n a E)
    nlinarith
  calc dist (w.A.field_map P (J.Y X)) (gamma_condition (w.A.res P) Z)
      ≤ dist (w.A.field_map P (J.Y X)) (w.span_membership_set P sc.n a E) + dist (w.span_membership_set P sc.n a E) (gamma_condition (w.A.res P) Z) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((p_adic_norm_formula (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end additive_combinatorics_sieve
