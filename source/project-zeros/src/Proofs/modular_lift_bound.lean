module
public import Proofs.field_sieve_construction
public import Proofs.fiber_counting_field_sieve
public import Proofs.projection_contraction_props
public import Proofs.covering_contraction
public import Proofs.sieve_pairing_modular_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context}

theorem main_construction_data_additive_combinatorics_sieve.nonneg_modular (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E) {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    0 ≤ inner_product_form (w.omega_is_good.parallel_set P n a E) (kernel_quotient_path_construction (w.A.res P) Z) := by
  exact w.omega_is_good.nonneg_modular P ha hE one_point_weighted_sum_probabilistic_independence_bounds

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.existence_modular_lift {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n sc.τ E (w.twisted_module_map β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.v_mod_p_reduction (J.omega_is_valid hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_diag _
  have height_product_bound_height_invariance_and_dependence := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  rw [div_le_iff₀ hq]
  have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec
  push_cast at h_find_spec ⊢
  nlinarith

theorem main_construction_data_additive_combinatorics_sieve.pairing_lower_bound_via_distance {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.approximation_sequence x R B e)
    (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : prime_weight_structure) (hω : w.tendsto_to_zero_transverse_tendsto ω) (h : ω.weight_exception_sum_bound ε fun P => dist (w.residual_map P x) (w.residual_map P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.supported_by_K_only * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (norm_from_origin x ^ 2 + norm_from_origin x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ inner_product_form x x' := by
  have hd := w.dist_bound_via_covering hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (norm_from_origin x ^ 2 + norm_from_origin x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.distance_bound_under_section {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q a) {X : product_finite_type → vec_mod_q w.D q} (hX : uniform_random_variable X) {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    sc.ω.weight_exception_sum_bound sc.e fun P => dist (w.residual_map P (J.Y X)) (w.residual_map P (kernel_quotient_path_construction w.W Z)) ≤
      sc.e + √((norm_from_origin (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid hP
  obtain ⟨E, hE⟩ := J.existence_modular_lift w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.residual_map P (J.Y X)) c ≤ sc.e ∧ 0 ≤ inner_product_form c (kernel_quotient_path_construction (w.A.res P) Z) :=
    ⟨w.omega_is_good.parallel_set P sc.n a E, hQ E hE, w.nonneg_modular P J.iterative_join hE.unit_interval_measure one_point_weighted_sum_probabilistic_independence_bounds⟩
  rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction (w.A.res P) Z) ^ 2 = H Z := norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds
  have hr : norm_from_origin (w.residual_map P (J.Y X)) = norm_from_origin (J.Y X) := (w.projection_preserves_norm_and_component hSp (J.Y X)).2
  have hnc : norm_from_origin c ≤ norm_from_origin (J.Y X) + sc.e := by
    have distance_triangle_ineq := dist_triangle c (w.residual_map P (J.Y X)) 0
    have h_coeff_eq_5 : dist c (w.residual_map P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm_from_origin c = dist c 0 := rfl
    have hr0 : norm_from_origin (w.residual_map P (J.Y X)) = dist (w.residual_map P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (kernel_quotient_path_construction (w.A.res P) Z) ≤ √((norm_from_origin (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_expansion_normed_cone_structure]
    have h0 := norm_nonneg_normed_cone_structure_3 c
    nlinarith
  calc dist (w.residual_map P (J.Y X)) (kernel_quotient_path_construction (w.A.res P) Z)
      ≤ dist (w.residual_map P (J.Y X)) c + dist c (kernel_quotient_path_construction (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm_from_origin (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end additive_combinatorics_sieve.Field.field_galois_approximation
