module

public import Proofs.diophantine_approximation_stability
public import Proofs.spectral_approximation_bounds_2
public import Proofs.elliptic_crt_lift
public import Proofs.sieve_approximation_tools
public import Proofs.approximation_distance_bound_5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace approximation_transfer

theorem main_approximation_bound_approximation_transfer_3 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : bounded_measurable_function L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i))
      (W : ∀ i, product_finite_type → vec_mod_q E.w.D (q' i)), G = option_matrix μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (q' i)) → E.closeness_condition m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, E.good_norm_condition m r (q' i)) → E.family_independence X → E.family_independence W →
      (∀ i, probability_x (fun ω => E.lift_to_power r (W i) ω ≠ E.matrix_transformed_family G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q' W)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := stability_under_perturbation (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := approximation_distance_singleton.approximation_distance_bound_approximation_distance_singleton (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := approximation_extension_fiber_decomposition.existence_of_power_triple (L := L)
  obtain ⟨c₄, h₄⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  obtain ⟨h_witness_20, h₅⟩ := sieve_approximation_tools.sieve_approximation_existence_sieve_approximation_tools (L := L)
  refine ⟨max k₁ k₂, max (max c₁ c₂) (max c₃ (max c₄ h_witness_20)), fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX
    h_orthogonal_6 chi_exists poly_sum_expr h_log_sum_bound_2 h_j_single pow_j_le_w hres => ?_⟩
  subst hG
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h_closeness_condition : ∀ k₀ ≤ max k₁ k₂, E.closeness_condition m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    closeness_condition.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ jac_det_field hk)) chi_exists
  obtain ⟨hm1, hmn, witt_map_eq, hon, -⟩ := hfX none
  obtain ⟨e, orthogonal_bracket_yields_scalar, h_orthogonal_4, -⟩ := h₃ E (hE.mono (by omega)) m r hm1 witt_map_eq hmn hr
  have hP0 : E.P ≠ 0 := E.p.1.P.prop.ne_zero
  let prime_power_norm : Option μ → ℕ := fun i => Option.elim i (E.P ^ e) (fun _ => E.P ^ e * E.Υ ^ 2)
  have ext_implies_cohomological_dimension_growth_bound : ∀ i, NeZero (prime_power_norm i) := fun i => ⟨by
    cases i with
    | none => exact pow_ne_zero _ hP0
    | some _ => exact mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (NeZero.ne E.Υ))⟩
  have depth_bound_hypothesis : ∀ i, E.good_norm_condition m r (prime_power_norm i) := fun i => by
    cases i with
    | none => exact orthogonal_bracket_yields_scalar
    | some _ => exact h_orthogonal_4
  have h_good_regime : ∀ i, E.parameter_size_constraints_complexity_degree_bounds m s (prime_power_norm i) := fun i =>
    ⟨hm1, hmn, witt_map_eq, hon, h₄ E (hE.mono (by omega)) m r (prime_power_norm i) hm1 witt_map_eq hmn hr (depth_bound_hypothesis i)⟩
  have hasFDeriv_re_of_hasDerivAt : r ≤ e := by
    have h1 : E.P ^ r * E.Υ ^ 2 ≤ E.P ^ e := orthogonal_bracket_yields_scalar.2.1
    have h2 : E.P ^ r ≤ E.P ^ e :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) h1
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M)).1 h2
  have h_t_2 : ∀ k : μ, E.P ^ r ∣ prime_power_norm (some k) := fun _ =>
    Dvd.dvd.mul_right (pow_dvd_pow _ hasFDeriv_re_of_hasDerivAt) _
  obtain ⟨V, h_existence_5, hV⟩ := h₅ E (hE.mono (by omega)) m r q prime_power_norm X poly_sum_expr depth_bound_hypothesis h_j_single
  have hτ := E.sc.tau_positive_2
  have d1 := h₁ E (hE.mono (by omega)) m r (fun _ => s) q prime_power_norm X V hcard (fun i => hfX i) h_good_regime
    (fun _ => h_closeness_condition k₁ (le_max_left _ _)) poly_sum_expr depth_bound_hypothesis h_j_single h_existence_5 (fun i => (hV i).trans (by linarith))
  have d2 := h₂ E (hE.mono (by omega)) m r e s prime_power_norm V rfl (fun _ => rfl) hcard hr h_good_regime
    (h_closeness_condition k₂ (le_max_right _ _)) depth_bound_hypothesis h_existence_5
  have h_norm_sq_bound_4 : ∀ i, probability_x (fun o => E.lift_to_power r (elliptic_crt_lift.elliptic_crt_lift_2 E V i) o ≠ E.lift_to_power r (W i) o) ≤ E.sc.τ / 8 := by
    intro i
    cases i with
    | none =>
      calc _ ≤ probability_x (fun o => E.lift_to_power r (X none) o ≠ E.lift_to_power r (V none) o ∨
            E.lift_to_power r (W none) o ≠ E.matrix_transformed_family (option_matrix μ) r X none o) := by
            apply elliptic_crt_lift.outer_measure_monotone_crt_zmod_function_equivalences
            intro o ho
            rw [elliptic_crt_lift.elliptic_crt_none_component]
            by_contra hc
            push Not at hc
            exact ho (hc.1.symm.trans hc.2.symm)
        _ ≤ _ := (elliptic_crt_lift.density_subadditive_union _ _).trans (by linarith [hV none, hres none])
    | some k =>
      calc _ ≤ probability_x (fun o => (E.lift_to_power r (X (some k)) o ≠ E.lift_to_power r (V (some k)) o ∨
            E.lift_to_power r (X none) o ≠ E.lift_to_power r (V none) o) ∨
            E.lift_to_power r (W (some k)) o ≠ E.matrix_transformed_family (option_matrix μ) r X (some k) o) := by
            apply elliptic_crt_lift.outer_measure_monotone_crt_zmod_function_equivalences
            intro o ho
            rw [elliptic_crt_lift.elliptic_crt_some_component]
            by_contra hc
            push Not at hc
            apply ho
            rw [elliptic_crt_lift.elliptic_crt_lift_additivity_mod E V r k (h_t_2 k) o, ← hc.1.1, ← hc.1.2, hc.2]
        _ ≤ probability_x (fun o => E.lift_to_power r (X (some k)) o ≠ E.lift_to_power r (V (some k)) o ∨
            E.lift_to_power r (X none) o ≠ E.lift_to_power r (V none) o) +
            probability_x (fun o => E.lift_to_power r (W (some k)) o ≠ E.matrix_transformed_family (option_matrix μ) r X (some k) o) :=
          elliptic_crt_lift.density_subadditive_union _ _
        _ ≤ (probability_x (fun o => E.lift_to_power r (X (some k)) o ≠ E.lift_to_power r (V (some k)) o) +
            probability_x (fun o => E.lift_to_power r (X none) o ≠ E.lift_to_power r (V none) o)) +
            probability_x (fun o => E.lift_to_power r (W (some k)) o ≠ E.matrix_transformed_family (option_matrix μ) r X (some k) o) := by
          gcongr
          exact elliptic_crt_lift.density_subadditive_union _ _
        _ ≤ E.sc.τ / 8 := by linarith [hV (some k), hV none, hres (some k)]
  have d3 := h₁ E (hE.mono (by omega)) m r (fun _ => s) prime_power_norm q' (elliptic_crt_lift.elliptic_crt_lift_2 E V) W hcard h_good_regime
    (fun i => h_orthogonal_6 i) (fun _ => h_closeness_condition k₁ (le_max_left _ _)) depth_bound_hypothesis h_log_sum_bound_2 (elliptic_crt_lift.elliptic_crt_lift_preserves_condition E h_existence_5) pow_j_le_w h_norm_sq_bound_4
  have hz : E.Z⁻¹ * 3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith [E.lower_bound_z]
  have h_pos_7 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
  have h_set_eq_2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    calc 3 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = (E.Z ^ k)⁻¹ * (E.Z⁻¹ * 3) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz h_pos_7
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have t1 := dist_triangle (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q' W))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) prime_power_norm (elliptic_crt_lift.elliptic_crt_lift_2 E V))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X))
  have t2 := dist_triangle (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) prime_power_norm (elliptic_crt_lift.elliptic_crt_lift_2 E V)))
    (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) prime_power_norm V)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun _ => s) q X))
  rw [dist_comm] at d1 d3
  linarith

end approximation_transfer

end spectral_character_approximation.main_structure_spectral_character_approximation

end
