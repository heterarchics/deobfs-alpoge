module
public import Proofs.field_sieve_construction
public import Proofs.covering_contraction_bounds
public import Proofs.field_sieve_reduction_map
public import Proofs.projection_module_properties
public import Proofs.cone_mollifier_construction
public import Proofs.sieve_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

theorem main_construction_data_additive_combinatorics_sieve.cone_value_equality {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hb : decreasing_truncated_sequence_prop n b)
    {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) :
    fin_sum_inclusion (w.omega_is_good.span_membership_set P n a E) (w.omega_is_good.span_membership_set P n b E) = Cone.inner_product_of_Z_up P n a b :=
  w.omega_is_good.cone_value_equality P h7 ha hb hE

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.extension_existence_modulus {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)
    {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc β q a)
    {X : saturation_set → uniform_ball w.D q} (hX : proper_analytic_action_data X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), w.good_reduction_condition_field_sieve_construction P sc.n (sc.τ / 10) E (w.twisted_module_map β X) := by
  have hPs : P ∈ w.multiplicative_submultiplicative := J.omega_is_valid hP
  obtain ⟨E, hE⟩ := v_mod_p_reduction w hPs (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have house_pow_le_pow_house : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hb := J.hat
  have h_d_le_ypow : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
    nlinarith [mul_le_mul_of_nonneg_right hd (hP0.trans house_pow_le_pow_house)]
  push_cast
  rw [div_le_iff₀ hq]
  nlinarith

theorem main_construction_data_additive_combinatorics_sieve.good_reduction_condition_field_sieve_construction.parameter_addition {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : saturation_set → ZMod ((P : ℕ) ^ n)} {V V' : saturation_set → 𝓞 L}
    (h : w.good_reduction_condition_field_sieve_construction P n τ E V) (h' : probability_x (fun o => V o ≠ V' o) ≤ τ') : w.good_reduction_condition_field_sieve_construction P n (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {o | E o ≠ w.gamma_existence_2 P n (V' o)} ⊆ {o | E o ≠ w.gamma_existence_2 P n (V o)} ∪ {o | V o ≠ V' o} := by
    intro o hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1, hc.2])
  have h2 : probability_x (fun o => E o ≠ w.gamma_existence_2 P n (V' o)) ≤
      probability_x (fun o => E o ≠ w.gamma_existence_2 P n (V o)) + probability_x (fun o => V o ≠ V' o) := by
    unfold probability_x
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem sieve_parameter_context.sieve_density_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context)
    (hc : w.supported_by_K_only ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.supported_by_K_only * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.chain_edge_lengths_positive
  have hG : 100 ≤ sc.G := sc.sc_T_lower_bound.trans sc.t_upper_bound
  have h_min_spec : 0 < sc.G := by linarith
  have h_norm_nonzero := sc.ω.h_lambda_positive
  have he1 := sc.epsilon_le_one_over_hundred
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have power_series_homogenized_eval : w.supported_by_K_only ≤ sc.G := hc.trans sc.t_upper_bound
  have d_hyp : (Fintype.card w.D : ℝ) ≤ sc.G := w.card_D_le_bound.trans power_series_homogenized_eval
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith [w.card_D_le_bound]
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_extra_48 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    nlinarith
  have h_ratio_pow_bound : (1920 : ℝ) ≤ (sc.G / sc.e) ^ 15 :=
    calc (1920 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ sc.G / sc.e := hr
      _ ≤ (sc.G / sc.e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
  have term_vzvylp : sc.G ^ 2 ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ h_min_spec.le h_extra_48 2
  have heq : (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  have v_le_bound_expr : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 1920 * sc.G ^ 5 = 1920 * sc.G ^ 2 * sc.G ^ 3 := by ring
      _ ≤ (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := heq
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.scale_bound
  rw [div_le_iff₀ (by positivity)]
  have one_le_pow_eighteen : sc.G + sc.G + w.supported_by_K_only * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) =
      (2 * sc.G * sc.e + 18 * w.supported_by_K_only * sc.G ^ 2) / sc.e := by
    field_simp
    ring
  have opaque_X_property_from_group_data : 2 * sc.G * sc.e + 18 * w.supported_by_K_only * sc.G ^ 2 ≤ 2 * sc.G + 18 * sc.G ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right power_series_homogenized_eval (sq_nonneg sc.G)]
  have hN : (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.supported_by_K_only * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) ≤
      20 * sc.G ^ 4 / sc.e := by
    rw [one_le_pow_eighteen, mul_div_assoc', div_le_div_iff_of_pos_right he]
    have hpos : 0 ≤ 2 * sc.G * sc.e + 18 * w.supported_by_K_only * sc.G ^ 2 := by positivity
    calc (Fintype.card w.D : ℝ) * (2 * sc.G * sc.e + 18 * w.supported_by_K_only * sc.G ^ 2)
        ≤ sc.G * (2 * sc.G + 18 * sc.G ^ 3) := mul_le_mul d_hyp opaque_X_property_from_group_data hpos h_min_spec.le
      _ ≤ 20 * sc.G ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 2 ≤ 4 by norm_num)]
  have h2 : 20 * sc.G ^ 4 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have r_z_pow_lower_bound : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [r_z_pow_lower_bound, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem main_construction_data_additive_combinatorics_sieve.distance_transfer_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context)
    {x x' : w.W.M.F} (hx : w.approximation_sequence x sc.G sc.G sc.e) (hx' : w.approximation_sequence x' sc.G sc.G sc.e) (hω : w.monotone_predicate_le sc.ω)
    (hc : w.supported_by_K_only ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.weight_exception_sum_bound ε fun P => dist (w.truncated_composition_in_kernel P x) (w.truncated_composition_in_kernel P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.epsilon_le_one_over_hundred
  have hG : 100 ≤ sc.G := sc.sc_T_lower_bound.trans sc.t_upper_bound
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.dist_bound_via_covering hx hx' he hS hS hK0 sc.ω hω h
    (by linarith [sieve_parameter_context.sieve_density_bound w sc hc])
  have z_sub_x_ne_zero : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero] at key
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
