module
public import Proofs.sieve_parameter_context
public import Proofs.rational_approximation
public import Proofs.exceptional_set_density_sieve
public import Proofs.cone_mollifier_construction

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

theorem main_construction_data_additive_combinatorics_sieve.cone_value_equality (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (hb : decreasing_truncated_sequence_prop n b) {E : saturation_set → ZMod ((P : ℕ) ^ n)} (hE : proper_analytic_action_data E) :
    fin_sum_inclusion (w.span_membership_set P n a E) (w.span_membership_set P n b E) = Cone.inner_product_of_Z_up P n a b := by
  unfold main_construction_data_additive_combinatorics_sieve.span_membership_set
  rw [dif_pos h7, dif_pos h7, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
  exact Cone.cone_inner_product_formula (w.sys P h7) ha hb hE

theorem support_constraint_identity {p : ℕ} (hW : prime_interval_and_condition_prop) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : predicate_monotone_in_radius_v2 p γ = γ := by
  funext μ
  unfold predicate_monotone_in_radius_v2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem measure_integral_transform {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂inverse_measure_on_Ico p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold inverse_measure_on_Ico
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.extension_existence_modulus {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) {X : saturation_set → ZMod q}
    (hX : proper_analytic_action_data X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : saturation_set → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop (sc.τ / 10) E (inv_apply_2 X) := by
  obtain ⟨E, hE⟩ := v_mod_p_reduction (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have house_pow_le_pow_house : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _
  have hb := J.hat
  push_cast
  rw [div_le_iff₀ hq]
  linarith

theorem sieve_parameter_context.epsilon_lt_one (sc : sieve_parameter_context) : sc.e < 1 :=
  sc.degree_bound_under_map_over_morphism.trans_lt (by rw [div_lt_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])

theorem sq_diff_bound_by_product {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (h_case : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  have hs1 : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have h_mul_le_16 : √T ≤ T := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  have valuation_ring_hom_prop : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * T + T) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        linarith
    _ ≤ 100 * e * T := by nlinarith

theorem sieve_parameter_context.epsilon_le_one_over_hundred (sc : sieve_parameter_context) : sc.e ≤ 1 / 100 :=
  sc.degree_bound_under_map_over_morphism.trans (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)

theorem exceptional_set_density_prop.parameter_addition {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : saturation_set → ZMod m} {V V' : saturation_set → ℤ} (h : exceptional_set_density_prop τ E V)
    (h' : probability_x (fun ω => V ω ≠ V' ω) ≤ τ') : exceptional_set_density_prop (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {ω | E ω ≠ real_span_lie m V' ω} ⊆ {ω | E ω ≠ real_span_lie m V ω} ∪ {ω | V ω ≠ V' ω} := by
    intro ω hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1]; simp [real_span_lie, hc.2])
  have h2 : probability_x (fun ω => E ω ≠ real_span_lie m V' ω) ≤ probability_x (fun ω => E ω ≠ real_span_lie m V ω) + probability_x (fun ω => V ω ≠ V' ω) := by
    unfold probability_x
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem sieve_parameter_context.sieve_density_bound (sc : sieve_parameter_context) :
    (sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) / (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.chain_edge_lengths_positive
  have hG : 100 ≤ sc.G := sc.sc_T_lower_bound.trans sc.t_upper_bound
  have h_min_spec : 0 < sc.G := by linarith
  have h_norm_nonzero := sc.ω.h_lambda_positive
  have he1 := sc.epsilon_le_one_over_hundred
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have h_pow_lower_bound : (3456192 : ℝ) ≤ (sc.G / sc.e) ^ 17 := by
    calc (3456192 : ℝ) ≤ (10 ^ 4) ^ 2 := by norm_num
      _ ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      _ ≤ (sc.G / sc.e) ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have v_le_bound_expr : 3456192 * sc.G ^ 3 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 3456192 * sc.G ^ 3 ≤ (sc.G / sc.e) ^ 17 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by field_simp
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.scale_bound
  rw [div_le_iff₀ (by positivity)]
  have h1 : sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) ≤ 36002 * sc.G ^ 2 / sc.e := by
    rw [le_div_iff₀ he]
    have h_radical_pos : 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) * sc.e = 36000 * sc.G ^ 2 := by
      field_simp
      ring
    nlinarith
  have h2 : 36002 * sc.G ^ 2 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have r_z_pow_lower_bound : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [r_z_pow_lower_bound, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem main_construction_data_additive_combinatorics_sieve.distance_transfer_bound (sc : sieve_parameter_context) {x x' : w.A.M.F} (hx : w.approximation_sequence x sc.G sc.G sc.e)
    (hx' : w.approximation_sequence x' sc.G sc.G sc.e) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.weight_exception_sum_bound ε fun P => dist (w.A.field_map P x) (w.A.field_map P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.chain_edge_lengths_positive
  have he1 := sc.epsilon_le_one_over_hundred
  have hG : 100 ≤ sc.G := sc.sc_T_lower_bound.trans sc.t_upper_bound
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.dist_bound_via_covering hx hx' he hS hS hK0 sc.ω h (by linarith [sc.sieve_density_bound])
  have z_sub_x_ne_zero : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [z_sub_x_ne_zero] at key
  linarith

theorem square_difference_simple_bound {x c e s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hcs : c ≤ s)
    (he1 : e ≤ 1) : |x ^ 2 - c ^ 2| ≤ e * (2 * s + 1) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hxc
  have valuation_ring_hom_prop : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * s + 1) := mul_le_mul_of_nonneg_left (by linarith) he

end additive_combinatorics_sieve
