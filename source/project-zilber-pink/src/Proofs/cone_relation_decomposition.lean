module
public import Proofs.cone_quadratic_inequality
public import Proofs.crt_reduction_mod_p

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

def cone_relation (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) (L L' : saturation_set → ZMod (p ^ n)) : Prop :=
  ∃ g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)), IsUnit g.det ∧ L = linear_combination_of_evaluations (g 0) ![E₁, E₂] ∧
    L' = linear_combination_of_evaluations (g 1) ![E₁, E₂] ∧ ∃ u : (ZMod p)ˣ, ∀ ω, distribution_concentration_property p 0 (L ω) = u * distribution_concentration_property p 0 (one_point_linear_combo E₁ E₂ v ω)

omit [W.IsDense] in
theorem cone_eq_of_coefficients_agree (h : ∀ i, ∀ μ ∈ support_interval p, a i μ = b i μ) : mollifier_function_construction S n a = mollifier_function_construction S n b := by
  have hc : ∀ m, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m - a (m + 1)) = additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (b m - b (m + 1)) := by
    intro m
    funext μ
    by_cases hμ : μ ∈ support_interval p
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hμ, h m μ hμ, h (m + 1) μ hμ]
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, hμ]
  funext E
  simp only [mollifier_function_construction, hc]

theorem cone_decomposition_additive (hb : decreasing_truncated_sequence_prop n b) (he : decreasing_truncated_sequence_prop n e)
    (hint : ∀ m, ∀ μ ∈ support_interval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)} (hF : cone_relation E₁ E₂ v L L') :
    cone_construction_cone_evaluation_decomposition_2 S n b e E₁ E₂ v = mollifier_function_construction S n b L ⊞₂ mollifier_function_construction S n e L' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : saturation_set → ZMod (p ^ 0)), mollifier_function_construction S 0 c F = 0 := by
      intro c F
      simp [mollifier_function_construction, span_of_finset_pairwise]
    simp only [cone_construction_cone_evaluation_decomposition_2, scaled_ker_projection, h0]
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  obtain ⟨α, β, γ, δ, hL, hL', differentiability_of_matrix_determinant⟩ := matrix_action_decomposition_cone_evaluation_decomposition g hg E₁ E₂ v
  set X := one_point_linear_combo E₁ E₂ v with h_ratio_quantity_eq
  set Y := one_point_swap_combo E₁ E₂ v with h_y_def_4
  have hXY : proper_analytic_action_data (pair_height_add X Y) := (single_update_comb_eq hE v).1
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  obtain ⟨ω₁, hω₁⟩ := surjective_pairing hXY 1 0
  obtain ⟨omega_singleton, h_extra_51⟩ := surjective_pairing hXY 0 1
  have hα : IsUnit α := by
    apply nonzero_mod_p_implies_unit
    have h := hu ω₁
    rw [hL ω₁, hω₁.1, hω₁.2] at h
    simp only [mul_one, mul_zero, add_zero] at h
    rw [h, teichmuller_char_zero (1 : ZMod (p ^ n)), ZMod.val_one]
    simp
  obtain ⟨k, hk⟩ : ∃ k : ZMod (p ^ n), β = (p : ZMod (p ^ n)) * k := by
    apply zero_mod_p_divisible_by_p
    have h := hu omega_singleton
    rw [hL omega_singleton, h_extra_51.1, h_extra_51.2] at h
    simp only [mul_one, mul_zero, zero_add] at h
    rw [h, teichmuller_char_zero (0 : ZMod (p ^ n)), ZMod.val_zero]
    simp
  have h_inv_mul_eq_one : ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * α = 1 := hα.val_inv_mul
  have h1 : ∀ m, ∀ μ ∈ support_interval p, b (m + ((1 : Fin 2) : ℕ)) μ ≤ e m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).2
  have s1 := cone_shift_invariance_cone_evaluation_decomposition S hb he 1 h1 hα.unit k hXY
  have h_func_eq : (fun ω => (hα.unit : ZMod (p ^ n)) * X ω + (p : ZMod (p ^ n)) ^ ((1 : Fin 2) : ℕ) * k * Y ω) =
      linear_combination_of_evaluations (g 0) ![E₁, E₂] := by
    funext ω
    rw [hL ω, hk]
    simp only [IsUnit.unit_spec, Fin.val_one, pow_one]
  rw [h_func_eq] at s1
  have aeval_rename_eq : proper_analytic_action_data (pair_height_add Y (linear_combination_of_evaluations (g 0) ![E₁, E₂])) := by
    refine proper_analytic_action_data.indep_respects_indistinguishability hXY fun ω ω' => ?_
    simp only [pair_height_add, Prod.mk.injEq, hL]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨hy, by rw [hx, hy]⟩
    · rintro ⟨hy, hx⟩
      refine ⟨?_, hy⟩
      have h2 : α * X ω = α * X ω' := by
        rw [hy] at hx
        linear_combination hx
      have h3 := congrArg (fun t => ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * t) h2
      simpa [← mul_assoc, h_inv_mul_eq_one] using h3
  have h_degree_bound_34 : IsUnit (((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (α * δ - β * γ)) :=
    (Units.isUnit _).mul differentiability_of_matrix_determinant
  have h0 : ∀ m, ∀ μ ∈ support_interval p, e (m + ((0 : Fin 2) : ℕ)) μ ≤ b m μ := fun m μ hμ => by
    simpa using (hint m μ hμ).1
  have s2 := cone_shift_invariance_cone_evaluation_decomposition S he hb 0 h0 h_degree_bound_34.unit (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) aeval_rename_eq
  have unit_mul_y_add : (fun ω => (h_degree_bound_34.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) *
      (γ * ((hα.unit⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) * linear_combination_of_evaluations (g 0) ![E₁, E₂] ω) = linear_combination_of_evaluations (g 1) ![E₁, E₂] := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, hL ω, hL' ω]
    linear_combination (δ * Y ω + γ * X ω) * h_inv_mul_eq_one
  rw [unit_mul_y_add] at s2
  show mollifier_function_construction S n b X ⊞₂ mollifier_function_construction S n e Y = _
  rw [← s1, op_commutativity, ← s2, op_commutativity]

end additive_combinatorics_sieve.Cone
