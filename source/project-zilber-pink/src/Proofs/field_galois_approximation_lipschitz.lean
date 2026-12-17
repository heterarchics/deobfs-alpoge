module
public import Proofs.field_element_sum_def
public import Proofs.covering_contraction_bounds
public import Proofs.distance_correction_invariance
public import Proofs.step_function_degree_bounds
import Proofs.projection_orth_decomp
import Proofs.step_function_integration_2
import Proofs.step_function_lipschitz_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem map_decomposition_field_galois_approximation (ν : h.geometric_data) (y : h.W.M.F) : h.corrected_integral_def ν y = h.conductor_sum y - combine_integrals ν y := rfl

theorem invariant_under_projection_field_galois_approximation_2 (y : h.W.M.F) : h.conductor_sum y.is_rat_of = h.conductor_sum y := by
  have e := h.measure_scales_under_smul 1 (-y.step_mean) y
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of]
  exact e

private theorem sub_unit_eq_one_field_galois_approximation : lift_sum_formula (h.W.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.val_eq_M_val]
  exact h.W.mass

private theorem nonneg_field_galois_approximation (p : transcendental_witness L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p := by
  unfold Ext.normalized_log_norm_field_ext_galois_submodule
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

variable {h}

theorem correction_invariant_under_map (ν : h.geometric_data) (y : h.W.M.F) : combine_integrals ν y.is_rat_of = combine_integrals ν y := by
  unfold combine_integrals
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_scales_linearly 1 (-y.step_mean) y (ν.n p)
  rw [one_smul, NNReal.coe_one, one_mul] at e
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, e]

variable (h) in
theorem invariant_under_projection_field_galois_approximation_4 (ν : h.geometric_data) (y : h.W.M.F) : h.corrected_integral_def ν y.is_rat_of = h.corrected_integral_def ν y := by
  rw [map_decomposition_field_galois_approximation, map_decomposition_field_galois_approximation, invariant_under_projection_field_galois_approximation_2, correction_invariant_under_map]

theorem lipschitz_constant_nonneg (ν : h.geometric_data) : 0 ≤ h.weighted_log_distance ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (nonneg_field_galois_approximation h p) dist_nonneg

theorem lipschitz_bound_on_w_function (ν : h.geometric_data) (y y' : h.W.M.F) :
    |combine_integrals ν y - combine_integrals ν y'| ≤ dist y y' * h.weighted_log_distance ν := by
  unfold combine_integrals masking_structure.weighted_log_distance
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p := nonneg_field_galois_approximation h p
  have key := ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound y y').2.2.2.2 (ν.n p) chain_of_boxes.o (ν.atom_2 p) (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).rank_zero_eq_zero
  simp only [(h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_at_origin_is_zero, sub_zero] at key
  have hc : dist y.is_rat_of y'.is_rat_of ≤ dist y y' := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (sub_unit_eq_one_field_galois_approximation h) y y'
  calc |h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y (ν.n p) - h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y' (ν.n p)|
      = h.normalized_log_norm_field_ext_galois_submodule p * |(h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y (ν.n p) - (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.normalized_log_norm_field_ext_galois_submodule p * (dist y y' * dist (ν.n p) chain_of_boxes.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) hw
    _ = dist y y' * (h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) chain_of_boxes.o) := by ring

theorem dist_eq_abs_of_projection (y : h.W.M.F) : dist y.is_rat_of y = |y.step_mean| := by
  rw [dist_comm]
  exact measure_minkowski_constructions.asymptotic_bounds_and_scaling.dist_eq_abs_val (sub_unit_eq_one_field_galois_approximation h) y

theorem sum_component_equals_sum {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) : (span_of_finset_pairwise s p).step_mean = ∑ i ∈ s, (p i).step_mean := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem prime_pl_coeff_zero (p : transcendental_witness L) (n : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b 0 n = 0 := by
  have e := (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b_scales_linearly 0 0 (0 : h.W.M.F) n
  rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, NNReal.coe_zero, zero_mul] at e
  exact e

variable (h) in
theorem w_function_at_zero (ν : h.geometric_data) : h.corrected_integral_def ν 0 = 0 := by
  rw [map_decomposition_field_galois_approximation, h.functional_zero]
  simp [combine_integrals, prime_pl_coeff_zero]

end Host

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem approximation_existence_field_galois_approximation_3 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.approximation_sequence x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.W.M.F, w.finite_step_range_condition q ∧ step_function_is_staircase q δ (R + 2) ∧ w.conductor_sum q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.step_mean| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_sieve_weight_2⟩ := hy.quantize_step hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_sieve_weight_2⟩

theorem fold_sum_bound {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.W.M.F, l.length ≤ N → (∀ q ∈ l, w.finite_step_range_condition q ∧ step_function_is_staircase q δ (R + 2)) →
      w.finite_step_range_condition (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → step_function_is_staircase (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : w.geometric_data, w.corrected_integral_def ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.corrected_integral_def ν)).sum + l.length * (w.supported_by_K_only * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨Ext.IsRat.integrable_zero_2.fin, fun h => absurd rfl h, fun ν => ?_⟩
    simp [w_function_at_zero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have det_diophantine : R + 2 ≤ S := by rw [hS]; nlinarith
    have hc : (0 : ℝ) ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
    have hK : 0 ≤ w.supported_by_K_only * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (mul_nonneg hc (by linarith)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    by_cases hnil : l = []
    · subst hnil
      refine ⟨by simpa using hx.1, fun _ => by simpa using hx.2, fun ν => ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, op_zero_right, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.length_cons, List.length_nil]
      push_cast
      linarith
    · have hm := hl.2.1 hnil
      have h_length_le_s : (l.length : ℝ) * (R + 2) ≤ S := by
        rw [hS]
        have : (l.length : ℝ) ≤ N := by exact_mod_cast (by omega : l.length ≤ N)
        nlinarith
      refine ⟨w.subadditivity_of_evaluation hx.1 hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := step_function_is_staircase.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.entropy_admissible.box x (l.foldr (· ⊞₂ ·) 0) δ S hδ (by linarith) hx.1 hl.1 (step_function_is_staircase.mono' hx.2 det_diophantine)
          (step_function_is_staircase.mono' hm h_length_le_s) ν ∅ (by simp)
        simp only [Finset.sum_empty, add_zero] at h
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
