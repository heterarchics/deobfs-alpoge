module
public import Proofs.weighted_entropy_sections
public import Proofs.rational_approximation
public import Proofs.step_function_degree_bounds
import Proofs.projection_orth_decomp
import Proofs.step_function_integration_2
import Proofs.step_function_lipschitz_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

section Arith
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem map_decomposition_field_galois_approximation (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) (y : A.M.F) : d.corrected_integral_def ν y = d.D y - combine_integrals ν y := rfl

theorem invariant_under_projection_field_galois_approximation_2 (y : A.M.F) : d.D y.is_rat_of = d.D y := by
  have h := d.D_smul_eq 1 (-y.step_mean) y
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of]
  exact h

theorem correction_invariant_under_map (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) (y : A.M.F) : combine_integrals ν y.is_rat_of = combine_integrals ν y := by
  unfold combine_integrals
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h := (A.pl ℓ).b_scales_linearly 1 (-y.step_mean) y (ν.n ℓ)
  rw [one_smul, NNReal.coe_one, one_mul] at h
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, h]

theorem invariant_under_projection_field_galois_approximation_4 (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) (y : A.M.F) : d.corrected_integral_def ν y.is_rat_of = d.corrected_integral_def ν y := by
  rw [map_decomposition_field_galois_approximation, map_decomposition_field_galois_approximation, invariant_under_projection_field_galois_approximation_2, correction_invariant_under_map]

theorem lipschitz_constant_nonneg (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) : 0 ≤ weighted_log_distance ν :=
  Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) dist_nonneg

theorem lipschitz_bound_on_w_function (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) (y y' : A.M.F) :
    |combine_integrals ν y - combine_integrals ν y'| ≤ dist y y' * weighted_log_distance ν := by
  unfold combine_integrals weighted_log_distance
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  have nonvanishing_log_representation : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have key := ((A.pl ℓ).g_lipschitz_and_bilinear_bound y y').2.2.2.2 (ν.n ℓ) chain_of_boxes.o (ν.atom_2 ℓ) (A.pl ℓ).rank_zero_eq_zero
  simp only [(A.pl ℓ).b_at_origin_is_zero, sub_zero] at key
  have hc : dist y.is_rat_of y'.is_rat_of ≤ dist y y' := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (submodule_index_one A) y y'
  calc |Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ) - Real.log ℓ * (A.pl ℓ).b y' (ν.n ℓ)|
      = Real.log ℓ * |(A.pl ℓ).b y (ν.n ℓ) - (A.pl ℓ).b y' (ν.n ℓ)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg nonvanishing_log_representation]
    _ ≤ Real.log ℓ * (dist y y' * dist (ν.n ℓ) chain_of_boxes.o) :=
        mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)) nonvanishing_log_representation
    _ = dist y y' * (Real.log ℓ * dist (ν.n ℓ) chain_of_boxes.o) := by ring

theorem dist_eq_abs_of_projection (y : A.M.F) : dist y.is_rat_of y = |y.step_mean| := by
  rw [dist_comm]
  exact measure_minkowski_constructions.asymptotic_bounds_and_scaling.dist_eq_abs_val (submodule_index_one A) y

theorem projection_scalar_is_zero (y : A.M.F) : y.is_rat_of.step_mean = 0 := step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_index_one A) y

theorem sum_component_equals_sum {σ : Type} (s : Finset σ) (p : σ → A.M.F) : (span_of_finset_pairwise s p).step_mean = ∑ i ∈ s, (p i).step_mean := by
  have key : ∀ l : List A.M.F, (l.foldr (· ⊞₂ ·) 0).step_mean = (l.map step_function_structure_entropy_decomposition_determinant.step_mean).sum := by
    intro l
    induction l with
    | nil => simpa using step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ih]
  unfold span_of_finset_pairwise
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem prime_pl_coeff_zero (ℓ : Nat.Primes) (n : A.X ℓ) : (A.pl ℓ).b 0 n = 0 := by
  have h := (A.pl ℓ).b_scales_linearly 0 0 (0 : A.M.F) n
  rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self, NNReal.coe_zero, zero_mul] at h
  exact h

theorem w_function_at_zero (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) : d.corrected_integral_def ν 0 = 0 := by
  rw [map_decomposition_field_galois_approximation, d.D_zero]
  simp [combine_integrals, prime_pl_coeff_zero]

end Arith

theorem step_function_is_staircase.mono' {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {δ R R' : ℝ} (h : step_function_is_staircase y δ R) (hR : R ≤ R') :
    step_function_is_staircase y δ R' := by
  have h' : step_function_threshold_probabilistic_independence_bounds y R' := step_function_threshold_probabilistic_independence_bounds.mono ⟨h.2.1, h.2.2⟩ hR
  exact ⟨h.1, h'.1, h'.2⟩

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem approximation_existence_field_galois_approximation_3 {x : w.A.M.F} {R B e δ : ℝ} (hx : w.approximation_sequence x R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ q : w.A.M.F, w.A.finite_step_range_condition q ∧ step_function_is_staircase q δ (R + 2) ∧ w.d.D q ≤ B ∧ dist q x ≤ e + 2 * δ ∧ |q.step_mean| ≤ 2 * δ := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨q, hq, hm, hD, hd, h_sieve_weight_2⟩ := hy.quantize_step w.f_prime_additive hδ (by linarith : R + 2 * δ ≤ R + 2)
  exact ⟨q, hq, ⟨hm.1, hm.2.1, hm.2.2⟩, hD, by linarith [dist_triangle q y x], h_sieve_weight_2⟩

theorem fold_sum_bound {R δ S : ℝ} {N : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) :
    ∀ l : List w.A.M.F, l.length ≤ N → (∀ q ∈ l, w.A.finite_step_range_condition q ∧ step_function_is_staircase q δ (R + 2)) →
      w.A.finite_step_range_condition (l.foldr (· ⊞₂ ·) 0) ∧ (l ≠ [] → step_function_is_staircase (l.foldr (· ⊞₂ ·) 0) δ (l.length * (R + 2))) ∧
      ∀ ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A, w.d.corrected_integral_def ν (l.foldr (· ⊞₂ ·) 0) ≤
        (l.map (w.d.corrected_integral_def ν)).sum + l.length * (2000 * S * Real.log (2 * S / δ)) := by
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.integrable_zero_2, fun h => absurd rfl h, fun ν => ?_⟩
    simp [w_function_at_zero]
  | cons x l ih =>
    intro hlen hq
    have hx := hq x (List.mem_cons_self ..)
    have hlen' : l.length + 1 ≤ N := by simpa using hlen
    have hl := ih (by omega) fun q hq' => hq q (List.mem_cons_of_mem _ hq')
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have det_diophantine : R + 2 ≤ S := by rw [hS]; nlinarith
    have hK : 0 ≤ 2000 * S * Real.log (2 * S / δ) := by
      refine mul_nonneg (by linarith) (Real.log_nonneg ?_)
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
      refine ⟨hx.1.box hl.1, fun _ => ?_, fun ν => ?_⟩
      · have h := step_function_is_staircase.box hδ hx.2 hm
        simp only [List.foldr_cons, List.length_cons]
        push_cast
        convert h using 2
        ring
      · have h := w.d.height_subadditivity_with_log_correction ν w.f_prime_additive.box hδ (by linarith) hx.1 hl.1 (step_function_is_staircase.mono' hx.2 det_diophantine) (step_function_is_staircase.mono' hm h_length_le_s)
        have h2 := hl.2.2 ν
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith

end additive_combinatorics_sieve
