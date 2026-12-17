module
public import Proofs.field_sieve_separation
public import Proofs.projection_module_properties
public import Proofs.vojta_integral_functional
public import Proofs.rational_approx_construction
import Proofs.projection_orth_decomp
import Proofs.joint_measure_shifts
import Proofs.sup_convolution_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

theorem core_map_commutes_with_finset_sum_field_galois_approximation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simpa using c.zero_probabilistic_independence_bounds
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.additive_probabilistic_independence_bounds, ih]

theorem core_map_preserves_property_field_galois_approximation {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {x : c.W'.M.F}
    (h : subgaussian_moment_bound x) : subgaussian_moment_bound (c.core_morphism_map x) := by
  intro k
  rw [(c.map_preserves_components x).1, (c.embedding_preserves_gram_and_norm x x).2]
  exact h k

theorem algebraic_inequality_bound_field_galois_approximation {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
    (A * T ^ 4) ^ 2 * (2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2) ^ 100 ≤ (A / T ^ 200) ^ 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  have opaque_X_property_from_group_data : 2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2 = 200 / T ^ 6 := by
    field_simp
    ring
  rw [opaque_X_property_from_group_data]
  have h2 : 200 / T ^ 6 ≤ 2 / T ^ 5 := by
    have e : 200 / T ^ 6 = (200 / T) / T ^ 5 := by field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ valuation_subring_integral]
    linarith
  have h3 : (200 / T ^ 6) ^ 100 ≤ (2 / T ^ 5) ^ 100 := by gcongr
  have h4 : (2 : ℝ) ^ 100 ≤ T ^ 92 := by
    calc (2 : ℝ) ^ 100 ≤ 100 ^ 92 := by norm_num
      _ ≤ T ^ 92 := by gcongr
  calc (A * T ^ 4) ^ 2 * (200 / T ^ 6) ^ 100 ≤ (A * T ^ 4) ^ 2 * (2 / T ^ 5) ^ 100 := by gcongr
    _ = A ^ 2 * 2 ^ 100 / T ^ 492 := by field_simp
    _ ≤ A ^ 2 * T ^ 92 / T ^ 492 := by gcongr
    _ = (A / T ^ 200) ^ 2 := by field_simp

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem preserves_field_sieve_construction {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (y : w.W.M.F) : (w.truncated_composition_in_kernel P y).measure_m_equals_opaque_constant = y.measure_m_equals_opaque_constant := by
  rw [w.rel_implies hP]
  unfold additive_combinatorics_sieve.Field.masking_structure.field_map additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.field_map
  exact step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ _

open Classical in
theorem main_approximation_existence_field_sieve_construction {ν : Type} [Fintype ν] {ω : prime_weight_structure} {n : ℕ}
    {b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hb : ∀ i, decreasing_truncated_sequence_prop n (b i)) {V : ν → saturation_set → 𝓞 L}
    {ε e τ R B A T ζ : ℝ} {y : w.W.M.F} (hy : w.IsRat y R B) (pred_trace : w.structure_morphism_data ω n ε e τ b V y)
    (hω : w.monotone_predicate_le ω) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n τ E V)
    (h_red : ∀ P ∈ ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data (fun o i => E i o) →
      p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (zeta_is_integral_2 : ζ ≤ T) (he : 0 ≤ e) (h_result_16 : e ≤ A) :
    ∃ z : w.W.M.F, w.finite_step_range_condition z ∧ is_step_function_matrix_step_filtration_foundations z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.conductor_sum z ≤ w.conductor_sum y ∧ |z.step_mean| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have valuation_subring_integral : 0 < T := by linarith
  have h_poly_coeff_nonneg : 0 < A := by linarith
  have hm1 : lift_sum_formula (w.W.M.Sub Unit) = 1 := w.W.mass
  obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω pred_trace hε
  have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
  obtain ⟨E, morphism_point⟩ := hE P hP
  have trunc_error_bound_2 : proper_analytic_action_data (fun o i => E i o) := morphism_point.1
  have hm : dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n b E) ≤ e := hQ E morphism_point
  have hnm : p_adic_norm_formula (w.omega_is_good.cone_module_from_family P n b E) ≤ A * T :=
    (h_red P hP E trunc_error_bound_2).trans (mul_le_mul_of_nonneg_left zeta_is_integral_2 h_poly_coeff_nonneg.le)
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have g_lt_encard : w.omega_is_good.cone_module_from_family P n b E =
      (w.omega_is_good.core P).core_morphism_map (Cone.cone_module_from_family (w.omega_is_good.sys P h7) n b fun o i => E i o) := by
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family Cone.cone_module_from_family
    rw [core_map_commutes_with_finset_sum_field_galois_approximation]
    congr 1
    funext i
    simp [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.span_membership_set, h7]
  have hsub : subgaussian_moment_bound (w.omega_is_good.cone_module_from_family P n b E) := by
    rw [g_lt_encard]
    exact core_map_preserves_property_field_galois_approximation _ fun k => Cone.satisfies_approximation_property (w.omega_is_good.sys P h7) hb trunc_error_bound_2 k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with a_norm_sq
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.omega_is_good.cone_module_from_family P n b E) ((w.omega_is_good.cone_module_from_family P n b E).is_rat_trunc a) ≤ A / T ^ 200 := by
    have h1 := hsub.trunc_dist_sq_bound hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := algebraic_inequality_bound_field_galois_approximation h_poly_coeff_nonneg hT
    have hd := dist_nonneg (x := w.omega_is_good.cone_module_from_family P n b E) (y := (w.omega_is_good.cone_module_from_family P n b E).is_rat_trunc a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have analyticity_hyp_2 : dist y (y.is_rat_trunc a) = dist (w.truncated_composition_in_kernel P y) ((w.truncated_composition_in_kernel P y).is_rat_trunc a) := by
    have h1 := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared a y
    have h2 := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared a (w.truncated_composition_in_kernel P y)
    rw [w.preserves_field_sieve_construction hSp] at h2
    have hsq : dist y (y.is_rat_trunc a) ^ 2 = dist (w.truncated_composition_in_kernel P y) ((w.truncated_composition_in_kernel P y).is_rat_trunc a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.is_rat_trunc a)
    have d2 := dist_nonneg (x := w.truncated_composition_in_kernel P y) (y := (w.truncated_composition_in_kernel P y).is_rat_trunc a)
    apply le_antisymm <;> nlinarith
  have equivariant_data : dist y (y.is_rat_trunc a) ≤ 2 * e + A / T ^ 200 := by
    rw [analyticity_hyp_2]
    have hl : dist ((w.omega_is_good.cone_module_from_family P n b E).is_rat_trunc a) ((w.truncated_composition_in_kernel P y).is_rat_trunc a) ≤ e := by
      have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (w.omega_is_good.cone_module_from_family P n b E) (w.truncated_composition_in_kernel P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm (w.omega_is_good.cone_module_from_family P n b E) (w.truncated_composition_in_kernel P y)).trans_le hm)
    calc dist (w.truncated_composition_in_kernel P y) ((w.truncated_composition_in_kernel P y).is_rat_trunc a)
        ≤ dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.cone_module_from_family P n b E) + dist (w.omega_is_good.cone_module_from_family P n b E) ((w.omega_is_good.cone_module_from_family P n b E).is_rat_trunc a) +
            dist ((w.omega_is_good.cone_module_from_family P n b E).is_rat_trunc a) ((w.truncated_composition_in_kernel P y).is_rat_trunc a) := dist_triangle4 _ _ _ _
      _ ≤ e + A / T ^ 200 + e := by gcongr
      _ = 2 * e + A / T ^ 200 := by ring
  have h_sieve_weight_2 : |(y.is_rat_trunc a).step_mean| ≤ dist y (y.is_rat_trunc a) := by
    have hpy := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm1 (y.is_rat_trunc a) y
    rw [hy.mean, sub_zero] at hpy
    have hsq : (y.is_rat_trunc a).step_mean ^ 2 ≤ dist y (y.is_rat_trunc a) ^ 2 := by
      rw [dist_comm, hpy]
      nlinarith [sq_nonneg (dist (y.is_rat_trunc a).is_rat_of y.is_rat_of)]
    have d1 := dist_nonneg (x := y) (y := y.is_rat_trunc a)
    rw [abs_le]
    constructor <;> nlinarith
  have h_val_ideal : dist (y.is_rat_trunc a).is_rat_of (y.is_rat_trunc a) ≤ |(y.is_rat_trunc a).step_mean| := by
    have h := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm1 (y.is_rat_trunc a).is_rat_of (y.is_rat_trunc a)
    rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm1, dist_self, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm1] at h
    have hsq : dist (y.is_rat_trunc a).is_rat_of (y.is_rat_trunc a) ^ 2 = |(y.is_rat_trunc a).step_mean| ^ 2 := by
      rw [h, sq_abs]
      ring
    have d1 := dist_nonneg (x := (y.is_rat_trunc a).is_rat_of) (y := y.is_rat_trunc a)
    have d2 := abs_nonneg (y.is_rat_trunc a).step_mean
    nlinarith
  have hy' : w.IsRat y R (w.conductor_sum y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := Ext.IsRat.is_rat_trunc hy' a
  have h_j_bound_2 : A / T ^ 200 ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have cumulative_implication_4 : 3 ≤ T ^ 4 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR' : (a : ℝ) + |(y.is_rat_trunc a).step_mean| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (2 * A * T ^ 4)
    push_cast
    rw [ha]
    nlinarith [h_sieve_weight_2, equivariant_data]
  obtain ⟨z, hzf, h_unit_modulation_2, h_fixed_point, h_extra_45, h_unit_cond⟩ := Ext.IsRat.quantize_step hc one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using h_unit_modulation_2.1 x, by simpa using h_unit_modulation_2.2.1,
    h_unit_modulation_2.2.2 _ (by push_cast; linarith)⟩, h_fixed_point, by simpa using h_unit_cond, ?_⟩
  calc dist z y ≤ dist z (y.is_rat_trunc a).is_rat_of + dist (y.is_rat_trunc a).is_rat_of (y.is_rat_trunc a) + dist (y.is_rat_trunc a) y :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * 1 + |(y.is_rat_trunc a).step_mean| + dist y (y.is_rat_trunc a) := by
        rw [dist_comm (y.is_rat_trunc a) y]
        gcongr
    _ ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
        have : 2 * A / T ^ 200 = 2 * (A / T ^ 200) := by ring
        rw [this]
        linarith [h_sieve_weight_2, equivariant_data]

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
