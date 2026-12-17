module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.moment_double_factorial
public import Proofs.ball_truncation_lattice
import Proofs.projection_orth_decomp
import Proofs.sup_convolution_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem core_map_commutes_with_finset_sum_additive_combinatorics_sieve_3 {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.core_morphism_map (span_of_finset_pairwise s u) = span_of_finset_pairwise s fun i => c.core_morphism_map (u i) := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => simpa using c.zero_probabilistic_independence_bounds
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.additive_probabilistic_independence_bounds, ih]

theorem core_map_preserves_property_additive_combinatorics_sieve {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W) {x : c.W'.M.F} (h : subgaussian_moment_bound x) :
    subgaussian_moment_bound (c.core_morphism_map x) := by
  intro k
  rw [(c.map_preserves_components x).1, (c.embedding_preserves_gram_and_norm x x).2]
  exact h k

theorem power_inequality_AT {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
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
variable (w : main_construction_data_additive_combinatorics_sieve)

theorem main_approximation_existence_field_sieve_construction {σ : Type} [Fintype σ] [DecidableEq σ] {ω : prime_weight_structure} {n : ℕ} {b : σ → ℕ → ℝ → ℝ≥0}
    (hb : ∀ α, decreasing_truncated_sequence_prop n (b α)) {V : σ → saturation_set → ℤ} {ε e τ R B A T ζ : ℝ} {y : w.A.M.F} (hy : IsRat w.d y R B)
    (pred_trace : w.structure_morphism_data ω n ε e τ b V y) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data (fun o α => E α o) ∧
      ∀ α, probability_x (fun o => E α o ≠ real_span_lie _ (V α) o) ≤ τ)
    (h_red : ∀ P ∈ ω.S, ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data (fun o α => E α o) →
      p_adic_norm_formula (w.cone_module_from_family P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (zeta_is_integral_2 : ζ ≤ T) (he : 0 ≤ e) (h_result_16 : e ≤ A) :
    ∃ z : w.A.M.F, w.A.finite_step_range_condition z ∧ is_step_function_matrix_step_filtration_foundations z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ w.d.D y ∧ |z.step_mean| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have valuation_subring_integral : 0 < T := by linarith
  have h_poly_coeff_nonneg : 0 < A := by linarith
  have hm1 : lift_sum_formula (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  obtain ⟨P, hP, hQ⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω pred_trace hε
  obtain ⟨E, trunc_error_bound_2, root_field_bound⟩ := hE P hP
  have hm : dist (w.A.field_map P y) (w.cone_module_from_family P n b E) ≤ e := hQ E trunc_error_bound_2 root_field_bound
  have hnm : p_adic_norm_formula (w.cone_module_from_family P n b E) ≤ A * T :=
    (h_red P hP E trunc_error_bound_2).trans (mul_le_mul_of_nonneg_left zeta_is_integral_2 h_poly_coeff_nonneg.le)
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have g_lt_encard : w.cone_module_from_family P n b E = (w.core P).core_morphism_map (Cone.cone_module_from_family (w.sys P h7) n b fun o α => E α o) := by
    unfold main_construction_data_additive_combinatorics_sieve.cone_module_from_family Cone.cone_module_from_family
    rw [core_map_commutes_with_finset_sum_additive_combinatorics_sieve_3]
    congr 1
    funext α
    simp [main_construction_data_additive_combinatorics_sieve.span_membership_set, h7]
  have hsub : subgaussian_moment_bound (w.cone_module_from_family P n b E) := by
    rw [g_lt_encard]
    exact core_map_preserves_property_additive_combinatorics_sieve _ fun k => Cone.satisfies_approximation_property (w.sys P h7) hb trunc_error_bound_2 k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with a_norm_sq
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.cone_module_from_family P n b E) ((w.cone_module_from_family P n b E).is_rat_trunc a) ≤ A / T ^ 200 := by
    have h1 := hsub.trunc_dist_sq_bound hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := power_inequality_AT h_poly_coeff_nonneg hT
    have hd := dist_nonneg (x := w.cone_module_from_family P n b E) (y := (w.cone_module_from_family P n b E).is_rat_trunc a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have analyticity_hyp_2 : dist y (y.is_rat_trunc a) = dist (w.A.field_map P y) ((w.A.field_map P y).is_rat_trunc a) := by
    have h1 := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared a y
    have h2 := step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared a (w.A.field_map P y)
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_2] at h2
    have hsq : dist y (y.is_rat_trunc a) ^ 2 = dist (w.A.field_map P y) ((w.A.field_map P y).is_rat_trunc a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.is_rat_trunc a)
    have d2 := dist_nonneg (x := w.A.field_map P y) (y := (w.A.field_map P y).is_rat_trunc a)
    apply le_antisymm <;> nlinarith
  have equivariant_data : dist y (y.is_rat_trunc a) ≤ 2 * e + A / T ^ 200 := by
    rw [analyticity_hyp_2]
    have hl : dist ((w.cone_module_from_family P n b E).is_rat_trunc a) ((w.A.field_map P y).is_rat_trunc a) ≤ e := by
      have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz a).dist_le_mul (w.cone_module_from_family P n b E) (w.A.field_map P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans (by rw [dist_comm]; exact hm)
    calc dist (w.A.field_map P y) ((w.A.field_map P y).is_rat_trunc a)
        ≤ dist (w.A.field_map P y) (w.cone_module_from_family P n b E) + dist (w.cone_module_from_family P n b E) ((w.cone_module_from_family P n b E).is_rat_trunc a) +
            dist ((w.cone_module_from_family P n b E).is_rat_trunc a) ((w.A.field_map P y).is_rat_trunc a) := dist_triangle4 _ _ _ _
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
  have hy' : IsRat w.d y R (w.d.D y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := hy'.is_rat_trunc w.f_prime_additive a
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
  obtain ⟨z, hzf, h_unit_modulation_2, h_fixed_point, h_extra_45, h_unit_cond⟩ := hc.quantize_step w.f_prime_additive one_pos hR'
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

end additive_combinatorics_sieve
