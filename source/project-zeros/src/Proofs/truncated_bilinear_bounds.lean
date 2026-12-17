module
public import Proofs.sylvester_module_height
public import Proofs.coprime_polynomial_degree
public import Proofs.coeff_matrix_invertibility
public import Proofs.shifted_step_function

@[expose] public section

open Polynomial MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence.truncated_bilinear_form_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.coprime_polynomial_existence

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {F G : K[X]} {𝔟 : integral_element_structure M}

theorem step_truncation_identity (A : ℝ≥0) (x : M.F) {a : ℝ} (h₁ : -(A : ℝ) < a) (h₂ : a ≤ A) :
    (x.is_rat_trunc A).step a = x.step a := by
  show (if a ≤ -(A : ℝ) then ⊤ else if a ≤ (A : ℝ) then x.step a else ⊥) = x.step a
  rw [if_neg (not_le.2 h₁), if_pos h₂]

theorem zero_point_det_nonzero : (matrix_from_fin3 ((0 : K) : OnePoint K)).det ≠ 0 := by
  have h : matrix_from_fin3 ((0 : K) : OnePoint K) = !![1, -0; 0, 1] := rfl
  rw [h, Matrix.det_fin_two_of]
  simp

theorem coprime_index_lower_bound (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G)
    (hψ : reduce_modulo_place F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) :
    1 ≤ boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) := by
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    have hu : IsUnit F := isCoprime_zero_right.1 hFG
    have h0 : max_nat_degree F 0 = 0 := by simp [max_nat_degree, natDegree_eq_zero_of_isUnit hu]
    omega
  have bounded_integral_power_and_root : G.eval 0 = 0 := by
    have h := hψ
    change slope_to_one_point (F.eval 0) (G.eval 0) = ((0 : K) : OnePoint K) at h
    unfold slope_to_one_point at h
    split_ifs at h with h0
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · rcases div_eq_zero_iff.1 (OnePoint.coe_injective h) with h1 | h1
      · exact h1
      · exact absurd h1 h0
  rw [hψ]
  change 1 ≤ rootMultiplicity (0 : K) (G - C 0 * F)
  rw [map_zero, zero_mul, sub_zero]
  exact Polynomial.rootMultiplicity_pos'.2 ⟨h_min_spec, bounded_integral_power_and_root⟩

def truncated_bilinear_form_truncated_bilinear_form_bounds (𝔟 : integral_element_structure M) (z : M.F) (n : ℕ) (φ : ℝ) : ℝ :=
  𝔟.lipschitz_extension (matrix_from_fin3 ((0 : K) : OnePoint K)) ((shifted_step z φ).is_rat_trunc (n : ℝ≥0))

theorem truncated_bilinear_monotone (𝔟 : integral_element_structure M) (z : M.F) (n : ℕ) : Monotone (truncated_bilinear_form_truncated_bilinear_form_bounds 𝔟 z n) := by
  intro φ φ' hφ
  refine integral_element_structure.measure_monotone_in_step 𝔟 zero_point_det_nonzero fun a => shift_monotone_step (fun b => ?_) _ a
  rw [shifted_step_eval, shifted_step_eval]
  exact z.anti (by linarith)

theorem subadditivity_truncated_bilinear_sum (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition)
    (hψ : reduce_modulo_place F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) {e : ℕ}
    (he : boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) = e)
    (he1 : 1 ≤ e) (z : M.F) (n : ℕ) (θ : ℝ) :
    ∑ r : Fin e, truncated_bilinear_form_truncated_bilinear_form_bounds 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) ≤
      truncated_bilinear_form_truncated_bilinear_form_bounds (generated_module_def F G (max_nat_degree F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ := by
  have hg := (zero_point_det_nonzero : (matrix_from_fin3 ((0 : K) : OnePoint K)).det ≠ 0)
  have heR : (0 : ℝ) < e := by exact_mod_cast he1
  have he0 : (e : ℝ≥0) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have hL := coefficient_matrix_invertibility.sum_step_bound_coprime (𝔟 := 𝔟) hFG hδ hψ he n
    (fun r : Fin e => (shifted_step z ((((r : ℕ) : ℝ) + θ) / e)).is_rat_trunc (n : ℝ≥0))
    ((shifted_step ((e : ℝ≥0) • z) θ).is_rat_trunc ((e * n : ℕ) : ℝ≥0)) (by
      intro j hj r k hk hjk
      beta_reduce
      have hj' : (j : ℝ) < 2 * n := by exact_mod_cast hj
      have hk' : (k : ℝ) < 2 * ((e * n : ℕ) : ℝ) := by exact_mod_cast hk
      have j_lt_k : (e : ℝ) * j + ((r : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
      have h1 : ((shifted_step z ((((r : ℕ) : ℝ) + θ) / e)).is_rat_trunc (n : ℝ≥0)).step ((n : ℝ) - j) ≤
          z.step ((n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e) := by
        rw [step_truncation_identity (n : ℝ≥0) (shifted_step z ((((r : ℕ) : ℝ) + θ) / e))
          (by push_cast; linarith) (by push_cast; linarith), shifted_step_eval]
        exact z.anti (by linarith [Int.le_ceil ((n : ℝ) - j)])
      have h2 : z.step ((((e * n : ℕ) : ℝ) - k - θ) / e) ≤
          ((shifted_step ((e : ℝ≥0) • z) θ).is_rat_trunc ((e * n : ℕ) : ℝ≥0)).step (((e * n : ℕ) : ℝ) - k) := by
        rw [step_truncation_identity ((e * n : ℕ) : ℝ≥0) (shifted_step ((e : ℝ≥0) • z) θ)
          (by push_cast at hk' ⊢; linarith) (by push_cast; linarith), shifted_step_eval]
        have hc : ⌈((e * n : ℕ) : ℝ) - (k : ℝ)⌉ = ((e * n : ℕ) : ℤ) - k := by
          rw [show ((e * n : ℕ) : ℝ) - (k : ℝ) = ((((e * n : ℕ) : ℤ) - k : ℤ) : ℝ) by push_cast <;> ring,
            Int.ceil_intCast]
        rw [hc, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply he0]
        apply le_of_eq
        congr 1
        push_cast <;> ring
      have h3 : (((e * n : ℕ) : ℝ) - k - θ) / e ≤ (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e := by
        have hd : (n : ℝ) - j - (((r : ℕ) : ℝ) + θ) / e - (((e * n : ℕ) : ℝ) - k - θ) / e =
            ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := by
          push_cast
          field_simp
          ring
        have h0 : 0 ≤ ((k : ℝ) - e * j - ((r : ℕ) : ℝ)) / e := div_nonneg (by linarith) heR.le
        linarith
      exact h1.trans ((z.anti h3).trans h2))
  unfold truncated_bilinear_form_truncated_bilinear_form_bounds
  rw [integral_element_structure.b_eq_b_under _ hg (shift_preserves_matrix_step_filtration_foundations _ θ (e * n)),
    Finset.sum_congr rfl fun r _ => integral_element_structure.b_eq_b_under 𝔟 hg (shift_preserves_matrix_step_filtration_foundations z _ n)]
  simp only [integral_element_structure.local_energy_density]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    transformed_basis_param_preserved hFG hδ h_basis_le]
  have h4 : (e : ℝ) * ((n : ℝ) * 𝔟.rank_in_subset) = ((e * n : ℕ) : ℝ) * 𝔟.rank_in_subset := by push_cast; ring
  linarith

theorem integral_partition_identity {f : ℝ → ℝ} (hf : Monotone f) {e : ℕ} (he1 : 1 ≤ e) :
    (e : ℝ) * ∫ φ in (0 : ℝ)..1, f φ = ∑ r : Fin e, ∫ θ in (0 : ℝ)..1, f ((((r : ℕ) : ℝ) + θ) / e) := by
  have heR : (e : ℝ) ≠ 0 := by positivity
  have hr : ∀ r : ℕ, ∫ θ in (0 : ℝ)..1, f (((r : ℝ) + θ) / e) =
      (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ := by
    intro r
    simp_rw [add_div]
    rw [intervalIntegral.integral_comp_add_div f heR, smul_eq_mul, zero_div, add_zero,
      show ((r : ℝ) / e + 1 / e) = ((r + 1 : ℕ) : ℝ) / e by push_cast; ring]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun k : ℕ => (k : ℝ) / e) (n := e) (fun k _ => hf.intervalIntegrable)
  simp only [Nat.cast_zero, zero_div, div_self heR] at hsum
  rw [← hsum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ => (e : ℝ) * ∫ φ in ((r : ℝ) / e)..(((r + 1 : ℕ) : ℝ) / e), f φ)]
  exact Finset.sum_congr rfl fun r _ => (hr r).symm

theorem bilinear_form_scaling_inequality (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition)
    (hψ : reduce_modulo_place F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K)) (z : M.F) :
    (boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.lipschitz_extension (matrix_from_fin3 (reduce_modulo_place F G ((0 : K) : OnePoint K))) z ≤
      (generated_module_def F G (max_nat_degree F G) 𝔟).lipschitz_extension (matrix_from_fin3 ((0 : K) : OnePoint K)) ((boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z) := by
  have he1 := coprime_index_lower_bound hFG hδ hψ
  obtain ⟨e, he⟩ : ∃ e, boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G)
      (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) = e := ⟨_, rfl⟩
  rw [he] at he1 ⊢
  rw [hψ]
  have hg := (zero_point_det_nonzero : (matrix_from_fin3 ((0 : K) : OnePoint K)).det ≠ 0)
  have hint : ∀ n : ℕ, (e : ℝ) * 𝔟.lipschitz_extension (matrix_from_fin3 ((0 : K) : OnePoint K)) (z.is_rat_trunc (n : ℝ≥0)) ≤
      (generated_module_def F G (max_nat_degree F G) 𝔟).lipschitz_extension (matrix_from_fin3 ((0 : K) : OnePoint K))
        (((e : ℝ≥0) • z).is_rat_trunc ((e * n : ℕ) : ℝ≥0)) := by
    intro n
    rw [integral_element_structure.approximation_integral_decomposition 𝔟 hg z n, integral_element_structure.approximation_integral_decomposition _ hg _ (e * n)]
    have hmono : ∀ r : Fin e, Monotone fun θ : ℝ => truncated_bilinear_form_truncated_bilinear_form_bounds 𝔟 z n ((((r : ℕ) : ℝ) + θ) / e) := by
      intro r a b hab
      apply truncated_bilinear_monotone
      gcongr
    show (e : ℝ) * ∫ θ in (0 : ℝ)..1, truncated_bilinear_form_truncated_bilinear_form_bounds 𝔟 z n θ ≤
      ∫ θ in (0 : ℝ)..1, truncated_bilinear_form_truncated_bilinear_form_bounds (generated_module_def F G (max_nat_degree F G) 𝔟) ((e : ℝ≥0) • z) (e * n) θ
    rw [integral_partition_identity (truncated_bilinear_monotone 𝔟 z n) he1,
      ← intervalIntegral.integral_finset_sum fun r _ => (hmono r).intervalIntegrable]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Monotone.intervalIntegrable fun a b hab => Finset.sum_le_sum fun r _ => hmono r hab)
      (truncated_bilinear_monotone _ _ _).intervalIntegrable fun θ _ => ?_
    exact subadditivity_truncated_bilinear_sum hFG hδ h_basis_le hψ he he1 z n θ
  have h_deriv_tendsto := (integral_element_structure.tendsto_truncation_limit 𝔟 hg z).const_mul (e : ℝ)
  have h_tendsto_4 := (integral_element_structure.tendsto_truncation_limit (generated_module_def F G (max_nat_degree F G) 𝔟) hg ((e : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n he1) tendsto_id)
  exact le_of_tendsto_of_tendsto' h_deriv_tendsto h_tendsto_4 hint

end spectral_character_approximation.coprime_polynomial_existence.truncated_bilinear_form_bounds
