import Proofs.height_degree_density_filter
import Proofs.approximation_threshold
import Proofs.approximation_exponent_algebra

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.density_approximation_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space multivariate_polynomial_homogeneous.lattice_approximation

variable {A : adelic_structure} {σ : Type} [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem degree_sum_equals_k_times_d_y (d : entropy_structure A) (F : translation_data_structure Z α γ y ρ k N H π') :
    ∑ v, d.D (F.construct_matrix_family_sieve_approximation_bounds_2.z v) = k * d.D y := by
  have h v : d.D (F.construct_matrix_family_sieve_approximation_bounds_2.z v) = d.D y := by
    have e := d.degree_invariant_under_torsor (F.translation v)⁻¹ (F.construct_matrix_family_sieve_approximation_bounds_2.fin v)
    rw [F.translation_eq] at e ⊢
    rw [show A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem cardinality_equals_k_times_rho (F : translation_data_structure Z α γ y ρ k N H π') :
    (F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum : ℝ) = k * ρ := by
  change ((∑ v, F.construct_matrix_family_sieve_approximation_bounds_2.R v : ℕ) : ℝ) = _
  simp [F.r_formula_explicit_invariants]

private theorem height_log_bound_exp {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def main_hypothesis_prop_density_approximation_sieve : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ}
        (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (s : ℤ × ℤ) (T : ℝ),
    F.valid_params_structure s → 2 * H < S.s_bound → ht s + Real.log (H + 1) ≤ T →
    S.def_finite_exception_set (4 * (k * ρ) * F.height_bound_expression_translation_point_helpers S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.res_functorial_map P (F.extract_z_component s))
          (mackey_prime_characteristic (K := AlgebraicClosure (ZMod P)) P (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P))
        (fun v => A.res_functorial_map P (F.construct_matrix_family_sieve_approximation_bounds_2.z v)) (embed_zmod_to_algebraic_closure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem main_hypothesis_holds_density_approximation_sieve : main_hypothesis_prop_density_approximation_sieve := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, extended_node_to_base⟩ hH hT
  obtain ⟨total_coefficient_gap, total_coefficient_gap_nonneg, h_coefficient_bound_2, distance_p1X_2L⟩ := S.height_basic_properties_hold.goodReduction F.construct_matrix_family_sieve_approximation_bounds_2
  have h_matrix_eq := cardinality_equals_k_times_rho F
  have hbound := height_log_bound_exp hs₂ hT
  have abs_s_int_le_exp_t : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have special_point_in_image v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := approx_from_weighted_log_sum_multivariate_polynomial_homogeneous_3 S total_coefficient_gap (2 * (k * ρ) * F.height_bound_expression_translation_point_helpers S) S.η total_coefficient_gap_nonneg
    S.h_eta_pos_3 fun t => (h_coefficient_bound_2 t).trans_eq <| by
      rw [h_matrix_eq, degree_sum_equals_k_times_d_y, F.H_eq_via_subtype, translation_data_structure.height_bound_expression_translation_point_helpers]
  obtain ⟨B₂, hB₂, h₂⟩ := approx_from_integer_bound_trivial S s.2 T hs₂ (by exact_mod_cast abs_s_int_le_exp_t)
  obtain ⟨B₃, h_b3_exists, h₃⟩ := approx_finite_intersection_proof S Finset.univ (2 * T) _ fun v _ =>
    approx_from_integer_bound_trivial S (s.1 - N v * s.2) T (sub_ne_zero.2 (extended_node_to_base v)) (by exact_mod_cast special_point_in_image v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at h_b3_exists
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.height_bound_expression_translation_point_helpers S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have h_extra_10 := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have h_mod_ne_zero v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have h_above_cond := (S.prime_factor_log_bound P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have of_target := shear_update_and_product_bounds.dist_bound_via_algebraic_closure F.construct_matrix_family_sieve_approximation_bounds_2 F.degree_shifted_map_2 P (b := 4 * (k * ρ) * S.η)
    (fun E' h_main_bound_2 hoff => ((distance_p1X_2L P E' h_main_bound_2).2 s hoff).trans <| by rw [h_matrix_eq]; gcongr) hinj hunit
    h_mod_ne_zero
  exact ⟨hdvd, hinj, h_mod_ne_zero, Real.le_sqrt_of_sq_le of_target⟩

end multivariate_polynomial_homogeneous.density_approximation_sieve
