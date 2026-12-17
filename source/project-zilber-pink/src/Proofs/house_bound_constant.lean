module
public import Proofs.scalar_matrix_local_valuation
public import Proofs.block_lift_submodule
public import Proofs.house_bound_coefficients

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant NumberField

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem house_bound_with_constant (hb : ∀ j, b j = (ω j : L)) (deg : entropy_structure A) (S : proj_omega_action.W.M.Sub κ) (hS : proj_omega_action.W.sub_module_closure_inductive S) :
    ∃ C : ℝ, ∀ a : 𝓞 L, a ≠ 0 →
      A.delta_i (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) ≤
        (Fintype.card D * finite_strict_complete_distance.theta_log_map S) * Real.log (NumberField.house (a : L)) + C := by
  classical
  obtain ⟨c₀, hc₀, hrep⟩ := coefficients_bounded_by_house ω
  set H : ℝ := ∑ j, house ((ω j : 𝓞 L) : L)
  have h_alg_indep_apply : 0 ≤ H := Finset.sum_nonneg fun j _ => house_nonneg _
  set M : ℝ := c₀ * (H + 1) with hM
  have hlg : 0 ≤ (Fintype.card D : ℝ) * finite_strict_complete_distance.theta_log_map S := mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S)
  refine ⟨(Fintype.card D * finite_strict_complete_distance.theta_log_map S) * Real.log M +
      Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)), fun a ha => ?_⟩
  set g := at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))
  have hinj : Function.Injective g.mulVec := by
    refine injective_mulVec_preserved_under_map ω ?_
    intro v w hvw
    have h1 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec v = a • v := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 : (a • (1 : Matrix κ κ (𝓞 L))).mulVec w = a • w := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, h2] at hvw
    exact smul_right_injective _ ha hvw
  have h_zero_locus_prop := deg.g_S_bound g (proj_omega_action.e κ S) (proj_omega_action.free_implies_ext_free S hS) hinj
  rw [proj_omega_action.valuation_of_scalar_matrix_eq_original ω hb a ha S] at h_zero_locus_prop
  have h_measure_bound_3 : A.delta_i g (proj_omega_action.e κ S) ≤ finite_strict_complete_distance.theta_log_map (proj_omega_action.e κ S) * Real.log (matrix_max_abs_entry g) + row_support_log_sum g := by
    linarith only [h_zero_locus_prop]
  rw [proj_omega_action.log_cubed_map] at h_measure_bound_3
  have filter_eval_clear_denominator : row_support_log_sum g ≤ Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) := by
    unfold row_support_log_sum
    calc _ ≤ ∑ _k : κ × D, Real.log (1 + Fintype.card (κ × D)) := by
          refine Finset.sum_le_sum fun k _ => Real.log_le_log (by positivity) ?_
          have : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ Fintype.card (κ × D) := by
            exact_mod_cast Finset.card_filter_le _ _
          linarith
      _ = _ := by simp
  have diag_conjugator_low_eigenvalue : 1 ≤ c₀ * house (a : L) := by
    have hr : ω.repr a ≠ 0 := by simpa using ha
    obtain ⟨j, hj⟩ : ∃ j, ω.repr a j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hr (Finsupp.ext h)
    calc (1 : ℝ) ≤ |(ω.repr a j : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hj
      _ ≤ c₀ * house (a : L) := hrep a j
  have ha0 : 0 ≤ house (a : L) := house_nonneg _
  have analytic_at_m : 1 ≤ M * house (a : L) := by
    have : c₀ * house (a : L) ≤ M * house (a : L) := by
      rw [hM]
      apply mul_le_mul_of_nonneg_right _ ha0
      nlinarith
    linarith
  have h_p_divides : ∀ p q, |((g p q : ℤ) : ℝ)| ≤ M * house (a : L) := by
    intro p q
    have hx : house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 : 𝓞 L)) : L) ≤ house (a : L) := by
      by_cases h : p.1 = q.1
      · simp [h]
      · have h0 : house (0 : L) = 0 := by
          have := (house_intCast (0 : ℤ) : house ((0 : ℤ) : L) = _)
          simpa using this
        simpa [Matrix.one_apply_ne h, h0] using ha0
    have h_intro_128 : house ((ω q.2 : 𝓞 L) : L) ≤ H :=
      Finset.single_le_sum (f := fun j => house ((ω j : 𝓞 L) : L)) (fun j _ => house_nonneg _)
        (Finset.mem_univ q.2)
    calc |((g p q : ℤ) : ℝ)|
        ≤ c₀ * house ((((a • (1 : Matrix κ κ (𝓞 L))) p.1 q.1 * ω q.2 : 𝓞 L)) : L) := hrep _ _
      _ ≤ c₀ * (house (a : L) * H) := by
          apply mul_le_mul_of_nonneg_left _ hc₀
          push_cast
          exact (house_mul_le _ _).trans (mul_le_mul hx h_intro_128 (house_nonneg _) ha0)
      _ ≤ M * house (a : L) := by
          rw [hM]
          nlinarith [mul_nonneg hc₀ ha0]
  have hsup : (matrix_max_abs_entry g : ℝ) ≤ M * house (a : L) := by
    have : matrix_max_abs_entry g ≤ ⌊M * house (a : L)⌋₊ := by
      unfold matrix_max_abs_entry
      refine Finset.sup_le fun p _ => Nat.le_floor ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h_p_divides p.1 p.2
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
  have nonvanishing_log_representation : Real.log (matrix_max_abs_entry g) ≤ Real.log M + Real.log (house (a : L)) := by
    have omega1_relation : M ≠ 0 := by
      rintro h
      rw [h, zero_mul] at analytic_at_m
      linarith
    have a_ne_zero : house (a : L) ≠ 0 := by
      rintro h
      rw [h, mul_zero] at analytic_at_m
      linarith
    rw [← Real.log_mul omega1_relation a_ne_zero]
    rcases (Nat.cast_nonneg (matrix_max_abs_entry g) : (0 : ℝ) ≤ _).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg analytic_at_m
    · exact Real.log_le_log hpos hsup
  calc A.delta_i g (proj_omega_action.e κ S)
      ≤ (Fintype.card D * finite_strict_complete_distance.theta_log_map S) * Real.log (matrix_max_abs_entry g) + row_support_log_sum g := h_measure_bound_3
    _ ≤ (Fintype.card D * finite_strict_complete_distance.theta_log_map S) * (Real.log M + Real.log (house (a : L))) +
          Fintype.card (κ × D) * Real.log (1 + Fintype.card (κ × D)) :=
        add_le_add (mul_le_mul_of_nonneg_left nonvanishing_log_representation hlg) filter_eval_clear_denominator
    _ = _ := by ring

end filter_extension_data

end additive_combinatorics_sieve.Field
