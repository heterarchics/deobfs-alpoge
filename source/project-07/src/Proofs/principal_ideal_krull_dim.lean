module
public import Proofs.height_counting_props
public import Proofs.krull_dim_bivariate_quotient

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

theorem principal_ideal_quotient_krull_dim_le_one {H : lie_adjoint_and_bilinear_forms} (hH : H ≠ 0) :
    ringKrullDim (lie_adjoint_and_bilinear_forms ⧸ Ideal.span ({H} : Set lie_adjoint_and_bilinear_forms)) ≤ 1 := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hH)
  rw [bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations.mv_encoding_krull_dim.krull_dim_two_var_rational] at h
  generalize ringKrullDim (lie_adjoint_and_bilinear_forms ⧸ Ideal.span ({H} : Set lie_adjoint_and_bilinear_forms)) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    have ha : a + 1 ≤ 2 := WithBot.coe_le_coe.mp h
    have hb : a ≤ 1 := (ENat.add_le_add_iff_right ENat.one_ne_top).mp (by rwa [one_add_one_eq_two])
    exact_mod_cast hb

theorem main_theorem_14 : counting_bound_implies_zero_set_cardinality_prop := by
  intro K hK H ε hH hε
  set n := max 2 (max H.totalDegree ⌈1 / ε⌉₊) with hn
  refine ⟨K n, fun Y hY T hT => ?_⟩
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun z => ![z.1, z.2]
  have hf : Function.Injective f := by
    intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  have total_coeff_degree : ∀ F ∈ ({H} : Set lie_adjoint_and_bilinear_forms), F.totalDegree ≤ n := by
    intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    omega
  have key := hK n 2 (by omega) Y hY {H} (T.map ⟨f, hf⟩) total_coeff_degree
    (principal_ideal_quotient_krull_dim_le_one hH) (by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨hs, h0, hnot⟩ := hT z hz
      have log_height_upper_bound_height_bounds_and_monotonicity : 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)| ≤ Y := hs
      refine ⟨fun i => ?_, fun F hF => ?_, ?_⟩
      · fin_cases i
        · simp [f]
          linarith [abs_nonneg (z.2 : ℝ)]
        · simp [f]
          linarith [abs_nonneg (z.1 : ℝ)]
      · rw [Set.mem_singleton_iff] at hF
        subst hF
        have existence_special_eigenvector : (fun i => (((f z) i : ℤ) : ℚ)) = ![(z.1 : ℚ), (z.2 : ℚ)] := by
          funext i
          fin_cases i <;> rfl
        simp only [Function.Embedding.coeFn_mk]
        rw [existence_special_eigenvector]
        exact h0
      · rintro ⟨p, ⟨i, hi⟩, hp0, p_le_h⟩
        apply hnot
        refine ⟨p 0, p 1, ?_, by simpa [f] using hp0 0, by simpa [f] using hp0 1, ?_⟩
        · fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        · have hp : ![p 0, p 1] = p := by
            funext i
            fin_cases i <;> rfl
          rw [hp]
          exact p_le_h H rfl)
  rw [Finset.card_map] at key
  have hε' : (1 / (n + 1 : ℝ)) ≤ ε := by
    have h1 : 1 / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  calc (T.card : ℝ) ≤ K n * Y ^ (1 / (n + 1) : ℝ) := by exact_mod_cast key
    _ ≤ K n * Y ^ ε := by
      gcongr

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
