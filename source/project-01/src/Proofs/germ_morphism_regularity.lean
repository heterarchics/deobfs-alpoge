module
public import Proofs.germ_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

private theorem content_invariant_under_injective_rename_height_bound_roth_theorem {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (rename f P) = mv_polynomial_coefficient_sum_abs P := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

private theorem germ_morphism_preserves {F₀ F : Type} [Field F₀] [Field F] [Algebra F₀ F] {𝒢 : Germ F₀} {𝒢' : Germ F}
    (ε : 𝒢.structure_embedding 𝒢') {X L : ℕ} {f : 𝒢.K} (h : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f) : 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X L (ε.j f) := by
  obtain ⟨hA, P, hP, hS, hP0⟩ := h
  have hinj : Function.Injective (Option.map ε.e) := Option.map_injective ε.e.injective
  refine ⟨(ε.val f hA).1, rename (Option.map ε.e) P, fun h0 => hP (rename_injective _ hinj ?_), ?_, ?_⟩
  · rw [h0, map_zero]
  · exact ⟨(totalDegree_rename_le _ _).trans hS.1, (content_invariant_under_injective_rename_height_bound_roth_theorem hinj P).le.trans hS.2⟩
  · have hcomp : (fun o : Option (Fin 𝒢'.s) => o.elim (ε.j f) 𝒢'.T) ∘ Option.map ε.e =
        fun o : Option (Fin 𝒢.s) => ε.j.toIntAlgHom (o.elim f 𝒢.T) := by
      funext o
      cases o <;> simp [ε.coord]
    rw [aeval_rename, hcomp, ← comp_aeval_apply, hP0, map_zero]

private def trivial_germ_data : bounded_height_framework_2.V.pointed_stalk_hom ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩

private theorem empty_transcendence_basis_height_bound_roth_theorem :
    IsTranscendenceBasis ℚ (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun y => ?_⟩⟩
  exact isAlgebraic_algebraMap (⟨y, Subalgebra.algebraMap_mem _ y⟩ : Algebra.adjoin ℚ (Set.range Fin.elim0))

private def trivial_germ_instance : Germ ℚ where
  K := ℚ
  s := 0
  T := Fin.elim0
  basis := empty_transcendence_basis_height_bound_roth_theorem
  D := Fin.elim0
  dual i := Fin.elim0 i
  z := trivial_germ_data
  isLocal _ _ _ := Subring.mem_top _
  lift_fraction_ring := by simp [trivial_germ_data, Subfield.closure_univ]
  mem i := Fin.elim0 i

private theorem nonzero_eval_on_empty_vars {K : Type} [Field K] [CharZero K] (x : Fin 0 → K)
    {H : MvPolynomial (Fin 0) ℤ} (hH : H ≠ 0) : aeval x H ≠ 0 := by
  have hc : H.coeff 0 ≠ 0 := fun h0 => hH (by rw [eq_C_of_isEmpty H, h0, map_zero])
  rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast]
  exact Int.cast_ne_zero.mpr hc

theorem germ_base_case_and_morphism_compatibility_holds : germ_base_case_and_morphism_compatibility := by
  refine ⟨fun F₀ F _ _ _ 𝒢 𝒢' ε X L f h => germ_morphism_preserves ε h, trivial_germ_instance, rfl, fun a L L' J ha hL left_kernel_of_one_minus_eps => ?_⟩
  refine ⟨Nat.zero_le a, ha, hL, le_rfl, 0, ?_, fun H hH _ => nonzero_eval_on_empty_vars _ hH⟩
  have nonvanishing_log_representation : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hpos : (0 : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [zero_add]
  calc ((2 ^ size L' : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ ((2 ^ size L' : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left nonvanishing_log_representation hpos
    _ ≤ J := by rw [mul_one]; exact left_kernel_of_one_minus_eps

end bounded_height_framework_2.V.height_bound_roth_theorem
