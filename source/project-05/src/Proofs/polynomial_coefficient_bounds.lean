module
public import Proofs.poly_squarefree_conjecture

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module diophantine_approximation_height_bounds Polynomial

section Field

variable {F : Type} [Field F] [NumberField F]

private theorem mv_poly_coeff_height_bounded (P : MvPolynomial (Fin 2) F) :
    ∃ g : ℕ, ∀ m, ht (P.coeff m) ≤ g := by
  obtain ⟨g, hg⟩ := exists_nat_ge (∑ m ∈ P.support, ht (P.coeff m))
  refine ⟨g, fun m ↦ ?_⟩
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (fun _ _ ↦ height_elem_nonneg _) hm).trans hg
  · rw [MvPolynomial.notMem_support_iff.mp hm, height_zero_height_bound_algebraic_independence]
    exact Nat.cast_nonneg g

private theorem exists_doubling_bound {d : ℕ} (f : rigid_pair F d) (β : F) :
    ∃ g : ℕ, finrank ℚ F ≤ g ∧ bounded_form_condition g f ∧ ht β ≤ g := by
  choose c hc using fun e ↦ mv_poly_coeff_height_bounded (f.form e)
  obtain ⟨b, hb⟩ := exists_nat_ge (ht β)
  have hle (e : Fin 2) : (f.form e).totalDegree + c e ≤ ∑ e, ((f.form e).totalDegree + c e) :=
    Finset.single_le_sum (f := fun e ↦ (f.form e).totalDegree + c e)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  refine ⟨finrank ℚ F + d + b + ∑ e, ((f.form e).totalDegree + c e), by omega,
    ⟨by omega, fun e ↦ ⟨by linarith [hle e], fun m ↦ (hc e m).trans ?_⟩⟩, hb.trans ?_⟩
  · exact_mod_cast (show c e ≤ _ by linarith [hle e])
  · exact_mod_cast (show b ≤ _ by omega)

end Field

private theorem integer_polynomial_coefficient_bound (f : ℤ[X]) : ∃ g, int_poly_bounded_by g f := by
  refine ⟨f.natDegree + ∑ i ∈ f.support, (f.coeff i).natAbs, Nat.le_add_right _ _, fun i ↦ ?_⟩
  by_cases hi : i ∈ f.support
  · have := Finset.single_le_sum (f := fun i ↦ (f.coeff i).natAbs) (fun _ _ ↦ Nat.zero_le _) hi
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (show (f.coeff i).natAbs ≤ _ by omega)
  · rw [notMem_support_iff.mp hi, abs_zero]
    exact Int.natCast_nonneg _

theorem conjunction_of_universal_properties : opaque_conj_prop_def := by
  refine ⟨fun F _ _ B ↦ ⟨fun h d f α β hd hα hfin h_integrable_5 ↦ ?_, fun h d f α β hd hα hfin g_lt_encard ↦ ?_⟩,
    fun B h f α hd hf hinf ↦ ?_⟩
  · obtain ⟨g, hF, hf, hβ⟩ := exists_doubling_bound f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin h_integrable_5⟩
  · obtain ⟨g, hF, hf, hβ⟩ := exists_doubling_bound f β
    exact ⟨B g, h g hF d f α β hd hf hβ hα hfin g_lt_encard⟩
  · obtain ⟨g, hg⟩ := integer_polynomial_coefficient_bound f
    exact ⟨B g, h g f α hg hd hf hinf⟩

end valuation_height_bounds_4.algebraic_height_bounds
