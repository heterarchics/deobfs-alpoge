module
public import Proofs.derivation_existence_frobenius

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

variable {k : Type} [Field k] {R σ Λ : Type} [CommRing R] [Algebra k R] [Fintype Λ]

private theorem eval2_linear_combination_descent_data_frobenius_lifting {A : Type} [CommRing A] (x : R →+* A) (t : σ → A) (c : Λ → k)
    (Q : Λ → MvPolynomial σ R) :
    eval₂ x t (∑ l, c l • Q l) = ∑ l, x (algebraMap k R (c l)) * eval₂ x t (Q l) := by
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← algebraMap_smul R (c l) (Q l), smul_eq_C_mul, eval₂_mul, eval₂_C]

private theorem total_degree_linear_combination {𝒮 : torsion_valuation_setup k} {𝒜 : atlas_data 𝒮} {p : ℕ}
    {P : Λ → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hP : ∀ l, 𝒜.periodic_eigenform_structure p (P l))
    (c : Λ → k) : 𝒜.periodic_eigenform_structure p fun f => ∑ l, c l • P l f where
  totalDegree_le f := (totalDegree_finsetSum _ _).trans <|
    Finset.sup_le fun l _ => (totalDegree_smul_le _ _).trans ((hP l).totalDegree_le f)
  coeff_mem f I := by
    by_cases h : ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.action_2 p
    · obtain ⟨d, hd⟩ := h
      refine Or.inr ⟨d, hd, ?_⟩
      rw [coeff_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [coeff_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain h0 | ⟨d', hd', hmem⟩ := (hP l).coeff_mem f I
      · exact h0 ▸ Submodule.zero_mem _
      · obtain rfl : d' = d := by exact_mod_cast add_right_cancel (hd'.trans hd.symm)
        exact hmem
    · refine Or.inl ?_
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      obtain h0 | ⟨d', hd', -⟩ := (hP l).coeff_mem f I
      · rw [coeff_smul, h0, smul_zero]
      · exact (h ⟨d', hd'⟩).elim
  translate f A _ x t z := by
    simp only [eval2_linear_combination_descent_data_frobenius_lifting, (hP _).translate]
  cross A _ x δ hx hδ f f' := by
    simp only [torsion_valuation_setup.pullback_section_to_ring, eval2_linear_combination_descent_data_frobenius_lifting, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hP l).cross A x δ hx hδ f f'
    simp only [torsion_valuation_setup.pullback_section_to_ring] at this
    rw [mul_left_comm, this, mul_left_comm]

theorem conclusion_bundle_instance : conclusion_bundle_implies_schwarz_mahler_bound := by
  intro h_intro_4 h_reg_param p _ k _ _ _ 𝒮 𝒜 D _ A _ _ x t f hreg det_ratio_eq
  obtain ⟨P, cone_witt_cond, hnz⟩ := h_reg_param p k 𝒮 𝒜
  obtain ⟨c, hc⟩ := h_intro_4 k 𝒮.rational_approximation_data D A (fun j l => eval₂ (x j : 𝒮.Red →+* A j) (t j)
    (P l (f j))) fun j house_zero_eq_zero_house_function_and_theta_polynomials => by
      obtain ⟨l, hl⟩ := hnz (A j) (x j) (t j) (f j) (hreg j) (det_ratio_eq j)
      exact hl (congrFun house_zero_eq_zero_house_function_and_theta_polynomials l)
  refine ⟨fun g => ∑ l, c l • P l g, total_degree_linear_combination cone_witt_cond c, fun j => ?_⟩
  convert hc j using 1
  simp [Algebra.smul_def]

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting
