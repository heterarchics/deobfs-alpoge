module
public import Proofs.squarefree_bezout_resultant
public import Proofs.integer_poly_divisibility

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open MvPolynomial

private theorem totalDegree_nondecreasing_under_injective_rename {σ τ : Type*} {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ ℤ) :
    p.totalDegree ≤ (rename f p).totalDegree := by
  classical
  refine Finset.sup_le fun s hs => ?_
  have hmem : s.mapDomain f ∈ (rename f p).support := by
    rw [mem_support_iff, coeff_rename_mapDomain f hf]
    exact mem_support_iff.mp hs
  have hsum : (s.mapDomain f).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← hsum]
  exact le_totalDegree hmem

private theorem property_preserved_under_injective_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {e H : ℕ} (h : bounded_multivariate_polynomial_local_density_root_counting e H (rename f p)) : bounded_multivariate_polynomial_local_density_root_counting e H p := by
  refine ⟨(totalDegree_nondecreasing_under_injective_rename hf p).trans h.1, fun s => ?_⟩
  rw [← coeff_rename_mapDomain f hf p s]
  exact h.2 _

theorem squarefree_factorization_from_degree_bound : squarefree_factorization_from_hypothesis := by
  intro hG n F e H hF hsize
  obtain ⟨c, F₁, h_frobenius_defect_eq, hc, hF₁, hcop, hprim⟩ := multivariate_squarefree_factorization_result n F hF
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨c, F₁, h_frobenius_defect_eq, hc, hF₁, hcop, hprim, ?_, ?_⟩
  · exact property_preserved_under_injective_rename (Fin.succ_injective n)
      (hG (n + 1) F (rename Fin.succ c) F₁ e H h_frobenius_defect_eq hF0 hsize)
  · exact hG (n + 1) F F₁ (rename Fin.succ c) e H (h_frobenius_defect_eq.trans (mul_comm _ _)) hF0 hsize

end valuation_height_bounds_4.residue_field_derivations
