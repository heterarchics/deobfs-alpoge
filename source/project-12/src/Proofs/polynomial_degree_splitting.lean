module
public import Proofs.jacobian_poly_splitting

public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem injective_jacobian_criterion_and_polynomial_splitting {ι : Type} [DecidableEq ι] (T : Finset ι) :
    Function.Injective (option_split_by_finset T) := by
  intro a b hab
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · by_cases hb : b ∈ T <;> simp [option_split_by_finset, hb] at hab
  · by_cases ha : a ∈ T <;> simp [option_split_by_finset, ha] at hab
  · by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [option_split_by_finset, ha, hb] at hab <;> simp [hab]

private theorem rename_preserved {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem coeff_sum_alg_equiv_decompose {S R : Type} (V : MvPolynomial (S ⊕ R) ℤ) (β : S →₀ ℕ)
    (γ : R →₀ ℕ) : ((sumAlgEquiv ℤ S R V).coeff β).coeff γ = V.coeff (Finsupp.sumElim β γ) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem sum_elim_degree_additive {S R : Type} (β : S →₀ ℕ) (γ : R →₀ ℕ) :
    (Finsupp.sumElim β γ).degree = β.degree + γ.degree := by
  have hsplit : Finsupp.sumElim β γ = β.mapDomain Sum.inl + γ.mapDomain Sum.inr := by
    ext (x | x) <;> simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hsplit, map_add, Finsupp.degree_mapDomain, Finsupp.degree_mapDomain]

private theorem gheight_sumAlgEquiv_coeff {S R : Type} {g : ℕ} {V : MvPolynomial (S ⊕ R) ℤ}
    (hV : main_estimates_and_descent g V) (β : S →₀ ℕ) : main_estimates_and_descent g ((sumAlgEquiv ℤ S R V).coeff β) := by
  classical
  have hmem : ∀ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, Finsupp.sumElim β γ ∈ V.support := by
    intro γ hγ
    rw [mem_support_iff] at hγ ⊢
    rwa [coeff_sum_alg_equiv_decompose] at hγ
  have hinj : Function.Injective (Finsupp.sumElim β : (R →₀ ℕ) → (S ⊕ R →₀ ℕ)) := by
    intro γ γ' hγ
    ext x
    simpa using DFunLike.congr_fun hγ (Sum.inr x)
  refine ⟨Finset.sup_le fun γ hγ => ?_, ?_⟩
  · have hle : (Finsupp.sumElim β γ).degree ≤ V.totalDegree := le_totalDegree (hmem γ hγ)
    rw [sum_elim_degree_additive] at hle
    change γ.degree ≤ g
    have := hV.1
    omega
  · calc ∑ γ ∈ ((sumAlgEquiv ℤ S R V).coeff β).support, (((sumAlgEquiv ℤ S R V).coeff β).coeff γ).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ S R V).coeff β).support.map ⟨Finsupp.sumElim β, hinj⟩, (V.coeff m).natAbs := by
          simp [Finset.sum_map]
      _ ≤ ∑ m ∈ V.support, (V.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.1 hm
          exact hmem γ hγ
      _ ≤ 2 ^ g := hV.2

theorem split_polynomial_degree_bound_instance : split_polynomial_degree_bound := by
  intro ι _ T W g hW hg
  have kernel_nonzero_3 : mv_polynomial_split_vars T W ≠ 0 := by
    intro h
    apply hW
    apply rename_injective _ (injective_jacobian_criterion_and_polynomial_splitting T)
    apply (sumAlgEquiv ℤ _ _).injective
    simpa [mv_polynomial_split_vars] using h
  obtain ⟨β, hβ, exists_orthogonal_nilpotent_element⟩ :=
    (mv_polynomial_split_vars T W).support.exists_min_image Finsupp.degree (support_nonempty.2 kernel_nonzero_3)
  exact ⟨β, mem_support_iff.1 hβ,
    gheight_sumAlgEquiv_coeff (rename_preserved (injective_jacobian_criterion_and_polynomial_splitting T) hg) β, exists_orthogonal_nilpotent_element⟩

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
