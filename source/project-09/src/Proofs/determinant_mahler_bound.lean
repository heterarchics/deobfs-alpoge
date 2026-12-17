module
public import Proofs.homogeneous_system_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial

private lemma degree_map_injective (q N : ℕ) : Function.Injective (bounded_composition_main_development.to_finsupp (q := q) (N := N)) := by
  intro μ ν h
  apply Subtype.ext
  funext i
  apply Fin.ext
  have := congrArg (fun f : Fin q →₀ ℕ => f i) h
  simpa [bounded_composition_main_development.to_finsupp] using this

private lemma sum_coeff_abs_val_bound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (q N : ℕ)
    (p : MvPolynomial (Fin q) K) : ∑ μ : bounded_composition_main_development q N, v (p.coeff μ.to_finsupp) ≤ sum_natAbs_coeffs v p := by
  classical
  rw [← Finset.sum_image (f := fun m => v (p.coeff m)) (fun μ _ ν _ h => degree_map_injective q N h),
    ← Finset.sum_filter_of_ne (p := fun m => m ∈ p.support)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.1 hm).2)
      (fun _ _ _ => v.nonneg _)
  · intro m _ hm
    rw [mem_support_iff]
    intro h0
    exact hm (by simp [h0])

private lemma single_coeff_abs_val_bound {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K)
    (m : σ →₀ ℕ) : v (p.coeff m) ≤ linf_norm_polynomial v p := by
  by_cases hm : m ∈ p.support
  · exact le_ciSup (f := fun μ : p.support => v (p.coeff μ)) (Set.finite_range _).bddAbove ⟨m, hm⟩
  · rw [notMem_support_iff.1 hm, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

private lemma nonarch_sum_bound_main_development {K ι : Type} [Field K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v)
    (s : Finset ι) (g : ι → K) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, v (g i) ≤ B) : v (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (boolean_component_weight _ _).trans (max_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma perm_sign_product_abs_val {K n : Type} [Field K] [Fintype n] [DecidableEq n] (v : AbsoluteValue K ℝ)
    (M : Matrix n n K) (σ : Equiv.Perm n) :
    v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = ∏ i, v (M (σ i) i) := by
  rw [← v.map_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem determinant_absolute_value_bound_main_development_2 : determinant_absolute_value_bound_main_development_3 := by
  classical
  intro K _ v q N e
  set M := mv_polynomial_coefficient_matrix e
  have det_bound_divisibility : M.det = ∑ σ : Equiv.Perm (bounded_composition_main_development q N), Equiv.Perm.sign σ • ∏ k, M (σ k) k :=
    Matrix.det_apply M
  refine ⟨?_, fun boolean_component_weight => ?_⟩
  · calc v M.det ≤ ∑ σ : Equiv.Perm (bounded_composition_main_development q N), ∏ k, v (M (σ k) k) := by
          rw [det_bound_divisibility]
          refine (v.sum_le _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun σ _ => perm_sign_product_abs_val v M σ
      _ = ∑ f ∈ Finset.univ.map ⟨fun σ : Equiv.Perm (bounded_composition_main_development q N) => (σ : bounded_composition_main_development q N → bounded_composition_main_development q N),
            DFunLike.coe_injective⟩, ∏ k, v (M (f k) k) := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ f : bounded_composition_main_development q N → bounded_composition_main_development q N, ∏ k, v (M (f k) k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => v.nonneg _)
      _ = ∏ k, ∑ μ : bounded_composition_main_development q N, v (M μ k) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ ≤ ∏ k, sum_natAbs_coeffs v (e k) :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => v.nonneg _)
            (fun k _ => sum_coeff_abs_val_bound v q N (e k))
  · rw [det_bound_divisibility]
    refine nonarch_sum_bound_main_development v boolean_component_weight _ _ (Finset.prod_nonneg fun k _ =>
      (v.nonneg _).trans (single_coeff_abs_val_bound v (e k) 0)) fun σ _ => ?_
    rw [perm_sign_product_abs_val]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun k _ => single_coeff_abs_val_bound v (e k) _

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
