module
public import Proofs.tensor_eval_linear_map

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.tensor_evaluation_height_bounds

open MvPolynomial

variable {g s : ℕ} {κ : Type} (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ) (c : Fin s → κ)

theorem monomial_homomorphism_product (μ : Fin s × Fin g →₀ ℕ) (a : ℂ) :
    tensor_eval_linear_map h c (monomial μ a) = a * ∏ b, h (c b) (monomial (slice_finsupp μ b) 1) := by
  have e : monomial μ a = a • (basisMonomials (Fin s × Fin g) ℂ μ) := by
    simp only [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [e, tensor_eval_linear_map, map_smul, Module.Basis.constr_basis, smul_eq_mul]

theorem reindex_finsupp_sum_component (ν : Fin s → Fin g →₀ ℕ) (b : Fin s) :
    slice_finsupp (∑ b', Finsupp.mapDomain (fun j => (b', j)) (ν b')) b = ν b := by
  classical
  ext j
  simp only [slice_finsupp, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · exact Finsupp.mapDomain_apply_of_injective (fun j₁ j₂ hj => (Prod.mk.inj hj).2) _ _
  · intro b' _ hb'
    exact Finsupp.mapDomain_notin_range _ _ (by
      rintro ⟨j', hj'⟩
      exact hb' (Prod.mk.inj hj').1)
  · simp

theorem multilinear_rename_product (P : Fin s → MvPolynomial (Fin g) ℂ) :
    tensor_eval_linear_map h c (∏ b, rename (fun j => (b, j)) (P b)) = ∏ b, h (c b) (P b) := by
  classical
  have hP : ∀ b, P b = ∑ ν : (P b).support, C ((P b).coeff ν) * monomial ν.val 1 := fun b => by
    conv_lhs => rw [(P b).as_sum]
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun ν _ => by rw [C_mul_monomial, mul_one]
  have lhs : ∏ b, rename (fun j => (b, j)) (P b) = ∑ f : (b : Fin s) → (P b).support,
      C (∏ b, (P b).coeff (f b)) * monomial (∑ b, Finsupp.mapDomain (fun j => (b, j)) (f b).val) 1 := by
    conv_lhs => enter [2, b]; rw [hP b]
    simp only [map_sum, map_mul, rename_C, rename_monomial]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← monomial_sum_one]
  have rhs : ∏ b, h (c b) (P b) = ∑ f : (b : Fin s) → (P b).support,
      ∏ b, ((P b).coeff (f b) * h (c b) (monomial (f b).val 1)) := by
    conv_lhs => enter [2, b]; rw [hP b]
    simp only [map_sum, C_mul', map_smul, smul_eq_mul]
    rw [Fintype.prod_sum]
  rw [lhs, rhs, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [C_mul_monomial, mul_one, monomial_homomorphism_product, Finset.prod_mul_distrib]
  simp only [reindex_finsupp_sum_component]

theorem main_result_instance_tensor_evaluation_height_bounds : tensor_product_factorization_tensor_evaluation_height_bounds := by
  intro g s D κ h c k ℓ
  have e : ∏ t, rename (fun j => (k t, j)) (ℓ t) = ∏ b, rename (fun j => (b, j)) (∏ t with k t = b, ℓ t) := by
    rw [← Finset.prod_fiberwise Finset.univ k (fun t => rename (fun j => (k t, j)) (ℓ t))]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  rw [e, multilinear_rename_product]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.tensor_evaluation_height_bounds
