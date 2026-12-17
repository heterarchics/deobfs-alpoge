module
public import Proofs.modified_derivative_jacobian
public import Proofs.poly_eval_vanishing
public import Proofs.labeled_polynomial_conjectures
public import Proofs.polynomial_split_coefficients

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open Fintype (card)
open polynomial_eval_vanishing_transfer main_conjecture_statements
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (polynomial_coefficient_bounds_2.height_nonneg_height_reduction_main_theorem)

namespace subst_rename_commute

theorem subst_rename_sum_inl_identity {γ ι κ F : Type} [CommRing F] (c : γ → F) (f : ι → κ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst c (rename (Sum.map id f) P) = rename f (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [map_add, subst] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    rcases k with k | k <;> simp [subst, hp]

theorem instance_subst_rename_commute : statement_of_solutions_existence := by
  intro σ _ _ r 𝓛 x V A h_extra_17
  classical
  have hT : ∀ i, Sum.inl (𝓛.e i) ∈ Finset.univ.map (image_of_e_as_finset 𝓛) := fun i =>
    Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
  have h_t : ∀ i, Sum.inl i ∈ Finset.univ.map (image_of_e_as_finset 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [image_of_e_as_finset]
  have h_symplectic_invariance : ∀ k, Sum.inr k ∉ Finset.univ.map (image_of_e_as_finset 𝓛) := fun k => by simp [image_of_e_as_finset]
  have subst_inl_rename : ∀ i, subst 𝓛.c (rho_def 𝓛 (.inl i)) = rename Sum.inl (subst 𝓛.c (𝓛.R i)) := fun i =>
    subst_rename_sum_inl_identity _ _ _
  have forall_mv_poly : ∀ (y : σ ⊕ Fin r → ℚ) (P : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ),
      aeval y (subst 𝓛.c P) = ring_hom_from_pq 𝓛.c y P := fun y P => by
    exact (eval_subst_aeval_commute (S := ℚ) 𝓛.c y P).symm
  refine ⟨?_, fun v h_intro_61 boolean_component_weight => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [subst_inl_rename, aeval_rename]
      exact h_extra_17.etale.1 i (by rwa [← h_t])
    · beta_reduce
      exact (forall_mv_poly x _).trans (h_extra_17.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine h_extra_17.etale.2 (v ∘ Sum.inl) (fun l hl => h_intro_61 _ ((h_t l).2 hl)) (fun i hi => ?_)
    have h := boolean_component_weight (.inl i) (by rwa [h_t])
    beta_reduce at h ⊢
    rw [subst_inl_rename, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst 𝓛.c (𝓛.ρ j)))
    have hM : M.det ≠ 0 := by
      have h := h_extra_17.h_det_ne_zero_12
      rw [wit_jacobian_determinant, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
      exact h
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun j => ?_)
    have h := boolean_component_weight (.inr j) (h_symplectic_invariance j)
    beta_reduce at h
    rw [Fintype.sum_sum_type] at h
    simp only [show ∀ l, v (.inl l) = 0 from fun l => congrFun hl l, zero_mul, Finset.sum_const_zero,
      zero_add] at h
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact congrFun hl l
  · exact congrFun hr l

end subst_rename_commute
end bounded_height_framework.V.four_distinct_indices
