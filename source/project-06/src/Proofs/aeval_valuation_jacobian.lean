import Proofs.solution_existence_formula
import Proofs.subst_rename_commute

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.V.four_distinct_indices.subst_rename_commute (subst_rename_sum_inl_identity)
open bounded_height_framework.field_jacobian_criterion_main (tale_point_data)

private theorem aeval_subst_eq_eval_schanuel_height_main {γ ι F : Type} [Field F] (c : γ → F) (y : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval y (subst c P) = ring_hom_from_pq c y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst, ring_hom_from_pq]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst] at hp
    simp only [subst, map_mul, aeval_X, hp]
    rcases k with k | k <;> simp [ring_hom_from_pq]

theorem instance_subst_rename_commute : statement_of_solutions_existence := by
  intro F _ _ σ _ _ r 𝓛 c₀ x V A h_extra_17
  classical
  have h_t : ∀ i, Sum.inl i ∈ Finset.univ.map (image_of_e_as_finset 𝓛) ↔ i ∈ Finset.univ.map 𝓛.e := fun i => by
    simp [image_of_e_as_finset]
  have h_symplectic_invariance : ∀ k, Sum.inr k ∉ Finset.univ.map (image_of_e_as_finset 𝓛) := fun k => by simp [image_of_e_as_finset]
  have subst_inl_rename : ∀ i, subst c₀ (rho_def 𝓛 (.inl i)) = rename Sum.inl (subst c₀ (𝓛.R i)) := fun i =>
    subst_rename_sum_inl_identity _ _ _
  refine ⟨?_, fun v h_intro_61 boolean_component_weight => ?_⟩
  · rintro (i | k) hi
    · beta_reduce
      rw [subst_inl_rename, aeval_rename]
      exact h_extra_17.etale.1 i (by rwa [← h_t])
    · beta_reduce
      exact (aeval_subst_eq_eval_schanuel_height_main c₀ x _).trans (h_extra_17.zero k)
  have hl : v ∘ Sum.inl = 0 := by
    refine h_extra_17.etale.2 (v ∘ Sum.inl) (fun l hl => h_intro_61 _ ((h_t l).2 hl)) (fun i hi => ?_)
    have h := boolean_component_weight (.inl i) (by rwa [h_t])
    beta_reduce at h ⊢
    rw [subst_inl_rename, Fintype.sum_sum_type] at h
    simp only [pderiv_rename Sum.inl_injective, aeval_rename] at h
    have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R i)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
      fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
        exact Sum.inl_ne_inr ha
    simpa [h0] using h
  have hr : v ∘ Sum.inr = 0 := by
    let M : Matrix (Fin r) (Fin r) F := Matrix.of fun j k => aeval x (pderiv (.inr k) (subst c₀ (𝓛.ρ j)))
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

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
