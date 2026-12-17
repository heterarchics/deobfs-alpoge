import Proofs.jacobian_criterion_height

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

section h_section_17
variable {k : Type} [Field k] {d : ℕ} (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)

def jacobian_matrix_subst : Matrix (Fin d) (Fin d) k := Matrix.of fun i l =>
  if i ∈ Finset.univ.map 𝓛.e then (if i = l then 1 else 0)
  else ring_hom_from_pq c a (pderiv (.inr l) (𝓛.R i))

theorem subst_then_aeval_equals_custom_eval (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    aeval a (subst c P) = ring_hom_from_pq c a P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst, ring_hom_from_pq]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [ring_hom_from_pq]

theorem pderiv_subst_commutes_height_degree_bounds_2 (l : Fin d) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C z => simp [subst]
  | add P Q hP hQ => simp only [subst, map_add] at *; rw [hP, hQ]
  | mul_X P v hP =>
    simp only [subst, map_mul, map_add, Derivation.leibniz, smul_eq_mul] at *
    rw [hP]
    rcases v with v | v <;> simp [pderiv_X, Pi.single_apply, apply_ite (aeval _)]

theorem aeval_pderiv_R (i l : Fin d) :
    aeval a (pderiv l (subst c (𝓛.R i))) = ring_hom_from_pq c a (pderiv (.inr l) (𝓛.R i)) := by
  rw [pderiv_subst_commutes_height_degree_bounds_2, subst_then_aeval_equals_custom_eval]

theorem jacobian_injective (h : nonvanishing_jacobian_on_embedding 𝓛 c a) :
    Function.Injective (jacobian_matrix_subst 𝓛 c a).mulVecLin := by
  unfold nonvanishing_jacobian_on_embedding jacobian_nondegeneracy_algebraic_independence_bounding at h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine h.2 w (fun l hl => ?_) (fun i hi => ?_)
  · have hl' := congrFun hw l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, jacobian_matrix_subst, Matrix.of_apply,
      hl, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      Pi.zero_apply] at hl'
    exact hl'
  · have hi' := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, jacobian_matrix_subst, Matrix.of_apply,
      hi, ↓reduceIte, Pi.zero_apply] at hi'
    rw [← hi']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [aeval_pderiv_R, mul_comm]

end h_section_17

theorem main_result_60 : field_jacobian_criterion := by
  intro k _ d 𝓛 c a h
  have hs :=
    LinearMap.injective_iff_surjective.mp (jacobian_injective 𝓛 c a h)
  choose v boolean_component_weight using fun b : Fin 𝓛.s => hs (Pi.single (𝓛.e b) 1)
  refine ⟨v, fun i j => ?_, fun b i hi => ?_⟩
  · have hij' := congrFun (boolean_component_weight i) (𝓛.e j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, jacobian_matrix_subst, Matrix.of_apply,
      Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ j), ↓reduceIte, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ] at hij'
    rw [hij']
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [𝓛.e.injective.ne (Ne.symm hij), hij]
  · have kernel_nonzero : i ≠ 𝓛.e b := fun h' =>
      hi (h' ▸ Finset.mem_map_of_mem 𝓛.e (Finset.mem_univ b))
    have hb := congrFun (boolean_component_weight b) i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, jacobian_matrix_subst, Matrix.of_apply,
      hi, ↓reduceIte] at hb
    simp [hb, kernel_nonzero]

end bounded_height_framework.field_jacobian_criterion_main
