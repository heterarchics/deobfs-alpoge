import Proofs.schanuel_transfer_props
import Proofs.poly_eval_vanishing

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.four_distinct_indices.polynomial_eval_vanishing_transfer
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace specialization_transfer_def

theorem eval_mvar_subst_commute_algebraMap {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_at_derivation (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_at_derivation, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_at_derivation, subst] at hp ⊢ <;> rw [hp]

end specialization_transfer_def

open specialization_transfer_def in
theorem eval_mvar_subst_commute_algebraMap_restated : specialization_transfer_def := by
  intro F γ ι K _ _ _ _ _ A φ c combined_param hermitian_matrix_eq hφc T ρ xA x h_phi_eval_eq house_zero_eq_zero_house_function_and_theta_polynomials hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => eval_at_derivation combined_param xA (pderiv (.inr l.1) (ρ i.1))
  have complex_sign_to_zmod2 : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = eval_at_derivation (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [eval_mvar_subst_commute_algebraMap, subst_commutes_with_pderiv_polynomial_eval_vanishing_transfer]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [complex_sign_to_zmod2, aeval_map_eval]
    have e1 : (A.subtype ∘ combined_param) = algebraMap F K ∘ c := funext hermitian_matrix_eq
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [complex_sign_to_zmod2, aeval_map_eval]
    have e1 : (φ ∘ combined_param) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext h_phi_eval_eq
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have h_vanishing_implies : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a h_intro_88
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [h_intro_88 i i.2, zero_mul]), zero_add]
  have differentiability_of_matrix_determinant : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, boolean_component_weight, h_index_set_def⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have cons_le_sum_pairs := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun h_index_set_def ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply boolean_component_weight; funext l
    simpa [dite_eq_right l.2] using congrFun cons_le_sum_pairs l.1
  have det_ne_zero_3 : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply differentiability_of_matrix_determinant; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨house_zero_eq_zero_house_function_and_theta_polynomials, fun v h_intro_88 boolean_component_weight => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero det_ne_zero_3 (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := boolean_component_weight i.1 i.2
    rw [h_vanishing_implies v _ h_intro_88] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact h_intro_88 l hl
  · exact congrFun hw ⟨l, hl⟩

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.schanuel_height_main
