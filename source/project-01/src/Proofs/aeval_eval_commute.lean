module
public import Proofs.jacobian_independence_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_framework_2

namespace eval_aeval_commute

theorem eval2_aeval_commute_eval_aeval_commute {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem map_aeval_commute_eval_aeval_commute {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem jacobian_minor_det_commutes_with_ring_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    jacobian_minor_det T (fun i => map ψ (ρ i)) = map ψ (jacobian_minor_det T ρ) := by
  unfold jacobian_minor_det
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end eval_aeval_commute

open eval_aeval_commute in
theorem main_implication_chain_algebraic_independence_transfer_2 : eval_aeval_commute := by
  intro det_bound_divisibility h_equiv hlift K F π ι _ _ _ _ _ z p T ρ x hp h_forall_i_4 het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let sympl_alg_hom : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have complex_sign_to_zmod2 : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, pointed_stalk_hom.val, hp k]
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (fun i => map z.φ (sympl_alg_hom i)) = fun i => recursive_height_bound_chain.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [sympl_alg_hom, map_aeval_commute_eval_aeval_commute, complex_sign_to_zmod2, recursive_height_bound_chain.subst]
  have h_aeval_zero_15 : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (sympl_alg_hom i) = aeval x (recursive_height_bound_chain.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun map_commutes_homogeneous_component_linear_forms_and_integrality_conditions i, h_aeval_zero_15]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, sympl_alg_hom i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have det_ratio_eq : jacobian_minor_det T sympl_alg_hom ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← h_aeval_zero_15, ← jacobian_minor_det_commutes_with_ring_map, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at h
    exact det_bound_divisibility ι F F T _ x het h
  obtain ⟨q, hq, neg_j_tau_product, h_q_norm_lt_rho, h_q_exists_6⟩ := h_equiv ι z.A T sympl_alg_hom P hPprime hmem det_ratio_eq
  obtain ⟨K', _, _, x', z', hloc, hA, hx, house_zero_eq_zero_house_function_and_theta_polynomials, hind, hadj⟩ := hlift K F ι z T x q hq h_forall_i_4 neg_j_tau_product h_q_exists_6
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := house_zero_eq_zero_house_function_and_theta_polynomials (sympl_alg_hom i) (h_q_norm_lt_rho i hi)
  rwa [eval2_aeval_commute_eval_aeval_commute] at h

end bounded_height_framework_2.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
