module
public import Proofs.dual_height_implication
public import Proofs.dual_valuation_approximation
public import Proofs.condition_implication_chain

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open IntermediateField

public theorem prop_triple_implication_valuation_independence_main_theorems : triple_implication_chain_e := by
  classical
  intro K _ F _ _ s v
  refine ⟨strong_implies_weak, fun g ⟨T, h⟩ => ?_⟩
  obtain ⟨y, hy⟩ := h.etale
  let E := adjoin dual_algebraic_closure_Q (Set.range T)
  let t : Fin g → E := fun i => ⟨T i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin dual_algebraic_closure_Q (Set.range t) = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have ev (P : MvPolynomial (Fin g) dual_algebraic_closure_Q) : algebraMap E F (MvPolynomial.aeval t P) = MvPolynomial.aeval T P :=
    (MvPolynomial.aeval_algebraMap_apply F t P).symm
  obtain ⟨pl, fr⟩ := K.dual_extension_multivariate_theorem dual_algebraic_closure_Q E g t s s.v (v.comap (algebraMap E F)) (K.dual_valuation_axioms_dual_height_bound_instances s).1 top fun P => by
    rw [← h.gauss_norm P, Valuation.comap_apply, ev]
  refine ⟨insert y (Finset.univ.image T), fun x hx => ?_, fun x _ hx => ?_⟩
  · obtain rfl | hx := Finset.mem_insert.1 hx
    · exact dual_valuation_properties.valuation_bound_on_root_of_monic_poly v (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h.frame.mem i
  obtain ⟨a, b, hab, hb, e⟩ := (K.dual_extension_simple_theorem E F s v y pl hy).2 x hx
  refine dual_valuation_properties.valuation_integral_element_divisibility v _ (fun z hz => ?_) (Subring.subset_closure (.inl (by simp)))
    (fun i => (hab i).1) (fun i => (hab i).2) hb e
  have mem : ∀ P : MvPolynomial (Fin g) dual_algebraic_closure_Q, (∀ d, s.v (P.coeff d) ≤ 1) → MvPolynomial.aeval T P ∈ Subring.closure
      ((insert y (Finset.univ.image T) : Finset F) ∪ algebraMap dual_algebraic_closure_Q F '' {c | s.v c ≤ 1}) := fun P hP => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (Subring.subset_closure (.inr ⟨_, hP d, rfl⟩))
      (prod_mem fun i _ => pow_mem (Subring.subset_closure (.inl (by simp))) _)
  obtain ⟨P, Q, c, u, e'⟩ := fr z hz
  exact ⟨_, mem P fun d => (c d).1, _, mem Q fun d => (c d).2, ev Q ▸ u, by rw [← ev, ← ev, ← map_mul, e']⟩

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
