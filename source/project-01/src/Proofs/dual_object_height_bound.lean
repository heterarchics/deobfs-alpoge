import Proofs.abelian_variety_heights_2
import Proofs.scheme_morphism_extensionality
import Proofs.dual_height_lattice_bound
import Proofs.computable_growth_regularity
import Proofs.ramification_finiteness_2
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Additive in
open bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme (evaluate_section) in
theorem theta_abelian_variety_heights.P.decode_dyadic_level (top : bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) (mem : bounded_height_framework_2.gaussian_theta_transformations.Dual.rank_one_lattice_existence) : theta_abelian_variety_heights.existence_condition_theta_abelian_variety_heights := by
  intro K _ A
  refine ⟨?_, (mem K A).2.imp fun _ h => h.1⟩
  let X : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨n, hn⟩ := (matrix_quadratic_forms_2.ramification_finiteness_proved K X).1
  obtain ⟨H, R, -, -, h⟩ := matrix_quadratic_forms_2.constant_growth_is_regular (.inr top) (Module.finrank ℚ K + galois_stabilizer_spec.dim X)
  obtain ⟨m, -, d, -, c, -⟩ := h (n + (Module.finrank ℚ K + (NumberField.discr K).natAbs)) K X (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    ⟨(Nat.le_add_right _ _).trans (Nat.le_add_left _ _), (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩ fun w E o => hn w E ((Nat.le_add_right _ _).trans_lt o)
  refine ⟨m, ⟨⟨c.domain, c.ratio, c.cover, c.chosen_section_at_j_is_one, c.inf_eq, fun R _ e P i j k a b => c.ratio_mul R (toMul P).left i j k a b, fun R _ e P Q j a b o => ?_⟩⟩⟩
  refine Additive.toMul.injective (Over.OverMorphism.ext (ext_lemma.ext (c.affine j) a b fun s => ?_))
  obtain ⟨p, hp⟩ := c.generate j s
  have e1 : evaluate_section (toMul P).left _ s = evaluate_section (toMul Q).left _ s :=
    (hp R e (toMul P) a).trans ((congrArg (p.eval₂ e ·) (_root_.funext o)).trans (hp R e (toMul Q) b).symm)
  unfold evaluate_section at e1
  exact (dite_eq_left a).symm.trans (e1.trans (dite_eq_left b))
