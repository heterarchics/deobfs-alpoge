import Proofs.homogeneous_ideal_properties
set_option autoImplicit false

namespace ideal_saturation_main_theorems.W
open MvPolynomial derivation_frame_existence.primcodable_structure

theorem main_composite_theorem_ideal_theory_main : auxiliary_data_spectral_sl2_analytic → closure_under_arithmetic → entropy_admissibility → discrete_valuation_span_property → main_sieve_estimate → growth_function_lower_bounds → inductive_step_property_ideal_theory_main := by
  rintro o - f_is_additive ⟨c, cc, hc⟩ cut ge
  refine ⟨c, cc, fun σ N n d a b K _ _ I l m => ?_⟩
  have lifted_derivation : d ≤ c σ := ((Nat.le_add_left d N).trans l).trans (hc σ).1
  refine ⟨((f_is_additive N n K I).1 d a b m).2.2 _ lifted_derivation, fun O adjugate_times_eval ⟨g, sum_is_type_fn⟩ => ⟨g, ?_⟩⟩
  have m' : entropy_axioms_full n d a b (move g I) := (o.gl_action_preserves_val N n a b K I g).2 d m
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J, J = (move g I).comap (map O.subtype) := ⟨_, rfl⟩
  have fg : (Submodule.restrictScalars O J ⊓ homogeneousSubmodule (Fin N) O (c σ)).FG :=
    Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ J ∧ f.IsHomogeneous (c σ) := fun f => by rw [hG]; rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  have u : Ideal.span {f | f ∈ J ∧ f.IsHomogeneous (c σ)} = gen G := le_antisymm
    (Ideal.span_le.2 fun f v => Submodule.span_subset_span O _ _ ((e f).2 v)) (Ideal.span_mono (Set.range_subset_iff.2 g1))
  subst left_kernel_of_one_minus_eps
  obtain ⟨rk, on⟩ := (hc σ).2 N n d a b K O _ l m' sum_is_type_fn q G adjugate_times_eval e
  obtain ⟨sc, st⟩ := cut N n d a b K O _ adjugate_times_eval m' sum_is_type_fn q G (fun j => (g1 j).1) rk on
  refine ⟨fun f => ?_, sum_is_type_fn.integral, ge N n (c σ) a b K O _ adjugate_times_eval (((f_is_additive N n K _).1 d a b m').2.2 _ lifted_derivation) sum_is_type_fn q G (fun j => (g1 j).2)
    (((f_is_additive N n O _).2 sum_is_type_fn).2.2 inferInstance) sc st⟩
  rw [u]
  exact (SetLike.ext_iff.1 st f).symm

end ideal_saturation_main_theorems.W
