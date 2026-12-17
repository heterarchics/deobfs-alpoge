import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace lattice_reduction_implication_holds

variable {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ}
  (C : integral_data F K n)

def fixed_field_intermediate_field : IntermediateField dual_algebraic_closure_Q K where
  carrier := {x | ∃ Z : Finset dual_algebraic_closure_Q, ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, (∀ a ∈ Z, γ a = a) → C.ρ γ x = x}
  mul_mem' := by
    rintro x y ⟨Z, morphism_evaluation_at_points⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_mul, morphism_evaluation_at_points γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  add_mem' := by
    rintro x y ⟨Z, morphism_evaluation_at_points⟩ ⟨Z', hZ'⟩
    refine ⟨Z ∪ Z', fun γ hγ => ?_⟩
    rw [map_add, morphism_evaluation_at_points γ fun a ha => hγ a (Finset.mem_union_left _ ha),
      hZ' γ fun a ha => hγ a (Finset.mem_union_right _ ha)]
  algebraMap_mem' := by
    intro c
    refine ⟨{c}, fun γ hγ => ?_⟩
    rw [C.aeval_intertwining, hγ c (Finset.mem_singleton_self c)]
  inv_mem' := by
    rintro x ⟨Z, morphism_evaluation_at_points⟩
    exact ⟨Z, fun γ hγ => by rw [map_inv₀, morphism_evaluation_at_points γ hγ]⟩

theorem fixed_field_intermediate_field_is_top : fixed_field_intermediate_field C = ⊤ := by
  apply eq_top_iff.2
  rw [← C.half_module.1]
  exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨∅, fun γ _ => C.fix γ i⟩)

end lattice_reduction_implication_holds

theorem lattice_reduction_implication_holds : theorem_type_10_lattice_axioms_to_valuation_compat := by
  intro F K _ _ _ _ _ _ n C S
  have h : ∀ φ ∈ S, ∃ Z : Finset dual_algebraic_closure_Q, ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, (∀ a ∈ Z, γ a = a) →
      C.ρ γ φ = φ := by
    intro φ _
    have hφ : φ ∈ lattice_reduction_implication_holds.fixed_field_intermediate_field C := by
      rw [lattice_reduction_implication_holds.fixed_field_intermediate_field_is_top]; exact IntermediateField.mem_top
    exact hφ
  choose Z morphism_evaluation_at_points using h
  refine ⟨S.attach.biUnion fun φ => Z φ.1 φ.2, ?_⟩
  intro E _ _ _ hE φ hφ γ hγ
  apply morphism_evaluation_at_points φ hφ γ
  intro a ha
  obtain ⟨c, rfl⟩ := hE a (Finset.mem_biUnion.2 ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, ha⟩)
  exact hγ c

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
