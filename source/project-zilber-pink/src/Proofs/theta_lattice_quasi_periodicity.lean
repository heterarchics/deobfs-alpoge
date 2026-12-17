import Proofs.quadratic_form_norm_transfer
import Proofs.morphism_kernel_relation
import Proofs.theta_nonzero_density

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem orbit_existence_under_map (T : symmetry_data_matrix_quadratic_forms_2 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, pure_shimura_bounds_composite_structure Z → pure_shimura_bounds_composite_structure (f Z))
    (h₂ : ∀ Z, pure_shimura_bounds_composite_structure Z → ∃ Y, pure_shimura_bounds_composite_structure Y ∧ f Y = Z) (h₃ : ∀ Z, pure_shimura_bounds_composite_structure Z → ∃ κ, T.interchange_condition Z (f Z) κ) (h : pure_shimura_bounds_composite_structure Ω) :
    ∃ γ : equivalence_transform_data ν, γ.bidirectional_equivalence ∧ γ.perm_preserves_agreement_sets Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.exists_gamma_property
  have k : ∀ Z, pure_shimura_bounds_composite_structure Z → γ.perm_preserves_agreement_sets Z (f Z) := fun Z one_point_weighted_sum_probabilistic_independence_bounds => (h₃ Z one_point_weighted_sum_probabilistic_independence_bounds).elim fun κ => hγ _ _ κ one_point_weighted_sum_probabilistic_independence_bounds (h₁ Z one_point_weighted_sum_probabilistic_independence_bounds)
  refine ⟨γ, ⟨fun Z one_point_weighted_sum_probabilistic_independence_bounds => ⟨_, h₁ Z one_point_weighted_sum_probabilistic_independence_bounds, k Z one_point_weighted_sum_probabilistic_independence_bounds⟩, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z one_point_weighted_sum_probabilistic_independence_bounds
  exact ⟨Y, hY, k Y hY⟩

theorem matrix_reduction_relation.exists_gamma_property (s : matrix_reduction_relation Ω W) (h : pure_shimura_bounds_composite_structure Ω) : ∃ γ : equivalence_transform_data ν, γ.bidirectional_equivalence ∧ γ.perm_preserves_agreement_sets Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := hermitian_form_equiv_symm_shift hS
    have := orbit_existence_under_map T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => positive_def_add_symm_integer k hS)
      (fun _ k => decompose_positive_definite_plus_symm k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := hermitian_form_equiv_congruence hU
    have := orbit_existence_under_map T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => congruence_preserves_positive_definite k hU) (fun _ k => decompose_positive_definite_congruence k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact orbit_existence_under_map _ (fun _ k => schur_complement_preserves_property k i)
      (fun _ k => schur_complement_surjective k i) (fun Z k => ⟨_, automorphic_factor_for_theta k i⟩) h

theorem transitive_closure_preserves_positive_definite (c : Relation.ReflTransGen matrix_reduction_relation Ω W) (h : pure_shimura_bounds_composite_structure Ω) : pure_shimura_bounds_composite_structure W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.symm_implies ih

theorem reduction_implies_equivalence_holds : reduction_implies_equivalence := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := equivalence_transform_data.exists_gamma_related_to_all (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.exists_gamma_property (transitive_closure_preserves_positive_definite c h)
    obtain ⟨ε, hε⟩ := γ.composition_of_gamma_relations δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z one_point_weighted_sum_probabilistic_independence_bounds
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem theta_quasi_periodicity_holds : theta_quasi_periodicity_matrix_quadratic_forms_2 := fun _ _ h a =>
  ⟨theta_at_none_equals_base h.1 a, fun m j => by rw [theta_shift_factorization_matrix_quadratic_forms, add_comm]⟩

theorem theta_nonvanishing_holds : theta_nonvanishing_matrix_quadratic_forms_4 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.even_index_theta_nonzero (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + scaled_y0 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [scaled_y0, local_contribution_at_prime, energy_vector, div_eq_inv_mul]
  · simp [ring_automorphism_lifting.K.fin_enum_to_poly_ring, transpose_2, smul_smul, e]

end matrix_quadratic_forms
