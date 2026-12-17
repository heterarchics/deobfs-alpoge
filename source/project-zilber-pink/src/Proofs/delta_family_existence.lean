module

public import Proofs.approximation_limit_structure
import Proofs.integrated_counting_convexity
import Proofs.quadratic_form_isotropy
import Proofs.ultrafilter_limit_functionals

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem flat_structure_indexed_norm_entropy_fiber.eval_additive_on_disjoint {F : Flat} (Z : flat_structure_indexed_norm_entropy_fiber F) (I : Finset Nat_index_type) (E : Finset ℝ) :
    f_additivity I E (integrated_step_function Z.F) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact entropy_decomposition_determinant.eval_additive_on_disjoint Z.mass _ Z.F

theorem flat_structure_indexed_norm_entropy_fiber.condition_holds_indexed_norm_entropy_fiber_3 {F : Flat} (Z : flat_structure_indexed_norm_entropy_fiber F) (I : Finset Nat_index_type) (E : Finset ℝ) :
    f_of_weighted_construction_equals_sum I E (integrated_step_function Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [eval_eq_integral_decomposition]
  refine (identity_matrix_entropy_decomposition_determinant Z.mass (fun j => Z.F (x j)) β).trans ?_
  simp [ultrafilter_limit_functionals.vanishing_on_isotropic Z.normal (hx _).1 (hx _).2.1]

theorem existence_of_delta_family (J : functional_on_states_type Nat_index_type)
    (h : ∀ (I : Finset Nat_index_type) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → functional_on_states_type Nat_index_type,
      (∀ ℓ ∈ P, all_properties_bundle I E (Δ ℓ) J ℓ ∧ f_additivity I E (Δ ℓ) ∧ f_of_weighted_construction_equals_sum I E (Δ ℓ)) ∧ approximation_property_with_delta I E J P Δ) :
    ∃ Δ, entropy_method_data path_x.chain_of_boxes J Δ := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset Nat_index_type × Finset ℝ × Finset ℕ),
      ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a :=
    ⟨.of atTop, fun a₀ => Ultrafilter.of_le atTop (eventually_ge_atTop a₀)⟩
  choose Δ hΔ using fun a : Finset Nat_index_type × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, ultrafilter_limit_functionals.prime_limit_transfer (U := U) (I := fun a => a.1)
    ⟨fun I₀ => (hU (I₀, ∅, ∅)).mono fun a ha => ha.1,
      fun E₀ hE => (hU (∅, E₀, ∅)).mono fun a ha e he => mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he => (mem_filter.1 he).2⟩
    (fun ℓ hℓ => (hU (∅, ∅, {ℓ})).mono fun a ha => mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hℓ⟩)
    (fun a => (hΔ a).1) fun a => (hΔ a).2⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
