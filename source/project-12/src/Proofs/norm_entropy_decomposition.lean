module

public import Proofs.ultrafilter_limit_entropy
import Proofs.weighted_sum_integral_bounds
import Proofs.ultrafilter_limit_functionals
import Proofs.ultrafilter_limit_functional

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem flat_structure_indexed_norm_entropy_fiber.step_function_additivity {F : Flat} (Z : flat_structure_indexed_norm_entropy_fiber F) (I : Finset Nat_index_type) (E : Finset ℝ) :
    additivity_of_f_on_disjoint_structures I E (integrated_step_function Z.F) := fun s s' hs hs' => entropy_decomposition_determinant.step_function_additivity Z.mass _ Z.F s s' hs hs'

theorem flat_structure_indexed_norm_entropy_fiber.property_holds_indexed_norm_entropy_fiber_3 {F : Flat} (Z : flat_structure_indexed_norm_entropy_fiber F) (I : Finset Nat_index_type) (E : Finset ℝ) :
    f_of_weighted_construction_equals_sum I E (integrated_step_function Z.F) := fun x β hx => by
  refine (integral_equiv_reindex Z.F _).trans ((discrete_weighted_sum_formula Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [ultrafilter_limit_functionals.field_elem_zero Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem existence_of_delta_decomposition (J : functional_on_states_type Nat_index_type)
    (h : ∀ (I : Finset Nat_index_type) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → functional_on_states_type Nat_index_type,
      (∀ ℓ ∈ P, all_properties_bundle I E (Δ ℓ) J ℓ ∧ additivity_of_f_on_disjoint_structures I E (Δ ℓ) ∧ f_of_weighted_construction_equals_sum I E (Δ ℓ)) ∧ approximation_property_with_delta I E J P Δ) :
    ∃ Δ, entropy_method_data path_x.shift_admissible_point J Δ := by
  let U : Ultrafilter (Finset Nat_index_type × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have hyperfilter_cofinite_eventually_ge : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : ultrafilter_limit_functionals.coherent_index_data U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (hyperfilter_cofinite_eventually_ge (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (hyperfilter_cofinite_eventually_ge (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ module_morphism_id star using fun a : Finset Nat_index_type × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, ultrafilter_limit_functionals.prime_indexed_limit_validity ex (fun ℓ hℓ => (hyperfilter_cofinite_eventually_ge (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) module_morphism_id star⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
