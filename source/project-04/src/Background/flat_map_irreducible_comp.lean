import Mathlib

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem generalizing_map_irreducible_component_membership
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hcont : Continuous (fun x : ↥X => f x) := f.base.hom.continuous
  constructor
  · intro hx
    obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
    have eta_bound : closure ({η} : Set ↥Y) = C := hη
    have vec_in_lifted_ideal : (fun x : ↥X => f x) x ∈ closure ({η} : Set ↥Y) := by
      rw [eta_bound]
      exact hx
    have hspec : η ⤳ (fun x : ↥X => f x) x := specializes_iff_mem_closure.mpr vec_in_lifted_ideal
    obtain ⟨x', h_mem_spec, hfx'⟩ := hf hspec
    refine ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x',
      ?_, ?_⟩
    · have hsub : closure ({x'} : Set ↥X) ⊆ irreducibleComponent x' :=
        closure_minimal (Set.singleton_subset_iff.2 mem_irreducibleComponent)
          isClosed_irreducibleComponent
      exact hsub (specializes_iff_mem_closure.mp h_mem_spec)
    · have hsub : C ⊆ closure ((fun x : ↥X => f x) '' irreducibleComponent x') := by
        rw [← eta_bound]
        refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure
        exact subset_closure ⟨x', mem_irreducibleComponent, hfx'⟩
      have hirr : IsIrreducible (closure ((fun x : ↥X => f x) '' irreducibleComponent x')) :=
        (isIrreducible_irreducibleComponent.image (fun x : ↥X => f x)
          hcont.continuousOn).closure
      exact Set.Subset.antisymm (hC.2 hirr hsub) hsub
  · rintro ⟨C', -, h_c_prime, rfl⟩
    exact subset_closure ⟨x, h_c_prime, rfl⟩

theorem generalizing_map_preimage_irreducible_components
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', h_c_prime, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ :=
      (generalizing_map_irreducible_component_membership f hf hC x).1 hx
    exact ⟨C', ⟨hC', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, h_c_prime⟩
  · obtain ⟨C', ⟨hC', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, h_c_prime⟩ := hx
    exact (generalizing_map_irreducible_component_membership f hf hC x).2
      ⟨C', hC', h_c_prime, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩

theorem flat_map_irreducible_component_membership
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) (x : ↥X) :
    (fun x : ↥X => f x) x ∈ C ↔
      ∃ C' : Set ↥X, C' ∈ irreducibleComponents ↥X ∧ x ∈ C' ∧
        closure ((fun x : ↥X => f x) '' C') = C := by
  have hf : GeneralizingMap (fun x : ↥X => f x) :=
    AlgebraicGeometry.Flat.generalizingMap (f := f)
  exact generalizing_map_irreducible_component_membership f hf hC x

theorem flat_map_preimage_irreducible_components
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥Y} (hC : C ∈ irreducibleComponents ↥Y) :
    (fun x : ↥X => f x) ⁻¹' C =
      ⋃₀ {C' : Set ↥X | C' ∈ irreducibleComponents ↥X ∧
        closure ((fun x : ↥X => f x) '' C') = C} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨C', hC', h_c_prime, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ :=
      (flat_map_irreducible_component_membership f hC x).1 hx
    exact ⟨C', ⟨hC', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, h_c_prime⟩
  · obtain ⟨C', ⟨hC', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, h_c_prime⟩ := hx
    exact (flat_map_irreducible_component_membership f hC x).2 ⟨C', hC', h_c_prime, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩

end ideal_sheaf_smooth_resolution
