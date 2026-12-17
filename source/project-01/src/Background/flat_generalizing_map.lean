import Mathlib
import Background.ideal_sheaf_localization_4

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem flat_implies_generalizing_map_ideal_sheaf_smooth_resolution_3 {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    GeneralizingMap (fun x : ↥X => f x) :=
  AlgebraicGeometry.Flat.generalizingMap f

theorem generalizing_map_preserves_irreducible_components
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : GeneralizingMap (fun x : ↥X => f x))
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y := by
  have hcont : Continuous (fun x : ↥X => f x) := f.continuous
  have irreducible_map : IsIrreducible C := hC.1
  have weight_bound_3 : ∀ ⦃b : Set ↥X⦄, IsIrreducible b → C ≤ b → b ≤ C := hC.2
  have h_is_closed_9 : closure C = C :=
    subset_antisymm (weight_bound_3 irreducible_map.closure subset_closure) subset_closure
  have h_max_is_closed : IsClosed C := by rw [← h_is_closed_9]; exact isClosed_closure
  obtain ⟨η, hη⟩ := QuasiSober.sober irreducible_map h_max_is_closed
  have eta_bound : closure ({η} : Set ↥X) = C := hη
  have generic_pt_in_c : η ∈ C := by rw [← eta_bound]; exact subset_closure rfl
  have key : closure ((fun x : ↥X => f x) '' C) = closure ({f η} : Set ↥Y) := by
    have h1 : (fun x : ↥X => f x) '' C ⊆ closure ({f η} : Set ↥Y) := by
      rw [← eta_bound]
      intro w hw
      have exists_lift_with_decomposition := image_closure_subset_closure_image hcont hw
      rwa [Set.image_singleton] at exists_lift_with_decomposition
    have h2 : ({f η} : Set ↥Y) ⊆ (fun x : ↥X => f x) '' C :=
      Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ generic_pt_in_c)
    exact subset_antisymm (closure_minimal h1 isClosed_closure) (closure_mono h2)
  have hmax : ∀ y : ↥Y, y ⤳ f η → y = f η := by
    intro y hy
    obtain ⟨x', x_in_preimage, hfx'⟩ := hf hy
    have h1 : η ∈ closure ({x'} : Set ↥X) := specializes_iff_mem_closure.mp x_in_preimage
    have h2 : C ⊆ closure ({x'} : Set ↥X) := by
      rw [← eta_bound]
      exact closure_minimal (Set.singleton_subset_iff.mpr h1) isClosed_closure
    have h3 : closure ({x'} : Set ↥X) ⊆ C := weight_bound_3 isIrreducible_singleton.closure h2
    have x_prime_in_closure : x' ∈ C := h3 (subset_closure rfl)
    have h_eta_specializes : η ⤳ x' := specializes_iff_mem_closure.mpr (by rw [eta_bound]; exact x_prime_in_closure)
    have hA : nhds x' ≤ nhds η := x_in_preimage
    have hB : nhds η ≤ nhds x' := h_eta_specializes
    have h_algebraic_indep_2 : Inseparable x' η := le_antisymm hA hB
    have hxx : x' = η := h_algebraic_indep_2.eq
    rw [← hfx', hxx]
  rw [key]
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro Z morphism_evaluation_at_points hsub
  have hZ' : IsIrreducible Z := morphism_evaluation_at_points
  have h_support_subset_2 : closure ({f η} : Set ↥Y) ⊆ Z := hsub
  obtain ⟨z, hz⟩ := QuasiSober.sober hZ'.closure isClosed_closure
  have hz' : closure ({z} : Set ↥Y) = closure Z := hz
  have h1 : f η ∈ closure ({z} : Set ↥Y) := by
    rw [hz']
    exact subset_closure (h_support_subset_2 (subset_closure rfl))
  have h2 : z = f η := hmax z (specializes_iff_mem_closure.mpr h1)
  show Z ⊆ closure ({f η} : Set ↥Y)
  intro w hw
  rw [← h2, hz']
  exact subset_closure hw

theorem support_comap_eq_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = (fun x : ↥X => f x) ⁻¹' (I.support : Set ↥Y) := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap I f]
  rfl

namespace gen_generic_preservation

theorem gen_map_preserves_gen_generic {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : gen_generic_preservation I) (f : X ⟶ Y)
    (hf : GeneralizingMap (fun x : ↥X => f x)) :
    gen_generic_preservation (I.comap f) := by
  intro T hT hsub
  have h_support_subset_2 : closure ((fun x : ↥X => f x) '' T) ⊆ (I.support : Set ↥Y) := by
    refine closure_minimal ?_ I.support.2
    rintro _ ⟨x, h_prod_ne_zero, rfl⟩
    have hx : x ∈ ((I.comap f).support : Set ↥X) := hsub h_prod_ne_zero
    rw [support_comap_eq_preimage f I] at hx
    exact hx
  exact hI _ (generalizing_map_preserves_irreducible_components f hf hT) h_support_subset_2

theorem flat_preserves_gen_generic {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : gen_generic_preservation I) (f : X ⟶ Y) [AlgebraicGeometry.Flat f] :
    gen_generic_preservation (I.comap f) :=
  hI.gen_map_preserves_gen_generic f (flat_implies_generalizing_map_ideal_sheaf_smooth_resolution_3 f)

theorem open_immersion_preserves_gen_generic {X Y : Scheme.{u}} {I : Y.IdealSheafData}
    (hI : gen_generic_preservation I) (f : X ⟶ Y) [AlgebraicGeometry.IsOpenImmersion f] :
    gen_generic_preservation (I.comap f) :=
  hI.gen_map_preserves_gen_generic f f.isOpenEmbedding.generalizingMap

end gen_generic_preservation

theorem flat_map_preserves_irreducible_components
    {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Flat f]
    {C : Set ↥X} (hC : C ∈ irreducibleComponents ↥X) :
    closure ((fun x : ↥X => f x) '' C) ∈ irreducibleComponents ↥Y :=
  generalizing_map_preserves_irreducible_components f (flat_implies_generalizing_map_ideal_sheaf_smooth_resolution_3 f) hC

end ideal_sheaf_smooth_resolution
