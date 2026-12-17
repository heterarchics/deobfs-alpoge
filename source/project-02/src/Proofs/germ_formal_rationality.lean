module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry V_structure

private theorem germ_satisfies_property_at_point {k : Type} [Field k] (V : V_structure k)
    (U : V.X.Opens) (s : Γ(V.X, U)) (hη : genericPoint V.X ∈ U) {x : V.X} (hx : x ∈ U) :
    formally_rational_at_point x (V.X.presheaf.germ U (genericPoint V.X) hη s) := by
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact ⟨V.X.presheaf.germ U x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hx s⟩

private theorem definedness_locally_persistent {k : Type} [Field k] (V : V_structure k)
    (y : V.K) : ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ ∀ x ∈ U, formally_rational_at_point x y := by
  obtain ⟨U, hU, s, rfl⟩ := V.X.presheaf.exists_germ_eq y
  exact ⟨U, hU, fun x hx => germ_satisfies_property_at_point V U s hU hx⟩

private theorem rational_element_satisfies_property {k : Type} [Field k] [NumberField k]
    (V : V_structure k) (x : V.X) (q : ℚ) : formally_rational_at_point x (algebraMap ℚ V.K q) := by
  have h : algebraMap ℚ V.K q =
      V.X.presheaf.germ ⊤ (genericPoint V.X) trivial (V.const (q : k)) := by
    rw [eq_ratCast (algebraMap ℚ V.K) q, ← map_ratCast (algebraMap k V.K) q, V.algebraMap_eq]
    rfl
  rw [h]
  exact germ_satisfies_property_at_point V ⊤ _ trivial trivial

theorem finitely_generated_subalgebra_avoidance_result : finitely_generated_subalgebra_avoidance := by
  intro k _ _ V A hA
  obtain ⟨s, rfl⟩ := hA
  choose U hu_nonzero hU using definedness_locally_persistent V
  refine ⟨⟨⋃ y ∈ s, ((U y : Set V.X))ᶜ,
    isClosed_biUnion_finset fun y _ => (U y).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ ((⊤ : TopologicalSpace.Closeds V.X) : Set V.X) := trivial
    rw [← h] at hη
    obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.mp hη
    exact hy (hu_nonzero y)
  · intro x hx a ha
    have hxU : ∀ y ∈ s, x ∈ U y := fun y hy => by
      by_contra hn
      exact hx (Set.mem_iUnion₂.mpr ⟨y, hy, hn⟩)
    induction ha using Algebra.adjoin_induction with
    | mem y hy => exact hU y x (hxU y hy)
    | algebraMap q => exact rational_element_satisfies_property V x q
    | add y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.add_mem hy hz
    | mul y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.mul_mem hy hz

end bounded_height_framework.V.extended_scheme_height_properties
