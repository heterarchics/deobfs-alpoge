module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point

@[expose] public section

namespace bounded_height_framework.distance_completeness

open AlgebraicGeometry TopologicalSpace bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace proper_closed_generic_point_regularity

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private theorem closed_proper_iff_generic_point_not_in (Z : Closeds V.X) : Z ≠ ⊤ ↔ genericPoint V.X ∉ Z := by
  constructor
  · intro morphism_evaluation_at_points hη
    refine morphism_evaluation_at_points (eq_top_iff.2 fun x _ => ?_)
    exact ((genericPoint_spec V.X).specializes (Set.mem_univ x)).mem_closed Z.isClosed hη
  · rintro hη rfl
    exact hη trivial

private theorem nonzero_function_open_neighborhood (f : V.K) :
    ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ (f ≠ 0 → ∀ y ∈ U, regular_and_invertible y f) := by
  obtain ⟨U₁, h₁, hU₁⟩ := definedness_locally_persistent (generic_point_defined_everywhere (X := V.X) f)
  obtain ⟨U₂, h₂, hU₂⟩ := definedness_locally_persistent (generic_point_defined_everywhere (X := V.X) f⁻¹)
  exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, fun hf y hy => ⟨hf, hU₁ y hy.1, hU₂ y hy.2⟩⟩

private theorem product_space_construction (Φ : Set V.K) (hΦ : Φ.Finite) (h0 : 0 ∉ Φ) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, regular_and_invertible x f := by
  choose U hu_nonzero hU using nonzero_function_open_neighborhood (V := V)
  refine ⟨⟨⋃ f ∈ Φ, ((U f : Set V.X))ᶜ,
    hΦ.isClosed_biUnion fun f _ => (U f).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · refine (closed_proper_iff_generic_point_not_in _).2 fun hη => ?_
    obtain ⟨f, _, hf⟩ := Set.mem_iUnion₂.mp hη
    exact hf (hu_nonzero f)
  · intro x hx f hf
    refine hU f (fun h => h0 (h ▸ hf)) x ?_
    by_contra hn
    exact hx (Set.mem_iUnion₂.mpr ⟨f, hf, hn⟩)

private theorem singular_locus (D : V.divisor_data) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.singular_locus ⊆ Z := by
  obtain ⟨U, hu_nonzero, hU⟩ := D.locally (genericPoint V.X)
  obtain ⟨U', h_neighborhood, hU'⟩ := nonzero_function_open_neighborhood (D.eqn (genericPoint V.X))
  refine ⟨⟨((U ⊓ U' : V.X.Opens) : Set V.X)ᶜ, (U ⊓ U').isOpen.isClosed_compl⟩, ?_, ?_⟩
  · exact (closed_proper_iff_generic_point_not_in _).2 fun hη => hη ⟨hu_nonzero, h_neighborhood⟩
  · intro y hy hyU
    apply hy
    have h₁ := hU y hyU.1
    have h₂ := hU' (D.divisor_eqn_nonzero _) y hyU.2
    have hy0 := D.divisor_eqn_nonzero y
    have h_cc_nonzero := D.divisor_eqn_nonzero (genericPoint V.X)
    have heq : D.eqn y = D.eqn (genericPoint V.X) * (D.eqn (genericPoint V.X) / D.eqn y)⁻¹ := by
      field_simp
    rw [heq]
    exact h₂.mul h₁.one_inv_x

private theorem stab_union (ι : Type) [Finite ι] (Z : ι → Closeds V.X) (morphism_evaluation_at_points : ∀ i, Z i ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z' := by
  refine ⟨⟨⋃ i, (Z i : Set V.X), isClosed_iUnion_of_finite fun i => (Z i).isClosed⟩, ?_, ?_⟩
  · refine (closed_proper_iff_generic_point_not_in _).2 fun hη => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hη
    exact (closed_proper_iff_generic_point_not_in _).1 (morphism_evaluation_at_points i) hi
  · intro i x hx
    exact Set.mem_iUnion.mpr ⟨i, hx⟩

end proper_closed_generic_point_regularity

open proper_closed_generic_point_regularity in
theorem main_result_82 : proper_closed_generic_point_regularity := fun _ _ _ =>
  ⟨product_space_construction, singular_locus, stab_union⟩

end bounded_height_framework.distance_completeness
