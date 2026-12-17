import Proofs.ultraproduct_fiber_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open IntermediateField Filter

namespace span_range_equality

theorem span_range_f_is_top {k K : Type} [Field k] [Field K] [Algebra k K] (L : IntermediateField k K) {n : ℕ}
    (f : Fin n → K) (z : Set K) (hz : IntermediateField.adjoin k z = ⊤)
    (h1 : (1 : K) ∈ Submodule.span L (Set.range f))
    (hmul : ∀ j l, f j * f l ∈ Submodule.span L (Set.range f))
    (hsub : z ⊆ Submodule.span L (Set.range f)) : Submodule.span L (Set.range f) = ⊤ := by
  set N := Submodule.span L (Set.range f) with hN
  have h_sub_bound : ∀ a b, a ∈ N → b ∈ N → a * b ∈ N := by
    intro a b ha hb
    have hab : a * b ∈ N * N := Submodule.mul_mem_mul ha hb
    rw [hN, Submodule.span_mul_span] at hab
    refine Submodule.span_le.mpr ?_ hab
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
    exact hmul j l
  let A : Subalgebra L K := N.toSubalgebra h1 h_sub_bound
  have hfg : (Subalgebra.toSubmodule A).FG := Submodule.fg_span (Set.finite_range f)
  have hinv : ∀ a ∈ A, a⁻¹ ∈ A := fun a ha =>
    A.inv_mem_of_algebraic (x := ⟨a, ha⟩) (IsIntegral.of_mem_of_fg A hfg a ha).isAlgebraic
  have hle : IntermediateField.adjoin k z ≤ (A.toIntermediateField hinv).restrictScalars k :=
    adjoin_le_iff.mpr fun y hy => hsub hy
  rw [hz] at hle
  exact eq_top_iff.mpr fun y _ => hle (IntermediateField.mem_top (x := y))

end span_range_equality

open span_range_equality in
theorem final_property_instance : definition_of_final_property := by
  intro I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL x n e he
  let E : ∀ i, Subfield (F i) := fun i => (k⟮Φ i x⟯).toSubfield
  let S := (hL.hom.ultraproduct_subfield E).toIntermediateField (K := k₀) fun c => by
    show ∀ᶠ i in U, Φ i (algebraMap k₀ F₀ c) ∈ E i
    filter_upwards [hL.comm c] with i hi
    rw [hi]
    exact (k⟮Φ i x⟯).algebraMap_mem (φ i c)
  have hx : k₀⟮x⟯ ≤ S := adjoin_simple_le_iff.mpr <|
    show ∀ᶠ i in U, Φ i x ∈ E i from .of_forall fun i => mem_adjoin_simple_self k (Φ i x)
  have hmem : ∀ c : k₀⟮x⟯, ∀ᶠ i in U, Φ i c ∈ k⟮Φ i x⟯ := fun c => hx c.2
  have hex := fun w : F₀ => (Submodule.mem_span_range_iff_exists_fun k₀⟮x⟯).mp
    (he ▸ Submodule.mem_top : w ∈ Submodule.span k₀⟮x⟯ (Set.range e))
  choose C hC using hex
  have key : ∀ w, ∀ᶠ i in U, Φ i w ∈ Submodule.span k⟮Φ i x⟯ (Set.range fun j => Φ i (e j)) := by
    intro w
    filter_upwards [hL.hom.map_finset_sum_mul Finset.univ (fun j => (C w j : F₀)) e,
      eventually_all.mpr fun j => hmem (C w j)] with i h1 h2
    have hw : w = ∑ j, (C w j : F₀) * e j := by
      conv_lhs => rw [← hC w]
      simp only [IntermediateField.smul_def, smul_eq_mul]
    rw [hw, h1]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hj := Submodule.smul_mem _ (⟨Φ i (C w j), h2 j⟩ : k⟮Φ i x⟯)
      (Submodule.subset_span ⟨j, rfl⟩ : Φ i (e j) ∈ Submodule.span k⟮Φ i x⟯ (Set.range fun j => Φ i (e j)))
    rwa [IntermediateField.smul_def, smul_eq_mul] at hj
  obtain ⟨z, hz⟩ := hL.gen
  filter_upwards [hz, key 1, hL.hom.one,
    eventually_all.mpr fun j => eventually_all.mpr fun l => key (e j * e l),
    eventually_all.mpr fun j => eventually_all.mpr fun l => hL.hom.mul (e j) (e l),
    (eventually_all_finset z).mpr fun w _ => key w] with i coordinate_satisfies_H h1 house_one_le_one_house_function_and_theta_polynomials hjl hmul hzw
  refine span_range_f_is_top _ _ (Φ i '' z) coordinate_satisfies_H (house_one_le_one_house_function_and_theta_polynomials ▸ h1) (fun j l => hmul j l ▸ hjl j l) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hzw w hw

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
