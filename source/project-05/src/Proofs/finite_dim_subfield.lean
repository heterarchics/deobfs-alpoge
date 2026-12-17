module
public import Proofs.derivation_density_induction

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

theorem opaque_finite_dim_subfield_existence : finite_dim_subfield_existence := by
  intro k _ r ι ρ hρ ω G E _ _ _ Γ hΓ
  classical
  obtain ⟨S, hS⟩ := hΓ
  let T : Set E := ⋃ P ∈ (S : Set (G.pointed_stalk_hom E)), Set.range fun interleaved_element_construction : Fin (r + 1) × Fin (r + 1) =>
    (P : ω.pointed_stalk_hom E).1.rep interleaved_element_construction.2 / (P : ω.pointed_stalk_hom E).1.rep interleaved_element_construction.1
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun _ _ => Set.finite_range _
  haveI : Finite T := hT.to_subtype
  let F := IntermediateField.adjoin k T
  have hrange : Γ ≤ (G.map hρ F.val).range := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    have hrep : (P : ω.pointed_stalk_hom E).1.rep ≠ 0 := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (P : ω.pointed_stalk_hom E)).ne_zero_of_equiv
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hrep
    replace hb : (P : ω.pointed_stalk_hom E).1.rep b ≠ 0 := hb
    have hx := (gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (P : ω.pointed_stalk_hom E)).smul (inv_ne_zero hb)
    refine (G.base_change_map_ideal_hom_range hρ F.val (b := b) hx (by simp [hb])).2 fun l => ⟨⟨_, IntermediateField.subset_adjoin k T
      (Set.mem_biUnion hP ⟨(b, l), rfl⟩)⟩, ?_⟩
    simp [div_eq_inv_mul]
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun γ hγ x b hx hb l => ?_⟩
  obtain ⟨y, hy⟩ := (G.base_change_map_ideal_hom_range hρ F.val hx hb).1 (hrange hγ) l
  rw [← hy]
  exact y.2

end valuation_height_bounds_4.derivation_height_main
