module
public import Proofs.valuation_poly_annihilation
public import Proofs.algebraic_retraction
public import Proofs.transcendence_degree_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.galois_torsion_and_derivations
open gluing_data_structure_derivation_height_main

theorem adjoin_range_eq {S : number_field_setup} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {W : S.G.pointed_stalk_hom L}
    {b b' : Fin (S.r + 1)} {y y' : Fin (S.r + 1) → L} (hy : W.compatibility_condition_extension_data_boundedness y) (hy' : W.compatibility_condition_extension_data_boundedness y') (hb : S.ω.base_point_condition b y)
    (hb' : S.ω.base_point_condition b' y') :
    IntermediateField.adjoin S.E (Set.range y) = IntermediateField.adjoin S.E (Set.range y') := by
  have key : ∀ {c : Fin (S.r + 1)} {z z' : Fin (S.r + 1) → L}, W.compatibility_condition_extension_data_boundedness z → W.compatibility_condition_extension_data_boundedness z' → S.ω.base_point_condition c z →
      IntermediateField.adjoin S.E (Set.range z) ≤ IntermediateField.adjoin S.E (Set.range z') := by
    intro c z z' hz hz' hc
    obtain ⟨u, -, hzu⟩ := hz'.kernel_eq_image_pi_smul hz
    have hu : u = (z' c)⁻¹ := by
      have := congrFun hzu c
      simp only [hc.2.1, Pi.smul_apply, smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [hzu, Pi.smul_apply, smul_eq_mul, hu]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
      (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  exact le_antisymm (key hy hy' hb) (key hy' hy hb')

theorem add_subgroup_property {S : number_field_setup} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] (δ : S.G.pointed_stalk_hom L) {H : AddSubgroup (S.G.pointed_stalk_hom S.E)} (h : S.lifted_data_construction δ = H) :
    divisible_subgroup H := by
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ p : S.G.pointed_stalk_hom S.E, S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) p → p ∈ H := by
    intro p hp
    rw [← h] at hp
    have hp' : p ∈ S.lifted_data_construction δ := (number_field_setup.specialization_equivalence.equivalence_iff S δ p).1 hp
    rwa [h] at hp'
  obtain ⟨b, y, hb, hy⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous δ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    ((def_main_prop_8.adjoin_trdeg_bound S.E y).trans_lt Cardinal.natCast_lt_aleph0)
  have hδ : S.vanishing_condition_transcendence_setup (H : Set (S.G.pointed_stalk_hom S.E)) δ := by
    rw [← h]
    exact (number_field_setup.specialization_equivalence.equivalence_iff S δ δ).2 fun _ _ _ h0 => h0
  refine divisibility_closure_condition.trdeg_bound_from_subgroup_data S H nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (d := d) ?_ hδ hy hb hd.ge H h
  intro L' _ _ _ _ W hW b' y' hy' hb'
  rw [← h, number_field_setup.specialization_equivalence.equivalence_iff] at hW
  obtain ⟨c, ξ, x, hξ, hx, h_complex_lift, hxc, hrel⟩ := hW.elim_2 S.homogeneous
  rw [← hd, adjoin_range_eq hy' hx hb' hxc, adjoin_range_eq hy hξ hb h_complex_lift]
  exact polynomial_map_valuation.transcendence_degree_inequality_via_aeval ξ x hrel

end valuation_height_bounds_3.derivation_height_main.galois_torsion_and_derivations
