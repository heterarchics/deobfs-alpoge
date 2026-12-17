module
public import Proofs.derivation_height_nonvanishing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.master_implication_to
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup)

private theorem generator_weight_at_one {e : ℕ} {Ω : Type} [Field Ω] [Algebra S.E Ω] {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} {w : Fin (S.r + 1) → S.E} (hξ : ξ o = 1)
    (hgen : not_algebraically_independent_wrt_bound e ξ T w) : w o = 1 := by
  have h := hgen.1 (X o - 1) (by simp [hξ])
  simpa [sub_eq_zero] using h

theorem element_in_localization {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.good_tuple_condition_transcendence_setup g P o ξ T) {x : S.G.pointed_stalk_hom S.E}
    {w : Fin (S.r + 1) → S.E}
    (hx : x.compatibility_condition_extension_data_boundedness w) (hgen : not_algebraically_independent_wrt_bound e ξ T w) : x ∈ S.lifted_data_construction P := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := generator_weight_at_one S hξ hgen
  exact (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing hP.2.1 hx hξ hw).2 hgen.1

theorem galois_equiv_preserves_weight {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (hP : S.good_tuple_condition_transcendence_setup g P o ξ T) {τ : S.E ≃ₐ[S.k] S.E}
    (hloc : ∀ x, x ∈ S.lifted_data_construction P ↔ S.base_tag_true τ x ∈ S.lifted_data_construction P)
    {x : S.G.pointed_stalk_hom S.E} {w : Fin (S.r + 1) → S.E} (hx : x.compatibility_condition_extension_data_boundedness w) (hgen : not_algebraically_independent_wrt_bound e ξ T w) :
    (S.base_tag_true τ x).compatibility_condition_extension_data_boundedness (fun l => τ (w l)) ∧ not_algebraically_independent_wrt_bound e ξ T (fun l => τ (w l)) := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := generator_weight_at_one S hξ hgen
  have h_sum_elim : (S.base_tag_true τ x).compatibility_condition_extension_data_boundedness (fun l => τ (w l)) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  refine ⟨h_sum_elim, ?_, ?_⟩
  · have hmem := (hloc x).1 (element_in_localization S hP hx hgen)
    exact (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing hP.2.1 h_sum_elim hξ (by rw [hw, map_one])).1 hmem
  · rintro ⟨H, h_alg_indep_apply, h_second_component_24, hH⟩
    refine hgen.2 ⟨H, h_alg_indep_apply, h_second_component_24, ?_⟩
    have is_unit_preserved_under_ring_map : aeval (fun t : T => τ (w t)) H = τ (aeval (fun t : T => w t) H) :=
      (AlgHom.congr_fun (comp_aeval (R := ℤ) (fun t : T => w t)
        (τ : S.E →+* S.E).toIntAlgHom) H).symm
    rw [is_unit_preserved_under_ring_map, map_eq_zero_iff _ τ.injective] at hH
    exact hH

end valuation_height_bounds_3.derivation_height_main.master_implication_to
