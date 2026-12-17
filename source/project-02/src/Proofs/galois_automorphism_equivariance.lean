module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer

theorem intermediate_field_galois_characterization {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosure F E]
    (L : IntermediateField F E) {a : E} (h : ∀ τ : E ≃ₐ[F] E, (∀ t ∈ L, τ t = t) → τ a = a) : a ∈ L := by
  have : IsGalois F E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  exact fun τ hτ => h τ ((IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ)

theorem group_law_equivariant_under_automorphism (S : number_field_setup) (τ : S.E ≃ₐ[S.k] S.E) {p : S.G.pointed_stalk_hom S.E} {x : Fin (S.r + 1) → S.E} (h : p.compatibility_condition_extension_data_boundedness x) :
    (S.base_tag_true τ p).compatibility_condition_extension_data_boundedness fun l => τ (x l) := by
  exact S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) h

theorem trivial_partition_finite_place {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {F : Type}
    [Field F] [NumberField F] (w : NumberField.FinitePlace F) {x : Fin (r + 1) → F} {o : Fin (r + 1)} (ho : x o = 1) :
    dominant_coordinate_at_place Λ w x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => w (x l)) Finset.univ_nonempty
  refine ⟨m, hΛ m, fun h0 => ?_, fun l => hm l (Finset.mem_univ l)⟩
  have h1 := hm o (Finset.mem_univ o)
  rw [ho, h0, map_one, map_zero] at h1
  exact absurd h1 (by norm_num)

end valuation_height_bounds_3.derivation_height_main.schuel_schanuel_height_transfer
