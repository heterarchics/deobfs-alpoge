import Proofs.submodule_rank_pair_property

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

namespace field_twist_construction

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[nolint unusedArguments]
def field_twist (k F : Type) [Field k] [Field F] [Algebra k F] (_σ : k ≃+* k) : Type := F

instance field_twist_is_field (σ : k ≃+* k) : Field (field_twist k F σ) := inferInstanceAs (Field F)

instance field_twist_algebra_instance (σ : k ≃+* k) : Algebra k (field_twist k F σ) :=
  @RingHom.toAlgebra k (field_twist k F σ) _ _ ((algebraMap k F).comp σ.symm.toRingHom)

def field_twist_ring_equiv (σ : k ≃+* k) : F ≃+* field_twist k F σ := RingEquiv.refl F

def field_isomorphism_pair_construction (σ : k ≃+* k) : FieldIsomorphism k F (field_twist k F σ) where
  σ := field_twist_ring_equiv σ
  τ := σ
  comm c := by
    show algebraMap k F c = algebraMap k F (σ.symm (σ c))
    rw [RingEquiv.symm_apply_apply]

def field_twist_pair_backward (σ : k ≃+* k) : FieldIsomorphism k (field_twist k F σ) F where
  σ := (field_twist_ring_equiv σ).symm
  τ := σ.symm
  comm _ := rfl

def twisted_derivation (σ : k ≃+* k) (D : Derivation k F F) :
    Derivation k (field_twist k F σ) (field_twist k F σ) where
  toFun f := field_twist_ring_equiv σ (D ((field_twist_ring_equiv σ).symm f))
  map_add' a b := D.map_add a b
  map_smul' c f := by
    show field_twist_ring_equiv σ (D (algebraMap k F (σ.symm c) * (field_twist_ring_equiv σ).symm f)) =
      field_twist_ring_equiv σ (algebraMap k F (σ.symm c) * D ((field_twist_ring_equiv σ).symm f))
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' a b := D.leibniz a b

def twisted_frame_transport (σ : k ≃+* k) (X : Frame k F) : Frame k (field_twist k F σ) where
  x := field_twist_ring_equiv σ X.x
  D := twisted_derivation σ X.D
  hD := X.hD

variable {F' : Type} [Field F'] [Algebra k F']

theorem map_is_root_iff (hT : frame_place_compatibility) [alg_closed_char_zero_with_transcendental_ext k F] (φ : FieldIsomorphism k F F') (P : valuation_subring_data_reduced_basis_valuation k F)
    (n : ℤ) (f : F) : (P.map_3 φ).upper_tail_sup n (φ.σ f) ↔ P.upper_tail_sup n f := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
  rw [(hT k F F' φ P f).1, map_eq_zero_iff φ.σ φ.σ.injective]

theorem frame_K_invariance (L : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k F'] (φ : FieldIsomorphism k F F')
    (X : Frame k F) (X' : Frame k F') (hD : ∀ f, φ.σ (X.D f) = X'.D (φ.σ f)) (P : valuation_subring_data_reduced_basis_valuation k F) :
    X'.K (P.map_3 φ) = X.K P := by
  obtain ⟨z, hz⟩ := L.h_val_surjective k F P
  have hz' : (P.map_3 φ).to_fin_conversion (φ.σ z) = 1 := by rw [(L.frame_place_compat k F F' φ P z).1, hz]
  rw [L.frame_k_formula k F' X' _ _ hz', L.frame_k_formula k F X P z hz, ← hD, (L.frame_place_compat k F F' φ P _).1]

theorem range_membership_preserved (L : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k F'] (φ : FieldIsomorphism k F F')
    (ψ : FieldIsomorphism k F' F) (hψφ : ∀ f, ψ.σ (φ.σ f) = f) (X : Frame k F) (X' : Frame k F')
    (hD : ∀ f, ψ.σ (X'.D f) = X.D (ψ.σ f)) (n : ℤ) (q : F) (hq : q ∈ X.R n 0) :
    φ.σ q ∈ X'.R n 0 := by
  unfold Frame.R at hq ⊢
  rw [L.valuation_ring_membership] at hq ⊢
  intro P'
  have h := hq (P'.map_3 ψ)
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  rw [frame_K_invariance L ψ X' X hD P', ← hψφ q] at h
  exact (map_is_root_iff L.frame_place_compat ψ P' _ _).1 h

end field_twist_construction

open field_twist_construction in
theorem pair_property_chain_to_ac : prop_chain_to_ac := by
  intro L k F _ _ _ _ X σ
  have hG := L.frame_preserves k F (field_twist k F σ) (field_isomorphism_pair_construction σ)
  have := hG.1
  refine ⟨field_twist k F σ, inferInstance, inferInstance, hG.1, twisted_frame_transport σ X, field_twist_ring_equiv σ,
    (field_isomorphism_pair_construction σ).comm, hG.2, fun n q => ⟨range_membership_preserved L (field_isomorphism_pair_construction σ) (field_twist_pair_backward σ)
      (fun _ => rfl) X (twisted_frame_transport σ X) (fun _ => rfl) n q, fun h => ?_⟩⟩
  exact range_membership_preserved L (field_twist_pair_backward σ) (field_isomorphism_pair_construction σ) (fun _ => rfl) (twisted_frame_transport σ X) X
    (fun _ => rfl) n _ h

end bounded_height_framework.reduced_basis_valuation.Pair
