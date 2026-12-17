module
public import Proofs.algebraic_independence_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_and_algebraic_transfer

private theorem is_algebraic_injective_ring_map_residue_map_and_algebraic_transfer {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

private theorem encard_range_fin_le {κ : Type} {g : ℕ} (U : Fin g → κ) : (Set.range U).encard ≤ g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Finset.card_image_le.trans (by simp)

private theorem encard_range_fin_injective_eq {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

private theorem membership_iff_is_integral {κ : Type} [Field κ] (K : Subfield κ) (s : Set κ) (R : Type) [CommRing R] [Algebra R κ]
    (hinj : Function.Injective (algebraMap R κ)) (hR : ∀ r, algebraMap R κ r ∈ IntermediateField.adjoin K s)
    {x : κ} (hx : IsAlgebraic R x) : x ∈ (AlgebraicIndependent.matroid K κ).closure s := by
  classical
  let omega_construction := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, h_max_indep⟩ := AlgebraicIndependent.matroid_isFlat_iff.mp (omega_construction.isFlat_closure (X := s))
  have hC : ∀ y, y ∈ S ↔ y ∈ omega_construction.closure s := fun y => by rw [← hS]; rfl
  have inv_mem : ∀ y ∈ S, y⁻¹ ∈ S := fun y hy =>
    (hC _).2 (h_max_indep _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨y, hy⟩ : S))))
  let L : IntermediateField K κ := { S with inv_mem' := fun y hy => inv_mem y hy }
  have hsL : s ⊆ L := fun y hy => (hC y).2 (omega_construction.subset_closure s (by simp [omega_construction]) hy)
  have hle : IntermediateField.adjoin K s ≤ L := IntermediateField.adjoin_le_iff.mpr hsL
  let φ : R →+* S := (algebraMap R κ).codRestrict S (fun r => hle (hR r))
  exact h_max_indep x (is_algebraic_injective_ring_map_residue_map_and_algebraic_transfer φ (fun a b e => hinj (congrArg Subtype.val e)) (fun _ => rfl) hx)

public theorem is_residue_map_and_algebraic_transfer : algebraic_independence_transfer_residue_map_and_algebraic_transfer := by
  intro κ _ K K' g T U k_subset_k' hU hT halg
  classical
  let omega_construction := AlgebraicIndependent.matroid K κ
  let galois_action_condition_valuation_integrality_spectral := AlgebraicIndependent.matroid K' κ
  have h_indep_subset_3 : omega_construction.Indep (Set.range U) := AlgebraicIndependent.matroid_indep_iff.mpr hU.to_subtype_range
  have hUT : Set.range U ⊆ omega_construction.closure (Set.range T) := by
    rintro _ ⟨j, rfl⟩
    exact membership_iff_is_integral K _ _ (algebraMap (IntermediateField.adjoin K (Set.range T)) κ).injective (fun r => r.2)
      (halg j)
  have hTU : Set.range T ⊆ omega_construction.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    have hnot : T i ∉ Set.range U := fun h => hi (omega_construction.subset_closure _ (by simp [omega_construction]) h)
    have hind : omega_construction.Indep (insert (T i) (Set.range U)) :=
      (h_indep_subset_3.insert_indep_iff_of_notMem hnot).mpr ⟨by simp [omega_construction], hi⟩
    have hsub : insert (T i) (Set.range U) ⊆ omega_construction.closure (Set.range T) :=
      Set.insert_subset (omega_construction.subset_closure _ (by simp [omega_construction]) ⟨i, rfl⟩) hUT
    have h1 := omega_construction.eRk_mono hsub
    rw [hind.eRk_eq_encard, Set.encard_insert_of_notMem hnot, encard_range_fin_injective_eq U hU.injective,
      Matroid.eRk_closure_eq] at h1
    have h2 : ((g + 1 : ℕ) : ℕ∞) ≤ g := by
      exact_mod_cast h1.trans ((omega_construction.eRk_le_encard (Set.range T)).trans (encard_range_fin_le T))
    exact absurd (by exact_mod_cast h2 : g + 1 ≤ g) (by omega)
  have range_subset_closure : Set.range T ⊆ galois_action_condition_valuation_integrality_spectral.closure (Set.range U) := by
    rintro _ ⟨i, rfl⟩
    have hx : IsAlgebraic (Algebra.adjoin K (Set.range U)) (T i) := by
      have h := hTU ⟨i, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at h
      exact h
    refine membership_iff_is_integral K' _ _ Subtype.val_injective (fun r => ?_) hx
    have hr : (r : κ) ∈ (Algebra.adjoin K (Set.range U)).toSubring := r.2
    rw [Algebra.adjoin_eq_ring_closure] at hr
    refine (Subring.closure_le (t := (IntermediateField.adjoin K' (Set.range U)).toSubalgebra.toSubring)).mpr
      ?_ hr
    rintro _ (⟨k, rfl⟩ | hy)
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K' (Set.range U)) (⟨k.1, k_subset_k' k.2⟩ : K')
    · exact IntermediateField.subset_adjoin _ _ hy
  have hTi : galois_action_condition_valuation_integrality_spectral.Indep (Set.range T) := AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range
  have h1 := galois_action_condition_valuation_integrality_spectral.eRk_mono range_subset_closure
  rw [hTi.eRk_eq_encard, encard_range_fin_injective_eq T hT.injective, Matroid.eRk_closure_eq] at h1
  have hind : galois_action_condition_valuation_integrality_spectral.Indep (Set.range U) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U), encard_range_fin_injective_eq U hU.injective]
    exact le_antisymm ((galois_action_condition_valuation_integrality_spectral.eRk_le_encard _).trans (encard_range_fin_le U)) h1
  exact (algebraicIndependent_subtype_range hU.injective).mp (AlgebraicIndependent.matroid_indep_iff.mp hind)

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_and_algebraic_transfer
