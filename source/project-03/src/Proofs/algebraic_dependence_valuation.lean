module
public import Proofs.residue_valuation_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
open Dual

theorem is_algebraic_injective_ring_map_residue_map_valuation_subring_2 {R₁ R₂ A : Type} [CommRing R₁] [CommRing R₂] [CommRing A] [Algebra R₁ A]
    [Algebra R₂ A] (φ : R₁ →+* R₂) (hφ : Function.Injective φ) (hc : ∀ r, algebraMap R₂ A (φ r) = algebraMap R₁ A r)
    {x : A} (h : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, hx⟩ := h
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  convert hx using 2
  ext r
  exact hc r

theorem is_algebraic_subfield_extension_residue_map_valuation_subring_2 {κ : Type} [Field κ] {M M' : Subfield κ} (h : M ≤ M') {x : κ} (hx : IsAlgebraic M x) :
    IsAlgebraic M' x :=
  is_algebraic_injective_ring_map_residue_map_valuation_subring_2 (Subfield.inclusion h) (fun a b e => Subtype.ext (congrArg (fun y : M' => (y : κ)) e :))
    (fun _ => rfl) hx

private theorem non_injective_range_card_bound {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : ¬Function.Injective U) :
    (Set.range U).encard < g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  have hcard : (Finset.univ.image U).card < g := by
    refine lt_of_le_of_ne (by simpa using Finset.card_image_le (s := Finset.univ) (f := U)) fun h => hU ?_
    have h' : (Finset.univ.image U).card = (Finset.univ : Finset (Fin g)).card := by simpa using h
    exact Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp h')
  rw [hr, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

private theorem encard_range_fin_injective_eq {κ : Type} {g : ℕ} (U : Fin g → κ) (hU : Function.Injective U) :
    (Set.range U).encard = g := by
  classical
  have hr : Set.range U = ↑(Finset.univ.image U) := by simp
  rw [hr, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hU]
  simp

theorem dependent_family_subfield_existence_residue_map_valuation_subring_2_3 : dependent_family_subfield_existence_residue_map_valuation_subring_2_2 := by
  intro κ _ K g T U hT hU
  classical
  let omega_construction := AlgebraicIndependent.matroid K κ
  obtain ⟨S, hS, h_max_indep⟩ :=
    AlgebraicIndependent.matroid_isFlat_iff.mp (omega_construction.isFlat_closure (X := Set.range U))
  have hC : ∀ x, x ∈ S ↔ x ∈ omega_construction.closure (Set.range U) := fun x => by rw [← hS]; rfl
  have inv_mem : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx =>
    (hC _).2 (h_max_indep _ (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : S))))
  let κ' : Subfield κ := { S.toSubring with inv_mem' := inv_mem }
  let φ : κ' →+* S :=
    { toFun := fun y => ⟨y.1, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have closed : ∀ x, IsAlgebraic κ' x → x ∈ κ' := fun x hx =>
    (hC x).2 (h_max_indep x (is_algebraic_injective_ring_map_residue_map_valuation_subring_2 φ (fun a b e => Subtype.ext (congrArg Subtype.val e)) (fun _ => rfl) hx))
  obtain ⟨i, hi⟩ : ∃ i, T i ∉ omega_construction.closure (Set.range U) := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    have hsub : Set.range T ⊆ omega_construction.closure (Set.range U) := by
      rintro _ ⟨i, rfl⟩
      exact cubic_diophantine_bound_for_helper_fn i
    have h1 : omega_construction.eRk (Set.range T) = g := by
      rw [Matroid.Indep.eRk_eq_encard (AlgebraicIndependent.matroid_indep_iff.mpr hT.to_subtype_range),
        encard_range_fin_injective_eq T hT.injective]
    have h2 : omega_construction.eRk (Set.range U) < g := by
      by_cases hinj : Function.Injective U
      · have not_indep_x : ¬omega_construction.Indep (Set.range U) := fun h =>
          hU ((algebraicIndependent_subtype_range hinj).mp (AlgebraicIndependent.matroid_indep_iff.mp h))
        have kernel_nonzero := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range U)).not.mp not_indep_x
        have hle := omega_construction.eRk_le_encard (Set.range U)
        rw [encard_range_fin_injective_eq U hinj] at kernel_nonzero hle
        exact lt_of_le_of_ne hle kernel_nonzero
      · exact (omega_construction.eRk_le_encard _).trans_lt (non_injective_range_card_bound U hinj)
    have h3 := omega_construction.eRk_mono hsub
    rw [Matroid.eRk_closure_eq, h1] at h3
    exact absurd h3 (not_le.mpr h2)
  refine ⟨κ', i, fun k hk => ?_, ?_, closed, fun halg => hi ((hC _).1 (closed _ halg))⟩
  · show k ∈ S
    exact S.algebraMap_mem (⟨k, hk⟩ : K)
  · rintro _ ⟨j, rfl⟩
    show U j ∈ S
    exact (hC _).2 (omega_construction.subset_closure (Set.range U) (by simp [omega_construction]) ⟨j, rfl⟩)

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_valuation_subring
