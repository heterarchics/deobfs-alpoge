module
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory

variable {g : ℕ} {L E' : Type} [Field L] [Field E'] [Algebra L E'] {γ : L ≃+* L} {Γ : E' ≃+* E'}

private theorem ring_equiv_symm_commutes_algebra_map (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (a : L) : Γ.symm (algebraMap L E' a) = algebraMap L E' (γ.symm a) := by
  apply Γ.injective
  rw [RingEquiv.apply_symm_apply, hΓ, RingEquiv.apply_symm_apply]

private def subalgebra_comap_via_ring_equiv (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : Subalgebra L E' :=
  { R.toSubring.comap (Γ.symm : E' →+* E') with
    algebraMap_mem' := fun a => by
      change Γ.symm (algebraMap L E' a) ∈ R
      rw [ring_equiv_symm_commutes_algebra_map hΓ]
      exact R.algebraMap_mem _ }

private theorem comap_subalgebra_membership (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') {y : E'} : y ∈ subalgebra_comap_via_ring_equiv hΓ R ↔ Γ.symm y ∈ R :=
  Iff.rfl

private def ring_equiv_subalgebra_iso (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : R ≃+* subalgebra_comap_via_ring_equiv hΓ R where
  toFun y := ⟨Γ y, by
    rw [comap_subalgebra_membership, RingEquiv.symm_apply_apply]
    exact y.2⟩
  invFun z := ⟨Γ.symm z, z.2⟩
  left_inv y := Subtype.ext (Γ.symm_apply_apply _)
  right_inv z := Subtype.ext (Γ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul Γ _ _)
  map_add' x y := Subtype.ext (map_add Γ _ _)

private theorem ring_equiv_maps_algebra_map
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    ring_equiv_subalgebra_iso hΓ R (algebraMap L R a) = algebraMap L (subalgebra_comap_via_ring_equiv hΓ R) (γ a) :=
  Subtype.ext (hΓ a)

private theorem ring_equiv_symm_maps_algebra_map
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    (ring_equiv_subalgebra_iso hΓ R).symm (algebraMap L (subalgebra_comap_via_ring_equiv hΓ R) a) =
      algebraMap L R (γ.symm a) := by
  apply (ring_equiv_subalgebra_iso hΓ R).injective
  rw [RingEquiv.apply_symm_apply, ring_equiv_maps_algebra_map, RingEquiv.apply_symm_apply]

private theorem image_subalgebra_fg (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    {R : Subalgebra L E'} (hR : R.FG) : (subalgebra_comap_via_ring_equiv hΓ R).FG := by
  classical
  obtain ⟨t, ht⟩ := hR
  have key : ∀ w ∈ Algebra.adjoin L (t : Set E'),
      Γ w ∈ Algebra.adjoin L (Γ '' (t : Set E')) := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a => rw [hΓ]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨t.image Γ, ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, comap_subalgebra_membership, RingEquiv.symm_apply_apply, ← ht]
    exact Algebra.subset_adjoin hx
  · intro y hy
    have h2 : Γ.symm y ∈ Algebra.adjoin L (t : Set E') := by
      rw [ht]
      exact hy
    simpa using key _ h2

private theorem image_is_fraction_ring
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E')
    [IsFractionRing R E'] : IsFractionRing (subalgebra_comap_via_ring_equiv hΓ R) E' := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := R) (Γ.symm z)
  refine ⟨ring_equiv_subalgebra_iso hΓ R p, ring_equiv_subalgebra_iso hΓ R q, ?_⟩
  calc z = Γ (Γ.symm z) := (Γ.apply_symm_apply z).symm
    _ = Γ ((p : E') / q) := by rw [← hpq]; rfl
    _ = Γ p / Γ q := map_div₀ Γ _ _

private theorem algebraic_independent_preserved_gaussian_theta_transformations_2
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : AlgebraicIndependent L x) : AlgebraicIndependent L (Γ ∘ x) :=
  hx.ringHom_of_comp_eq γ Γ γ.surjective Γ.injective (RingHom.ext fun a => by simp [hΓ])

private theorem transcendence_basis_preserved_gaussian_theta_transformations_2
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : IsTranscendenceBasis L x) : IsTranscendenceBasis L (Γ ∘ x) := by
  refine ⟨algebraic_independent_preserved_gaussian_theta_transformations_2 hΓ hx.1, fun s hs hxs => ?_⟩
  have hind : AlgebraicIndependent L (Γ.symm ∘ fun y : s => (y : E')) :=
    algebraic_independent_preserved_gaussian_theta_transformations_2 (ring_equiv_symm_commutes_algebra_map hΓ) hs
  have ht := hx.2 _ hind.to_subtype_range (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨Γ (x j), hxs ⟨j, rfl⟩⟩, by simp⟩)
  refine Set.Subset.antisymm hxs fun y hy => ?_
  have hmem : Γ.symm y ∈ Set.range x := by
    rw [ht]
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, by simp [hj]⟩

private def map_monogenic_data (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : transcendence_basis_data_gaussian_theta_transformations L E' g) : transcendence_basis_data_gaussian_theta_transformations L E' g :=
  haveI := m.isFractionRing
  { ring := subalgebra_comap_via_ring_equiv hΓ m.ring
    fg_property := image_subalgebra_fg hΓ m.fg_property
    isFractionRing := image_is_fraction_ring hΓ m.ring
    coord := fun j => ring_equiv_subalgebra_iso hΓ m.ring (m.coord j)
    isTranscendenceBasis := transcendence_basis_preserved_gaussian_theta_transformations_2 hΓ m.isTranscendenceBasis
    coeff := ring_equiv_subalgebra_iso hΓ m.ring m.coeff
    coeff_ne_zero := (map_ne_zero_iff _ (ring_equiv_subalgebra_iso hΓ m.ring).injective).mpr m.coeff_ne_zero }

private def embedding_set_equiv (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : transcendence_basis_data_gaussian_theta_transformations L E' g) (s : L →+* ℂ) (z : Fin g → ℂ) :
    {ψ : subalgebra_comap_via_ring_equiv hΓ m.ring →+* ℂ //
        ψ.comp (algebraMap L (subalgebra_comap_via_ring_equiv hΓ m.ring)) = s ∧
          ∀ j, ψ (ring_equiv_subalgebra_iso hΓ m.ring (m.coord j)) = z j} ≃
      {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s.comp (γ : L →+* L) ∧ ∀ j, φ (m.coord j) = z j} where
  toFun ψ := ⟨ψ.1.comp (ring_equiv_subalgebra_iso hΓ m.ring : m.ring →+* subalgebra_comap_via_ring_equiv hΓ m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ψ.2.2 j⟩
    change ψ.1 (ring_equiv_subalgebra_iso hΓ m.ring (algebraMap L m.ring a)) = s (γ a)
    rw [ring_equiv_maps_algebra_map]
    exact RingHom.congr_fun ψ.2.1 (γ a)⟩
  invFun φ := ⟨φ.1.comp
      ((ring_equiv_subalgebra_iso hΓ m.ring).symm : subalgebra_comap_via_ring_equiv hΓ m.ring →+* m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ?_⟩
    · change φ.1 ((ring_equiv_subalgebra_iso hΓ m.ring).symm (algebraMap L _ a)) = s a
      rw [ring_equiv_symm_maps_algebra_map]
      simpa using RingHom.congr_fun φ.2.1 (γ.symm a)
    · change φ.1 ((ring_equiv_subalgebra_iso hΓ m.ring).symm (ring_equiv_subalgebra_iso hΓ m.ring (m.coord j))) = z j
      rw [RingEquiv.symm_apply_apply]
      exact φ.2.2 j⟩
  left_inv ψ := Subtype.ext (RingHom.ext fun y =>
    congrArg ψ.1 ((ring_equiv_subalgebra_iso hΓ m.ring).apply_symm_apply y))
  right_inv φ := Subtype.ext (RingHom.ext fun y =>
    congrArg φ.1 ((ring_equiv_subalgebra_iso hΓ m.ring).symm_apply_apply y))

private theorem eval_composition_gamma
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (m : transcendence_basis_data_gaussian_theta_transformations L E' g)
    (s : L →+* ℂ) :
    (map_monogenic_data hΓ m).embedding_weight_integral s = m.embedding_weight_integral (s.comp (γ : L →+* L)) := by
  unfold transcendence_basis_data_gaussian_theta_transformations.embedding_weight_integral
  refine lintegral_congr fun z => ?_
  exact Equiv.tsum_eq (embedding_set_equiv hΓ m s z) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

theorem coordinate_preservation_main_result : coordinate_preservation_under_automorphism := by
  intro g L E' _ _ _ γ Γ hΓ m
  exact ⟨map_monogenic_data hΓ m, fun j => rfl, rfl, eval_composition_gamma hΓ m⟩

end bounded_height_framework_2.gaussian_theta_transformations
