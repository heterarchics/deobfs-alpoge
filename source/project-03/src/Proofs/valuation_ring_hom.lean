import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

section section_start_16

open Polynomial IsLocalRing

def valuation_ring_hom_field_extension_valuation {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) : M.O →+* Γ.V where
  toFun c := ⟨algebraMap M.O M.K c, Γ.base c⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def valuation_subring_hom {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) {h : M.O[X]} {M' : auxiliary_polynomial_system_height_bound_transcendence}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) : Γ.V →+* W where
  toFun f := ⟨i (AdjoinRoot.of _ f.1), (hW f.1).2 f.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem valuation_ring_local_hom {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) {h : M.O[X]} {M' : auxiliary_polynomial_system_height_bound_transcendence}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) :
    IsLocalHom (valuation_subring_hom Γ i W hW) := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨u, hu⟩ := hf
  let ι : M.K →+* M'.K := i.toRingHom.comp (AdjoinRoot.of (h.map (algebraMap M.O M.K)))
  have h1 : ι f.1 * (u⁻¹ : Wˣ).1.1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at this
    exact this
  have rational_in_zmultiples_implies_zero : f.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ι f.1⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact (u⁻¹ : Wˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, (hW _).1 h2⟩, by ext; simp [rational_in_zmultiples_implies_zero]⟩

theorem root_in_valuation_subring_field_extension_valuation {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) {h : M.O[X]} {M' : auxiliary_polynomial_system_height_bound_transcendence}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (h_nat_degree_bound_3 : h.Monic) :
    i (AdjoinRoot.root _) ∈ W := by
  have hint : IsIntegral W (i (AdjoinRoot.root (h.map (algebraMap M.O M.K)))) := by
    refine ⟨h.map ((valuation_subring_hom Γ i W hW).comp (valuation_ring_hom_field_extension_valuation Γ)), h_nat_degree_bound_3.map _, ?_⟩
    rw [eval₂_map]
    have e1 := hom_eval₂ h ((AdjoinRoot.of (h.map (algebraMap M.O M.K))).comp
      (algebraMap M.O M.K)) i.toRingHom (AdjoinRoot.root _)
    rw [← eval₂_map, AdjoinRoot.eval₂_root, map_zero] at e1
    exact e1.symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem integral_closure_in_valuation_subring_field_extension_valuation {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) {h : M.O[X]} {M' : auxiliary_polynomial_system_height_bound_transcendence}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_nat_degree_bound_3 : h.Monic)
    (a : M'.O) : algebraMap M'.O M'.K a ∈ W := by
  obtain ⟨b, rfl⟩ := e.surjective a
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    change ((algebraMap M'.O M'.K).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ W
    rw [hom_eval₂, eval₂_eq_sum_range]
    refine sum_mem fun k _ => mul_mem ?_ (pow_mem ?_ _)
    · change algebraMap _ M'.K (e (AdjoinRoot.of h _)) ∈ W
      rw [he]
      exact (hW _).2 (Γ.base _)
    · change algebraMap _ M'.K (e (AdjoinRoot.root h)) ∈ W
      rw [hr]
      exact root_in_valuation_subring_field_extension_valuation Γ i W hW h_nat_degree_bound_3

def restrict_algebra_map_to_valuation_subring {M' : auxiliary_polynomial_system_height_bound_transcendence} (W : ValuationSubring M'.K)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : M'.O →+* W :=
  (algebraMap M'.O M'.K).codRestrict W hb

end section_start_16

section h_section_40

open Polynomial IsLocalRing

theorem restricted_map_is_local_hom {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) {h : M.O[X]} {M' : auxiliary_polynomial_system_height_bound_transcendence}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : IsLocalHom (restrict_algebra_map_to_valuation_subring W hb) := by
  have := valuation_ring_local_hom Γ i W hW
  refine ((IsLocalRing.local_hom_TFAE _).out 4 1).mp ?_
  rw [← hmax, Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h1 : restrict_algebra_map_to_valuation_subring W hb (((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) m) =
      valuation_subring_hom Γ i W hW (valuation_ring_hom_field_extension_valuation Γ m) := Subtype.ext (he m)
  rw [h1]
  intro hu
  have h2 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
  have h3 : Γ.ρ (valuation_ring_hom_field_extension_valuation Γ m) = 0 := by
    rw [show valuation_ring_hom_field_extension_valuation Γ m = ⟨_, Γ.base m⟩ from rfl, Γ.const,
      (residue_eq_zero_iff _).2 hm, map_zero]
  rw [h3] at h2
  exact not_isUnit_zero h2

theorem transcendental_preserved_under_residue {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) {h : M.O[X]} {M' : auxiliary_polynomial_system_height_bound_transcendence}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (h_nat_degree_bound_3 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) [Algebra M'.residue_field_field_extension_valuation (ResidueField W)]
    (halg : ∀ a : M'.O, algebraMap M'.residue_field_field_extension_valuation (ResidueField W) (residue M'.O a) = residue W ⟨_, hb a⟩)
    (z : Γ.V) (pred_trace : Transcendental M.residue_field_field_extension_valuation (Γ.ρ z)) :
    Transcendental M'.residue_field_field_extension_valuation (residue W (valuation_subring_hom Γ i W hW z)) := by
  have := valuation_ring_local_hom Γ i W hW
  let g : M.O →+* M'.O := (e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 3 1).mp (le_of_eq hmax)
  letI : Algebra M.residue_field_field_extension_valuation M'.residue_field_field_extension_valuation := (ResidueField.map g).toAlgebra
  letI : Algebra M.residue_field_field_extension_valuation (ResidueField W) :=
    ((algebraMap M'.residue_field_field_extension_valuation (ResidueField W)).comp (algebraMap M.residue_field_field_extension_valuation M'.residue_field_field_extension_valuation)).toAlgebra
  have : IsScalarTower M.residue_field_field_extension_valuation M'.residue_field_field_extension_valuation (ResidueField W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral M.residue_field_field_extension_valuation (residue M'.O (e (AdjoinRoot.root h))) := by
    refine ⟨h.map (residue M.O), h_nat_degree_bound_3.map _, ?_⟩
    rw [eval₂_map]
    have h1 : (algebraMap M.residue_field_field_extension_valuation M'.residue_field_field_extension_valuation).comp (residue M.O) = (residue M'.O).comp g :=
      ResidueField.map_comp_residue g
    rw [h1]
    have h2 := hom_eval₂ h (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
      (AdjoinRoot.root h)
    rw [AdjoinRoot.eval₂_root, map_zero] at h2
    exact h2.symm
  have : Algebra.IsIntegral M.residue_field_field_extension_valuation M'.residue_field_field_extension_valuation := ⟨fun y => by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : residue M'.O (e (AdjoinRoot.mk h p)) ∈
          Algebra.adjoin M.residue_field_field_extension_valuation {residue M'.O (e (AdjoinRoot.root h))} := by
        have h3 := hom_eval₂ p (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
          (AdjoinRoot.root h)
        rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
        change ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ _
        rw [h3]
        have h4 : ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)).comp (AdjoinRoot.of h) =
            (algebraMap M.residue_field_field_extension_valuation M'.residue_field_field_extension_valuation).comp (residue M.O) := (ResidueField.map_comp_residue g).symm
        rw [h4, ← eval₂_map, ← aeval_def]
        exact aeval_mem_adjoin_singleton _ _
      exact adjoin_le_integralClosure ht hmem⟩
  refine Transcendental.extendScalars_of_isIntegral (R := M.residue_field_field_extension_valuation) M'.residue_field_field_extension_valuation ?_
  have existence_of_differentiable_determinant_function : RingHom.ker Γ.ρ ≤ RingHom.ker ((residue W).comp (valuation_subring_hom Γ i W hW)) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h5 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
    rw [hf] at h5
    exact not_isUnit_zero h5
  let combined_map_first_component : Γ.L →+* ResidueField W := (Γ.ρ.liftOfSurjective Γ.surjective_cover) ⟨_, existence_of_differentiable_determinant_function⟩
  have hψ : ∀ f, combined_map_first_component (Γ.ρ f) = residue W (valuation_subring_hom Γ i W hW f) :=
    fun f => RingHom.liftOfSurjective_comp_apply _ Γ.surjective_cover ⟨_, existence_of_differentiable_determinant_function⟩ f
  let ψ : Γ.L →ₐ[M.residue_field_field_extension_valuation] ResidueField W :=
    { combined_map_first_component with
      commutes' := fun r => by
        obtain ⟨m, rfl⟩ := residue_surjective r
        change combined_map_first_component (algebraMap M.residue_field_field_extension_valuation Γ.L (residue M.O m)) =
          algebraMap M'.residue_field_field_extension_valuation (ResidueField W) (ResidueField.map g (residue M.O m))
        rw [← Γ.const m, hψ, ResidueField.map_residue, halg]
        congr 1
        exact Subtype.ext (he m).symm }
  have reduction_coordinate_height_dichotomy : residue W (valuation_subring_hom Γ i W hW z) = ψ (Γ.ρ z) := (hψ z).symm
  rw [Transcendental, reduction_coordinate_height_dichotomy, isAlgebraic_algHom_iff ψ combined_map_first_component.injective]
  exact pred_trace

end h_section_40

section section_start_25

open Polynomial IsLocalRing

def transfer_valuation_structure {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) {h : M.O[X]} {M' : auxiliary_polynomial_system_height_bound_transcendence}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (h_nat_degree_bound_3 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hch : ∀ c ∈ M.mk_coordinate_ring_data, (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1),
      i (AdjoinRoot.of _ c.2)) ∈ M'.mk_coordinate_ring_data) : matrix_filtration_data M' :=
  have hb := integral_closure_in_valuation_subring_field_extension_valuation Γ i W hW e he hr h_nat_degree_bound_3
  have := restricted_map_is_local_hom Γ i W hW e he hmax hb
  letI : Algebra M'.residue_field_field_extension_valuation (ResidueField W) := (ResidueField.map (restrict_algebra_map_to_valuation_subring W hb)).toAlgebra
  { V := W
    L := ResidueField W
    ρ := residue W
    surjective_cover := residue_surjective
    base := hb
    const := fun a => (ResidueField.map_residue (restrict_algebra_map_to_valuation_subring W hb) a).symm
    build_monic_poly := by
      obtain ⟨c, hc, c_in_span, z, hz, pred_trace⟩ := Γ.build_monic_poly
      let S : Subalgebra M'.O M'.K := { W.toSubring with algebraMap_mem' := hb }
      refine ⟨_, hch c hc, fun x hx => ?_, valuation_subring_hom Γ i W hW z, ?_,
        transcendental_preserved_under_residue Γ i W hW e he h_nat_degree_bound_3 hmax hb
          (fun a => ResidueField.map_residue _ a) z pred_trace⟩
      · refine Algebra.adjoin_le (S := S) ?_ hx
        rintro _ ⟨f, hf, rfl⟩
        exact (hW f).2 (c_in_span hf)
      · change i (AdjoinRoot.of _ z.1) = i (AdjoinRoot.of _ c.2)
        rw [hz] }

end section_start_25

theorem main_result_placeholder_assertion : prop_p_field_extension_valuation_3 := by
  intro _ intro_hypothesis_7 h_one_le_mul h_identity_fixes_period M Γ h h_nat_degree_bound_3 hirr
  obtain ⟨M', e, i, he, hr, hch⟩ := h_one_le_mul M h h_nat_degree_bound_3 hirr
  obtain ⟨_, _, _, ideal_ne_bot, _⟩ := intro_hypothesis_7 M.O M.F h h_nat_degree_bound_3 hirr
  have hmax : (IsLocalRing.maximalIdeal M.O).map
      ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) = IsLocalRing.maximalIdeal M'.O := by
    rw [← Ideal.map_map, ideal_ne_bot,
      ← IsLocalRing.maximalIdeal_comap (e : AdjoinRoot h →+* M'.O)]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  refine ⟨M'.K, inferInstance, i, fun W W' hW hW' => ?_⟩
  have hV := h_identity_fixes_period M' (transfer_valuation_structure Γ i W hW e he hr h_nat_degree_bound_3 hmax hch)
    (transfer_valuation_structure Γ i W' hW' e he hr h_nat_degree_bound_3 hmax hch)
  simpa only [transfer_valuation_structure] using hV

end bounded_height_framework.smooth_proper_integral_curve
