import Proofs.approximation_divisibility

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data
open approximation_divisibility_specialization

namespace derivation_kernel_finite_generation

theorem finite_2 {X : Scheme.{0}} (b : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType b] (O : X.Opens) (h : IsAffineOpen O)
    {L : Type} [Field L] (ρ : Γ(X, O) →+* L) : ∃ s : Finset Γ(X, O), ∀ C : Subring L, (∀ q : ℚ, (q : L) ∈ C) →
      (∀ x ∈ s, ρ x ∈ C) → ∀ x, ρ x ∈ C := by
  have f : (b.appLE ⊤ O le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType b inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨O, h⟩ le_top
  let _ := (b.appLE ⊤ O le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := f.out
  refine ⟨s, fun C hq hC x => ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of ℚ), ⊤) (s : Set Γ(X, O)) := hs.ge trivial
  induction hx using Algebra.adjoin_induction with
  | mem x m => exact hC x m
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective r
    have := eq_ratCast ((ρ.comp (algebraMap Γ(Spec (.of ℚ), ⊤) Γ(X, O))).comp
      (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.toRingHom) q
    exact (show ρ _ = _ from this) ▸ hq q
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q

def psi_bot_comap {K L : Type} [Field K] [Field L] [Algebra K L] (d : Derivation K L L) : Subring L where
  carrier := {x | d x = 0}
  mul_mem' p q := by simp_all
  one_mem' := by simp
  add_mem' p q := by simp_all
  zero_mem' := by simp
  neg_mem' p := by simp_all

end derivation_kernel_finite_generation

theorem condition_level_nine_implies_genus_bound (h : condition_level_9) : genus_bound_with_ratios := by
  classical
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.span_cone_pairing K L Φ d S
  obtain ⟨y, n⟩ := sequence_term S hU
  obtain ⟨T, image_in_domain, subspace_family_trivial⟩ := (g y n.1).2.2.2
  have co := (f_is_additive Φ.togeometric_setup_structure).2.1
  have ul := pole_instance.val_ring_axioms Φ.X
  have ev : ∀ᶠ z in nhds y, regular_and_invertible z (Φ.log_of_bounded y / Φ.log_of_bounded z) ∧ ∀ f ∈ T, f ∈ stalk_image_subring z :=
    (co y).and ((eventually_all_finset T).2 fun f m => (ul.1 f).1.mem_nhds (image_in_domain f m))
  obtain ⟨_, ⟨O, choose_integral_root, rfl⟩, measurable_option_wrap, sub⟩ := Φ.X.isBasis_affineOpens.mem_nhds_iff.1 ev
  have isomorphism_property_O : genericPoint Φ.X ∈ O := ((genericPoint_spec Φ.X).specializes (Set.mem_univ _)).mem_open O.2 measurable_option_wrap
  have mem_valuation_subring_2 := n.1.mem_open O.2 measurable_option_wrap
  obtain ⟨ρ, hρ⟩ := hom O isomorphism_property_O mem_valuation_subring_2
  obtain ⟨s, hs⟩ := derivation_kernel_finite_generation.finite_2 (Φ.π ≫ Φ.b) O choose_integral_root ρ
  obtain ⟨-, sec, fr⟩ := pole_instance.sections' ℚ Φ.X (Φ.π ≫ Φ.b) O isomorphism_property_O
  have reg := fun a z m => (ul.2.2 O isomorphism_property_O a z m).1
  refine ⟨s.image ρ, γ y, ?_, ?_, fun U' r m => ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    exact ring_hom_maps_into_subfield (n.2 _ (reg a y measurable_option_wrap)) (hρ a)
  · by_contra! z
    have all : ∀ a, d (ρ a) = 0 := hs (derivation_kernel_finite_generation.psi_bot_comap d) (fun q => by
      rw [← map_ratCast (algebraMap K L)]; exact d.map_algebraMap _) fun x m => z _ (Finset.mem_image_of_mem _ m)
    obtain ⟨f, coeff_lift_surjective, e, sl, neg_units_bounded⟩ := exists_divisibility_and_unit S
    obtain ⟨f', hf⟩ := ex coeff_lift_surjective
    obtain ⟨e', he⟩ := ex neg_units_bounded.2.1
    obtain ⟨_, ⟨_, a, rfl⟩, a0, independent_2, _, b, matrix_dim⟩ := (fr choose_integral_root).1 _ mem_valuation_subring_2 f coeff_lift_surjective
    have h_gamma_weighted := (nonzero_iff (hρ a)).2 ⟨a0, reg a _ mem_valuation_subring_2, independent_2⟩
    have := all b
    rw [floor_div_unique (hρ b) (matrix_dim ▸ mul (hρ a) hf), d.leibniz, all, smul_zero, add_zero, smul_eq_mul] at this
    have k := (g _ specializes_rfl).2.2.1 f e f' e' sl hf he
    rw [(mul_eq_zero.1 this).resolve_left h_gamma_weighted, zero_pow Φ.pos.ne'] at k
    exact pow_ne_zero _ (mul_ne_zero ((nonzero_iff he).2 neg_units_bounded) (g _ specializes_rfl).1) k.symm
  · have val : ∀ f, (∀ z ∈ O, f ∈ stalk_image_subring z) → ∃ w ∈ U', stalk_eval_at_point S.q f w := fun f hf => by
      obtain ⟨_, a, rfl⟩ := (sec f).2 hf
      exact ⟨ρ a, hs U'.toSubring r (fun x interleave_sequences_transcendental_element_existence => m _ (Finset.mem_image_of_mem _ interleave_sequences_transcendental_element_existence)) a, hρ a⟩
    refine ⟨subspace_family_trivial U' fun f coeff_lift_surjective => val f fun z substitution_preserves_property => (sub substitution_preserves_property).2 f coeff_lift_surjective, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    have sl : ∀ z ∈ O, ∃ e ∈ stalk_image_subring z, Φ.power_condition (Φ.log_of_bounded y) (Φ.X.presheaf.germ O _ isomorphism_property_O a) e := fun z substitution_preserves_property => by
      obtain ⟨e, membership_predicate_from_set_family, pointwise_eq_of_set_family⟩ := (pole_instance.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation z).2.2.2 _ (reg a z substitution_preserves_property)
      refine ⟨_, mul_mem (mul_mem membership_predicate_from_set_family ((f_is_additive Φ.togeometric_setup_structure).2.2 z).1) (sub substitution_preserves_property).1.2.2, pointwise_eq_of_set_family.trans ?_⟩
      rw [inv_div, mul_assoc, div_mul_cancel₀ _ (function_field_nonzero co y), geometric_setup_structure.log_of_bounded, mul_assoc,
        mul_div_cancel₀ _ (function_field_nonzero (f_is_additive _).1 z)]
    obtain ⟨e, -, pointwise_eq_of_set_family⟩ := sl y measurable_option_wrap
    obtain ⟨w, complement_wrt_subalgebra_sup, hw⟩ := val e fun z substitution_preserves_property => by
      obtain ⟨e', membership_predicate_from_set_family, h_mem_9⟩ := sl z substitution_preserves_property
      rwa [mul_right_cancel₀ (function_field_nonzero co y) (smul_left_injective Φ.K Φ.ne (pointwise_eq_of_set_family.symm.trans h_mem_9))]
    rw [ratio_mod_p g n.1 pointwise_eq_of_set_family (hρ a) hw U']
    exact mul_le_of_le_one_left' ((U'.valuation_le_one_iff _).2 complement_wrt_subalgebra_sup)

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
