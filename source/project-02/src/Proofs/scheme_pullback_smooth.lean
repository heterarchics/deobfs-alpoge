import Proofs.derivation_pushout_quotient
import Proofs.spec_integral_lifting
import Proofs.flat_preimmersion_stalk

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential smooth_proper_integral_curve TopologicalSpace Limits
open scoped TensorProduct
namespace section_conclusion

theorem kaehler_differential_smul_height_kahler_differential_bounds {E K : Type} [Field E] [Field K] [Algebra E K] (m : ℕ) (c : K) (ω : Ω[K⁄E]) :
    omega_tprod E m (c • ω) = c ^ m • omega_tprod E m ω := by
  simpa [omega_tprod] using (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => c) fun _ => ω

variable {E A : Type} [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E]
  {C : smooth_proper_integral_curve E} [Algebra A C.field] [IsScalarTower A E C.field] {𝒳 : Scheme.{0}}
  {f : 𝒳 ⟶ Spec (.of A)} {i : C.X ⟶ 𝒳}

theorem cone_generator_existence (extended_scheme_structure_instance : large_curve_properties_bundle) (hI : Integral) (hC : graded_commutator_formula) (hM : full_reduction_structure_axioms C f i) : ∃ (_ : IsIntegral 𝒳)
    (e : 𝒳.functionField ≃+* C.field), i (genericPoint C.X) = genericPoint 𝒳 ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = restrict_embedding_to_smaller_subalgebra C i U h a) ∧
    (∀ U δ h, good_parametrization_structure f U δ → ∃ ϑ, ∀ a, D E C.field (restrict_embedding_to_smaller_subalgebra C i U h a) = restrict_embedding_to_smaller_subalgebra C i U h (δ a) • ϑ) ∧
    (∀ U h ϑ n, monic_root_nondeg_deriv C f i U h ϑ → omega_tprod E n ϑ ≠ 0) ∧
    ∀ U h ϑ U' h' threshold_val y, monic_root_nondeg_deriv C f i U h ϑ → monic_root_nondeg_deriv C f i U' h' threshold_val → y ∈ U → y ∈ U' →
      ∃ c, regular_and_invertible y c ∧ ϑ = e c • threshold_val := by
  obtain ⟨_, e, hg, hc, hr, -⟩ := hI E A C 𝒳 f i hM
  have hf := (extended_scheme_structure_instance.feasible_set_def E C).1.1
  obtain ⟨-, ⟨t, ht⟩, hb⟩ := extended_scheme_structure_instance.separating_polynomial_def E C.field hf
  replace hb := hb t ht
  have kill : ∀ r : Base f, D E C.field (e (algebraMap (Base f) 𝒳.functionField r)) = 0 := fun r => by
    obtain ⟨x, y, hxy⟩ := main_result_193.base_element_as_fraction f r
    rw [hxy, map_div₀, hc, hc, IsScalarTower.algebraMap_apply A E C.field, IsScalarTower.algebraMap_apply A E C.field,
      ← map_div₀, Derivation.map_algebraMap]
  obtain ⟨L, L1, L2⟩ : ∃ L : Ω[𝒳.functionField⁄Base f] → Ω[C.field⁄E], (∀ u, L (D _ _ u) = D E _ (e u)) ∧
      ∀ (c : 𝒳.functionField) θ, L (c • θ) = e c • L θ := by
    let lift_affine_point : Module 𝒳.functionField Ω[C.field⁄E] := Module.compHom _ e.toRingHom
    let power_bound_formula : Module (Base f) Ω[C.field⁄E] := Module.compHom _ (e.toRingHom.comp (algebraMap _ _))
    have : IsScalarTower (Base f) 𝒳.functionField Ω[C.field⁄E] := ⟨fun a b m => by
      show e (a • b) • m = e (algebraMap _ _ a) • (e b • m)
      rw [Algebra.smul_def, map_mul, mul_smul]⟩
    let D' : Derivation (Base f) 𝒳.functionField Ω[C.field⁄E] := Derivation.mk'
      { toFun := fun u => D E _ (e u)
        map_add' := fun a b => by simp
        map_smul' := fun r u => by
          show D E _ (e (r • u)) = e (algebraMap _ _ r) • D E _ (e u)
          rw [Algebra.smul_def, map_mul, Derivation.leibniz, kill, smul_zero, add_zero] }
      fun a b => by
        show D E _ (e (a * b)) = e a • D E _ (e b) + e b • D E _ (e a)
        rw [map_mul, Derivation.leibniz]
    exact ⟨D'.liftKaehlerDifferential, D'.liftKaehlerDifferential_comp_D, fun c θ => map_smul _ c θ⟩
  have height_of_finite_family_nonneg : D E C.field t ≠ 0 := fun h => one_ne_zero (hb.1 (show (1 : C.field) • _ = (0 : C.field) • _ by simp [h]))
  have hex : ∀ U h, IsAffineOpen U → ∃ a, D E C.field (restrict_embedding_to_smaller_subalgebra C i U h a) ≠ 0 := fun U h hU => by
    by_contra! hn
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    have : Nonempty U := ⟨⟨_, g⟩⟩
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm t)
    have hpq' : (𝒳.presheaf.germ U _ g p : 𝒳.functionField) / 𝒳.presheaf.germ U _ g q = e.symm t := hpq
    apply height_of_finite_family_nonneg
    rw [← e.apply_symm_apply t, ← hpq', map_div₀, hr U g h, hr U g h, Derivation.leibniz_div, hn, hn, smul_zero,
      smul_zero, sub_self, smul_zero]
  have h1 : ∀ U δ h, good_parametrization_structure f U δ → ∃ θ, derivation_condition_on_open f U θ ∧
      ∀ a, D E C.field (restrict_embedding_to_smaller_subalgebra C i U h a) = restrict_embedding_to_smaller_subalgebra C i U h (δ a) • L θ := fun U δ h hδ => by
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨θ, hθ, H⟩ := main_result_193.germ_scaling_factor U extended_scheme_structure_instance.cramer f g hδ
    exact ⟨θ, hθ, fun a => by rw [← hr U g h, ← hr U g h, ← L1, H, L2]⟩
  have h2 : ∀ U h ϑ, monic_root_nondeg_deriv C f i U h ϑ → ϑ ≠ 0 ∧ ∃ θ, derivation_condition_on_open f U θ ∧ ϑ = L θ := by
    rintro U h ϑ ⟨δ, hδ, h_threshold_pos⟩
    obtain ⟨θ, hθ, H⟩ := h1 U δ h hδ
    obtain ⟨-, -, hU, -⟩ := hδ
    obtain ⟨a, ha⟩ := hex U h hU
    rw [h_threshold_pos] at ha
    exact ⟨right_ne_zero_of_smul ha, θ, hθ, smul_right_injective _ (left_ne_zero_of_smul ha) ((h_threshold_pos a).symm.trans (H a))⟩
  refine ⟨‹_›, e, hg, hr, fun U δ h hδ => ?_, fun U h ϑ n h_threshold_pos h0 => ?_, fun U h ϑ U' h' threshold_val y h_threshold_pos h_eval_split_def hy hy' => ?_⟩
  · obtain ⟨θ, -, H⟩ := h1 U δ h hδ
    exact ⟨_, H⟩
  · obtain ⟨s, rfl⟩ := hb.2 ϑ
    refine pow_ne_zero n (left_ne_zero_of_smul (h2 _ _ _ h_threshold_pos).1) ((extended_scheme_structure_instance.powers E C.field hf t n ht).1.1 ?_)
    exact ((kaehler_differential_smul_height_kahler_differential_bounds n s _).symm.trans h0).trans (zero_smul _ _).symm
  · obtain ⟨-, θ, hθ, rfl⟩ := h2 _ _ _ h_threshold_pos
    obtain ⟨-, θ', h_theta_2, rfl⟩ := h2 _ _ _ h_eval_split_def
    obtain ⟨c, h3, rfl⟩ := hC _ 𝒳 f U U' θ θ' y hθ h_theta_2 hy hy' ⟨e.symm t, fun h0 => height_of_finite_family_nonneg (by
      rw [← e.apply_symm_apply t, ← L1, h0, ← zero_smul 𝒳.functionField 0, L2, map_zero, zero_smul])⟩
    exact ⟨c, h3, L2 _ _⟩

theorem membership_iff_integrality {𝒳 : Scheme.{0}} [IsIntegral 𝒳] {y : 𝒳} {a c : 𝒳.functionField} (hc : regular_and_invertible y c) (n : ℕ) :
    regular_and_invertible y (a * c ^ n) ↔ regular_and_invertible y a := by
  have mul : ∀ {a c : 𝒳.functionField}, regular_and_invertible y c → regular_and_invertible y a → regular_and_invertible y (a * c ^ n) := fun hc ha =>
    ⟨mul_ne_zero ha.1 (pow_ne_zero n hc.1), mul_mem ha.2.1 (pow_mem hc.2.1 n), by
      rw [mul_inv, ← inv_pow]; exact mul_mem ha.2.2 (pow_mem hc.2.2 n)⟩
  refine ⟨fun h => ?_, mul hc⟩
  have := mul (c := c⁻¹) ⟨inv_ne_zero hc.1, hc.2.2, by rw [inv_inv]; exact hc.2.1⟩ h
  rwa [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n hc.1)] at this

theorem upper_range_set_is_closed (extended_scheme_structure_instance : large_curve_properties_bundle) (hI : Integral) (hC : graded_commutator_formula) {R : Type} [CommRing R] [Algebra R E] [Algebra R A]
    {𝒵 : Scheme.{0}} {s : 𝒵 ⟶ Spec (.of R)} {p : 𝒳 ⟶ 𝒵} (H : IsPullback p f s (spec (algebraMap R A)))
    (H' : IsPullback i C.hom f (spec (algebraMap A E))) (hS : patching_data_valuation_ring_core C s (i ≫ p)) : patching_data_valuation_ring_core C f i := by
  obtain ⟨hM, hS⟩ := hS
  have : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) H.flip inferInstance
  have hM' : full_reduction_structure_axioms C f i := ⟨H', MorphismProperty.of_isPullback (P := @IsProper) H hM.proper,
    MorphismProperty.of_isPullback (P := @Flat) H hM.flat,
    MorphismProperty.of_isPullback (P := @GeometricallyReduced) H hM.reduced, fun y => by
      obtain ⟨U, δ, hy, hδ⟩ := hM.nodes (p y)
      obtain ⟨δ', h_delta_prime_bound, -⟩ := local_deriv_bound extended_scheme_structure_instance.jacobian_presentation H hδ
      exact ⟨_, δ', hy, h_delta_prime_bound⟩⟩
  obtain ⟨_, e, hg, hr, h1, h2, h3⟩ := cone_generator_existence extended_scheme_structure_instance hI hC hM'
  refine ⟨hM', fun y => ?_⟩
  obtain ⟨n, hn, ω, W, hy, hW, hω⟩ := hS (p y)
  refine ⟨n, hn, ω, p ⁻¹ᵁ W, hy, hW.preimage p, fun U h ϑ h_threshold_pos => ?_⟩
  have g : genericPoint 𝒳 ∈ U := hg ▸ h
  have key : ∀ z ∈ U, ∃ φ, ω = e φ • omega_tprod E n ϑ ∧ φ ∈ stalk_image_subring z ∧ (regular_and_invertible z φ ↔ p z ∈ W) := fun z hz => by
    obtain ⟨V, δ, hzV, hδ⟩ := hM.nodes (p z)
    obtain ⟨δ', h_delta_prime_bound, e1⟩ := local_deriv_bound extended_scheme_structure_instance.jacobian_presentation H hδ
    have g' : genericPoint 𝒳 ∈ p ⁻¹ᵁ V :=
      ((genericPoint_spec 𝒳).mem_open_set_iff (p ⁻¹ᵁ V).isOpen).mpr ⟨z, trivial, hzV⟩
    have h' : genericPoint C.X ∈ i ⁻¹ᵁ p ⁻¹ᵁ V := by
      change i (genericPoint C.X) ∈ p ⁻¹ᵁ V
      rwa [hg]
    obtain ⟨threshold_val, e2⟩ := h1 _ δ' h' h_delta_prime_bound
    have eval_one_neg_three_sum_twelve : ∀ a, restrict_embedding_to_smaller_subalgebra C (i ≫ p) V h' a = restrict_embedding_to_smaller_subalgebra C i (p ⁻¹ᵁ V) h' (p.app V a) := fun _ => rfl
    obtain ⟨a, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq⟩ := hω V h' threshold_val ⟨δ, hδ, fun a => by rw [eval_one_neg_three_sum_twelve, eval_one_neg_three_sum_twelve, e2, e1]⟩
    obtain ⟨c, hc, rfl⟩ := h3 _ h' threshold_val U h ϑ z ⟨δ', h_delta_prime_bound, e2⟩ h_threshold_pos hzV hz
    have eval_zero_neg_poly_eq_three_t_minus_one_sq := (extended_scheme_structure_instance.function_field_stalk_valuation 𝒳).2.2 _ g' (p.app V a) z hzV
    refine ⟨(𝒳.presheaf.germ _ _ g' (p.app V a) : 𝒳.functionField) * c ^ n, ?_, mul_mem eval_zero_neg_poly_eq_three_t_minus_one_sq.1 (pow_mem hc.2.1 n), ?_⟩
    · rw [eval_one_plus_three_sum_twelve, eval_one_neg_three_sum_twelve, kaehler_differential_smul_height_kahler_differential_bounds, smul_smul, map_mul, map_pow, hr _ g' h']
    · rw [membership_iff_integrality hc, eval_zero_neg_poly_eq_three_t_minus_one_sq.2, ← Scheme.preimage_basicOpen, ← eval_zero_neg_poly_eq_t_minus_three_sq]
      exact and_iff_right hzV
  obtain ⟨φ, hφ, -⟩ := key _ g
  replace key : ∀ z ∈ U, φ ∈ stalk_image_subring z ∧ (regular_and_invertible z φ ↔ p z ∈ W) := fun z hz => by
    obtain ⟨φ', e1, e2⟩ := key z hz
    rwa [e.injective (smul_left_injective _ (h2 U h ϑ n h_threshold_pos) (hφ.symm.trans e1))]
  obtain ⟨_, a, rfl⟩ := ((extended_scheme_structure_instance.sections A 𝒳 f U g).2.1 φ).mpr fun z hz => (key z hz).1
  refine ⟨a, by rw [hφ, hr U g h], ?_⟩
  ext z
  change z ∈ U ∧ p z ∈ W ↔ z ∈ 𝒳.basicOpen a
  refine (and_congr_right fun hz => ?_).trans (and_iff_right_of_imp fun h => 𝒳.basicOpen_le a h)
  rw [← (key z hz).2, ((extended_scheme_structure_instance.function_field_stalk_valuation 𝒳).2.2 U g a z hz).2]

theorem count_in_N {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) {𝒳 𝒵 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of A)}
    {s : 𝒵 ⟶ Spec (.of R)} {p : 𝒳 ⟶ 𝒵} (H : IsPullback p f s (spec φ)) (P : Ideal R) [P.IsPrime] (Q : Ideal A)
    [Q.IsPrime] (h1 : Q.comap φ = P) (h2 : (Q ^ 2).comap φ = P ^ 2) :
    ∃ e : closed_point_data s P ↪ closed_point_data f Q, ∀ q, (e q).1.2 = q.1.2 := by
  obtain ⟨ι, hι⟩ := spec_map_residue_field_lifting.option_elim_to_sum P ((algebraMap A (AlgebraicClosure Q.ResidueField)).comp φ) (by
    rw [← h1, ← RingHom.comap_ker, IsScalarTower.algebraMap_eq A Q.ResidueField,
      RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField])
  have := spec_map_residue_field_lifting.spec_map_is_epi ι
  have key : ∀ q : closed_point_data s P, ∃ q' : closed_point_data f Q, q'.1.1 ≫ p = spec ι ≫ q.1.1 ∧ q'.1.2 = q.1.2 := by
    rintro ⟨⟨q, m⟩, hq, π, h3, h4, h5⟩
    have w : (spec ι ≫ q) ≫ s = spec (algebraMap A _) ≫ spec φ := by
      rw [Category.assoc, hq, ← Spec.map_comp, ← Spec.map_comp]
      exact congr(Spec.map (CommRingCat.ofHom $hι))
    refine ⟨⟨(H.lift _ _ w, m), H.lift_snd _ _ _, φ π, h1.ge h3, fun h => h4 (h2.le h), ?_⟩, H.lift_fst _ _ _, rfl⟩
    rw [← map_pow]
    refine pair_index_to_nat φ _ H _ ?_
    have : p (H.lift _ _ w (IsLocalRing.closedPoint _)) = derivation_interpolation_data.derivative_region q :=
      (congr(derivation_interpolation_data.derivative_region $(H.lift_fst _ _ w))).trans (spec_map_residue_field_lifting.spec_map_composition_invariant ι q)
    exact this ▸ h5
  choose e he coroot_commutes_with_other_e using key
  refine ⟨⟨e, fun q q' h => Subtype.ext (Prod.ext ?_ ?_)⟩, coroot_commutes_with_other_e⟩
  · rw [← cancel_epi (spec ι), ← he, ← he, h]
  · rw [← coroot_commutes_with_other_e, ← coroot_commutes_with_other_e, h]

end section_conclusion
open section_conclusion

theorem section_conclusion : implication_integral_to_extended_scheme_height_properties_4 := by
  intro extended_scheme_structure_instance hI _ hC E _ _ C 𝒳 f i l hS
  suffices ∀ O : ValuationSubring E, l.valuationSubringAtPrime E = O → ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of O))
      (j : C.X ⟶ 𝒴) (e : closed_point_data f l.asIdeal ↪ closed_point_data g (IsLocalRing.maximalIdeal _)), patching_data_valuation_ring_core C g j ∧
        ∀ q, (e q).1.2 = q.1.2 from this _ l.valuationSubringAtPrime_eq_valuationSubring
  rintro _ rfl
  have H := IsPullback.of_hasPullback f (spec (algebraMap (𝓞 E) (l.valuationSubringAtPrime E)))
  have F := hS.1.fibre
  rw [IsScalarTower.algebraMap_eq (𝓞 E) (l.valuationSubringAtPrime E) E, CommRingCat.ofHom_comp, Spec.map_comp] at F
  have := l.isMaximal
  obtain ⟨e, he⟩ := section_conclusion.count_in_N _ H l.asIdeal (IsLocalRing.maximalIdeal _) (IsLocalization.AtPrime.under_maximalIdeal _ _)
    (IsLocalization.AtPrime.under_maximalIdeal_pow _ _ 2)
  exact ⟨_, _, _, e, upper_range_set_is_closed extended_scheme_structure_instance hI hC H (F.of_right' H) (by rw [H.lift_fst]; exact hS), he⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
