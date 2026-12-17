import Proofs.curve_morphism_compatibility
import Proofs.valuation_pullback_construction
import Proofs.bounded_approximation_2

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open CategoryTheory AlgebraicGeometry IntermediateField derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data smooth_proper_integral_curve.extended_curve_data.full_equivalence_data

namespace genus_zero_curve_iso
variable {E : Type} [Field E] [NumberField E]

theorem embed_option_sigma (b : verification_structure_A) {C : smooth_proper_integral_curve E} (g : C.genus_2 = 0) {W} (w : valuation_subring_bundle (C := C) W) (y : Fin 3 → C.pointed_stalk_hom)
    (hy : Function.Injective y) : ∃ v, Transcendental E v ∧ E⟮v⟯ = ⊤ ∧
      ∀ k, (W (y k).sequence_term).valuation (main_comparison v k) < 1 := by
  obtain ⟨u, f, hu, pole, -⟩ : ∃ (u : C.field) (f : Polynomial E), E⟮u⟯ = ⊤ ∧ u ∉ stalk_image_subring (y 2).sequence_term ∧ _ :=
    ((b.separable_polynomial_pair_statement_theorem E).1 ⟨C, y 2, ∅, by simp, by simp⟩).1.1 g
  replace pole := mt (w.mem _ _).2 pole
  have ne : ∀ j k, W (y j).sequence_term = W (y k).sequence_term → j = k := fun j k e => hy (w.centre _ _ (w.inj e))
  have val : ∀ k ≠ 2, ∃ a, (W (y k).sequence_term).valuation (u - algebraMap E _ a) < 1 := fun k hk => by
    have m : u ∈ W (y k).sequence_term := by_contra fun n =>
      hk (ne _ _ (unique_2 (adjoin_inverse_eq_top_valuation_pullback_construction hu) (w.base _) (w.base _) (not_mem_implies_inverse_valuation_lt_one n) (not_mem_implies_inverse_valuation_lt_one pole)))
    obtain ⟨a, ha⟩ := stalk_image_subring_reduction_compatibility (p := (y k).1) ((w.mem _ _).2 m)
    have m' := (w.mem _ _).2 (sub_mem m (w.base _ a))
    exact ⟨a, (w.lower_tail_sup m').2 fun h =>
      (((b.val_ring_axioms C.X).1 _).2.2 _ m').1 h (((b.curve_over_field_axiom_2 E C).2.2 (y k) u a).1 ha)⟩
  obtain ⟨α, hα⟩ := val 0 (by decide)
  obtain ⟨β, hβ⟩ := val 1 (by decide)
  have n : β - α ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    exact absurd (ne _ _ (unique_2 (adjoin_shift_eq_top hu β) (w.base _) (w.base _) hα hβ)) (by decide)
  have n' : algebraMap E C.field (β - α) ≠ 0 := (map_ne_zero _).2 n
  obtain ⟨v, frame_derivative_formula⟩ : ∃ v, v = (u - algebraMap E _ α) / algebraMap E _ (β - α) := ⟨_, rfl⟩
  have e : u = algebraMap E _ (β - α) * v + algebraMap E _ α := by
    rw [frame_derivative_formula, mul_div_cancel₀ _ n', sub_add_cancel]
  have v_not_in_seq : v ∉ W (y 2).sequence_term := fun h => pole (e ▸ add_mem (mul_mem (w.base _ _) h) (w.base _ _))
  refine ⟨v, fun h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨c, rfl⟩ := b.alg_lift E C v h
    exact v_not_in_seq (w.base _ _)
  · rw [eq_top_iff, ← hu, adjoin_simple_le_iff, e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E v))
      (IntermediateField.algebraMap_mem _ _)
  · fin_cases k
    · change (W (y 0).sequence_term).valuation v < 1
      rwa [frame_derivative_formula, map_div₀, val_algebraMap_eq_id (w.base _) n, div_one]
    · change (W (y 1).sequence_term).valuation (v - 1) < 1
      rwa [frame_derivative_formula, div_sub_one n', map_div₀, val_algebraMap_eq_id (w.base _) n, div_one, map_sub (algebraMap E _), sub_sub, add_sub_cancel]
    · exact not_mem_implies_inverse_valuation_lt_one v_not_in_seq

theorem lift_equiv_unique {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {u : K} {v : L}
    (unit_type_decidable : Transcendental F u) (total_variation_distance : Transcendental F v) (hu : F⟮u⟯ = ⊤) (frame_derivative_formula : F⟮v⟯ = ⊤) :
    ∃ e : K ≃ₐ[F] L, e u = v := by
  let a := ((RatFunc.algEquivOfTranscendental u unit_type_decidable).trans (equivOfEq hu)).trans topEquiv
  let c := ((RatFunc.algEquivOfTranscendental v total_variation_distance).trans (equivOfEq frame_derivative_formula)).trans topEquiv
  have ha : a RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u unit_type_decidable
  have hc : c RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v total_variation_distance
  exact ⟨a.symm.trans c, by rw [← hc, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq a).2 ha.symm]⟩

theorem equivalence_instance (b : verification_structure_A) (c : permutation_agreement_data) {C C' : smooth_proper_integral_curve E} (g : C.genus_2 = 0) (g' : C'.genus_2 = 0)
    (y : Fin 3 → C.pointed_stalk_hom) (y' : Fin 3 → C'.pointed_stalk_hom) (hy : Function.Injective y) (hy' : Function.Injective y') :
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom ∧ ∀ k, (y k).1 ≫ f.hom = (y' k).1 := by
  obtain ⟨W, w⟩ := full_equivalence_data.existence_valuation_subring_bundle b.tomain_structure C
  obtain ⟨W', w'⟩ := full_equivalence_data.existence_valuation_subring_bundle b.tomain_structure C'
  obtain ⟨v, t, top, h⟩ := embed_option_sigma b g w y hy
  obtain ⟨v', t', top', h'⟩ := embed_option_sigma b g' w' y' hy'
  obtain ⟨e, rfl⟩ := lift_equiv_unique t' t top' top
  obtain ⟨f, h₁, h₂⟩ := c E C C' e
  refine ⟨f, h₁, fun k => h₂ _ _ fun a => ?_⟩
  have eq : e (main_comparison v' k) = main_comparison (e v') k := by fin_cases k <;> simp [main_comparison]
  have : (W (y k).sequence_term).comap (e : C'.field →+* C.field) = W' (y' k).sequence_term := by
    refine unique_2 (test_elements_generate_top top' k) (fun a => ?_) (w'.base _) ?_ (h' k)
    · change e (algebraMap E _ a) ∈ W _
      rw [e.commutes]
      exact w.base _ _
    · rcases eq_or_ne (main_comparison v' k) 0 with z | z
      · rw [z, map_zero]
        exact one_pos
      · rw [← inv_inv (main_comparison v' k)]
        refine not_mem_implies_inverse_valuation_lt_one fun m => inverse_not_small_valuation (u := e (main_comparison v' k)⁻¹) (by simpa using z) m ?_
        rw [map_inv₀ e, inv_inv, eq]
        exact h k
  rw [w.mem, w'.mem, ← this]
  rfl

theorem change (b : verification_structure_A) (c : permutation_agreement_data) {F : Type} [Field F] [NumberField F] [Algebra F E] {C₀ : smooth_proper_integral_curve F}
    {C : smooth_proper_integral_curve E} (g₀ : C₀.genus_2 = 0) (g : C.genus_2 = 0) (y₀ : Fin 3 → C₀.pointed_stalk_hom) (y : Fin 3 → C.pointed_stalk_hom)
    (hy₀ : Function.Injective y₀) (hy : Function.Injective y) : ∃ p : C.X ⟶ C₀.X, scheme_pullback_condition p ∧
      p ⁻¹' (Set.range fun k => (y₀ k).sequence_term) = Set.range fun k => (y k).sequence_term := by
  obtain ⟨⟨C', p, hp⟩, H⟩ := b.base_change_compatibility_condition_holds F E C₀
  obtain ⟨g', e, he, -⟩ := H C' p hp
  obtain ⟨W, w⟩ := full_equivalence_data.existence_valuation_subring_bundle b.tomain_structure C₀
  have mk_valuation_data_entropy_decomposition_determinant : ∀ x, p (e x).sequence_term = x.sequence_term := fun x => (he x).ge rfl
  obtain ⟨f, h₁, h₂⟩ := equivalence_instance b c g (g'.trans g₀) y (e ∘ y₀) hy fun j k h =>
    hy₀ (w.centre _ _ (by rw [← mk_valuation_data_entropy_decomposition_determinant, ← mk_valuation_data_entropy_decomposition_determinant (y₀ k)]; exact congrArg (fun x : C'.pointed_stalk_hom => p x.sequence_term) h))
  have h₃ : ∀ k, f.hom (y k).sequence_term = (e (y₀ k)).sequence_term := fun k =>
    congrArg (fun q : Spec (.of E) ⟶ C'.X => q (IsLocalRing.closedPoint E)) (h₂ k)
  refine ⟨f.hom ≫ p, ?_, Set.ext fun x => exists_congr fun k => ⟨fun h => ?_, ?_⟩⟩
  · have : IsPullback f.hom C.hom C'.hom (𝟙 _) := .of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
    simpa [scheme_pullback_condition] using this.paste_horiz hp
  · refine f.hom.isOpenEmbedding.injective ((h₃ k).trans (Eq.symm ((he (y₀ k)).le ?_)))
    exact h.symm
  · rintro rfl
    exact ((congrArg p (h₃ k)).trans (mk_valuation_data_entropy_decomposition_determinant _)).symm

end genus_zero_curve_iso

theorem base_case_approximation_from_split (b : verification_structure_A) (c : permutation_agreement_data) (split : pair_extension_existence) (psi_fibre_iff : base_case_hypothesis_field_extension_valuation) : base_case_approximation_field_extension_valuation := by
  classical
  obtain ⟨Φ, s, composition_is_well_behaved, finite_set_of_pullbacks, algebra_presentation_from_quadratic, H⟩ := psi_fibre_iff
  obtain ⟨P₀, σ₀, t, i, g₀, hi, hz, -⟩ := H 2 (by norm_num) (by norm_num)
  have g₁ := (((b.base_change_compatibility_condition_holds _ _ P₀.C).2 _ _ σ₀.change).1).trans g₀
  have key : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), ∃ w, P.C.genus_2 = 0 → P.frame_degree = 3 →
      Φ.height_ratio_via_pullback s ![1] 1 3 P w := fun F _ _ P => by
    by_cases h : P.C.genus_2 = 0 ∧ P.frame_degree = 3
    swap
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨E, _, _, _, -, -, hσ⟩ := (split F P F).2
    rw [h.2] at hσ
    obtain ⟨σ⟩ := hσ
    obtain ⟨p, hp, hy⟩ := genus_zero_curve_iso.change b c g₁ ((((b.base_change_compatibility_condition_holds _ _ P.C).2 _ _ σ.change).1).trans h.1) σ₀.y σ.y
      σ₀.injective σ.injective
    obtain ⟨u, h₁, h₂⟩ := algebra_presentation_from_quadratic ((σ.x.1 ≫ p ≫ i) (IsLocalRing.closedPoint E))
    obtain ⟨a, ha⟩ := (b.point_eval_uniqueness _ E _ _ _).1.2 ⟨_, h₁⟩
    obtain ⟨a', ha'⟩ := (b.point_eval_uniqueness _ E _ _ _).1.2 ⟨_, h₂⟩
    refine ⟨_, fun _ _ => ⟨E, _, inferInstance, _, σ, _, p ≫ i, a, a', hp.paste_horiz hi, ?_, ha, ha', rfl⟩⟩
    rw [σ.divisor, ← hy, ← σ₀.divisor, ← hz]
    rfl
  choose h hh using key
  exact ⟨h, Φ, _, _, s, ![1], 1, 0, composition_is_well_behaved, finite_set_of_pullbacks, one_pos, algebra_presentation_from_quadratic, fun F _ _ P h₁ h₂ => ⟨_, hh F P h₁ h₂, by simp⟩⟩

theorem base_case_approximation_via_split_property (b : main_structure) (S : derivation_interpolation_data.valuation_subring_axioms) (split : pair_extension_existence) : base_case_approximation_field_extension_valuation :=
  base_case_approximation_from_split (pole_instance S b) (ring_homomorphism_preservation (pole_instance S b)) split (main_result_wrapper_modular_axioms_implications b S)

end bounded_height_framework.smooth_proper_integral_curve
