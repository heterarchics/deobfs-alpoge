import Proofs.valuation_ring_axiom_levels

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open CategoryTheory AlgebraicGeometry smooth_proper_integral_curve

namespace integral_element_division_lemmas

theorem property_closed_under_division {L : Type} [Field L] {C : Subring L} {x y : L} (h : is_unit_in_subring_valuation_ring_axioms C x) (h' : is_unit_in_subring_valuation_ring_axioms C y) :
    is_unit_in_subring_valuation_ring_axioms C (x / y) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem combined_field_map (h : condition_level_9_with_descend) {m : ℕ} (σ : derivation_setup m) : ∃ Φ : presentation_data_field_extension_valuation, ∀ (F : Type) [Field F] (P : Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (τ : P.matrix_split_data E m),
    σ.compatibility_condition_extension_data_boundedness E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = stalk_image_subring (τ.y j).sequence_term} →
      ∃ w, Φ.height_ratio_via_pullback Φ.s Φ.r Φ.k m P w := by
  obtain ⟨S⟩ := h.nonempty_structure σ.K σ.L m σ.Q σ.d 16 σ.A
  have con : GeometricallyConnected S.π := h.geo_connected σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨θ, c, l, hθ, local_deriv_bound, hc⟩ := h.diff_form_trivialization σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨Z, z, f, hz, cylinder_indicator, eqn, hf, supp⟩ := h.closed_etale_cover σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨composition_is_well_behaved, n, n', s, r, algebra_presentation_from_quadratic⟩ := h.bounded_factorization_property σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) l
    (fun y => c y / f y) fun j hj b χ hχ y hy => by
      have := property_closed_under_division (hc j hj b χ hχ y hy) (hf j hj b χ hχ y hy)
      rwa [one_mul, div_div_div_comm, mul_div_assoc, ← map_div₀, div_div] at this
  refine ⟨⟨⟨⟨S.X.X, S.T.X, S.π, S.T.b, θ, hθ, c, local_deriv_bound⟩, Z, z, f, eqn⟩, n, n', s, r, 16, composition_is_well_behaved, by norm_num, algebra_presentation_from_quadratic⟩, ?_⟩
  rintro F _ P E _ _ _ τ ⟨φ⟩
  obtain ⟨t, i, sq, hi⟩ := h.h_val_ring_axioms σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) σ.j σ.mem E τ.C _ f φ hf
  obtain ⟨u, hu, hu'⟩ := algebra_presentation_from_quadratic ((τ.x.1 ≫ i) (IsLocalRing.closedPoint E))
  obtain ⟨a, ha⟩ := (derivation_interpolation_data.extend_nnreal_function.evaluation_uniqueness_2 _ E _ (τ.x.1 ≫ i) s).1.2 ⟨_, hu⟩
  obtain ⟨b, hb⟩ := (derivation_interpolation_data.extend_nnreal_function.evaluation_uniqueness_2 _ E _ (τ.x.1 ≫ i) r).1.2 ⟨_, hu'⟩
  refine ⟨_, E, _, inferInstance, _, τ, t, i, a, b, sq, ?_, ha, hb, rfl⟩
  obtain ⟨-, e, he⟩ := main_construction.valuation_local_props E τ.C
  rw [τ.divisor]
  refine Set.ext fun p => ((supp _).trans (hi p)).trans ⟨?_, ?_⟩
  · rintro ⟨O, ⟨j, hj⟩, hO⟩
    exact ⟨j, e.injective (Subtype.ext (ValuationSubring.toSubring_injective
      ((he _).1.trans (hj.symm.trans (hO.trans (he _).1.symm)))))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(e _).1, ⟨j, (he _).1⟩, (he _).1⟩

end integral_element_division_lemmas

theorem main_result_from_hypothesis_valuation_ring_axioms_3 (h : condition_level_9_with_descend) : smooth_proper_integral_curve.distance_completeness := by
  intro g m hyp
  obtain ⟨N, σ, hσ⟩ := h.lifted_polynomial g m hyp
  choose Φ hΦ using fun i => integral_element_division_lemmas.combined_field_map h (σ i)
  refine ⟨N, Φ, fun F _ _ P hg hm => ?_⟩
  obtain ⟨M, _, _, _, y, e, inj, H⟩ := h.descend F P m hm
  obtain ⟨i, hi⟩ := hσ M y (e.trans hg) inj
  obtain ⟨E, _, _, _, τ, hτ⟩ := H _ hi
  exact ⟨i, hΦ i F P E τ hτ⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
