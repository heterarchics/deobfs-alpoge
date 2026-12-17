import Proofs.approximation_divisibility

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data
open approximation_divisibility_specialization

namespace derivation_valuation_bound

theorem argmax_index {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field L] (δ : Derivation A B B)
    (h : derivation_is_jacobian δ) (h' : derivation_formally_unramified δ) (U : ValuationSubring L) (ρ : B →+* L) (m : ∀ b, ρ b ∈ U) (a : B)
    (ha : ρ (δ a) ≠ 0) : ∃ u, ρ (δ u) ≠ 0 ∧ U.valuation (ρ u) ≤ U.valuation (ρ (δ u)) := by
  obtain ⟨_, P, -⟩ := h
  obtain ⟨n, u, hu, e⟩ := pole_instance.delta_image_ideal_3 A B δ P.toGenerators.finiteType h'
  have key : ∀ c, (∀ l, U.valuation (ρ (δ (u l))) ≤ c) → ∀ b ∈ Ideal.span (Set.range δ), U.valuation (ρ b) ≤ c := by
    intro c hc b hb
    rw [← e] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hc l
    | zero => simp
    | add x y _ _ p q => rw [map_add]; exact U.valuation.map_add_le p q
    | smul r x _ p =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (m r))).trans p
  have k := fun c hc => key c hc _ (Ideal.subset_span ⟨a, rfl⟩)
  cases isEmpty_or_nonempty (Fin n) with
  | inl i => exact (ha (by simpa using k 0 i.elim)).elim
  | inr i =>
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => U.valuation (ρ (δ (u l)))
    exact ⟨u l, fun z => ha (by simpa [z] using k _ hl), key _ hl _ (hu l)⟩

end derivation_valuation_bound

theorem condition_level_8_implies_mth_power_condition (h : condition_level_8_ultraproduct_valuation_hierarchy) : cone_bound_implication_chain := by
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.span_cone_pairing K L Φ d S
  obtain ⟨y, n⟩ := sequence_term S hU
  obtain ⟨ν, O, P, a, top, r⟩ := scaled_tuple_construction pole_instance f_is_additive (modular_form_implication_main pole_instance (formally_unramified_nonvanishing_from_modular_forms pole_instance) f_is_additive)
    Φ.togeometric_setup_structure
  obtain ⟨j, measurable_option_wrap⟩ := TopologicalSpace.Opens.mem_iSup.1 (top.ge (Set.mem_univ y))
  obtain ⟨-, sub, twisted_action_on_triple, alt⟩ := r j
  have mem_valuation_subring_2 := n.1.mem_open (O j).2 measurable_option_wrap
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (P j).B →+* L, ∀ s, stalk_eval_at_point S.q ((P j).ι s) (ρ s) := hom (P j).U (P j).mem (sub mem_valuation_subring_2)
  have ul := (pole_instance.val_ring_axioms Φ.X).2.2 (P j).U (P j).mem
  have m : ∀ b, ρ b ∈ U := fun b => ring_hom_maps_into_subfield (n.2 _ (ul b y (sub measurable_option_wrap)).1) (hρ b)
  have adjusted_weight := vanishing_at_product ((P j).unit y (sub measurable_option_wrap)) (denominator_inv (twisted_action_on_triple y measurable_option_wrap))
  obtain ⟨w, hw⟩ := ex (valuation_unit_if_both_le_one n.1 adjusted_weight).2.1
  have coordinate_condition_implies_unit_variable := vanishing_at_product (twisted_action_on_triple _ mem_valuation_subring_2) (((f_is_additive Φ.togeometric_setup_structure).2.2 _).2.2 S.off)
  rw [div_mul_cancel₀ _ (function_field_nonzero (f_is_additive _).1 _)] at coordinate_condition_implies_unit_variable
  have a0 := (nonzero_iff (hρ (a j))).2 coordinate_condition_implies_unit_variable
  have key : ∀ u, U.valuation (d (ρ u)) = U.valuation (ρ ((P j).δ u)) * U.valuation (ρ (a j)) * U.valuation (γ y) := by
    intro u
    rw [ratio_mod_p g n.1 (((P j).slope u).trans ?_) (hρ u) (mul (mul (hρ ((P j).δ u)) (hρ (a j))) hw) U, map_mul, map_mul,
      valuation_eq_one_from_data n adjusted_weight hw, mul_one]
    have := coordinate_condition_implies_unit_variable.1
    have := function_field_nonzero (f_is_additive Φ.togeometric_setup_structure).1 y
    have := (pole_instance.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation y).1
    congr 1
    rw [geometric_setup_structure.log_of_bounded]
    field_simp
  rcases alt with c | c
  · obtain ⟨b, hb⟩ := ((pole_instance.ratio_subalgebra_smooth Φ.togeometric_setup_field_extension_valuation).2.2 (P j).toreduction_problem_data _ (sub mem_valuation_subring_2)).1 S.smooth
    obtain ⟨u, u0, lie_subalgebra_from_embedding⟩ := derivation_valuation_bound.argmax_index (P j).δ (P j).derivation_is_jacobian_2 (P j).nodal U ρ m b
      ((nonzero_iff (hρ _)).2 ((ul _ _ (sub mem_valuation_subring_2)).2.2 hb))
    have k := key u
    rw [valuation_eq_one_from_data n (c y measurable_option_wrap) (hρ _), mul_one] at k
    have : ρ u ≠ 0 := fun z => by simp [z, u0, (g y n.1).1] at k
    refine ⟨γ y, ρ u, size g n, ?_⟩
    rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 (by simpa using this)), k, mul_comm]
    gcongr
  · refine ⟨γ y, ρ (a j), size g n, ?_⟩
    rw [map_div₀, key, valuation_eq_one_from_data n (c y measurable_option_wrap) (hρ _), one_mul, mul_div_cancel_left₀ _ (by simpa using a0)]

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
