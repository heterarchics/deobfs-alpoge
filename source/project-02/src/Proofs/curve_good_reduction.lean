import Proofs.no_counterexample_height
import Proofs.subalgebra_height_conjecture
import Proofs.height_bound_polynomials
import Proofs.finite_place_log_bound
import Proofs.height_bound_field_extension
import Proofs.field_valuation_structure

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 height_bound_conjectures_2.Field height_bound_conjectures_2.mordell_heights_and_laurent_derivatives integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle Module NumberField IsDedekindDomain
open scoped LaurentSeries

variable {F : Type} [Field F] [NumberField F]

theorem eq_log_abs_norm_sum (S : Finset (FinitePlace F)) : sum_log_abs_norm_places (S : Set (FinitePlace F)) =
    ∑ l ∈ S.map FinitePlace.equivHeightOneSpectrum.toEmbedding, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [sum_log_abs_norm_places, finsum_mem_coe_finset, Finset.sum_map]
  rfl

theorem constructible_set_conclusion_bundle.condition_on_complement_places (T : constructible_set_conclusion_bundle) (C : smooth_proper_integral_curve F) (S : Finset (FinitePlace F)) :
    C.good_outside_finset (S.map FinitePlace.equivHeightOneSpectrum.toEmbedding) ↔
      ∀ w ∉ S, local_growth_realization C.field C.genus_2 w.1 := by
  refine (FinitePlace.equivHeightOneSpectrum.forall_congr fun w => imp_congr ?_ ?_).symm
  · exact not_congr (Finset.mem_map' FinitePlace.equivHeightOneSpectrum.toEmbedding).symm
  exact (T.finite_place_correspondence_property F C w _ fun a => by simpa using T.valuation_subring_from_embedding_valuation_ring_integral_closure F w.maximalIdeal a).symm

theorem constructible_set_conclusion_bundle.admissible_extension_algHom (T : constructible_set_conclusion_bundle) (back : herbrand_dimension_formula_2.number_field_construction) {g : ℕ} (pos : 0 < g) {A : Subalgebra F F⸨X⸩}
    (h : smooth_subalgebra_with_pole_count g A) : ∃ (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) (j : C.field →ₐ[F] F⸨X⸩), C.genus_2 = g ∧
      place_order_condition x j ∧ valuation_adjoin_subalgebra j = A ∧ ∀ w : FinitePlace F, height_bounds_product_formula g A w.1 → local_growth_realization C.field g w.1 := by
  obtain ⟨K, _, _, j, gen, ⟨t, ht⟩, rfl, red⟩ := back F g A pos h
  obtain ⟨C, ⟨e⟩⟩ := T.curve_existence_property F K (((T.herbrand_rank_characterization_field_extension_valuation_3 F K).1 g).1 gen).1
  obtain ⟨up, h_row_op_invariance, off⟩ := T.transport F _ K e g
  obtain ⟨x, hx⟩ := (T.rational_map_parametrization_property F C).2.1 (j.comp (e : _ →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
  refine ⟨C, x, _, ?_, hx, off j, fun w hw => h_row_op_invariance _ (red w hw)⟩
  exact (((T.herbrand_rank_characterization_field_extension_valuation_3 F _).1 _).1 (T.feasible_set_def F C).2.2.1).2.symm.trans (((T.herbrand_rank_characterization_field_extension_valuation_3 F _).1 g).1 (up gen)).2

theorem implies_field_extension_valuation_8 (T : constructible_set_conclusion_bundle) (back : herbrand_dimension_formula_2.number_field_construction) {g r : ℕ} {a b B : ℝ} (pos : 0 < g)
    (h : height_bound_property_field_extension_valuation g r a b B) : bounded_degree_bound_property_mordell_heights_and_laurent_derivatives g r a b B := by
  intro F E _ _ _ _ _ hr A S def_X good m hm
  obtain ⟨C, x, j, rfl, hx, rfl, red⟩ := T.admissible_extension_algHom back pos def_X
  exact eq_log_abs_norm_sum S ▸ h F E C x j _ hr rfl hx ((T.condition_on_complement_places C S).2 fun w hw => red w (good w hw)) m hm

theorem implies_with_adjusted_bound (T : constructible_set_conclusion_bundle) (conjunction_2 : extended_scheme_height_properties) {g r : ℕ} {a b B : ℝ} (pos : 0 < g) (h0 : 0 ≤ a)
    (h : bounded_degree_bound_property_mordell_heights_and_laurent_derivatives g r a b B) : height_bound_property_field_extension_valuation g r a b (B + a * (r * small g)) := by
  classical
  rintro F E _ _ _ _ _ C x j S hr rfl hx good m hm η θ h₁ h₂ h₃
  obtain ⟨S, rfl⟩ := FinitePlace.equivHeightOneSpectrum.finsetCongr.surjective S
  obtain ⟨def_X, reduce⟩ := conjunction_2 F _ _ j pos (T.feasible_set_def F C).2.2.1 hx.1
  have hpos : 0 < small C.genus_2 := by unfold small; positivity
  have hT : {w : FinitePlace F | w (small C.genus_2) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hpos.ne')
  refine (h F E hr _ (S ∪ hT.toFinset) def_X (fun w hw => ?_) m hm η θ h₁ h₂ h₃).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact reduce w (not_not.mp hw.2) ((T.condition_on_complement_places C S).1 good w hw.1)
  have hu := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    S.finite_toSet hT
  have hi : 0 ≤ sum_log_abs_norm_places (S ∩ {w : FinitePlace F | w (small C.genus_2) ≠ 1}) :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hb := adelic_transcendence_setup.finite_place_bound.sum_log_bound_finite_places (small C.genus_2) hpos hT
  have hl : (finrank ℚ F : ℝ) * Real.log (small C.genus_2) ≤ r * small C.genus_2 :=
    mul_le_mul (Nat.cast_le.mpr hr) (Real.log_le_self (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  rw [Equiv.finsetCongr_apply, ← eq_log_abs_norm_sum, Finset.coe_union, Set.Finite.coe_toFinset]
  unfold sum_log_abs_norm_places at hi hb ⊢
  nlinarith

theorem height_bound_triple_conclusion (T : constructible_set_conclusion_bundle) (back : herbrand_dimension_formula_2.number_field_construction) (h : no_counterexample_odd_gcd ∧ no_counterexample_general) : adelic_transcendence_setup :=
  ⟨fun n pos a ha b B hB => h.1 n pos a ha b B
      (implies_field_extension_valuation_8 T back (by have := Nat.gcd_le_left 4 pos; omega) hB),
    fun g r two hr b hb a B hB => h.2 g r two hr b hb a B (implies_field_extension_valuation_8 T back (by omega) hB)⟩

theorem good_and_implies (T : constructible_set_conclusion_bundle) (back : herbrand_dimension_formula_2.number_field_construction) (good : finitely_many_exceptional_places) (h : height_bound_conjectures_2.graded_index_type) : graded_index_type := by
  intro F _ _ g pos
  obtain ⟨A, -, -, def_X, -⟩ := h F g pos
  obtain ⟨C, x, j, rfl, -, -, red⟩ := T.admissible_extension_algHom back pos def_X
  exact ⟨C, _, rfl, ⟨x⟩, (T.condition_on_complement_places C (good F _ A pos def_X).toFinset).2 fun w hw => red w (by simpa using hw)⟩

end bounded_height_framework.smooth_proper_integral_curve
