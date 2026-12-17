import Proofs.etale_sheaf_criterion

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Polynomial CategoryTheory AlgebraicGeometry smooth_proper_integral_curve
open scoped Polynomial.Bivariate

namespace valuation_ideal_etale_sheaf
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem subring_eq_implies_iso (M : proper_integral_group_object_etale_derivations_galois_spectrum L) {U : M.X.Opens} {A : Subring L} (h : M.good_parametrization_structure U A) : ∃ e : Γ(M.X, U) ≃+* A,
    ∀ a, (e a).1 = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A fun a =>
    h.2.2.1.le ⟨_, ⟨_, a, rfl⟩, rfl⟩) ⟨fun a b e => germ_injective_of_isIntegral M.X _ h.2.1
      (M.ι.injective (congrArg Subtype.val e)), fun x => ?_⟩, fun _ => rfl⟩
  obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := h.2.2.1.ge x.2
  exact ⟨a, Subtype.ext e⟩

theorem val_poly_in_subring {C : Subring L} {x y : L} (hx : x ∈ C) (hy : y ∈ C) {p : K[X][Y]}
    (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C) : aevalAeval x y p ∈ C := by
  rw [p.as_sum_range_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  exact mul_mem (sum_mem fun j _ => by rw [Algebra.smul_def]; exact mul_mem (hp i j) (pow_mem hx j)) (pow_mem hy i)

variable {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L} {k : ℕ} {A : extended_polynomial_valuation_conditions Q d k} (S : lifting_data_valuation_ring_axioms A)

theorem exists_open_covering_element [CharZero K] (h : graded_localization_algebra) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool} {c : reduction_problem_data K L m}
    (hc : c ∈ (A.Δ j).torsor_construction b) : ∃ O ≤ S.U j b, S.X.good_parametrization_structure O (c.ring (witt_bilinear_form A.ρ j)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨e, g, z, u, -⟩ := (A.good j hj).local_deriv_bound b c hc
  have φ : c.φ ∈ (A.Δ j).ring (witt_bilinear_form A.ρ j) b := e ▸ ((A.good j hj).mem b).2
  obtain ⟨O, le, hO⟩ := ((h L).2 S.X).1 _ _ ((S.local_deriv_bound j hj).2.1 b) (c.val c.h)
    (val_poly_in_subring φ z fun i i' => algebra_map_mem_gen (g.coeff i i').2) g.ne
  refine ⟨O, le, ?_⟩
  convert hO using 1
  refine le_antisymm (gen_le_iff.2 ⟨fun a ha => Subring.subset_closure (.inr (algebra_map_mem_gen ha)), ?_⟩)
    (Subring.closure_le.2 (Set.insert_subset (mem_gen_of_mem_set (by simp))
      (gen_le_iff.2 ⟨fun a ha => algebra_map_mem_gen ha, Set.range_subset_iff.2 u⟩)))
  rintro _ (rfl | rfl | rfl)
  exacts [Subring.subset_closure (.inr φ), Subring.subset_closure (.inr z), Subring.subset_closure (.inl rfl)]

theorem germ_compatibility_algebra_map {O : S.X.X.Opens} {V : S.T.X.Opens} (le : O ≤ S.π ⁻¹ᵁ V) {y : S.X.X} (hy : y ∈ O)
    (h : genericPoint S.X.X ∈ O) (h' : genericPoint S.T.X ∈ V) (x : Γ(S.T.X, V)) :
    S.X.ι (S.X.X.presheaf.germ O _ h (S.π.appLE V O le x)) =
      algebraMap K L (S.T.ι (S.T.X.presheaf.germ V _ h' x)) := by
  rw [← derivation_interpolation_data.function_field_stalk_valuation.stalk_to_function_field_germ_compat (show S.π y ∈ V from le hy), ← S.compat,
    ← derivation_interpolation_data.function_field_stalk_valuation.stalk_to_function_field_germ_compat hy, Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE,
    CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]

def ideal_sheaf_data_infimum : S.X.X.IdealSheafData := ⨅ j, valuation_ideal_sheaf_data S.X.ι (Q j).1

theorem principal_ideal_etale_quotient [IsAlgClosed K] [CharZero K] [transcendence_cone_data K L] (h : away_ring_indexed) {j : Fin A.n} (hj : j ∈ A.J) {b : Bool}
    {c : reduction_problem_data K L m} (hc : c ∈ (A.Δ j).torsor_construction b) {O : S.X.X.Opens} (le : O ≤ S.π ⁻¹ᵁ S.V j)
    (hO : S.X.good_parametrization_structure O (c.ring (witt_bilinear_form A.ρ j))) : ∃ a : Γ(S.X.X, O), a ≠ 0 ∧
    S.X.ι (S.X.X.presheaf.germ O _ hO.2.1 a) = c.denominator_2 Q ∧ (ideal_sheaf_data_infimum S).ideal ⟨O, hO.1⟩ = Ideal.span {a} ∧
    ((Ideal.Quotient.mk (Ideal.span {a})).comp (S.π.appLE (S.V j) O le).hom).Etale := by
  obtain ⟨-, a, ha, n, cylinder_indicator, mem⟩ := h K L m Q _ c ((A.good j hj).local_deriv_bound b c hc).2.1
  obtain ⟨e, he⟩ := subring_eq_implies_iso S.X hO
  obtain ⟨e', coroot_commutes_with_other_e⟩ := subring_eq_implies_iso S.T (S.local_deriv_bound j hj).1
  obtain ⟨a, rfl⟩ := e.surjective a
  have sp : Ideal.span {a} = (Ideal.span {e a}).map e.symm.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  refine ⟨a, fun z => n (by rw [z, map_zero]), (he a).symm.trans ha, Ideal.ext fun y => ?_, ?_⟩
  · rw [ideal_sheaf_data_infimum, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf, Ideal.mem_span_singleton,
      ← map_dvd_iff e, ← Ideal.mem_span_singleton, mem, he]
    refine forall_congr' fun i => (valuation_ideal_membership hO.2.1).trans (imp_congr_left ⟨fun H z hz => ?_, fun H z => ?_⟩)
    · obtain ⟨z', e⟩ := e.surjective ⟨z, hz⟩
      exact (congrArg (Q i).1 ((congrArg Subtype.val e).symm.trans (he z'))).trans_le (H z')
    · exact (congrArg (Q i).1 (he z)).symm.trans_le (H _ (e z).2)
  · have := RingHom.Etale.respectsIso.1 _ (Ideal.quotientEquiv _ _ e.symm sp)
      (RingHom.Etale.respectsIso.2 _ e' (RingHom.etale_algebraMap.2 cylinder_indicator))
    convert this using 1
    ext x
    have : e (S.π.appLE (S.V j) O le x) = algebraMap (witt_bilinear_form A.ρ j) _ (e' x) := by
      apply Subtype.ext
      rw [algebra_map_R_to_gen_coe, he, coroot_commutes_with_other_e]
      exact germ_compatibility_algebra_map S le hO.2.1 _ _ x
    change Ideal.Quotient.mk _ (S.π.appLE (S.V j) O le x) = Ideal.Quotient.mk _ (e.symm (algebraMap _ _ (e' x)))
    rw [← this, e.symm_apply_apply]

theorem open_subset_preimage {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : S.U j b ≤ S.π ⁻¹ᵁ S.V j := by
  rw [(S.local_deriv_bound j hj).2.2]
  cases b
  exacts [le_sup_left, le_sup_right]

end valuation_ideal_etale_sheaf
open valuation_ideal_etale_sheaf

theorem main_result_from_hypothesis_valuation_ring_axioms_2 (h : condition_level_1_valuation_ring_axioms) : closed_immersion_etale_cover := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _
  choose j hj b c hc O mem le hO using S.chart_scheme
  choose a n ha sp cylinder_indicator using fun y =>
    principal_ideal_etale_quotient S h.section_map_from_spec_open (hj y) (hc y) ((le y).trans (open_subset_preimage S (hj y) _)) (hO y)
  refine ⟨_, (ideal_sheaf_data_infimum S).subschemeι, fun y => S.X.X.presheaf.germ (O y) _ (hO y).2.1 (a y), inferInstance,
    etale_composition_result _ _ fun y => ⟨⟨O y, (hO y).1⟩, ⟨_, (S.local_deriv_bound _ (hj y)).1.1⟩, _, mem y, sp y ▸ cylinder_indicator y⟩,
    fun y => ⟨⟨O y, (hO y).1⟩, (hO y).2.1, a y, mem y, ?_, fun w hw => ?_⟩, fun i hi β χ hχ y hy => ?_,
    fun y => point_in_open_range_via_stalk _ _ (sp y) (mem y)⟩
  · rw [Scheme.IdealSheafData.ker_subschemeι, sp]
  · exact ratio_of_generators_is_regular_function _ _ _ (sp y) (sp w) hw (mem w) (n y) (n w)
  · obtain ⟨O', le', h_comap_bound⟩ := exists_open_covering_element S h.projective hi hχ
    obtain ⟨a', n', ha', derivation_expansion, -⟩ := principal_ideal_etale_quotient S h.section_map_from_spec_open hi hχ (le'.trans (open_subset_preimage S hi _)) h_comap_bound
    obtain ⟨u, v, w⟩ := ratio_of_generators_is_regular_function _ (hO y).2.1 h_comap_bound.2.1 (sp y) derivation_expansion (mem y) ((h_comap_bound.2.2.2 y).2 hy) (n y) n'
    dsimp only
    rw [one_mul, ← ha', ← map_div₀]
    exact ⟨(_root_.map_ne_zero _).2 u, ⟨_, v, rfl⟩, ⟨_, w, map_inv₀ _ _⟩⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
