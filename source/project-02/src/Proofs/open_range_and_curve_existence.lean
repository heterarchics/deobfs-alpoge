import Proofs.curve_genus_conjecture
import Proofs.valuation_subring_scheme
import Proofs.arbitrary_precision_height

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity

open CategoryTheory smooth_proper_integral_curve AlgebraicGeometry Polynomial IntermediateField full_equivalence_data IsLocalRing KaehlerDifferential
open main_arithmetic_geometry_results (derivation_condition_for_conductor chart_scheme)

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

theorem point_in_open_range_via_stalk (hK : Scheme.scheme_data_bundle) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (convex_closure O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : convex_closure O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ stalk_image_subring z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ stalk_image_subring z) : z ∈ j.opensRange := by
  refine membership_via_valuation_subrings hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

theorem nonempty_gluing_data (hk : Scheme.scheme_data_bundle) (hB : extended_structure_field_extension_valuation) (hS : formally_smooth_derivation_equiv) (hC : derivation_interpolation_data.cramer_rule_determinant) [PerfectField F] {x y : K}
    {a a' : O[X]} {n : ℕ}
    (hK : purely_transcendental F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : derivation_structure_main_implication_chain_3 O x a)
    (h2 : derivation_structure_main_implication_chain_3 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : derivation_condition_for_conductor O x y n)
    (h4 : derivation_condition_for_conductor O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : smooth_proper_integral_curve F, Nonempty (C.field ≃ₐ[F] K) ∧ smoothness_condition_at_level_m C O n ∧ height_one_bound_property C O n := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.dual_basis_matrix O K x hx0
  obtain ⟨G', i, hi⟩ := hB.localization_integral_closure_2 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.opens_range_smoothness F K x G' hK hx
  have hI := formal_smoothness_and_reducedness.to_function_integral O K x G
  have log_height_div : IsProper G.t := (hB.valuative_lift O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have h_main_bound_4 : GeometricallyReduced G.t := formal_smoothness_and_reducedness.geometrically_reduced_of_reduced_tensors O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : bounded_formally_smooth_locus C O 1 G.t (e.hom ≫ i) := by
    refine ⟨log_height_div, h_main_bound_4, hpb, formal_smoothness_and_reducedness.torsor_construction F K O x a a' (main_result_193 hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (formal_smoothness_and_reducedness.fiber_card F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  have := G.is_open_immersion_2
  have := G.is_open_immersion
  obtain ⟨δ, m, d, hD, hN, h3⟩ := h3
  obtain ⟨δ', m', d', hD', hN', -⟩ := h4
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have one_then_delta : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index⟩ := chart_scheme hC G.t G.a δ G.commuting_matrix_entry_bound_lie_lattice_entry_bounds h0 hD hN
  obtain ⟨θ', ι', h_card_bound_20, -, avg_point_eq, delta_prime, -⟩ := chart_scheme hC G.t G.b δ' G.b_factors_through_t
    (fun h => d0 (Subtype.ext (by simp [← one_then_delta, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (matrix_divisibility_implies_subspace_preservation.trans avg_point_eq.symm))
  have combined_map_normalized_theta_component := G.meet.lift_fst _ _ (matrix_divisibility_implies_subspace_preservation.trans avg_point_eq.symm)
  have psi_natAdd_succ_eq := G.meet.lift_snd _ _ (matrix_divisibility_implies_subspace_preservation.trans avg_point_eq.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at combined_map_normalized_theta_component psi_natAdd_succ_eq
  replace combined_map_normalized_theta_component : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) combined_map_normalized_theta_component).symm
  replace psi_natAdd_succ_eq : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) psi_natAdd_succ_eq).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [combined_map_normalized_theta_component, psi_natAdd_succ_eq, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [combined_map_normalized_theta_component, combined_map_normalized_theta_component, psi_natAdd_succ_eq, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext one_then_delta)
  have eval_one_neg_three_sum_twelve : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (four_element_fin_vector _).2, (delta_prime _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  obtain ⟨δ₀, pair_zero_eq_encode_decode_state, weighted_derivative_combination, -, monotone_in_g_independence_valuation⟩ := h1.shift_deriv
  obtain ⟨E⟩ := monotone_in_g_independence_valuation (ResidueField O)
  obtain ⟨φ, hφ⟩ := E.symm ⟨0, by rw [← coeff_zero_eq_aeval_zero']; exact (residue_eq_zero_iff _).2 a0, by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, a1, zero_mul, map_zero]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (convex_closure O x), q = .comap φ.toRingHom (closedPoint _) := ⟨_, rfl⟩
  have q_bracket_bound : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have pm_identity : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [formal_smoothness_and_reducedness.formally_smooth_stalk_iff_algebra G.t G.a G.commuting_matrix_entry_bound_lie_lattice_entry_bounds q, hS _ _ δ₀ weighted_derivative_combination pair_zero_eq_encode_decode_state q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
  have ga := Scheme.main_theorem_namespace_level.gen_mem_span c1
  have gb := Scheme.main_theorem_namespace_level.gen_mem_span h_card_bound_20
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ stalk_image_subring z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (four_element_fin_vector b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ stalk_image_subring z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (delta_prime b).1 z hz
  have block_to_move_alt : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [combined_map_normalized_theta_component, psi_natAdd_succ_eq, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have twisted_action_on_triple : ∀ z, z ∈ G.a.opensRange ↔ u ∈ stalk_image_subring z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (point_in_open_range_via_stalk hk G.t G.a ga matrix_divisibility_implies_subspace_preservation (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (block_to_move_alt z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ stalk_image_subring z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (point_in_open_range_via_stalk hk G.t G.b gb avg_point_eq (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (block_to_move_alt z h')) _)⟩
  have one : ∀ z : G.X, regular_and_invertible z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at eval_one_neg_three_sum_twelve
  obtain ⟨c, mv_poly_add_coeff, tuple_x⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have scaled_variance_param : integral_closeness_condition c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [mv_poly_add_coeff z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [tuple_x z hz, pow_one, one_div]
        exact ⟨(ub z).1 (block_to_move_alt z hz), iff_of_false hz fun h => hz ((twisted_action_on_triple z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, block_to_move_alt y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [mv_poly_add_coeff z hz, one_pow, div_one, ub]
        exact ⟨(twisted_action_on_triple z).1 hz, fun h => ⟨u0, (twisted_action_on_triple z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [tuple_x z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (block_to_move_alt z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ derivation_condition_on_open G.t (U y) (c y • θ) ∧ ∀ z ∈ U y,
      regular_and_invertible z (c y / c z) ∧ (¬(G.t.stalkMap z).hom.FormallySmooth → flat_submodular_inequality G.t (U y) (c y • θ) z n) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [mv_poly_add_coeff y hy, one_smul]
      refine ⟨hy, c1, fun z hz => ⟨by rw [mv_poly_add_coeff z hz, div_one]; exact one z, fun h => .inr fun b hb => ?_⟩⟩
      obtain ⟨r : PrimeSpectrum (convex_closure O x), rfl⟩ := hz
      rw [formal_smoothness_and_reducedness.formally_smooth_stalk_iff_algebra G.t G.a G.commuting_matrix_entry_bound_lie_lattice_entry_bounds r, hS _ _ δ hD h0 r.asIdeal] at h
      obtain ⟨s, hs, h5⟩ := shifted_cl_index r b hb
      exact h3 r (by simpa using h) s hs b h5
    · rw [tuple_x y hy, ← eval_one_neg_three_sum_twelve]
      refine ⟨block_to_move_alt y hy, h_card_bound_20, fun z hz => ⟨?_, fun h => ?_⟩⟩
      · by_cases h : z ∈ G.a.opensRange
        · rw [mv_poly_add_coeff z h, div_one]
          exact ⟨u0, (twisted_action_on_triple z).1 h, (ub z).1 hz⟩
        · rw [tuple_x z h, div_self u0]
          exact one z
      · obtain ⟨r : PrimeSpectrum (convex_closure O x⁻¹), rfl⟩ := hz
        obtain ⟨δ₁, g_at_base, diff_times_count, -, epsilon_choice_satisfies_compatible⟩ := h2.shift_deriv
        rw [formal_smoothness_and_reducedness.formally_smooth_stalk_iff_algebra G.t G.b G.b_factors_through_t r, hS _ _ δ₁ diff_times_count g_at_base r.asIdeal] at h
        obtain ⟨E'⟩ := epsilon_choice_satisfies_compatible r.asIdeal.ResidueField
        obtain ⟨w, period_matrix_col0, between_points_inequality⟩ := E' ⟨IsScalarTower.toAlgHom O _ _, fun b =>
          Ideal.algebraMap_residueField_eq_zero.mpr (by_contra fun hb => h ⟨b, hb⟩)⟩
        obtain ⟨v, v', frame_derivative_formula⟩ := hc
        simpa [period_matrix_col0, between_points_inequality] using congrArg (aeval w) frame_derivative_formula
  refine ⟨C, ⟨eK⟩, ⟨1, G.X, hI, G.t, _, U, θ, c, hM, scaled_variance_param, hU⟩, 1, G.X, hI, G.t, _,
    fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, U, θ, c, hM, fun y => ⟨(hU y).1, (hU y).2.1, ?_,
      fun z hz => ((hU y).2.2 z hz).1⟩, scaled_variance_param, ResidueField O, _, spec (algebraMap O _), {spec φ.toRingHom ≫ G.a},
    fun p hp => Finset.mem_singleton.1 hp ▸ ⟨?_, q_bracket_bound ▸ pm_identity⟩, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [.inl rfl, ((hU y).2.2 y (hU y).1).2 h]
  · rw [Category.assoc, G.commuting_matrix_entry_bound_lie_lattice_entry_bounds, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · rw [Finset.sum_singleton, q_bracket_bound]
    exact (if_neg pm_identity).ge

open NumberField special_subvariety_dynamical_conjectures main_arithmetic_geometry_results.bezout_identities_and_degree8_polynomials in
open full_equivalence_data.main_result_104 (valuation_subring_at_five two_is_unit_five_adic_dvr_construction unit_iff_not_divisible_by_five five_not_unit_in_valuation_subring squarefree_lift) in
theorem auxiliary_transfer_and_pair_spectrum (g : diophantine_approximation_main_3.cone_hypotheses) (formal_derivative_of_bivariate_poly : reduced_basis_valuation.counting_bound_axioms.kappa_formula_for_linear_shift) (hb : extended_structure_field_extension_valuation) (hj : derivation_interpolation_data.every_presentation_admits_compatible_derivation)
    (hr : derivation_interpolation_data.frobenius_energy_measure) (hc : derivation_interpolation_data.cramer_rule_determinant) (hs : derivation_interpolation_data.local_smoothness_from_nonzero_derivation) : counterexample_over_Q := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨drop_first_var_aeval, ceiling_quotient_formula, ackermann_8_realization, ackermann_9_realization⟩ := A_B_coefficients (c : valuation_subring_at_five)
  have a1 : (c : valuation_subring_at_five) ∈ maximalIdeal valuation_subring_at_five ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow five_not_unit_in_valuation_subring m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : valuation_subring_at_five) ^ 3) ^ 2) := .mul (by simpa using unit_iff_not_divisible_by_five 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : valuation_subring_at_five.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : valuation_subring_at_five)).map valuation_subring_at_five.subtype) := by
    rw [map_A_subtype]
    exact (a_c_separable_when_c_unit (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map valuation_subring_at_five.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := number_field_height_control_main hb _ sep (by rw [map_A_subtype, nat_degree_A])
  have : CharZero K := algebraRat.charZero K
  have residual_vector : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have frobenius_composition := coprime_B_derivative_B u
  have h_pi_vanish : IsUnit ((A (c : valuation_subring_at_five)).coeff 8) := ackermann_8_realization ▸ isUnit_one
  have sq := squarefree_lift _ 8 h_pi_vanish sep
  rw [reverse_commutes_with_injective_map (f := valuation_subring_at_five.subtype) Subtype.val_injective, reverse_A_eq_B] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := nonempty_gluing_data g.scheme_data_property hb (triple_implication_prop_main_implication_chain_3 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero residual_vector)
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x y _ two_is_unit_five_adic_dvr_construction hd sq ⟨8, h_pi_vanish⟩ (quotient_formally_unramified_five_adic_dvr_construction u))
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x⁻¹ (y / x ^ 4) _ two_is_unit_five_adic_dvr_construction hdr (Separable.squarefree frobenius_composition)
      ⟨0, ackermann_9_realization ▸ isUnit_one⟩ (formally_unramified_quotient_by_separable_poly _ frobenius_composition)) frobenius_composition
    (main_arithmetic_geometry_results.squarefree_polynomial_derivation_property (n := m) hj valuation_ring_membership_main two_is_unit_five_adic_dvr_construction hd sq (quotient_formally_unramified_five_adic_dvr_construction u)
      (.inr ⟨proj_X_in_away_one u, fun h => q0 (by rw [← drop_first_var_aeval, h, map_zero]), by rwa [drop_first_var_aeval], ceiling_quotient_formula⟩))
    (main_arithmetic_geometry_results.squarefree_polynomial_derivation_property hj valuation_ring_membership_main two_is_unit_five_adic_dvr_construction hdr (Separable.squarefree frobenius_composition) (formally_unramified_quotient_by_separable_poly _ frobenius_composition) (.inl rfl))
    (by rwa [drop_first_var_aeval]) ceiling_quotient_formula fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (cons_zero_extend u k a h.1 h.2).trans (cons_zero_extend u k d h'.1 h'.2).symm
  obtain ⟨l, counting_function_upper_bound_choice_cardinality_bounds, hl⟩ := axiomatic_witness_structure.step_2a5_reduction g.place
  have h3 := rank_bound_for_differentials hb C K e hK _ hli hreg
  have h0 : ¬exists_bounded_formally_smooth_model C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := diophantine_approximation_main_3.algebraic_element_bivariate_polynomial g.scheme_data_property ℚ C
    obtain ⟨K', _, _, _, _, j, P, valuation_extension_property_via_adjoin, gen, -, -, rat⟩ :=
      diophantine_approximation_main_3.scalar_tower_finrank g.scheme_data_property g.trans_derivation g.is_galois_extension_galois_ring_of_integers g.frame_span_basis g.frame_height_bound_3 g.sub_fin_succ ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, map_A_subtype, map_natCast]
      simp [A]
    have top : adjoin dual_algebraic_closure_Q {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (valuation_extension_property_via_adjoin.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin dual_algebraic_closure_Q {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin dual_algebraic_closure_Q {ι _, ι y} (by simp)
        · exact subset_adjoin dual_algebraic_closure_Q {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.def_X.exists_derivation_unit dual_algebraic_closure_Q K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap dual_algebraic_closure_Q K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := reduced_basis_valuation.alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := dual_algebraic_closure_Q) (F := K')
      have h2 : adjoin dual_algebraic_closure_Q {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have rho_x_equals_T : P.is_fixed ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact no_solution_at_place_five g.def_X formal_derivative_of_bivariate_poly g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr residual_vector) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 rho_x_equals_T counting_function_upper_bound_choice_cardinality_bounds
      (diophantine_approximation_main_3.prop_scheme_chain_to_alias g.def_X g.scheme_data_property g.trans_derivation g.torsor_construction g.frame_transfer_3 ℚ K' C j valuation_extension_property_via_adjoin n P _ l 0 (by omega) rat rho_x_equals_T h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

theorem psi_fibre_iff (h : counterexample_over_Q) : existence_high_genus_curve :=
  have ⟨C, l, h1, _, _, h2⟩ := h 2 two_pos
  ⟨C, l, h1, h2⟩

end bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity
