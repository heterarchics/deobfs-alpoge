import Proofs.genus_asymptotic_bounds
import Proofs.derivation_generic_point
import Proofs.arith_geometry_conclusion

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open CategoryTheory smooth_proper_integral_curve AlgebraicGeometry Polynomial IntermediateField full_equivalence_data IsLocalRing KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def derivation_condition_for_conductor (O : ValuationSubring F) (x y : K) (n : ℕ) : Prop := ∃ (δ : Derivation O (convex_closure O x) (convex_closure O x))
  (h : x ∈ convex_closure O x), (δ ⟨x, h⟩ : K) = -(2 * y) ∧ derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧ ∀ q : PrimeSpectrum (convex_closure O x),
    (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
      ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

open adjoin_root_quadratic_presentation in
theorem squarefree_polynomial_derivation_property (left_kernel_of_one_minus_eps : derivation_interpolation_data.every_presentation_admits_compatible_derivation) (hR : valuation_ring_membership_prop) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : transcendental_pair_condition x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (H : n = 0 ∨ .X ∈ Ideal.span {a, a.derivative} ∧ a.coeff 0 ≠ 0 ∧ a.coeff 0 ∈ maximalIdeal O ^ n ∧ a.coeff 1 = 0) :
    derivation_condition_for_conductor O x y n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := left_kernel_of_one_minus_eps O (convex_closure O x) 1 (algebra_presentation_from_quadratic hrep hx hy hy2)
  have hs := span_range_delta_eq_ideal (a := a) hrep hδ h2
  have parameter_y_at_least_one : embed_y_adjoin_root_quadratic_presentation hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (embed_x hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, (embed_x hrep).2, congrArg Subtype.val (delta_eq_adjoin_root_quadratic_presentation_3 (a := a) hrep hδ), ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · unfold derivation_formally_unramified
    rw [hs]
    exact existence_of_separating_derivation hrep hx hy hy2 hU
  obtain rfl | ⟨hX, a0, a1, a2⟩ := H
  · simp
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have q_bracket_bound : aeval (embed_x hrep) a ∈ q.asIdeal := y_squared_relation hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le parameter_y_at_least_one) 2 two_pos
  have pm_identity : embed_x hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (embed_x hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ q_bracket_bound) (Ideal.mul_mem_left _ _ (le y2))
  have ev_negation_identity (p : O[X]) : aeval (embed_x hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ pm_identity)
  have four_arg_typed_product : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((ev_negation_identity a).mp q_bracket_bound)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have eval_alg_hom : lift_to_quotient_alg_hom hrep hx hy hy2 _ hφ (embed_y_adjoin_root_quadratic_presentation hrep) = 0 := by rw [eq_X0_aeval hrep, lift_agrees_on_aeval, MvPolynomial.aeval_X]; rfl
  have alg_hom_def : lift_to_quotient_alg_hom hrep hx hy hy2 _ hφ (embed_x hrep) = 0 := by rw [eq_X1_aeval hrep, lift_agrees_on_aeval, MvPolynomial.aeval_X]; rfl
  generalize lift_to_quotient_alg_hom hrep hx hy hy2 _ hφ = φ at eval_alg_hom alg_hom_def
  have h_eval_coeff (p : O[X]) : φ (aeval (embed_x hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, alg_hom_def, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((ev_negation_identity p).mpr (four_arg_typed_product.ge h)) (Ideal.mul_mem_left _ _ (le parameter_y_at_least_one)))
  have := congrArg φ e
  simp only [map_add, map_mul, eval_alg_hom, h_eval_coeff, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

theorem nonempty_gluing_data (hB : extended_structure_field_extension_valuation) (hS : formally_smooth_derivation_equiv) (hC : derivation_interpolation_data.cramer_rule_determinant) [PerfectField F] {x y : K} {a a' : O[X]} {n : ℕ}
    (hK : purely_transcendental F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : derivation_structure_main_implication_chain_3 O x a)
    (h2 : derivation_structure_main_implication_chain_3 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : derivation_condition_for_conductor O x y n)
    (h4 : derivation_condition_for_conductor O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : smooth_proper_integral_curve F, Nonempty (C.field ≃ₐ[F] K) ∧ (0 < n → scheme_height_bound_property C O (1 / n)) ∧ height_one_spectrum_bound_condition_scheme_height_bounds C O n := by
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
  have hT (hn : 0 < n) : scheme_height_bound_property C O (1 / n) := by
    refine ⟨1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
      fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
    · rcases G.cover.ge (Set.mem_univ y) with hy | hy
      · obtain ⟨θ, hθ⟩ := polynomial_derivations_and_arithmetic_geometry.scheme_open_immersion_smoothness_bound hS hC ⟨δ, h0, hD, hN, h3⟩ G.t G.a G.commuting_matrix_entry_bound_lie_lattice_entry_bounds
        exact ⟨_, θ, hy, hθ⟩
      · obtain ⟨θ, hθ⟩ := polynomial_derivations_and_arithmetic_geometry.scheme_open_immersion_smoothness_bound hS hC (polynomial_derivations_and_arithmetic_geometry.coprime_polynomial_implies_derivation_property h2 hc n) G.t G.b G.b_factors_through_t
        exact ⟨_, θ, hy, hθ⟩
    · have h4 : (T.card : ℝ) ≤ 1 := by
        have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
          le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      dsimp only
      rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) h4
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
  have ev_negation_identity : G.a q ∈ G.a.opensRange := ⟨q, rfl⟩
  refine ⟨C, ⟨eK⟩, hT, 1, G.X, hI, G.t, _, fun z => if z = G.a q then n else 1,
    fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, θ,
    fun z => if z ∈ G.a.opensRange then 1 else -ι ⟨x, m⟩ ^ 2, hM, fun z => ?_, ResidueField O, _,
    spec (algebraMap O _), 1, 1, fun _ => spec φ.toRingHom ≫ G.a, fun _ => 1, fun _ _ => 1,
    fun _ => ⟨?_, q_bracket_bound ▸ pm_identity⟩, fun _ z => ?_, fun _ _ => ?_, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  · dsimp only
    by_cases hz : z ∈ G.a.opensRange
    · rw [if_pos hz, if_pos hz, one_smul]
      refine ⟨hz, c1, ?_⟩
      split_ifs with h
      · rw [formal_smoothness_and_reducedness.formally_smooth_stalk_iff_algebra G.t G.a G.commuting_matrix_entry_bound_lie_lattice_entry_bounds q, hS _ _ δ hD h0 q.asIdeal] at pm_identity
        refine .inr fun c hc => ?_
        obtain ⟨s, hs, h5⟩ := shifted_cl_index q c (h ▸ hc)
        exact h3 q (by simpa using pm_identity) s hs c h5
      · exact .inl rfl
    · rw [if_neg hz, if_neg hz, if_neg fun h : z = G.a q => hz (h ▸ ev_negation_identity), ← eval_one_neg_three_sum_twelve]
      exact ⟨(G.cover.ge (Set.mem_univ z)).resolve_left hz, h_card_bound_20, .inl rfl⟩
  · rw [Category.assoc, G.commuting_matrix_entry_bound_lie_lattice_entry_bounds, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · dsimp only
    split_ifs
    · simpa using (four_element_fin_vector 1).1
    · convert (delta_prime (⟨x⁻¹, m'⟩ ^ 4)).1 using 1
      rw [map_pow, eq_inv_of_mul_eq_one_left e1]
      ring
  · dsimp only
    rw [q_bracket_bound, if_pos ev_negation_identity, one_pow, div_one]
    exact ⟨1, map_one _, map_one _⟩
  · simp only [q_bracket_bound, if_true, Finset.univ_unique, Finset.sum_singleton, le_refl]

open full_equivalence_data.main_result_104 (valuation_subring_at_five two_is_unit_five_adic_dvr_construction five_not_unit_in_valuation_subring squarefree_lift) in
theorem main_conclusion_from_hypotheses_bundle (pl : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) (hb : extended_structure_field_extension_valuation) (hj : derivation_interpolation_data.every_presentation_admits_compatible_derivation) (hr : derivation_interpolation_data.frobenius_energy_measure)
    (hc : derivation_interpolation_data.cramer_rule_determinant) (hs : derivation_interpolation_data.local_smoothness_from_nonzero_derivation) : existence_genus3_height2_over_Q_scheme_height_bounds_2 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := number_field_height_control_main hb (polynomial_derivations_and_arithmetic_geometry.A.map valuation_subring_at_five.subtype)
    polynomial_derivations_and_arithmetic_geometry.map_a_separable.squarefree (by rw [polynomial_derivations_and_arithmetic_geometry.monic_A.natDegree_map, polynomial_derivations_and_arithmetic_geometry.nat_degree_A])
  have : CharZero K := algebraRat.charZero K
  have frobenius_composition : IsCoprime polynomial_derivations_and_arithmetic_geometry.A.reverse polynomial_derivations_and_arithmetic_geometry.A.reverse.derivative := polynomial_derivations_and_arithmetic_geometry.reverse_A_eq_B ▸ polynomial_derivations_and_arithmetic_geometry.coprime_B_derivative_B
  have h_pi_vanish : IsUnit (polynomial_derivations_and_arithmetic_geometry.A.coeff 8) := polynomial_derivations_and_arithmetic_geometry.a_coeff_8_eq_one ▸ isUnit_one
  have sq := squarefree_lift _ 8 h_pi_vanish polynomial_derivations_and_arithmetic_geometry.map_a_separable.squarefree
  have a1 : polynomial_derivations_and_arithmetic_geometry.A.coeff 0 ∈ maximalIdeal valuation_subring_at_five ^ 2 := by
    rw [polynomial_derivations_and_arithmetic_geometry.a_coeff_0_eq_five, show (25 : valuation_subring_at_five) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow five_not_unit_in_valuation_subring 2
  have a0 : polynomial_derivations_and_arithmetic_geometry.A.coeff 0 ≠ 0 := fun h => by
    have := congrArg valuation_subring_at_five.subtype (polynomial_derivations_and_arithmetic_geometry.a_coeff_0_eq_five ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rw [reverse_commutes_with_injective_map (f := valuation_subring_at_five.subtype) Subtype.val_injective polynomial_derivations_and_arithmetic_geometry.A] at hdr
  obtain ⟨C, ⟨e⟩, -, hT⟩ := main_arithmetic_geometry_results.nonempty_gluing_data hb (triple_implication_prop_main_implication_chain_3 hr hc hs) hc hK hd.1
    (mul_ne_zero two_ne_zero fun h : y = 0 => hd.2.2.2 (h ▸ zero_mem _))
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x y polynomial_derivations_and_arithmetic_geometry.A two_is_unit_five_adic_dvr_construction hd sq ⟨8, h_pi_vanish⟩ polynomial_derivations_and_arithmetic_geometry.quotient_formally_unramified_five_adic_dvr_construction)
    (adjoin_root_quadratic_presentation hj valuation_ring_membership_main ℚ K valuation_subring_at_five x⁻¹ (y / x ^ 4) polynomial_derivations_and_arithmetic_geometry.A.reverse two_is_unit_five_adic_dvr_construction hdr (Separable.squarefree frobenius_composition)
      ⟨0, by rw [polynomial_derivations_and_arithmetic_geometry.reverse_A_eq_B, polynomial_derivations_and_arithmetic_geometry.b_coeff_0_eq_one]; exact isUnit_one⟩ (formally_unramified_quotient_by_separable_poly _ frobenius_composition)) frobenius_composition
    (main_arithmetic_geometry_results.squarefree_polynomial_derivation_property hj valuation_ring_membership_main two_is_unit_five_adic_dvr_construction hd sq polynomial_derivations_and_arithmetic_geometry.quotient_formally_unramified_five_adic_dvr_construction (.inr ⟨polynomial_derivations_and_arithmetic_geometry.proj_X_in_away_one, a0, a1, polynomial_derivations_and_arithmetic_geometry.a_coeff_1_eq_zero⟩))
    (main_arithmetic_geometry_results.squarefree_polynomial_derivation_property hj valuation_ring_membership_main two_is_unit_five_adic_dvr_construction hdr (Separable.squarefree frobenius_composition) (formally_unramified_quotient_by_separable_poly _ frobenius_composition) (.inl rfl))
    (Ideal.pow_le_self two_ne_zero a1) polynomial_derivations_and_arithmetic_geometry.a_coeff_1_eq_zero fun k _ _ => Set.encard_le_one_iff.mpr fun c d h h' =>
      (polynomial_derivations_and_arithmetic_geometry.cons_zero_extend k c h.1 h.2).trans (polynomial_derivations_and_arithmetic_geometry.cons_zero_extend k d h'.1 h'.2).symm
  obtain ⟨l, -, hl⟩ := axiomatic_witness_structure.step_2a5_reduction pl
  exact ⟨C, l.maximalIdeal, rank_bound_for_differentials hb C K e hK _ hli hreg, hl ▸ hT⟩

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
