import Proofs.derivation_germ_compatibility
import Proofs.formal_smoothness_reduced
import Proofs.adjoin_root_quadratic

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.polynomial_derivations_and_arithmetic_geometry

open CategoryTheory smooth_proper_integral_curve AlgebraicGeometry Polynomial IntermediateField full_equivalence_data IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def derivation_coprime_condition (O : ValuationSubring F) (x : K) (n : ℕ) : Prop := ∃ δ : Derivation O (convex_closure O x) (convex_closure O x),
  δ ≠ 0 ∧ derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧ ∀ q : PrimeSpectrum (convex_closure O x), (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
    ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

theorem coprime_polynomial_implies_derivation_property {x : K} {a : O[X]} (h : derivation_structure_main_implication_chain_3 O x a) (hc : IsCoprime a a.derivative) (n : ℕ) :
    derivation_coprime_condition O x n := by
  obtain ⟨δ, h0, hD, hN, hk⟩ := h.shift_deriv
  refine ⟨δ, h0, hD, hN, fun q hq => ?_⟩
  obtain ⟨E⟩ := hk q.asIdeal.ResidueField
  obtain ⟨c, c1, c2⟩ := E ⟨IsScalarTower.toAlgHom O _ _, fun b => Ideal.algebraMap_residueField_eq_zero.mpr (hq b)⟩
  obtain ⟨u, v, huv⟩ := hc
  simpa [c1, c2] using congrArg (aeval c) huv

open adjoin_root_quadratic_presentation in
theorem squarefree_polynomial_derivation_property (left_kernel_of_one_minus_eps : derivation_interpolation_data.every_presentation_admits_compatible_derivation) (hR : valuation_ring_membership_prop) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : transcendental_pair_condition x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (hX : .X ∈ Ideal.span {a, a.derivative}) (a0 : a.coeff 0 ≠ 0) (a1 : a.coeff 0 ∈ maximalIdeal O ^ n)
    (a2 : a.coeff 1 = 0) : derivation_coprime_condition O x n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := left_kernel_of_one_minus_eps O (convex_closure O x) 1 (algebra_presentation_from_quadratic hrep hx hy hy2)
  have hs := span_range_delta_eq_ideal (a := a) hrep hδ h2
  have parameter_y_at_least_one : embed_y_adjoin_root_quadratic_presentation hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (embed_x hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, ?_, ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · rintro rfl
    have : Ideal.span (Set.range (0 : Derivation O (convex_closure O x) (convex_closure O x))) ≤ ⊥ :=
      Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; rfl)
    have h0 : y = 0 := congrArg Subtype.val (this parameter_y_at_least_one)
    exact hy (h0 ▸ zero_mem _)
  · unfold derivation_formally_unramified
    rw [hs]
    exact existence_of_separating_derivation hrep hx hy hy2 hU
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

open Classical in
theorem scheme_open_immersion_smoothness_bound (hS : formally_smooth_derivation_equiv) (hC : derivation_interpolation_data.cramer_rule_determinant) {x : K} {n : ℕ} (h : derivation_coprime_condition O x n) {𝒳 : Scheme.{0}}
    [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of (convex_closure O x)) ⟶ 𝒳) [IsOpenImmersion j]
    (hj : j ≫ t = spec (algebraMap O _)) : ∃ θ, derivation_condition_on_open t j.opensRange θ ∧ ∀ z ∈ j.opensRange,
      flat_submodular_inequality t j.opensRange θ z (if (t.stalkMap z).hom.FormallySmooth then 1 else n) := by
  obtain ⟨δ, h0, hD, hN, h⟩ := h
  obtain ⟨θ, h1, h2⟩ := chart_scheme hC t j δ hj h0 hD hN
  refine ⟨θ, h1, ?_⟩
  rintro _ ⟨q : PrimeSpectrum (convex_closure O x), rfl⟩
  split_ifs with h3
  · exact .inl rfl
  rw [formal_smoothness_and_reducedness.formally_smooth_stalk_iff_algebra t j hj q, hS _ _ δ hD h0 q.asIdeal] at h3
  refine .inr fun a ha => ?_
  obtain ⟨s, hs, h4⟩ := h2 q a ha
  exact h q (by simpa using h3) s hs a h4

theorem nonempty_gluing_data (hB : extended_structure_field_extension_valuation) (hS : formally_smooth_derivation_equiv) (hC : derivation_interpolation_data.cramer_rule_determinant) [PerfectField F] {x : K} {a a' : O[X]} {n : ℕ}
    (hn : 0 < n) (hK : purely_transcendental F K) (hx : Transcendental F x) (h1 : derivation_structure_main_implication_chain_3 O x a)
    (h2 : derivation_structure_main_implication_chain_3 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : derivation_coprime_condition O x n)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : smooth_proper_integral_curve F, Nonempty (C.field ≃ₐ[F] K) ∧ scheme_height_bound_property C O (1 / n) := by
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
  refine ⟨C, ⟨eK⟩, 1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
    fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
  · have := G.is_open_immersion_2
    have := G.is_open_immersion
    rcases (G.cover.ge (Set.mem_univ y)) with hy | hy
    · obtain ⟨θ, hθ⟩ := scheme_open_immersion_smoothness_bound hS hC h3 G.t G.a G.commuting_matrix_entry_bound_lie_lattice_entry_bounds
      exact ⟨_, θ, hy, hθ⟩
    · obtain ⟨θ, hθ⟩ := scheme_open_immersion_smoothness_bound hS hC (coprime_polynomial_implies_derivation_property h2 hc n) G.t G.b G.b_factors_through_t
      exact ⟨_, θ, hy, hθ⟩
  · have h4 : (T.card : ℝ) ≤ 1 := by
      have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
        le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
      rw [Set.encard_coe_eq_coe_finsetCard] at this
      exact_mod_cast this
    dsimp only
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h4

end bounded_height_framework.scheme_height_bounds.polynomial_derivations_and_arithmetic_geometry
