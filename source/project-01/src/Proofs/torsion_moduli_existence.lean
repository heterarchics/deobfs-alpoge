import Proofs.abelian_smooth_model
import Proofs.quotient_periodicity_scaled
import Proofs.determinant_bound_embedding
import Proofs.torsion_classification
import Proofs.period_matrix_kernel_2
import Proofs.torsion_compatibility_morphisms

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec ring_automorphism_lifting.K CategoryTheory AlgebraicGeometry Matrix

variable {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ} {ι : Type} {F : abelian_variety_multiplicative_structure A e g}
  {X : abelian_variety_data g k (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))}

private theorem abelian_variety_multiplicative_structure.covering_structure.torsion_action_trivial (cover : F.covering_structure X) {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)} {s : stabilizer_of_intermediate_field K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : main_structure_unitary_approximation_setup A, n • P = 0 → s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, valuation_ring_structure.map A e rfl P = y :=
    axiom_bundle.torsion_element_lifts_kz_exponential_property (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (axiom_bundle.conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight) rfl n₀ hy
  refine valuation_ring_structure.ext ?_
  conv_rhs => rw [← h P (axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) e rfl
    ((map_nsmul (valuation_ring_structure.map A e rfl) n P).trans (hy.trans (map_zero (valuation_ring_structure.map A e rfl)).symm)))]
  rw [cover.2]
  change spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_abelian_variety_classification e ≫ P.additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification e ≫ spec_map_of_ring_hom_abelian_variety_classification (s.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ P.additive_spec_hom_left_component
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (spec_map_of_ring_hom_abelian_variety_classification · ≫ P.additive_spec_hom_left_component) (RingHom.ext hs)

private theorem abelian_variety_multiplicative_structure.covering_structure.finite_type_surjective_decomposition [Fintype ι] (cover : F.covering_structure X) {ψ : ι → V (Fin g) → ℂ}
    (s : X.theta_span_condition_theta_galois_modular ψ) : ∃ (B : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_matrix_quadratic_forms B.X ι) (u : V (Fin g) →+ valuation_ring_structure B (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))),
      isomorphic_divisor_classes A B ∧ Function.Surjective u ∧ ∀ a, c.lifts_to (u a).additive_spec_hom_left_component (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.period_matrix_implies_approximation
  have instance_construction_discriminant_height_main (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ := fixed_point_in_subfield 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.self_conjugation_property
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).equivariance_under_fixed_points n₀ (fun y => cover.torsion_action_trivial (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) instance_construction_discriminant_height_main
  obtain ⟨B, c, u, hu⟩ := tor.existence_with_galois_condition K fun σ hσ =>
    h.torsion_implies_extension s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((motive_character_torsion_finiteness_result K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.schematization_data_2.1, F'.schematization_data_2.2, F'.schematization_data_2.3, F'.schematization_data_2.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (affine_transform X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.regular_add_scalar, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom, motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3.implies_matrix_quadratic_forms_3 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := group_action_lifting.T.over_morphism_nonempty e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.implies_4 (g := γ) hσ (hQ'.trans ha') _).2 (h.alt_preserves_relation s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (valuation_ring_structure.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change spec_map_of_ring_hom_abelian_variety_classification (σ : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_abelian_variety_classification e ≫ Q.additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification e ≫ spec_map_of_ring_hom_abelian_variety_classification (γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ Q.additive_spec_hom_left_component
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (spec_map_of_ring_hom_abelian_variety_classification · ≫ Q.additive_spec_hom_left_component) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).smul.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem abelian_variety_moduli_existence_matrix_quadratic_forms_2 : abelian_variety_moduli_existence_matrix_quadratic_forms_3 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := number_field_embedding_existence_matrix_quadratic_forms A e
  obtain ⟨Y, law⟩ := X.quotient_exists_theta_galois_modular_2
  have fix {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)} {s : stabilizer_of_intermediate_field K} (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : main_structure_unitary_approximation_setup A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) : Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.action_equiv_iff σ a a).2 (cover.torsion_action_trivial hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← eval_smul_nat, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ => (axiom_bundle.lie_adjugation_intertwining.finite_set_fixed_point_via_finset (axiom_bundle.lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := group_action_lifting.T.ring_aut_extends_to_group_action e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : stabilizer_of_intermediate_field K := ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1
        ((axiom_bundle.padic_data.divisibility_iff_dvd ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form finite_rank_spanning_set fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, mvpoly_eq_sum_monomials_from_support, co⟩ := abelian_variety_multiplicative_structure.covering_structure.finite_type_surjective_decomposition (F := F) (X := X.loc_scale t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [omega_form_smul, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.spanning_property_scaled t₀ form finite_rank_spanning_set fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, mvpoly_eq_sum_monomials_from_support.comp fun a => ⟨_, scalar_cancel_natural t₀ a⟩, fun a => ?_⟩
  change c.lifts_to (u (t • a)).additive_spec_hom_left_component _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), scalar_cancel_natural s₀] using co (t • a)

end matrix_quadratic_forms_2
