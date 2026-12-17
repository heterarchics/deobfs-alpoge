import Proofs.isogeny_homogeneous
import Proofs.modular_form_computability
import Proofs.modular_form_existence
import Proofs.scaling_lattice_identity

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K ring_automorphism_lifting.K.approximation_hypotheses_valuation_definitions Matrix galois_stabilizer_spec

open CategoryTheory in
private theorem exists_compatible_module_endomorphism {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) :
    ∃ φ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) →* Module.End ℤ (valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))),
      ∀ σ P, (φ σ P).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component :=
  ⟨{ toFun σ := (valuation_ring_structure.map A (σ.1 : ℂ →+* ℂ) (RingHom.ext fun z => σ.2 _ ⟨z, z.2, rfl⟩)).toIntLinearMap
     map_one' := LinearMap.ext fun P => axiom_bundle.valuation_ring_structure.ext (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (by
       change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (RingHom.id ℂ) ≫ P.additive_spec_hom_left_component = _
       simp [axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification]
       rfl)
     map_mul' σ τ := LinearMap.ext fun P => axiom_bundle.valuation_ring_structure.ext (A := lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A) (by
       change axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.additive_spec_hom_left_component =
         axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification (τ.1 : ℂ →+* ℂ) ≫ P.additive_spec_hom_left_component
       simp [axiom_bundle.spec_map_of_ring_hom_abelian_variety_classification]) }, fun _ _ => rfl⟩

open CategoryTheory in
private theorem exponential_period_classification (K : field_structure_def) [NumberField K] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ} (tor : vanishing_ideal_cone_geometry.complex_analytic_structure e Λ f) (E_element_sum_zero : ∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (F : abelian_variety_multiplicative_structure A e g) (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, residue_pair_def e y (f z) → ∃ P, valuation_ring_structure.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : main_structure_unitary_approximation_setup A) y z, valuation_ring_structure.map A e rfl P = F.exp (T z) → (c.lifts_to P.additive_spec_hom_left_component y ↔ residue_pair_def e y (f z))) ∧
        ∀ (σ : ℂ →+* ℂ) z z', (F.exp (T z')).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification σ ≫ (F.exp (T z)).additive_spec_hom_left_component →
          ∃ a : ℂ, ∀ i, σ (f z i) = a * f z' i := by
  obtain ⟨B, c, u, hu⟩ := tor.existence_with_galois_condition K fun σ hσ => by
    let τ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine existence_of_group_homomorphism_on_quotient tor (E_element_sum_zero τ).2 (fun w => ?_) (E_element_sum_zero τ).1
    obtain ⟨z, a, q⟩ := (E_element_sum_zero τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (vanishing_ideal_cone_geometry.sigma_equiv_scalar_nonzero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((motive_character_torsion_finiteness_result K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.regular_add_scalar, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun σ z z' q => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.holds_commutation_under_algebra_map z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.subset_lemma c (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := vanishing_ideal_cone_geometry.map_injective_on_points B e ((axiom_bundle.valuation_ring_structure.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · rw [rep, rep] at q
    have k := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map c σ (hu.co z)
    obtain ⟨a, ha⟩ := (hu.co z').smul.1 (show c.tale_point_data (u z').additive_spec_hom_left_component _ from (congrArg (c.tale_point_data · _) q).mpr k)
    exact ⟨a, congrFun ha⟩

theorem auxiliary_data_structure_matrix_quadratic_forms.good_hypotheses.constructs_abelian_scheme_from_data {K : field_structure_def} [NumberField K] {g k m n q R : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} {ζ : algebraic_closure_Q_galois_stabilizer_arithmetic}
    (v : c.good_hypotheses K n) (submodule_family_from_aux : c.approximation_conditions_one_point_action_gl_transform ζ q R) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} (he : e ζ = ex (1 / (scaled_tower_exponent_bound g k : ℂ) ^ 2)) :
    ∃ (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (F : abelian_variety_multiplicative_structure A e g) (Y : analytic_cover_structure g q m _ _),
      c.chamber_condition A ∧ F.theta_span_condition_theta_galois_modular Y ∧ Y.ring_hom_compatibility_dense_set_cover_map e c := by
  have k₀ := v.ne_zero
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  obtain ⟨Ω, κ, sym_implies, infinite_place_coefficient_data, table⟩ := submodule_family_from_aux.table.discrete_lattice_basis_representation M₀ ⟨2 * k, by ring⟩ (dvd_mul_right _ _) he
  have := NeZero.mk (show 16 * k * scaled_tower_exponent_bound g k ≠ 0 by positivity)
  obtain ⟨origin, null⟩ := v.zero 0 rfl
  have t₀ : main_result_degree_four (scaled_tower_exponent_bound g k) (up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k))) = 0 :=
    (congrArg _ zero_eq_zero_theta_exponential_symmetry).trans (smul_zero _)
  have hy (b) : matrix_quadratic_forms_2.evaluate_quadratic_form 8 Ω b = κ * e (c.evaluate_quadratic_form b) := by
    obtain ⟨b', q⟩ := exists_scaling_lift (s := 2 * k) (t := 16 * k) (by positivity) (by ring) b
    have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [← null b b' q, ← table, t₀, theta_shift_identity_matrix_quadratic_forms_2 sym_implies, sqrt_eight_lambda_eta, sym_zero_right, zero_add, eq_scaled_up b', q,
      show lattice_span ((2 * k) • up b) = (2 * k) • lattice_span (up b) from map_nsmul (lattice_to_module_homomorphism g) _ _, matrix_quadratic_forms_2.evaluate_quadratic_form, eq_scaled_up]
    simp only [Complex.ofReal_zero, mul_zero, ex_zero, one_mul]
    congr 1
    push_cast
    match_scalars
    field_simp
    norm_num
  obtain ⟨a₀, ha₀, zero⟩ := v.zero_mem
  let X := quotient_module_with_exponent_structure sym_implies k₀ (L := c.kahler_span) fun l => AddSubgroup.subset_closure ⟨a₀, ha₀, l, by rw [zero, zero_add]⟩
  obtain ⟨ψ, s, val, alg⟩ := X.existence_of_interpolating_functions infinite_place_coefficient_data M₀ (dvd_mul_right _ _) (fun b => by
    rw [show matrix_quadratic_forms_2.evaluate_quadratic_form 8 X.Ω b = _ from hy b, mul_div_cancel_left₀ _ infinite_place_coefficient_data]
    exact ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _).algHom e.toRatAlgHom) table (v.finite_rank_spanning_set.trans (by
      simp only [c.membership_iff_map_condition k₀, show X.map.ker = _ from QuotientAddGroup.ker_mk' _]))
  obtain ⟨f, Λ, h⟩ := s.period_matrix_implies_approximation
  have cone := @h.kernel_span_characterization _ _ _ _ e _ _ _ _ _ _ s M₀ dvd_rfl _ val _ v.kernel
  have tor := h.tor (e := e) alg
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  have pred_zero_iff : residue_pair_def e c.origin (f 0) := by
    obtain ⟨a, a₀, r⟩ := h.value 0
    refine ⟨a, a₀, ?_⟩
    rw [← map_zero P, hP]
    refine r.trans (congrArg _ (funext fun i => ?_))
    rw [smul_zero, ← t₀, val, origin, Function.comp_apply]
  have fix (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) {x} (hx : x ∈ K) : σ.1 (e x) = e x := σ.2 _ ⟨x, hx, rfl⟩
  obtain ⟨A, F, ch, T, ker, holds_commutation_under_algebra_map, coord, conj⟩ := exponential_period_classification K tor
    fun σ => ⟨pred_zero_iff.elim fun a r => ⟨σ.1 a / a, funext fun i => by
      simp [r.2, fix σ (v.bounded_degree_polynomial_representation_height_integrality_etal.1 i), ← mul_assoc, r.1]⟩, fun z => (cone fun q => tor.ne z (funext fun i =>
        (map_eq_zero σ.1).1 (congrFun q i))).2 fun Q hQ => by
      simpa [fix σ (v.bounded_degree_polynomial_representation_height_integrality_etal.2 Q hQ _)] using
        congrArg σ.1 ((cone (tor.ne z)).1 ⟨z, 1, (one_smul _ _).symm⟩ Q hQ)⟩
  let j := (F.exp.comp T.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have mem (a) : j a = 0 ↔ X.map a = 0 := (ker _).trans (hP ▸ h.mem_iff a)
  have mvpoly_eq_sum_monomials_from_support : Function.Surjective j := F.schematization_data_2.surj.comp (T.surjective.comp P.surjective)
  obtain ⟨r, hr⟩ : q ∣ k := ((dvd_mul_right q q).mul_right _).trans submodule_family_from_aux.dvd
  have exponent (l) : j (q • lattice_span l) = 0 := by
    have := NeZero.mk k₀
    obtain ⟨a, ha⟩ := subgroup_map (m := k) (q • l)
    obtain ⟨u, hu⟩ := ha 0
    rw [show up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) k) = 0 from rfl, zero_add, zero_add, natCast_zsmul] at hu
    refine (mem _).2 ((QuotientAddGroup.eq_zero_iff _).2 ⟨q • l, AddSubgroup.subset_closure
      ⟨a, submodule_family_from_aux.exponent a ⟨l - r • u, ?_⟩, u, hu⟩, map_nsmul (lattice_to_module_homomorphism g) q l⟩)
    rw [smul_sub, hu, smul_smul, ← hr, add_sub_cancel_right]
  let Z := abelian_variety_data.construct_isogeny_structure sym_implies (left_ne_zero_of_mul (hr ▸ k₀)) j mvpoly_eq_sum_monomials_from_support (fun a ha => X.integral a ((mem a).1 ha)) exponent
  have theta {G} : Z.is_theta_compatible G ↔ X.is_theta_compatible G :=
    and_congr_right' (forall_congr' fun l => imp_congr_left (mem l))
  obtain ⟨φ, mor⟩ := exists_compatible_module_endomorphism A e
  refine ⟨A, F, ⟨Z, ψ, φ, ⟨fun i => theta.2 (s.isTheta i), fun σ i => (theta.2 (s.isTheta i)).self_conjugation_property σ,
    fun b => Submodule.span_le.2 (Set.range_subset_iff.2 s.finite_rank_spanning_set)
      (span_membership_from_condition_matrix_quadratic_forms_2 _ _ _ _ X _ (theta.1 (abelian_variety_data.satisfies_predicate b)))⟩, fun σ a a' q => ?_⟩,
    ⟨ch, (coord 0 _ 0 (by simp)).2 pred_zero_iff, fun y => ?_⟩,
    ⟨⟨LinearMap.toMatrix' T.toLinearMap, ?_, fun a => ?_⟩, mor⟩, val⟩
  · obtain ⟨t, ht⟩ := conj σ.1 (P a) (P a') ((congrArg valuation_ring_structure.additive_spec_hom_left_component q).symm.trans (mor σ _))
    obtain ⟨b, b₀, hb⟩ := h.value a
    obtain ⟨b', -, hb'⟩ := h.value a'
    refine ⟨(σ.1 b)⁻¹ * t * b', fun i => ?_⟩
    have := ht i
    rw [hP, show f (affine_transform Ω a) = _ from hb, show f (affine_transform Ω a') = _ from hb'] at this
    rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ.1).2 b₀), ← map_mul]
    exact this
  · have ne : e ∘ y ≠ 0 ↔ y ≠ 0 := by simp [funext_iff]
    have triple_from_pair (y₀ : y ≠ 0) : (∃ z, ∃ a : ℂ, e ∘ y = a • f z) ↔ ∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j, y (μ j) = 0 :=
      (cone (ne.2 y₀)).trans (forall₂_congr fun Q _ => by
        simp only [Function.comp_apply, ← map_prod, ← map_mul, ← map_sum, map_eq_zero])
    refine ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, q⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := mvpoly_eq_sum_monomials_from_support (valuation_ring_structure.map A e rfl Q)
      obtain ⟨b, b₀, r⟩ := (coord Q y _ ha.symm).1 hQ
      have y₀ := ne.1 (right_ne_zero_of_smul (r.symm.trans_ne (tor.ne _)))
      exact ⟨y₀, (triple_from_pair y₀).1 ⟨_, _, (eq_inv_smul_iff₀ b₀).2 r.symm⟩⟩
    · obtain ⟨z, b, r⟩ := (triple_from_pair y₀).2 q
      have b₀ := left_ne_zero_of_smul (r.symm.trans_ne (ne.2 y₀))
      have y : residue_pair_def e y (f z) := ⟨_, inv_ne_zero b₀, (eq_inv_smul_iff₀ b₀).2 r.symm⟩
      exact (holds_commutation_under_algebra_map _ _ y).imp fun R hR => (coord R _ _ hR).2 y
  · rw [LinearMap.det_toMatrix']
    exact T.isUnit_det'.ne_zero
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg (fun z => F.exp (T z)) (congrFun hP a)

end matrix_quadratic_forms_2
