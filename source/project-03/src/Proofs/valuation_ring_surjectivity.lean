import Proofs.dual_tensor_product
import Proofs.admissible_base_change
import Proofs.cube_root_28_field
import Proofs.galois_weierstrass_curve
import Proofs.scheme_gluing_spec_2
import Proofs.elliptic_curve_rational_point
import Proofs.fiber_product_decomposition
import Proofs.formal_smoothness_factorization
import Proofs.number_field_ring_integer

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.main_implication_framework
open CategoryTheory Limits AlgebraicGeometry NumberField smooth_frame_approximation_height_bounds Dual valuation_independence_main_theorems galois_stabilizer_arithmetic kz_exponential_property vanishing_ideal_cone_geometry MvPolynomial matrix_quadratic_forms

theorem unit_discriminant_module_surjective {O : Type} [CommRing O] {a : O} (hΔ : IsUnit (pair_to_fin2 a).Δ)
    (M : graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {(pair_to_fin2 a).polynomial})) : formal_smoothness M.space.hom := by
  have := M.proper
  refine formal_smoothness_criterion _ fun R B _ _ _ _ _ _ z Q hQ gen q _ => ?_
  obtain ⟨r, rfl⟩ := Spec.map_surjective z
  obtain ⟨⟨e, y, h⟩, H⟩ := (fiber_product_decomposition_holds O _ _ 3 M (galois_weierstrass_points.weierstrass_polynomial_is_homogeneous_3 _)).1 _ Q
  have T_r_determine_point : ∀ e y, weierstrass_data_local_condition M Q e y → e = (algebraMap R _).comp r.hom := fun e y h => congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((H e y h).2.2.1.symm.trans (hQ.trans (Spec.map_comp _ _).symm)))
  obtain rfl := T_r_determine_point e y h
  obtain ⟨y₀, eq, -, par⟩ := H _ y h
  obtain ⟨t, m, c, ψ, k, u, one, zero, o, e⟩ := polynomial_proportionality_localization r.hom hΔ y₀ eq (fun p _ b => by
    obtain ⟨c, g, hg⟩ := gen p b
    obtain ⟨k, w⟩ := M.cover (g (IsLocalRing.closedPoint _))
    obtain ⟨α, hα⟩ := gen_sub_iterate g (M.adjoin_subalgebra k) w
    have h' : weierstrass_data_local_condition M Q ((c.toRingHom.comp α).comp ((M.specialized_aeval k).comp C)) fun i => c (α (M.specialized_aeval k (X i))) :=
      ⟨k, 1, c.toRingHom.comp α, by rw [← hg, ← hα, ← Category.assoc, spec_comp], fun _ => rfl, fun _ =>
          (one_mul _).symm⟩
    rw [T_r_determine_point _ _ h'] at h'
    obtain ⟨t, ht⟩ := (par Q _ h').1 rfl
    exact ⟨c, fun i => α (M.specialized_aeval k (X i)), k, t, (congrArg α (M.specialized_aeval_eq_one k)).trans (map_one α), ht⟩) q
  obtain ⟨α, rfl⟩ := M.lift k _ ψ one zero
  exact ⟨t, m, c, Spec.map (CommRingCat.ofHom α) ≫ M.adjoin_subalgebra k, (par _ _ ⟨k, 1, c.toRingHom.comp α,
    by rw [← Category.assoc, spec_comp], o, fun _ => (one_mul _).symm⟩).2 ⟨u, e⟩⟩

theorem finset_prod_x {K : Type} [Field K] {A B : geometrically_integral_proper_over_spec K} {h_analytic_4 : smooth_model_structure A (𝓞 K)} {hb_witness : smooth_model_structure B (𝓞 K)}
    (analytic_apply_shift : formal_smoothness h_analytic_4.hom) (pB : formal_smoothness hb_witness.hom) : ∃ 𝒩 : smooth_model_structure (dual_tensor_product.finset_prod_x A B) (𝓞 K), formal_smoothness 𝒩.hom := by
  have := h_analytic_4.smooth
  have := hb_witness.smooth
  have := h_analytic_4.separated
  have := hb_witness.separated
  have := h_analytic_4.quasi_compact_hyp
  have := hb_witness.quasi_compact_hyp
  have h_spec_map_eq : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_analytic_4.build_monic_poly ≫ h_analytic_4.hom :=
    h_analytic_4.isPullback.w.symm
  have h_spec_map_eq_2 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = hb_witness.build_monic_poly ≫ hb_witness.hom :=
    hb_witness.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ hb_witness.build_monic_poly) (pullback.fst A.toOver.hom B.toOver.hom)
      hb_witness.hom (h_analytic_4.build_monic_poly ≫ h_analytic_4.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz hb_witness.isPullback
    rwa [h_spec_map_eq] at this
  have top : IsPullback (pullback.map _ _ _ _ h_analytic_4.build_monic_poly hb_witness.build_monic_poly _ h_spec_map_eq h_spec_map_eq_2)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_analytic_4.hom hb_witness.hom) h_analytic_4.build_monic_poly :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_analytic_4.build_monic_poly hb_witness.build_monic_poly _ h_spec_map_eq h_spec_map_eq_2 ≫ pullback.snd h_analytic_4.hom hb_witness.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ hb_witness.build_monic_poly from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_analytic_4.hom hb_witness.hom).flip
  exact ⟨{ left := pullback h_analytic_4.hom hb_witness.hom
           hom := pullback.fst h_analytic_4.hom hb_witness.hom ≫ h_analytic_4.hom
           smooth := inferInstance
           separated := inferInstance
           quasi_compact_hyp := inferInstance
           build_monic_poly := pullback.map _ _ _ _ h_analytic_4.build_monic_poly hb_witness.build_monic_poly _ h_spec_map_eq h_spec_map_eq_2
           isPullback := top.paste_vert h_analytic_4.isPullback }, analytic_apply_shift.finset_prod_x pB⟩

open dual_cube_root_28 in
theorem number_field_order_integer_existence : number_field_ring_integer_existence := by
  intro g
  have hΔ : IsUnit weierstrass_curve_from_cube_root.Δ := by rw [weierstrass_curve_discriminant_one]; exact isUnit_one
  obtain ⟨E, c, -, dim, hc, -⟩ := elliptic_curve_rational_point_existence_valuation_independence_main_theorems_3 adjoin_cube_root_28 weierstrass_curve_over_field
  obtain ⟨M, j, char_coeff_map_range, -, pb, -⟩ := smooth_model_weierstrass_condition_instance adjoin_cube_root_28 weierstrass_curve_from_cube_root E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h⟩ : ∃ (A : geometrically_integral_proper_over_spec adjoin_cube_root_28) (𝒩 : smooth_model_structure A (𝓞 adjoin_cube_root_28)),
      A.dim = g ∧ formal_smoothness 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, trivial_dual_morphism _ _, dual_tensor_product.trivial_dual_dim_zero, identity_is_formally_smooth⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h⟩ := ih
      obtain ⟨set_3, h'⟩ := finset_prod_x (B := ⟨E.X, E.grp, E.proper, E.integral⟩) (hb_witness := ⟨M.space.left, M.space.hom, char_coeff_map_range,
        inferInstance, inferInstance, j, pb⟩) h (unit_discriminant_module_surjective (a := cube_root_28_integral) hΔ M)
      exact ⟨_, set_3, (dual_tensor_product.dual_tensor_dim_additive _ _).trans (congrArg₂ (· + ·) d dim), h'⟩
  refine ⟨adjoin_cube_root_28, inferInstance, A, d, fun L _ _ a => ?_⟩
  obtain ⟨ψ, hψ⟩ := admissible_base_change.admissible_ring_hom_lifts a A
  exact ⟨_, ψ, admissible_base_change.admissible_base_change_2 a 𝒩, hψ, h.formal_smoothness_pullback_lifting (.of_hasPullback 𝒩.hom (Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom a)))) (admissible_base_change.admissible_base_change_2 a 𝒩).isPullback.w⟩

end bounded_height_framework.gaussian_theta_transformations.main_implication_framework
