import Proofs.proper_smooth_model
import Proofs.local_ring_tensor_existence

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem isomorphic_modules_with_compatible_map.isomorphism_of_equivalence {K : intermediate_field_Q_galois_scheme_definitions} {A B : proper_integral_group_obj K} (h : isomorphic_modules_with_compatible_map A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    morphism_equality_on_dense_subset (S := Set.univ) (Set.image_univ ▸ algebraically_closed_points_dense
      (algebraMap K algebraic_closure_Q_galois_scheme_definitions) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg points_over_algebra.to_monoid_hom (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem diophantine_transfer_abelian_varieties : isogeny_transfer := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.isomorphism_of_equivalence.map (· ≪≫ ψ)⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open NumberField MvPolynomial TensorProduct

theorem local_ring_condition.reindex_T {K : intermediate_field_Q_galois_scheme_definitions} {A : proper_integral_group_obj K} {ι F Ω : Type} [Field F] [Field Ω]
    {c : chart_data_matrix_quadratic_forms A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : local_ring_condition c O π (ψ.comp i) T) :
    local_ring_condition c O π i (T.comap ψ) := by
  let c' : affine_cover_data_galois_evaluation_ideal A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, is_denominator (T.comap ψ) x 1 ↔ is_denominator T (fun k => ψ (x k)) 1 := by
    simp [is_denominator]
  have co : ∀ {P : points_over_algebra A i} {x}, c.lifts_to_affine P.to_left_component x →
      c.lifts_to_affine (points_over_algebra.points_map_galois_scheme_definitions A ψ rfl P).to_left_component fun k => ψ (x k) :=
        fun h => affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.map c' ψ h
  refine ⟨fun P Q x y hx hy nested_aeval_evaluation_map gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx nested_aeval_evaluation_map => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 nested_aeval_evaluation_map) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.exists_chart_data (P - Q).to_left_component
    obtain ⟨a, rfl⟩ :=
      (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv c' (co hz)).1
      (map_sub (points_over_algebra.points_map_galois_scheme_definitions A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (affine_cover_data_galois_evaluation_ideal.G_property_transference_main_8.chart_data_scalar_equiv c' hz).2 ⟨_, rfl⟩,
      one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 nested_aeval_evaluation_map)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem instance_matrix_quadratic_forms : complex_reduction_implies_uniform := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)).toAlgebra
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_scheme_definitions := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_scheme_definitions := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := countable_field_embeds_into_complex_matrix_quadratic_forms K F
  have hw : w = theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (E.e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ :=
    simultaneous_comap_local_ring ψ ⟨e, fun _ => rfl⟩ (S := padic_valuation_subring E.e) hR (Subring.ext fun z =>
    (theory_with_continuous_lub.valuation_le_one_iff_norm_le_one_padic_norm_valuation_ideals (E.e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))).symm.trans (hw ▸ .rfl))
  exact .reindex_T _ (ψ.comp_algebraMap.symm ▸ law T hT)

end matrix_quadratic_forms

end
