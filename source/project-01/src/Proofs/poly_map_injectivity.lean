import Proofs.height_proportionality_relation
import Proofs.voronoi_lattice_morphism
import Proofs.scheme_section_evaluation_2

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height CategoryTheory AlgebraicGeometry shimura_data_matrix_quadratic_forms

namespace polynomial_evaluation_injectivity

variable {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {m : ℕ}

def coeff_in_W_of_sum_mem (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) : affine_cover_data_vanishing_ideal_cone_geometry A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem evaluation_preserved_under_ring_map (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) {R : Type} [CommRing R] (ψ : K →+* R)
    {P : valuation_ring_structure A (RingHom.id K)} {y : Fin m → K} (h : c.lifts_to P.additive_spec_hom_left_component y) :
    c.lifts_to (valuation_ring_structure.map A ψ (RingHom.comp_id ψ) P).additive_spec_hom_left_component fun i => ψ (y i) :=
  affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map (coeff_in_W_of_sum_mem c) ψ h

theorem nonzero_evaluation_point (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) {R : Type} [CommRing R] [Nontrivial R]
    {P : Spec (.of R) ⟶ A.X.left} {y : Fin m → R} (h : c.lifts_to P y) : y ≠ 0 := fun z => by
  obtain ⟨j, -, u, -⟩ := h
  exact u.ne_zero (congrFun z j)

theorem phi_component_injective (c : affine_cover_data_matrix_quadratic_forms A.X (Fin m)) {R : Type} [Field R] (ψ : K →+* R) :
    Function.Injective (valuation_ring_structure.map A ψ (RingHom.comp_id ψ)) := fun P Q h => by
  let c' := coeff_in_W_of_sum_mem c
  obtain ⟨x, hx⟩ := c'.local_ring_point_factorization_exists P.additive_spec_hom_left_component
  obtain ⟨y, hy⟩ := c'.local_ring_point_factorization_exists Q.additive_spec_hom_left_component
  have e : spec_map_of_ring_hom_abelian_variety_classification ψ ≫ P.additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification ψ ≫ Q.additive_spec_hom_left_component := congrArg valuation_ring_structure.additive_spec_hom_left_component h
  have hy' := affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map c' ψ hy
  rw [← e] at hy'
  obtain ⟨a, ha⟩ := (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul c' (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map c' ψ hx)).1 hy'
  obtain ⟨j, -, xj, -⟩ := id hx
  have hψ : ψ (x j) ≠ 0 := (xj.map ψ).ne_zero
  have hj : ψ (y j) = a * ψ (x j) := by simpa [Units.smul_def] using congrFun ha j
  have hb : ∀ i, y i = y j / x j * x i := fun i => ψ.injective (by
    have hi : ψ (y i) = a * ψ (x i) := by simpa [Units.smul_def] using congrFun ha i
    rw [map_mul, map_div₀, hi, hj, mul_div_cancel_right₀ _ hψ])
  have hb₀ : y j / x j ≠ 0 := fun z => nonzero_evaluation_point c hy (funext fun i => by
    rw [hb i, z, zero_mul, Pi.zero_apply])
  have hP : c'.tale_point_data P.additive_spec_hom_left_component y := (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul c' hx).2 ⟨Units.mk0 _ hb₀, funext fun i => by
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hb i]⟩
  exact valuation_ring_structure.ext (congrArg (fun f => f.left) (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.ext c' (P := P.hom) (Q := Q.hom) hP hy))

end polynomial_evaluation_injectivity

open polynomial_evaluation_injectivity in
theorem factor_through_quotient : witness_structure_properties → polynomial_evaluation_injectivity := by
  intro hS K _ A e m c U t u hu k Z X P hX
  have law := (hS K A e m c U t u hu k Z X hX).2.2
  have h_surjective_4 := hu.surj
  set ι := e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)
  let span_2 := valuation_ring_structure.map A ι (RingHom.comp_id ι)
  have additive_spec_hom_eq_comp : ∀ Q, (span_2 Q).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification ι ≫ Q.additive_spec_hom_left_component := fun Q => rfl
  have posdef_matrix_surjectivity : Function.Surjective Z.cover := fun Q => by
    obtain ⟨v, rfl⟩ := h_surjective_4 Q
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.symm_implies.lift_equiv_from_images
    obtain ⟨x, rfl⟩ := R.surjective w
    exact ⟨x, by rw [Z.opens_range_cover, hR]⟩
  obtain ⟨a, ha⟩ := posdef_matrix_surjectivity (span_2 P)
  have hj : ∀ j : ℤ, Z.cover (j • a) = span_2 (j • P) := fun j => by rw [map_zsmul, map_zsmul, ha]
  have hn : ∀ j : ℤ, Z.cover (-(j • a)) = span_2 (-(j • P)) := fun j => by rw [map_neg, map_neg, hj]
  refine ⟨a, fun σ => (law σ a a).2 ?_, fun j => ⟨?_, ?_, fun y y' hy hy' => ?_⟩⟩
  · have fix : (σ.1 : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
    show (Z.cover a).additive_spec_hom_left_component = spec_map_of_ring_hom_abelian_variety_classification (σ.1 : ℂ →+* ℂ) ≫ (Z.cover a).additive_spec_hom_left_component
    rw [ha, additive_spec_hom_eq_comp, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · show (Z.cover (j • a)).additive_spec_hom_left_component = _
    rw [hj]
    rfl
  · rw [hX.periods, hj]
    exact ⟨fun h => phi_component_injective c ι (h.trans (map_zero span_2).symm), fun h => by rw [h, map_zero]⟩
  · have k₁ := Z.variable_inclusion_map_substitution_polynomial_construction (j • a)
    have k₂ := Z.variable_inclusion_map_substitution_polynomial_construction (-(j • a))
    rw [hj] at k₁
    rw [hn] at k₂
    obtain ⟨v, ratio_le_sum_cross⟩ := (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul (coeff_in_W_of_sum_mem c) (evaluation_preserved_under_ring_map c ι hy)).1 k₁
    obtain ⟨v', hv'⟩ := (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul (coeff_in_W_of_sum_mem c) (evaluation_preserved_under_ring_map c ι hy')).1 k₂
    have h₁ : ∀ l, Z.form l (j • a) = v * ι (y l) := fun l => by simpa [Units.smul_def] using congrFun ratio_le_sum_cross l
    have h₂ : ∀ l, Z.form l (-(j • a)) = v' * ι (y' l) := fun l => by simpa [Units.smul_def] using congrFun hv' l
    refine ⟨fun i => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3)),
      ⟨(v : ℂ) ^ 2 * (v' : ℂ) ^ 2, by simp, funext fun i => ?_⟩, ?_⟩
    · simp only [abelian_cover_data.quartic_form_product, h₁, h₂, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · have hx : ∀ b : Fin 4, ![y, y', y, y'] b ≠ 0 := fun b => by
        fin_cases b
        exacts [nonzero_evaluation_point c hy, nonzero_evaluation_point c hy',
          nonzero_evaluation_point c hy, nonzero_evaluation_point c hy']
      have key := logHeight_fun_prod_eq (ι := fun _ : Fin 4 => Fin m) hx
      simp only [Fin.prod_univ_four, Fin.sum_univ_four] at key
      have hw : (fun i : Fin 4 → Fin m => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3))) =
          fun I => ![y, y', y, y'] 0 (I 0) * ![y, y', y, y'] 1 (I 1) * ![y, y', y, y'] 2 (I 2) *
            ![y, y', y, y'] 3 (I 3) := funext fun i => by simp only [Matrix.cons_val]; ring
      rw [hw, key]
      simp only [Matrix.cons_val]
      ring

end matrix_quadratic_forms_2.height_approximation_main
