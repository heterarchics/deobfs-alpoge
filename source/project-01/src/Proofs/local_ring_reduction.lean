import Proofs.abelian_smooth_model
import Proofs.local_subring_existence
import Proofs.scheme_section_evaluation_2

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField MvPolynomial vanishing_ideal_cone_geometry TensorProduct

theorem local_ring_divisibility_condition.reindex_T {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {ι F Ω : Type} [Field F] [Field Ω] {c : affine_cover_data_matrix_quadratic_forms A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : local_ring_divisibility_condition c O π (ψ.comp i) T) :
    local_ring_divisibility_condition c O π i (T.comap ψ) := by
  let c' : affine_cover_data_vanishing_ideal_cone_geometry A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, is_denominator (T.comap ψ) x 1 ↔ is_denominator T (fun k => ψ (x k)) 1 := by simp [is_denominator]
  have co : ∀ {P : valuation_ring_structure A i} {x}, c.lifts_to P.additive_spec_hom_left_component x →
      c.lifts_to (valuation_ring_structure.map A ψ rfl P).additive_spec_hom_left_component fun k => ψ (x k) := fun h => affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.map c' ψ h
  refine ⟨fun P Q x y hx hy nested_aeval_evaluation_map gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx nested_aeval_evaluation_map => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 nested_aeval_evaluation_map) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.local_ring_point_factorization_exists (P - Q).additive_spec_hom_left_component
    obtain ⟨a, rfl⟩ := (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul c' (co hz)).1 (map_sub (valuation_ring_structure.map A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul c' hz).2 ⟨_, rfl⟩, one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 nested_aeval_evaluation_map)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem local_ring_reduction_to_complex_embeddings : local_ring_reduction_to_complex := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)).toAlgebra
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := nonempty_k_algebra_map_to_complex K F
  have hw : w = galois_stabilizer_arithmetic.padic_norm_roots_of_unity.height_one_ideal (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ := joint_local_subring_existence ψ ⟨e, fun _ => rfl⟩ (S := padic_integral_closure E.e) hR (Subring.ext fun z =>
    (galois_stabilizer_arithmetic.padic_norm_roots_of_unity.valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))).symm.trans (hw ▸ .rfl))
  exact .reindex_T _ (ψ.comp_algebraMap.symm ▸ law T hT)

end matrix_quadratic_forms_2
