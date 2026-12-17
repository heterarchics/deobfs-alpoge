import Proofs.algebraic_transfer_localization
import Proofs.ackermann_valuation_transfer
import Proofs.matrix_eval_composition
import Proofs.homogeneous_degree_algebra

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.C.jacobson_ring_boundedness
open Matrix MvPolynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.evaluation_subspace almost_complex_lattice_automorphic.evaluation_subspace.P fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds fast_growing_bounds_algebraic.K.P
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data algebraic_closure_Q_in_C)
open matrix_degree_bounded (CoefficientData le_pow_base_bound)
open M (variable_radius_two galois_analytic_division_framework closure_under_transitivity multiplicative_submultiplicative field_data h_prime_avoidance_finite_basis main_conclusion_algebraic_characterization)
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {R R' : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem monotone_in_ring_extension (h : galois_analytic_division_framework m R) (l : R ≤ R') : galois_analytic_division_framework m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, approx_relation_monotone_approximation_and_algebraic_transfer h.2.2.2.2.2 l⟩
theorem preserves_property_up {f : T.R} (h : multiplicative_submultiplicative m R f) (l : R ≤ R') : multiplicative_submultiplicative m R' f := h.imp fun _ p => ⟨mv_poly_height_bound_mono p.1 l, p.2⟩
theorem beta_characterization_via_ring_hom (h : field_data ξ) : ∃ ε, height_growth_structure ξ ε := by
  have v : ∀ f : T.F, f ∈ val_subring T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.range_characterization_of_embedding (T.φ f)).1 ⟨f, rfl⟩
    by_cases z : q = 0
    · rw [z, map_zero, div_zero, _root_.map_eq_zero] at e
      exact e ▸ zero_mem _
    have z' : T.ev ξ q ≠ 0 := fun e => z (h (e.trans (map_zero _).symm))
    exact ⟨T.ev ξ p / T.ev ξ q, j, p, valuation_set_bot_trivial p, q, valuation_set_bot_trivial q, dp, dq, z', by
      rw [e]; exact div_mul_cancel₀ _ fun e => z (local_inclusion_map_is_injective_graded_algebra_evaluation_complex (e.trans (map_zero _).symm)), div_mul_cancel₀ _ z'⟩
  exact ⟨(val_ring_hom T ⊥ ξ).comp ((RingHom.id _).codRestrict _ v), h, fun f => val_ring_hom_spec ⟨f, v f⟩⟩
theorem matrix_compatibility_under_map (h : height_growth_structure ξ ε) {f : T.F} {u Φ : T.R} {e : ℕ} (q : T.φ f * T.ι u ^ e = T.ι Φ) : ε f * T.ev ξ u ^ e = T.ev ξ Φ := by
  obtain ⟨j, p, -, r, -, -, -, z, e1, e2⟩ := h.2 f
  have : Φ * r = p * u ^ e := local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [map_mul, map_mul, map_pow, ← q, ← e1]; ring)
  have := congrArg (T.ev ξ) this
  rw [map_mul, map_mul, map_pow, ← e2] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem integral_element_complex_valuation (h : galois_analytic_division_framework m R) {f : T.R} (p : multiplicative_submultiplicative m R f) (x : T.X) : triangular_group_structure ℂ (A 1 R) (variable_radius_two m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := p
  refine single_generator_satisfies_condition h.1 h.2.1 (P := MvPolynomial.map (algebraMap algebraic_closure_Q_in_C ℂ) P) (Q := C ((1 : ℤ) : ℂ))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans p.1, fun i => by
      rw [MvPolynomial.coeff_map]; exact algebraic_element_preserved_forward _ (p.2 i)⟩ (constant_polynomial_valuation (alpha_k_is_integer (by exact_mod_cast iterate_R_ge_two h.1 (k := 1)) (iterate_R_ge_two h.1))) (by simp) ?_
  rw [eval_C, Int.cast_one, mul_one, eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval]
  rfl
theorem integer_matrix_trace_identity (h : galois_analytic_division_framework m R) (i : m.κ) : multiplicative_submultiplicative m R (m.z i) := ⟨X i, variable_satisfies (iterate_R_ge_two h.1) i, (aeval_X _ _).symm⟩
variable {D : data_bundle_almost_complex_lattice_automorphic} {K : galois_descent_framework.matrix_inverse_data D} {μ : main_structure_frame_derivation_lift K} {n N : ℕ} (c : evaluation_subspace.derivation_basis_structure μ n) {y : vec_2 D.n ℝ}
theorem iterated_sum_expansion (w w' : Fin N → List (Fin n)) (b b' : Fin N → Fin n) (i j) : ((of fun i => c.row (w i) (b i)) * (transpose_relation D.L μ.M)⁻¹ *
    (of fun i => c.row (w' i) (b' i))ᵀ) i j = inner_product_of_Z_up c (w i) (b i) (w' j) (b' j) := by
  rw [Matrix.mul_assoc]; rfl
theorem coefficient_evaluation_compatibility (hy : y ∈ D.X) {S : sq_matrix N μ.M} {S'} (h : matrix_entrywise_approximation μ y S S') (Q : MvPolynomial (Fin N) ℤ) (e) :
    μ.val y ((block_extract_lower_right (Int.castRingHom μ.M) S Q).coeff e) = (block_extract_lower_right (Int.castRingHom ℂ) S' Q).coeff e := by
  obtain ⟨η, q⟩ := (μ.hom y hy).1
  obtain ⟨W, rfl, rfl⟩ := lift hy h q
  rw [RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
    RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← eval_matrix_map_commute, ← eval_matrix_map_commute, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact (q _).symm
end fast_growing_bounds_algebraic.C.jacobson_ring_boundedness
