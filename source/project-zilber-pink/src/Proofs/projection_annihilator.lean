import Proofs.matrix_reduction_mod
import Proofs.p_adic_matrix_approximation
import Proofs.lie_algebra_complexification
import Proofs.exp_conjugation_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open Matrix almost_complex_lattice_automorphic.matrix_degree_bounded Complex
open L (ad_antisymmetric_simultaneous_diagonalization_lie ad_antisymmetry_lie_algebra_adjoint_properties ad_zero_simultaneous_diagonalization_lie ad_smul_linear_bilinear_symplectic_bounds ad_complex_lifts_real mat_vec_mul_commutes_real_embedding complex_set_is_real_embedding dot_product_symmetry ad_skew_orthogonality one_over_E_positive exp_ad_preserves_set)
namespace span_of_bilinear_pair
open scoped ComplexOrder in
theorem unit_sum_mod_p (D : data_bundle_almost_complex_lattice_automorphic) : ∃ ε : sq_matrix D.n ℂ, (∀ x, (∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0) ↔ ε *ᵥ x = x) ∧ ∀ a, ε * ad D.L ℂ a = ad D.L ℂ a * ε := by
  have m : ∀ x, x ∈ ⨅ y ∈ D.X, LinearMap.ker (D.embed_right_real y).mulVecLin ↔ ∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0 := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  obtain ⟨ε, e1, e2, g_inverse_lipschitz⟩ := existence_of_commuting_projection (dot_product_symmetry (L := D.L)) (⨅ y ∈ D.X, LinearMap.ker (D.embed_right_real y).mulVecLin) fun x a b => by_contra fun z => by
    have p := ((one_over_E_positive D.mem.2).dotProduct_mulVec_pos z).ne'
    rw [show Matrix.map (-(transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2)) : sq_matrix D.n ℝ) ofReal = -(transpose_relation D.L ℂ * (1 + (2 : ℂ) • D.embed_right_real D.y₀ ^ 2)) by
      rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, complex_set_is_real_embedding]
      ext i j
      simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite ofReal], neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, (m x).1 a _ (mem_connectedComponentIn D.mem), mulVec_zero, smul_zero, add_zero, dotProduct_neg,
      b _ ((m _).2 fun y t => funext fun i => ?_), neg_zero] at p
    · exact p rfl
    · simpa [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, mulVec, dotProduct] using congrArg star (congrFun ((m x).1 a y t) i)
  refine ⟨ε, fun x => ⟨fun h => e2 x ((m x).2 h), fun h => (m x).1 (h ▸ e1 x)⟩, fun a => g_inverse_lipschitz _ (fun x h => (m _).2 fun y t => ?_)
    (ad_skew_orthogonality a)⟩
  have k := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate y) x
  rw [show ad D.L ℂ (unit_conjugate y) *ᵥ x = 0 from (m x).1 h y t, ad_zero_simultaneous_diagonalization_lie, eq_comm, sub_eq_zero] at k
  rw [ad_antisymmetric_simultaneous_diagonalization_lie a, mulVec_neg, mulVec_mulVec, data_bundle_almost_complex_lattice_automorphic.embed_right_real, k, show ad D.L ℂ x * ad D.L ℂ (unit_conjugate y) = 0 from ext_of_mulVec_single fun i => ?_,
    zero_mulVec, neg_zero]
  rw [zero_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie (unit_conjugate y), show (Pi.single i 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single i 1) from funext fun j => by
    simp [unit_conjugate, Pi.single_apply, apply_ite ofReal], ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, mulVec_neg, neg_eq_zero]
  exact matrix_ode_invariant_subspace _ _ y fun s => by
    rw [← ad_smul_linear_bilinear_symplectic_bounds, ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]
    exact (m x).1 h _ (exp_ad_preserves_set _ t)
end span_of_bilinear_pair
open span_of_bilinear_pair
theorem identity_lift_in_equivalence_class (poly_size_bound : transfer_structure_congruence.central_element_commutation_transfer_structure_congruence) : valuation_compatibility_integral_extension_automorphism := fun D C p hp v σ d α β y y' x x' u u' c h m m' l o => by
  have q := hp.out.pos
  let f : sq_matrix D.n v.V →+* sq_matrix D.n ℂ := v.V.subtype.mapMatrix
  have frobenius_lift_degree_bound_result : ∀ A : sq_matrix D.n ℤ, f ((Int.castRingHom v.V).mapMatrix A) = le_pow_base_bound (map_int_to_rat A) := fun A => Matrix.ext fun i j =>
    (map_intCast v.V.subtype _).trans (Rat.cast_intCast _).symm
  have qs : ∀ (e : ℕ) (A : sq_matrix D.n ℚ), le_pow_base_bound ((e : ℚ) • A) = (e : ℂ) • le_pow_base_bound A := fun e A => Matrix.ext fun i j =>
    (Rat.cast_mul _ _).trans (congrArg (· * _) (Rat.cast_natCast e))
  have integrated_slice_measure : ∀ (g : sq_matrix D.n v.V) (z : vec_2 D.n ℂ), (∀ i, z i ∈ v.V) → ∀ i, (f g *ᵥ z) i ∈ v.V := fun g z a i =>
    show ∑ j, (g i j).1 * z j ∈ v.V from sum_mem fun j _ => mul_mem (g i j).2 (a j)
  have lim : ∀ {y y' u}, C.is_Galois_equivariant_pair σ y y' u → ∃ g g' : sq_matrix D.n v.V, matrix_entrywise_analytic_analytic_matrix_implicit_function p g u ∧ f g * f g' = 1 ∧
      ∀ z : vec_2 D.n ℂ, (∀ i, (f g *ᵥ z) i ∈ v.V) ↔ ∀ i, z i ∈ v.V := fun m => by
    obtain ⟨w, complement_wrt_subalgebra_sup, i⟩ := C.inv _ _ _ _ m
    obtain ⟨g, a⟩ := matrix_p_adic_limit_exists_matrix_modular_reduction_p_adic c q (C.wf _ _ _ _ m).2.2.2.1
    obtain ⟨g', a'⟩ := matrix_p_adic_limit_exists_matrix_modular_reduction_p_adic c q (C.wf _ _ _ _ complement_wrt_subalgebra_sup).2.2.2.1
    have e : f g' * f g = 1 := by rw [← map_mul, (a'.mul a).eq c q (approx_matrix_int_cast 1) i, map_one, map_one]
    refine ⟨g, g', a, mul_eq_one_comm.1 e, fun z => ⟨fun b => ?_, integrated_slice_measure g z⟩⟩
    have := integrated_slice_measure g' _ b
    rwa [mulVec_mulVec, e, one_mulVec] at this
  obtain ⟨g, g', a, i, b⟩ := lim m
  obtain ⟨g₁, -, a₁, -, b₁⟩ := lim m'
  obtain ⟨e, A, B, e0, hA, hB, l⟩ := l
  have k : f g₁ * le_pow_base_bound α = le_pow_base_bound β * f g := lift_factorization_existence (K := ℂ) e0 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← qs, ← hA, ← hB, ← frobenius_lift_degree_bound_result, ← frobenius_lift_degree_bound_result, ← map_mul, ← map_mul,
      (a₁.mul (approx_matrix_int_cast A)).eq c q ((approx_matrix_int_cast B).mul a) l])
  obtain ⟨ε, e1, e2⟩ := unit_sum_mod_p D
  have cm : f g * ε = ε * f g := matrix_membership_via_q_linear_maps ((LinearMap.mulLeft ℂ (f g)).eqLocus (LinearMap.mulRight ℂ (f g))) ε fun φ => by
    obtain ⟨t, t0, Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := den (ε.map φ)
    have one_point_weighted_sum_probabilistic_independence_bounds : map_int_to_rat Z = (t : ℚ) • ε.map φ := Matrix.ext one_point_weighted_sum_probabilistic_independence_bounds
    refine lift_factorization_existence (K := ℂ) t0 (show (t : ℂ) • (f g * le_pow_base_bound (ε.map φ)) = (t : ℂ) • (le_pow_base_bound (ε.map φ) * f g) from ?_)
    rw [← mul_smul_comm, ← smul_mul_assoc, ← qs, ← one_point_weighted_sum_probabilistic_independence_bounds, ← frobenius_lift_degree_bound_result, ← map_mul, ← map_mul, (a.mul (approx_matrix_int_cast Z)).eq c q ((approx_matrix_int_cast Z).mul a)
      (poly_size_bound D C σ y y' u m Z fun s => norm_injective ?_)]
    rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, one_point_weighted_sum_probabilistic_independence_bounds, smul_mul_assoc, mul_smul_comm, commuting_integer_matrix_preserved_by_q_linear_map φ]
    rw [show (ad D.L ℤ s).map (Int.cast : ℤ → ℂ) = ad D.L ℂ fun i => s i from Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, -zsmul_eq_mul], e2]
  intro z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = f g *ᵥ w := ⟨f g' *ᵥ z, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [b, mulVec_mulVec, ← k, ← mulVec_mulVec, b₁]
  refine o w ((e1 w).2 ?_)
  have := congrArg (f g' *ᵥ ·) ((e1 _).1 hz)
  simpa only [mulVec_mulVec, ← cm, ← mul_assoc, mul_eq_one_comm.1 i, one_mul, one_mulVec] using this
end almost_complex_lattice_automorphic.integral_extension_automorphism
