import Proofs.lifting_property_integrality
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_scaling
import Proofs.lifting_approximation_properties
import Proofs.local_ring_factorial_unit
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing
variable {Λ : lie_algebra_basis_structure l} {ν μ : Fin l → ℤ}
theorem Std.std_factorial_conditions (σ : Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → unit_separated_ring H R ∧ graded_hopf_algebra_structure H R ∧ isomorphism_data_affine_map_intertwining H R ∧ bounded_commuting_family H R :=
  fast_growing_bounds_algebraic.bounded_field_degree_framework.filter_add_step 1 σ.sum_of_coefficients fun _ => fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_search_A1 σ.sum_of_coefficients (fast_growing_bounds_algebraic.algebraic_group_decomposition.exists_factorial_unit_implies_properties σ)
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : local_ring_lift_structure p φ)
include w
end
theorem finite_generation_from_existence (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) : pade_approximation_main.finite_generation_property_pade_approximation_main := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.std_factorial_conditions
  refine (torus_integral_analyticity.local_ring_factorial_unit_condition leaf_2 s c).compose_bounded_search_witness fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := local_lift_construction leaf_2 e
  have γ := (hc e.W (w.lift_mul_invariance (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 double_submodule_via_product => ?_, finite_transversal ⟨fun x x' => ∃ g : sq_matrix e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      pade_approximation_main.diagonal_twist p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z integer_matrix_one y total_scale using fun a b => w.distribution_concentration_property (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.sigma_on_W a b - g a b)
    obtain ⟨g', -, -, eta2_over_eta3_cubed⟩ := γ.G_has_inverses g1
    have extract_witness_from_existential_bounded_field_degree_framework : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.constant_direction_field.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * pade_approximation_main.diagonal_twist p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [pade_approximation_main.diagonal_twist, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, boolean_component_weight⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (pade_approximation_main.diagonal_twist p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.lift_zmod_equidistribution_approximation.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework k)).1, fun k => (abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework k)).2⟩, fun a b => ⟨z a b, integer_matrix_one a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [boolean_component_weight, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', eta2_over_eta3_cubed, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (total_scale a b)))
  exact co e.W (.id _) e.sigma_on_W N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (double_submodule_via_product a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)
end almost_complex_lattice_automorphic.algebraic_group_decomposition
