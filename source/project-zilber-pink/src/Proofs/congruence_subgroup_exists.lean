import Proofs.galois_descent_valuation_4
import Proofs.bounded_field_degree_2
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
open Matrix Polynomial
open scoped IntermediateField
open frobenius_lift_framework (graded_structure map_int_to_rat)
open N.bounded_integrality (bounded_integral_element_bounded_integrality nat_is_integral_bounded_integrality)
variable {p n m l : ℕ} (e : Loc p)
theorem level_two_congruence_subgroup_exists (lb : algebraic_group_decomposition.torus_conjugation_property) (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : condition_level_2_congruence_subgroup := fun D C g _ => by
  obtain ⟨c, -, lb⟩ := lb _ _ _ g.hH.1
  refine ⟨(4 * D.n + 1) * c + 1, by positivity, fun p _ e eg l Λ ϱ j hj E δ x N ⟨t1, t2, sum_bounded_by_next_growth⟩ it ne rk exponential_bound_k_bounded_field_degree_framework max_bound_bounded_arithmetic_instances_3_2 hk fx => ?_⟩
  subst eg
  have σ := e.hH.1
  have hp := e.v.hp.1
  have lc : c < p := (Nat.le_mul_of_pos_left c (Nat.succ_pos _)).trans_lt (Nat.lt_of_succ_lt l)
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := inverse_in_group σ t1
  obtain ⟨triangular_action_conditions, h1, h2, -, ⟨A, hA⟩, -⟩ := K.iff_integral_extension_automorphism.1 hk
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 ((LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (rk.trans (Module.finrank_fin_fun ℂ).symm)))
  obtain ⟨η, -, hη, -⟩ := diagonal_galois_descent e.toLoc it.2
  have one_le_y_x : ϱ⁻¹ * E * (S * ϱ) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hS, one_mul, minimum_exponential_sum_implies_zero_derivative]
  have y0_in_domain_X : diagonal η * ϱ⁻¹ = ϱ⁻¹ * e.C j := by rw [← hη, mul_assoc, r2, mul_one]
  have y2 : ϱ⁻¹ * E * matrix_degree_bounded.le_pow_base_bound δ = diagonal η * (ϱ⁻¹ * E) := by
    rw [Matrix.mul_assoc, ← exponential_bound_k_bounded_field_degree_framework, ← Matrix.mul_assoc, ← Matrix.mul_assoc, y0_in_domain_X]
  have h_zero_set_cover : ∀ P : ℚ[X], aeval δ P = 0 → ∀ i, aeval (η i) P = 0 := fun P z i =>
    (eval_map_algebraMap P _).symm.trans (eigenvalue_polynomial_root one_le_y_x y2 (dual_annihilator_of_submodule z) i)
  have def_delta_weighted_term : ∀ i, IsIntegral ℤ (N * η i) := fun i => ⟨_, A.charpoly_monic, by
    have := eigenvalue_polynomial_root (A := A.map (algebraMap ℤ ℂ)) (d := (N : ℂ) • η) one_le_y_x (by
      rw [diagonal_smul, Matrix.smul_mul, ← y2, ← Matrix.mul_smul]
      exact congrArg _ (Matrix.ext fun a b => by
        have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hA a b)
        simpa [map_int_to_rat] using this)) (aeval_self_charpoly _) i
    rwa [charpoly_map, eval_map] at this⟩
  have monomial_to_poly := minpoly.monic (Matrix.isIntegral δ)
  have basis_product : algebraic_group_decomposition.G e.H Λ (⊤ : Subring ℂ) ≤ algebraic_group_decomposition.G e.H ⊤ ⊤ := by
    refine sup_le le_sup_left (Submonoid.closure_le.2 ?_)
    rintro _ ⟨i, a, -, b⟩
    exact Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, a, trivial, b⟩)
  have nm := (property_N D x max_bound_bounded_arithmetic_instances_3_2 δ h2.1 ((isUnit_iff_isUnit_det δ).1 (IsUnit.of_mul_eq_one _ h1)).ne_zero fx).2.2.1
  obtain ⟨t, u1, double_submodule_via_product⟩ := lb ⊤ ℂ e.w.V ⟨_, (e.valuation_power_set_bound _).2 (by
      rw [map_inv₀, e.nonunit_iff_valuation_lt_one (hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 lc.not_ge)).symm, inv_one]),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩ _ (pow_mem (natCast_mem _ p) (Nat.log p ((2 * N) ^ (4 * D.n + 1))))
    _ it.2 (fun i o _ => by
      have n1 := ne i o
      rw [hη, diagonal_apply_eq] at n1 ⊢
      have := unit_equation_bound e.toLoc triangular_action_conditions n1 (def_delta_weighted_term i) δ.charpoly_monic (h_zero_set_cover _ (aeval_self_charpoly δ) i) fun τ => nm _ (monomial_to_poly.mem_rootSet.2
        ((aeval_algHom_apply τ.toRingHom.toRatAlgHom _ _).trans (by rw [h_zero_set_cover _ (minpoly.aeval ℚ δ), map_zero])))
      rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at this)
    _ (basis_product r1) (e.C j)
    (map_preserves_group_membership two_ne_zero.isUnit e.K.subtype (fun _ h => h) hj) (by rw [hη, y0_in_domain_X])
  obtain ⟨d, d₀, rfl, v1, v2⟩ := diagonal_galois_descent e.toLoc u1
  have z : ∀ i, d i * d₀ i ≠ 0 := fun i => e.v.ν.ne_zero_iff.1 ((v2 i).2.trans_ne one_ne_zero)
  have inv_apply_2 : ∀ d : vec_2 e.s.N ℂ, (∀ i, d i ≠ 0) → (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := fun d h => inv_eq_right_inv (by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (h i)))
  have m0 : diagonal d₀ ∈ algebraic_group_decomposition.G e.H Λ ⊤ := Submonoid.mem_sup_left (v1 (.id ℂ))
  refine ⟨ϱ * diagonal d₀, Nat.log p ((2 * N) ^ (4 * D.n + 1)) * c, ⟨mul_mem t1 m0, fun i j => by
    rw [mul_diagonal]; exact (t2 i j).mul (v2 j).1, fun τ h => ?_⟩, fun g h => ⟨h.1, ?_⟩, ?_, fun i j => ?_⟩
  · obtain ⟨a, b⟩ := sum_bounded_by_next_growth τ h
    rw [Matrix.mul_inv_rev, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    refine ⟨mul_mem (inverse_in_group σ m0).1 (mul_mem a (Submonoid.mem_sup_left (v1 τ))), fun j o => (b j o).imp fun i k i' n => ?_⟩
    rw [inv_apply_2 _ fun i => right_ne_zero_of_mul (z i), diagonal_mul, diagonal_map (map_zero τ), mul_diagonal, k i' n, zero_mul, mul_zero]
  · obtain ⟨d', -, k, -⟩ := diagonal_galois_descent e.toLoc h.2
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ ϱ⁻¹, mul_assoc _ _ ϱ, k, mul_assoc, (commute_diagonal d' d₀).eq, ← mul_assoc,
      (inverse_in_group σ m0).2.2, one_mul, ← k]
    exact h.2
  · rw [pow_mul]
    refine ((Nat.pow_le_pow_left ((Nat.pow_log_le_self p (by positivity)).trans (Nat.pow_le_pow_left ((mul_comm _ _).trans_le
      (Nat.mul_le_mul_left N hp.two_le)) _)) c).trans_eq (pow_mul _ _ _).symm).trans
      (Nat.pow_le_pow_right (mul_pos triangular_action_conditions hp.pos) (Nat.le_succ _))
  · have := (e.valuation_power_set_bound _).1 (double_submodule_via_product i j).2
    rw [Matrix.mul_inv_rev, inv_eq_left_inv r2, inv_apply_2 _ fun i => left_ne_zero_of_mul (z i), mul_diagonal, ← pow_mul, map_mul, map_pow,
      e.v.hp.2, inv_pow, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) _), mul_one, ← mul_one (e.v.ν _), ← (v2 j).2, ← map_mul,
      mul_assoc, inv_mul_cancel_left₀ (left_ne_zero_of_mul (z j))] at this
    rwa [mul_diagonal]
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B
