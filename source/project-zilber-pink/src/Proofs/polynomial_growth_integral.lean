import Proofs.block_matrix_factorization_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
open Matrix Finset Polynomial

def rho_structure (f : ℕ → ℕ) : Prop := ∃ c, ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
theorem rho_structure.const (n : ℕ) : rho_structure fun _ => n := ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem rho_structure.identity_is_polynomial_growth : rho_structure fun Y => Y := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem rho_structure.mul {f g : ℕ → ℕ} : rho_structure f → rho_structure g → rho_structure fun Y => f Y * g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)⟩
theorem rho_structure.add {f g : ℕ → ℕ} : rho_structure f → rho_structure g → rho_structure fun Y => f Y + g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega⟩
theorem rho_structure.pow {f : ℕ → ℕ} (n : ℕ) : rho_structure f → rho_structure fun Y => f Y ^ n := fun ⟨a, ha⟩ => ⟨a * n, fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n⟩

theorem M_of {a b c d e : ℕ} (h : a + b + (c + d) ≤ e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by omega
def definable_by_bounded_degree_polynomials {g d : ℕ} (V : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ) (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ) :
    Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := {A | ∃ (N : ℕ) (l : Fin d), N ≤ V * V ∧ A.map (algebraMap ℤ ℚ) = (N : ℚ) • (σ * main_hypotheses_bundle_automorphic_transfer_framework_2 C l * σ')}
theorem integral_matrix_properties {g d T V : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G u : Matrix (Fin d) (Fin d) ℝ} {σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ}
    {σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ} (discriminant_of_z : data_structure_height_bounds_and_theta_series_approximation 1 C) (cayley_transform_cayley_transform_exponential : permutation_coding_structure (R C)) (hG : subspace_data_structure G) (b : adjoint_pair_integral_symplectic_embedding G (R C) (-R C)) (t : -(R C * R C).trace ≤ T)
    (T1 : 1 ≤ T) (gl_lift_valuation_cover : 2 ≤ V) (formal_derivative_lift : d ≤ V) (conjecture_implies_weak_conjecture : T ^ d ≤ V) (hp : Commute u (R C) ∧ u * u = -1) (y : structure_factorization_bound V (-J (Fin g) ℚ) 1 σ σ')
    (double_poly_map : subspace_data_structure (-(J (Fin g) ℝ * (R σ * u * R σ')))) (ad_J_is_idempotent_cubed : ∀ k, adjoint_pair_integral_symplectic_embedding (J (Fin g) ℚ) (σ * main_hypotheses_bundle_automorphic_transfer_framework_2 C k * σ') (-(σ * main_hypotheses_bundle_automorphic_transfer_framework_2 C k * σ'))) :
    (R σ * u * R σ' * (R σ * u * R σ') = -1 ∧ subspace_data_structure (-(J (Fin g) ℝ * (R σ * u * R σ')))) ∧
      R σ * u * R σ' ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' definable_by_bounded_degree_polynomials V C σ σ') ∧ ∀ A ∈ definable_by_bounded_degree_polynomials V C σ σ',
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ V ^ 8 ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ definable_by_bounded_degree_polynomials V C σ σ', A * A' = A' * A := by
  obtain ⟨-, w, hw⟩ := cayley_transform_cayley_transform_exponential.z_in_odd_power_span hG b hp.1 hp.2
  have s := hp.2
  have mm : ∀ A B : Matrix (Fin d) (Fin d) ℚ, σ * A * σ' * (σ * B * σ') = σ * (A * B) * σ' := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc σ' σ, y.construct_vector_from_key, Matrix.one_mul]
  refine ⟨⟨by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), bad_reduction_condition y.construct_vector_from_key, Matrix.one_mul, ← Matrix.mul_assoc u, s]
              simp [bad_reduction_condition y.period_domain_implies_product_expansion], double_poly_map⟩, ?_, ?_⟩
  · rw [hw, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun l _ => ?_
    obtain ⟨N, n0, n1, shift_two⟩ := ((y.seminorm_vanishes_on_j.mul (integrality_preserved_under_construction discriminant_of_z l)).mul y.vanishing_on_invertible_R_matrices).eval2_U_j_scaling
    obtain ⟨A, hA⟩ := shift_two.int
    have : R σ * w l • main_hypotheses_bundle_automorphic_transfer_framework_2 (R C) l * R σ' = (w l / N) • A.map (Int.cast : ℤ → ℝ) := by
      rw [show A.map (Int.cast : ℤ → ℝ) = R (A.map (algebraMap ℤ ℚ)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, hA]
      simp [real_map_commutes_with_matrix_power, smul_smul, n0.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ⟨N, l, by rwa [mul_one] at n1, hA⟩, rfl⟩)
  rintro A ⟨N, l, n1, hA⟩
  have inj := Matrix.map_injective (m := Fin g ⊕ Fin g) (n := Fin g ⊕ Fin g) (algebraMap ℤ ℚ).injective_int
  have transition_matrix_e7_padic_matrix_and_dense_action : Aᵀ * J (Fin g) ℤ = J (Fin g) ℤ * -A := inj (by
    simpa only [Matrix.map_mul, map_J, transpose_map, Matrix.map_neg _ (map_neg (algebraMap ℤ ℚ)), hA, smul_neg, adjoint_pair_integral_symplectic_embedding] using (ad_J_is_idempotent_cubed l).smul (N : ℚ))
  refine ⟨?_, by rw [transition_matrix_e7_padic_matrix_and_dense_action, mul_neg, neg_add_cancel], ?_⟩
  · have z := basis_vector_has_property_G hG b (by exact_mod_cast (by omega : 1 ≤ T)) t l
    have z' := (neg_le_abs _).trans (hG.trace_scaling_relation (z.mul z (by positivity)))
    have e : (((A * A).trace : ℤ) : ℚ) = N * N * (main_hypotheses_bundle_automorphic_transfer_framework_2 C l * main_hypotheses_bundle_automorphic_transfer_framework_2 C l).trace := by
      rw [show (((A * A).trace : ℤ) : ℚ) = ((A * A).map (algebraMap ℤ ℚ)).trace by simp [trace], Matrix.map_mul, hA, smul_mul_smul_comm, mm,
        trace_smul, trace_mul_cycle, y.construct_vector_from_key, one_mul]; rfl
    rw [← real_map_commutes_with_matrix_power, ← R_mul_integral_symplectic_embedding, R_trace_eq_trace, Fintype.card_fin] at z'
    rw [mul_assoc _ Aᵀ, transition_matrix_e7_padic_matrix_and_dense_action, ← mul_assoc, J_squared, neg_mul_neg, one_mul]
    have l1 : N * N * (d * (1 + T ^ d * T ^ d)) ≤ V ^ 8 := by
      calc _ ≤ V * V * (V * V) * (V * (V * V + V * V)) := by gcongr <;> first | omega | nlinarith
        _ = 2 * V ^ 7 := by ring
        _ ≤ _ := by rw [pow_succ' V 7]; gcongr
    have choice_q_H_pi_bound : -(main_hypotheses_bundle_automorphic_transfer_framework_2 C l * main_hypotheses_bundle_automorphic_transfer_framework_2 C l).trace ≤ (d * (1 + T ^ d * T ^ d) : ℕ) := by exact_mod_cast z'
    have m_divisible_by_three : (-((A * A).trace : ℤ) : ℚ) ≤ (V ^ 8 : ℕ) := by
      rw [e, ← mul_neg]; exact (mul_le_mul_of_nonneg_left choice_q_H_pi_bound (by positivity)).trans (by exact_mod_cast l1)
    exact_mod_cast m_divisible_by_three
  · rintro A' ⟨N', l', -, hA'⟩
    exact inj (by simp only [Matrix.map_mul, hA, hA', smul_mul_smul_comm, mm, mul_comm (N : ℚ), (commute_odd_power_matrix (commute_odd_power_matrix (Commute.refl C) l).symm l').eq])

theorem main_reduction_to_integral_matrices (witt_trunc_lift : ∀ m, ∃ c, reduced_theta_data m c) (m d : ℕ) : ∃ c₀, ∀ c ≥ c₀, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    digit_weighted_with_piecewise_gamma a = d → ψᵀ = -ψ → ψ.det ≠ 0 → adjoint_pair_integral_symplectic_embedding ψ a (-a) → Irreducible (minpoly ℚ a) → data_structure_height_bounds_and_theta_series_approximation X ψ → data_structure_height_bounds_and_theta_series_approximation X ψ⁻¹ → data_structure_height_bounds_and_theta_series_approximation 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, subspace_data_structure Q ∧ adjoint_pair_integral_symplectic_embedding Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ subspace_data_structure (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), subspace_data_structure Q → j * R a = R a * j → adjoint_pair_integral_symplectic_embedding (R ψ) j (-j) → (∀ i, structure_idempotent_commutation ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + digit_weighted_with_piecewise_gamma a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        main_conjunction_structure ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  obtain ⟨c₁, s1⟩ := witt_trunc_lift d
  obtain ⟨c₂, s2⟩ := witt_trunc_lift m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : rho_structure t := ht ▸ (rho_structure.const _).mul (rho_structure.identity_is_polynomial_growth.mul rho_structure.identity_is_polynomial_growth)
  obtain ⟨k, hk⟩ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (c₁ + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (c₂ + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => M_of (hk Y h)
  refine ⟨k * 5 * 4, ?_⟩
  rintro c hc ψ a X u rfl hψ u0 property_B_monotone_in_R ir h_pderiv_analytic h_cross_ratio_derivation derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities ta hu ⟨Q₀, q0, q_bracket_bound⟩
  have d0 : 0 < digit_weighted_with_piecewise_gamma a := ir.natDegree_pos
  have : NeZero (digit_weighted_with_piecewise_gamma a) := ⟨d0.ne'⟩
  have good_dim : digit_weighted_with_piecewise_gamma a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have f_i_nonzero := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have relation_monotone_zero_level := Nat.factorial_le good_dim
  obtain ⟨C, discriminant_of_z, derivation_vanishes_on_k0⟩ := comp ir derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities
  obtain ⟨Y₀, y0_in_domain_X, -⟩ := vanishing_of_matrix_power ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have proj_second_component : R a * R (kronecker_vector_matrix a 1) = R (kronecker_vector_matrix a 1) * R C := by simpa using congrArg R (derivation_vanishes_on_k0 1)
  have cayley_transform_cayley_transform_exponential : permutation_coding_structure (R C) := fun l => by
    have e : ∀ l : Fin (digit_weighted_with_piecewise_gamma a), R (kronecker_vector_matrix a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← R_pow_integral_symplectic_embedding]; simp [R, kronecker_vector_matrix, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← bad_reduction_condition y0_in_domain_X, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (kronecker_vector_matrix a 1) = R (kronecker_vector_matrix a 1) * R C ^ l.1 by
        simpa using aeval_intertwining proj_second_component (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      bad_reduction_condition y0_in_domain_X, Matrix.one_mul]
  have hG := q0.pull (bad_reduction_condition y0_in_domain_X)
  have b := q_bracket_bound.polynomial_nat_bounded_by_power proj_second_component
  have o : growth_bound_structure ((R (kronecker_vector_matrix a 1))ᵀ * Q₀ * R (kronecker_vector_matrix a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← proj_second_component, ← mulVec_mulVec]
    exact (q0.has_transition q_bracket_bound).2.mono q0 (by rw [neg_mul, trace_neg, ← R_mul_integral_symplectic_embedding, R_trace_eq_trace]; exact_mod_cast ta) _
  have complex_analytic_bound : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.trace_scaling_relation (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ good_dim).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have metric_det_is_unit : ∀ i, u i * R (kronecker_vector_matrix a 1) = R (kronecker_vector_matrix a 1) * aeval (R C) (P i) := fun i => hP i ▸ aeval_intertwining proj_second_component _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨aeval_intertwining rfl _, lift_factorization_existence (bad_reduction_condition y0_in_domain_X) (by
    rw [← Matrix.mul_assoc, ← metric_det_is_unit, Matrix.mul_assoc, ← metric_det_is_unit, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (digit_weighted_with_piecewise_gamma a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := tb _ le_rfl
  have kappa_injective := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 double_poly_map ad_J_is_idempotent_cubed using main_application_U s1 (g2.trans (two_mul g).symm) discriminant_of_z cayley_transform_cayley_transform_exponential hG b (complex_analytic_bound _ sum_bounded_by_next_growth) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => definable_by_bounded_degree_polynomials ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (integral_matrix_properties discriminant_of_z cayley_transform_cayley_transform_exponential hG b (complex_analytic_bound _ sum_bounded_by_next_growth) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (double_poly_map _ (hp i))
      (ad_J_is_idempotent_cubed _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨opaque_implication_3, implies_four_properties, implies_conjunction_of_properties⟩ := tb (X + B + 2) (by omega)
  have matrix_right_inverse := (hk (X + B + 2) (by omega)).2.2.2
  have matrix_left_inverse := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have roundtrip : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) implies_four_properties
  obtain ⟨φ, φ', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := index_type_constructor (W := (X + B + 2) ^ k) (T := t (X + B + 2)) cayley_transform_cayley_transform_exponential hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans matrix_left_inverse))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans matrix_left_inverse)) (by simp; omega) (le_trans (by nlinarith) implies_four_properties) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := row_update_single s2 ir derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities hψ u0 property_B_monotone_in_R (g2.trans (two_mul g).symm) derivation_vanishes_on_k0 cayley_transform_cayley_transform_exponential (complex_analytic_bound _ (implies_conjunction_of_properties.trans roundtrip)) (h_pderiv_analytic.mono (t8.trans roundtrip))
        (h_cross_ratio_derivation.mono (t8.trans roundtrip)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [lift_factorization_existence (bad_reduction_condition y0_in_domain_X) ((metric_det_is_unit 0).symm.trans (z.1 ▸ metric_det_is_unit 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A.trans (Nat.cast_le.2 l)⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
