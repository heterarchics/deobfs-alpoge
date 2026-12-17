import Proofs.bounded_height_decomposition
import Proofs.rational_integer_multiples
import Proofs.bounded_predicate_tower
set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.polynomial_bound_closure
def extract_witness_from_existential_bounded_field_degree_framework {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
end fast_growing_bounds_algebraic.polynomial_bound_closure
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open Matrix
theorem _root_.fast_growing_bounds_algebraic.polynomial_bound_closure.at_2m_plus_3 (m : ℕ) : fast_growing_bounds_algebraic.polynomial_bound_closure.extract_witness_from_existential_bounded_field_degree_framework (fun h : monic_polynomial_separation => h m) (2 * m + 3) := by
  intro ψ e g B hψ hd h_combined_map e_intertwining heB e2_intertwining heψ hr
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator, h_integral_valued, denominator_bound_3⟩ := h_combined_map
  obtain ⟨pm_identity, norm_inv_two_rat_le_one, h_q2_b_nonneg, h_q2_nat_degree⟩ := e_intertwining
  obtain ⟨root_of_unity_map, h_approx_3, h_eb_root, h_extra_23⟩ := heB
  have h1 : ∀ i j, q_mul_is_integer q_bracket_bound (ψ i j) := fun i j => den_dvd_implies_q_mul_integer (denominator_bound_3 i j)
  have h2 : ∀ i j, q_mul_is_integer pm_identity (ψ⁻¹ i j) := fun i j => den_dvd_implies_q_mul_integer (h_q2_nat_degree i j)
  have he : ∀ i j, q_mul_is_integer root_of_unity_map (e i j) := fun i j => den_dvd_implies_q_mul_integer (h_extra_23 i j)
  have hrm : e.rank ≤ m := by simpa using Matrix.rank_le_card_width e
  obtain ⟨k, x, y, hxi, hyi, hxx, h_eval_pair, hxy, hex, h_vanishing_7, hsum⟩ :=
    idempotent_symplectic_decomposition ψ q_bracket_bound pm_identity integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hψ hd h1 h2 m e root_of_unity_map h_approx_3 hrm e2_intertwining heψ he
  obtain ⟨σ', hσ'⟩ : ∃ σ' : Matrix (Fin m) (Fin k ⊕ Fin k) ℚ,
      σ' = Matrix.of fun i a => Sum.elim (fun l => y l i) (fun l => x l i) a := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix (Fin k ⊕ Fin k) (Fin m) ℚ,
      σ = Matrix.of fun a j => Sum.elim (fun l => (x l ᵥ* ψ) j) (fun l => -(y l ᵥ* ψ) j) a := ⟨_, rfl⟩
  have hd_one_one : σ * σ' = 1 := by
    ext a b
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ, hσ', Matrix.mul_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib, bilinear_form_sum_expansion, Matrix.one_apply]
    · simp [hxy]
    · simp [hxx]
    · simp [h_eval_pair]
    · rw [bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation hψ, neg_neg, hxy]; simp [eq_comm]
  have blocks_eq : σ' * σ = e := by
    ext i j
    conv_rhs => rw [hsum]
    simp only [hσ, hσ', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.sum_apply, antisym_matrix_from_vec_mul, Matrix.sub_apply, vecMulVec_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    ring
  have h_inter_prop : σ'ᵀ * ψ * σ' = J (Fin k) ℚ := by
    have left_kernel_of_one_minus_eps : J (Fin k) ℚ = Matrix.fromBlocks 0 (-1) 1 0 := rfl
    rw [left_kernel_of_one_minus_eps]
    ext a b
    rw [congruence_bilinear_form_entry]
    rcases a with l | l <;> rcases b with l' | l' <;>
      simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · simpa using h_eval_pair l l'
    · rw [bilinear_form_antisymmetry_matrix_determinant_diophantine_approximation hψ, hxy]; simp [Matrix.one_apply, eq_comm]
    · rw [hxy]; simp [Matrix.one_apply]
    · simpa using hxx l l'
  have hk : k = g := by
    have r1 : (σ * σ').rank = k + k := by rw [hd_one_one, Matrix.rank_one]; simp
    have r2 : (σ * σ').rank ≤ e.rank := by
      calc (σ * σ').rank = (σ * σ' * (σ * σ')).rank := by rw [hd_one_one, Matrix.one_mul]
        _ = (σ * e * σ').rank := by rw [← blocks_eq]; simp only [Matrix.mul_assoc]
        _ ≤ (σ * e).rank := Matrix.rank_mul_le_left _ _
        _ ≤ e.rank := Matrix.rank_mul_le_right _ _
    have minimum_exponential_sum_implies_zero_derivative : e.rank ≤ k + k := by
      calc e.rank = (σ' * σ).rank := by rw [blocks_eq]
        _ ≤ σ'.rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin k ⊕ Fin k) := Matrix.rank_le_card_width _
        _ = k + k := by simp
    omega
  subst hk
  have pos_power_term : 0 < root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity * q_bracket_bound := by positivity
  have h_choose_property : root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity * q_bracket_bound ≤ (B + 2) ^ (2 * m + 3) := by
    calc root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity * q_bracket_bound ≤ B * (B * B) ^ m * B * B := by gcongr
      _ = B ^ (2 * m + 3) := by ring
      _ ≤ (B + 2) ^ (2 * m + 3) := Nat.pow_le_pow_left (by omega) _
  refine ⟨σ, σ', hd_one_one, blocks_eq, h_inter_prop, ⟨_, pos_power_term, h_choose_property, fun a j => ?_⟩, ⟨_, pos_power_term, h_choose_property, fun i a => ?_⟩⟩
  · apply q_mul_integer_implies_den_dvd pos_power_term
    rcases a with l | l <;> simp only [hσ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact q_mul_integer_dvd ⟨root_of_unity_map * (q_bracket_bound * pm_identity) ^ m * pm_identity, by ring⟩ (vec_mul_matrix_integrality (x l) ψ (hxi l) h1 j)
    · exact q_mul_integer_neg (vec_mul_matrix_integrality (y l) ψ (hyi l) h1 j)
  · apply q_mul_integer_implies_den_dvd pos_power_term
    rcases a with l | l <;> simp only [hσ', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · exact q_mul_integer_dvd ⟨q_bracket_bound, rfl⟩ (hyi l i)
    · exact q_mul_integer_dvd (one_dvd _) (hxi l i)
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
namespace fast_growing_bounds_algebraic.polynomial_bound_closure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.descent_approximation_framework almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding Matrix Finset Polynomial
def domain_conditions (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
section
variable {f g : ℕ → ℕ} {a b : ℕ}
theorem domain_conditions.const (n : ℕ) : domain_conditions n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem domain_conditions.identity_is_polynomial_growth : domain_conditions 1 fun Y => Y := fun _ _ => (pow_one _).ge
theorem domain_conditions.mul (ha : domain_conditions a f) (hb : domain_conditions b g) : domain_conditions (a + b) fun Y => f Y * g Y := fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)
theorem domain_conditions.add (ha : domain_conditions a f) (hb : domain_conditions b g) : domain_conditions (a + b + 1) fun Y => f Y + g Y := fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega
theorem domain_conditions.pow (n : ℕ) (ha : domain_conditions a f) : domain_conditions (a * n) fun Y => f Y ^ n := fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n
end
def ceil_t_pow (m d : ℕ) : ℕ := ((m.factorial + 4 * m + (1 + 1)) * d * 7 * (2 * d + 2) + 2 + 1) * (2 * d + 3 + 1) * (6 * d + 8) +
  (m.factorial + 4 * m + (1 + 1)) * d + 1 + ((((m.factorial + 4 * m + (1 + 1)) * 2 + 2) * m + 2 + 1) * (2 * m + 3 + (d + 2)) * (6 * d + 8) +
    (m.factorial + 4 * m + (1 + 1)) + 1) + 1

end fast_growing_bounds_algebraic.polynomial_bound_closure
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
open fast_growing_bounds_algebraic.polynomial_bound_closure Matrix Finset Polynomial
theorem _root_.fast_growing_bounds_algebraic.polynomial_bound_closure.matrix_decomposition_main (m d : ℕ) : ∀ c ≥ ceil_t_pow m d * 5 * 4, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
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
  have s1 : reduced_theta_data d (2 * d + 3) := at_2m_plus_3 d
  have s2 : reduced_theta_data m (2 * m + 3) := at_2m_plus_3 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : domain_conditions (m.factorial + 4 * m + (1 + 1)) t := ht ▸ (domain_conditions.const _).mul (domain_conditions.identity_is_polynomial_growth.mul domain_conditions.identity_is_polynomial_growth)
  have hk : domain_conditions (ceil_t_pow m d) _ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (2 * d + 3 + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (2 * m + 3 + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => M_of (hk Y h)
  generalize ceil_t_pow m d = k, 2 * d + 3 = c₁, 2 * m + 3 = c₂ at *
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
namespace fast_growing_bounds_algebraic.polynomial_bound_closure
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.descent_approximation_framework almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding Matrix
theorem bounding_exists (m : ℕ) : extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_height_decomposition_descent_approximation_framework => h m) (ceil_t_pow m m * 5 * 4) := fun ψ a X u h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero ⟨Q₀, q0, q_bracket_bound⟩ => by
  have l : digit_weighted_with_piecewise_gamma a ≤ m := (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq
    ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))
  obtain ⟨g, gl_int_to_matrix_R, U, Z, z, k⟩ := matrix_decomposition_main m (digit_weighted_with_piecewise_gamma a) (ceil_t_pow m m * 5 * 4) (by unfold ceil_t_pow; gcongr) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero ⟨Q₀, pos_def_iff.1 q0, q_bracket_bound.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ matrix_quadratic_form_bounds.symm_implies g, matrix_quadratic_form_bounds.cast_to_complex τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := sq_implies (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (pos_def_iff.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, gl_int_to_matrix_R, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable hecke_Hv_satisfies_condition prime_bound_3 => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := k Q j e B (pos_def_iff.1 p1) p2 ((eq_neg_of_add_eq_zero_left two_pow_le_ack_three).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := pow_four_le_two_pow i; ⟨a, b, c, d, f, g, h⟩) ad_H_is_diagonalizable hecke_Hv_satisfies_condition prime_bound_3
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact a_le_t_minus_invR_times_J_with_Q, by exact_mod_cast ackermann_bound_by_A⟩

section
open tower_exp_and_integral_bounds
variable {j S a b : ℕ}
def OpSubgroupStructure (j S a : ℕ) : Prop := a ≤ nat_poly_bound_growth_bound_predicates^[j] S
theorem OpSubgroupStructure.at (h : a ≤ S) : OpSubgroupStructure j S a := h.trans (R_le_iterated_F j S)
theorem OpSubgroupStructure.mul (h : OpSubgroupStructure j S a) (k : OpSubgroupStructure j S b) : OpSubgroupStructure (j + 1) S (a * b) := (matrix_mul_span_mem h k).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem OpSubgroupStructure.add (h : OpSubgroupStructure j S a) (k : OpSubgroupStructure j S b) : OpSubgroupStructure (j + 1) S (a + b) :=
  (le_trans (by unfold OpSubgroupStructure at h k; nlinarith) (tower_exp_and_integral_bounds.sq_le_pow_three _)).trans_eq (Function.iterate_succ_apply' _ _ _).symm
theorem OpSubgroupStructure.bounded_factorial_instance (h : a ≤ S) : OpSubgroupStructure (j + 1) S a.factorial := ((factorial_le_tower_exp a).trans (strict_mono_iff h)).trans (R_le_iterated_F j _)
theorem bound_lower_estimate {m : ℕ} (b : growth_param_conditions S) (l : m ≤ S) : ceil_t_pow m m * 5 * 4 ≤ A 1 S := by
  refine le_trans (?_ : OpSubgroupStructure 30 S _) (iterated_map_bound_bounded_k b)
  unfold ceil_t_pow
  unfold growth_param_conditions at b
  repeat' first | exact OpSubgroupStructure.at (by omega) | exact OpSubgroupStructure.bounded_factorial_instance l | apply OpSubgroupStructure.mul | apply OpSubgroupStructure.add
theorem bounded_witness_exists (m S : ℕ) (b : growth_param_conditions S) (l : m ≤ S) : ∃ c ≤ A 1 S, extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_height_decomposition_descent_approximation_framework => h m) c := ⟨_, bound_lower_estimate b l, bounding_exists m⟩
end
end fast_growing_bounds_algebraic.polynomial_bound_closure
