import Proofs.bounded_field_degree_height
import Proofs.taylor_bound_transfer
import Proofs.cubic_bound_chain
import Proofs.ackermann_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open Matrix Finset almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion

theorem power_bound_from_linear {X : ℝ} (h : 2 ≤ X) {a b c : ℕ} (e : a + b ≤ c) : a * X ^ b + 1 ≤ X ^ c :=
  (nat_poly_bound_growth_bound_predicates h a b).trans (pow_le_pow_right₀ (by linarith) (by omega))
theorem lift_to_extended_index {X : ℝ} (h : 2 ≤ X) {m c : ℕ} (e : m ≤ c) : m + 1 ≤ X ^ c := by simpa using power_bound_from_linear h (a := m) (b := 0) e
theorem Q.bound_witness {X : ℝ} (h : 2 ≤ X) {m j b c : ℕ} {z} (u : Q m (X ^ b) j z) (e : (2 * m + 3) ^ j + b ≤ c) : bounded_rational_scaling (X ^ c) z :=
  integral_monotone_bound u (by have := power_bound_from_linear h e; push_cast at this; linarith)
theorem Q.of_exists_and_bound {X : ℝ} (h : 2 ≤ X) {m b c : ℕ} {z} (u : bounded_rational_scaling (X ^ b) z) (e : b ≤ c) : Q m (X ^ c) 0 z :=
  integral_monotone_bound u (by rw [pow_zero, one_mul]; exact pow_le_pow_right₀ (by linarith) e)
theorem prop_implies_succ {R : ℕ} {z : ℂ} (h : vanishing_ideal_cone_geometry R z) : bounded_rational_scaling (R + 1) z := by
  obtain ⟨P, p0, -, c, e⟩ := h
  refine root_of_integral_poly_is_integral ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 p0) (fun i => ?_) ((Polynomial.eval_map_algebraMap P z).trans e)
  rw [Polynomial.coeff_map]
  refine ⟨isIntegral_algebraMap, fun σ => ?_⟩
  rw [eq_intCast, map_intCast, Complex.norm_intCast]
  have : |(P.coeff i : ℝ)| ≤ R := by exact_mod_cast c i
  linarith [Real.add_one_le_exp (R : ℝ)]
theorem bound_chain_for {R : ℕ} (b : growth_param_conditions R) : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ A 1 R :=
  ⟨(chain_of_bounds_R b).1, (chain_of_bounds_R b).2.1, (chain_of_bounds_R b).2.2.trans (fast_growing_bounds_algebraic.N.tower_one_lower_bound R)⟩
theorem A_doubling_in_k (k R : ℕ) : 2 * A k R ≤ A (k + 1) R := ((bound_two_a _).trans (fast_growing_bounds_algebraic.N.tower_one_lower_bound _)).trans_eq (Function.iterate_succ_apply' _ k R).symm
theorem A_monotone_in_k_bounded_field_degree_framework (R : ℕ) : Monotone (A · R) := monotone_nat_of_le_succ fun k => (Nat.le_mul_of_pos_left _ two_pos).trans (A_doubling_in_k k R)
theorem integrality_conditions_main : pair_to_lie_eval := fun σ τ _ _ R x z X b c h hx scaling_factor_existence i => by
  obtain ⟨P, embed_to_r_vector, e, t, n⟩ := scaling_factor_existence (i, ())
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := bound_chain_for b
  have := trace_nilpotency_bound b
  have F := Q_satisfies (lift_to_extended_index h (le_refl (2 ^ R ^ 3)))
  have U := truncation_is_approximate_ring_hom (σ := Unit) (k := R + 1) F (bound_a_pow_c b (by omega) le_rfl)
  let y : σ × Unit ⊕ Unit → Polynomial ℂ := Sum.elim (fun a => .C (x a.1)) fun _ => .X
  have ev : ∀ t, (P.eval₂ Polynomial.C y).eval t = fast_growing_bounds_algebraic.ev (x, t) P := fun t =>
    (MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) _ _ _).trans (MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ => Polynomial.eval_C)
      (funext (Sum.forall.2 ⟨fun _ => Polynomial.eval_C, fun _ => Polynomial.eval_X⟩)) rfl)
  have k := U.ev (j := 0) (PowerSeries.C (R := ℂ)) (x := Polynomial.coeToPowerSeries.ringHom ∘ y) embed_to_r_vector.1 (bound_a_pow_c b le_rfl (by
    simpa [derivation_basis_structure.ι] using c)) (fun μ => monomial_satisfies_truncation F 0 (.of_exists_and_bound h (integral_monotone_bound (prop_implies_succ (embed_to_r_vector.2 μ)) (lift_to_extended_index h le_rfl)) (by omega))) (Sum.forall.2
      ⟨fun a => (congrArg (T _ _ _) (Polynomial.coe_C (x a.1))).mpr (monomial_satisfies_truncation F 0 (.of_exists_and_bound (b := 1) h ((pow_one X).symm ▸ hx _) (by omega))),
        fun _ => (congrArg (T _ _ _) Polynomial.coe_X).mpr (monomial_satisfies_truncation F _ F.one_2)⟩)
  rw [← show Polynomial.coeToPowerSeries.ringHom.comp Polynomial.C = PowerSeries.C from RingHom.ext Polynomial.coe_C,
    ← MvPolynomial.eval₂_comp_left] at k
  have n1 := rational_num_bound b le_rfl (show 2 * (0 + 2 * R + 1) ≤ R ^ 3 by omega)
  refine integral_monotone_bound (factorization_exponent_stability_result (P := P.eval₂ Polynomial.C y) (n := R + 1) (fun q => n (by rw [← ev, q, Polynomial.eval_zero])) (Nat.lt_succ_of_le
    ((MvPolynomial.aeval_natDegree_le P embed_to_r_vector.1 y (Sum.forall.2 ⟨fun _ => (Polynomial.natDegree_C _).trans_le zero_le_one,
      fun _ => Polynomial.natDegree_X_le⟩)).trans_eq (mul_one R))) (fun l => (congrArg (bounded_rational_scaling _) (Polynomial.coeff_coe _ l.1)).mp
        ((k _ ((Finsupp.degree_single _ _).trans_lt l.2)).bound_witness h le_rfl))
    ((ev _).trans e)) (power_bound_from_linear h ?_)
  omega
theorem option_eval_selector (special_mu_set : hodge_locus_property) : weight_bound_on_solution_coefficients := fun D C s K N g R fd b c submatrix_2 d J ⟨n, υ, _, smul_zero_is_zero, _, _, eval_shifted, pr⟩ _ l X x ψ W h _ f hf i ν e => by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := bound_chain_for b
  have := trace_nilpotency_bound b
  have n1 := rational_num_bound b le_rfl (show 2 * ((J + 2) * (2 * R + 13)) ≤ R ^ 3 by
    have := Nat.mul_le_mul (show J + 2 ≤ 3 * R by omega) (show 2 * R + 13 ≤ 3 * R by omega)
    rw [mul_mul_mul_comm] at this; omega)
  have : A 1 R ≤ A 4 R ∧ A 4 R ≤ A 5 R ∧ 2 * A 5 R ≤ A 7 R := ⟨A_monotone_in_k_bounded_field_degree_framework R (by omega), A_monotone_in_k_bounded_field_degree_framework R (by omega), (A_doubling_in_k 5 R).trans (A_monotone_in_k_bounded_field_degree_framework R (by omega))⟩
  refine (transfer_taylor_bound (J := J) (Q_satisfies (lift_to_extended_index h (show 2 ^ R ^ 3 ≤ A 5 R by omega))) (fun _ _ => ultraproduct_inv) ⟨by have := submatrix_2.1; omega, fun i a b =>
    s.hH.2.1 ▸ (submatrix_2.2 i a b).trans (by omega)⟩ ((Nat.factorial_le_pow _).trans (bound_a_pow_c b (submatrix_2.1.trans R.le_succ) (submatrix_2.1.trans R.le_succ)))
    (bound_a_pow_c b (by omega) (by omega)) (bound_a_pow_c b le_rfl (by have := smul_zero_is_zero.1; rw [Fintype.card_fin] at this; omega)) submatrix_2.1 (by omega) (fun _ => id) pr f
    (fun i => .of_exists_and_bound h (integrality_conditions_main _ _ (A 4 R) _ _ X (show 65536 ≤ _ by omega) (by rw [Fintype.card_fin]; omega) h (fun j => (congrArg (bounded_rational_scaling X) (f.pt.1 _)).mp (hf j 0 (by simp)))
      (special_mu_set D C s K N g R fd b c submatrix_2 n υ smul_zero_is_zero eval_shifted x) i) (Function.iterate_add_apply _ 1 4 R).ge)
    (fun j ν l => .of_exists_and_bound (b := 1) h ((pow_one X).symm ▸ hf j ν (by omega)) (by omega)) i ν (by omega)).bound_witness h (by omega)
theorem coeff_bound_for_M1_M2 (s : approx_condition_A) (d R : ℕ) (b : growth_param_conditions R) (submatrix_2 : choice_admissibility s.s.L R) (X : ℝ) (W : vec_2 s.s.N (MvPowerSeries (Fin d) ℂ)) (h : 2 ≤ X)
    (u : ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → bounded_rational_scaling X ((W i).coeff ν)) : (∀ i j, bounded_rational_scaling (X ^ A 1 R) (M₁ W i j)) ∧ ∀ i j, bounded_rational_scaling (X ^ A 1 R) (M₂ W i j) := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := bound_chain_for b
  have := trace_nilpotency_bound b
  have n1 := rational_num_bound (m := R) b (by omega) (show 18 ≤ R ^ 3 by omega)
  exact (small (Q_satisfies (lift_to_extended_index h (le_refl R))) (fun _ _ => ultraproduct_inv) ⟨submatrix_2.1, s.hH.2.1 ▸ submatrix_2.2⟩ (by omega) fun i ν l =>
    .of_exists_and_bound (b := 1) h ((pow_one X).symm ▸ u i ν (by omega)) (by omega)).imp (fun k i j => (k i j).bound_witness h (by omega)) fun k i j => (k i j).bound_witness h (by omega)

end fast_growing_bounds_algebraic.bounded_field_degree_framework
