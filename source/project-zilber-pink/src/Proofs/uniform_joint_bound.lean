import Proofs.seminorm_approximation_lipschitz
import Proofs.bounded_geometry_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference t_pow_r_eq domain_regular_axiom)

theorem bound_8n_plus_4 (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (n : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ n) : fast_growing_bounds_algebraic.growth_bounds_and_global_properties.structure_admissible_data (8 * n + 4) D := fun x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := theta_ratio_finset hx hy (c := 8 * n + 4) (by omega)
  have h := X_mem_domain_of_L hy
  obtain ⟨N, m⟩ := seminorm_existence h
  obtain ⟨N', m'⟩ := seminorm_existence (X_mem_domain_of_L hx)
  have e : ∀ v, evaluation_norm_bound D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, evaluation_norm_bound D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.swap_sum_components x v).trans ?_, fun T p spec_condition_a => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [coercion_difference, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((trace_norm_lt_one_implies_x_small D y hy).2.2.1 x hx).2.2.1, coercion_difference, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t spec_condition_a, mul_nonneg n0 spec_condition_a]
  · obtain ⟨b, k, rfl⟩ := surjectivity_onto_X hx hy
    obtain ⟨A, B⟩ := m.extract_witness_from_existential_bounded_field_degree_framework h k
    rw [co_equals_lie h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), coercion_difference, e]
    refine (m.evaluated_family_in_kernel h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.commutator_x v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩

theorem bound_32_16n_sq (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (n : ℕ) (D : data_bundle_almost_complex_lattice_automorphic) (hn : D.n ≤ n) : fast_growing_bounds_algebraic.growth_bounds_and_global_properties.kernel_zero_submodule (32 * (16 * (n + 1)) ^ 2) D := fun t y ⟨r, _, ty, hy⟩ => by
  have h := X_mem_domain_of_L hy
  obtain ⟨N, m⟩ := seminorm_existence h
  obtain ⟨β₀, bound_iterated, k_leq_R_bound⟩ := galois_span (posDef_simultaneous_diagonalization_lie h) (LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id)
  refine ⟨_, (Submodule.finrank_mono (inf_le_left (b := LinearMap.eqLocus (t.map ofReal).mulVecLin .id))).trans (dim hy).le,
    fun o => Eq.trans (by rw [inf_eq_left.2 fun v _ => by simp [o]]) (dim hy), ?_⟩
  replace bound_iterated : ∀ ξ, ξ ∈ Set.range β₀ ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := bound_iterated
  generalize Module.finrank ℂ ↥(LinearMap.eqLocus (D.pm y).mulVecLin .id ⊓ LinearMap.eqLocus (t.map ofReal).mulVecLin .id) = d
    at β₀ bound_iterated k_leq_R_bound ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 16 * (n + 1) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have K0 : 16 ≤ K := by linarith
  have K1 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have c0 : ((32 * (16 * (n + 1)) ^ 2 : ℕ) : ℝ) = 32 * K ^ 2 := by rw [hK]; push_cast; rfl
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℂ) →L[ℂ] vec_2 D.n ℂ, ∀ a, β ((K : ℂ) • a) = β₀ a := ⟨(K : ℂ)⁻¹ • β₀, fun a => by
    rw [ContinuousLinearMap.smul_apply, map_smul, inv_smul_smul₀ K1]⟩
  have t_is_divisible_by_p : ∀ ξ, ξ ∈ Set.range β ↔ D.pm y *ᵥ ξ = ξ ∧ t.map ofReal *ᵥ ξ = ξ := fun ξ => Iff.trans
    ⟨fun ⟨a, e⟩ => ⟨(K : ℂ)⁻¹ • a, by rw [← hβ, smul_inv_smul₀ K1, e]⟩, fun ⟨a, e⟩ => ⟨_, (hβ a).trans e⟩⟩ (bound_iterated ξ)
  obtain ⟨R, pair_relation_def, bad_reduction_condition⟩ : ∃ R : (Fin d → ℂ) →+ vec_2 D.n ℝ, (∀ a, eigenvector_equation D.L y (R a)) ∧ ∀ a, Lie.evaluated_family_in_kernel D.L y (R a) = β a :=
    ⟨AddMonoidHom.mk' (fun a i => (β a i).re) fun a b => by rw [map_add]; rfl,
      forall_and.1 fun a => real_part_reconstruction (negative_eigenvalue_identity h ((t_is_divisible_by_p _).1 ⟨a, rfl⟩).1)⟩
  have xj : ∀ {a b}, Lie.evaluated_family_in_kernel D.L y a = Lie.evaluated_family_in_kernel D.L y b → a = b := fun {a b} e => by rw [← real_part_of_lie_is_b y a, e, real_part_of_lie_is_b]
  have galois_root_adjoin : ∀ a, ‖a‖ ^ 2 ≤ 2 * K ^ 2 * N (R a) ^ 2 ∧ 16 * N (R a) ≤ ‖a‖ := fun a => by
    obtain ⟨a, rfl⟩ : ∃ a', a = (K : ℂ) • a' := ⟨_, (smul_inv_smul₀ K1 a).symm⟩
    obtain ⟨p, q⟩ := k_leq_R_bound a
    rw [← hβ, ← bad_reduction_condition, m.evaluated_family_in_kernel h (pair_relation_def _)] at p q
    rw [norm_smul, Complex.norm_of_nonneg (by linarith)]
    have l : 128 * (D.n : ℝ) ≤ K ^ 2 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left p (sq_nonneg K)],
      sq_le_implies_le_seminorm_approximation_decomposition (by nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ‖a‖)])⟩
  have valuation_bounded_by_prime_power : ∀ a ∈ Metric.ball 0 1, N (R a) ≤ 1 / 4 := fun a ha => by linarith [(galois_root_adjoin a).2, mem_ball_zero_iff.1 ha]
  refine ⟨β, fun a => real_to_complex D.L y (R a), t_is_divisible_by_p, fun a ha => ?_, ⟨by rw [map_zero]; exact (cayley_zero_in_domain h).2.symm, fun x hx l => ?_⟩,
    fun a ha => ?_⟩
  · obtain ⟨k, d1⟩ := m.submatrix_2 h (pair_relation_def a) (valuation_bounded_by_prime_power a ha)
    have hx := (holds_for_lie hy k).1
    have e := ad_expansion_identity r.1.2 ty k
    rw [xj ((equivariant_cocycle_action r.1.2 ty).symm.trans ((bad_reduction_condition a).symm ▸ ((t_is_divisible_by_p _).1 ⟨a, rfl⟩).2))] at e
    refine ⟨⟨hx, (cayley_transform_equation k).2 e⟩, (co_equals_lie h k).trans (bad_reduction_condition a), fun b hb => ?_⟩
    obtain ⟨l1, choice_q_H_pi_bound⟩ := m.minimizer_stability h (pair_relation_def b) (valuation_bounded_by_prime_power b hb) (pair_relation_def a) (valuation_bounded_by_prime_power a ha)
    obtain ⟨m_divisible_by_three, choice_cp_log_q_bound⟩ := galois_root_adjoin (b - a)
    obtain ⟨N', m'⟩ := seminorm_existence (X_mem_domain_of_L hx)
    have s : N' (y - real_to_complex D.L y (R a)) ≤ 1 := (sq_le_implies_le_seminorm_approximation_decomposition ((m'.sq _).trans (((trace_norm_lt_one_implies_x_small D y hy).2.2.1 _ hx).2.2.1.symm.trans
      (m.sq _).symm)).le).trans (by linarith)
    have u := (m.swap_sum_components (real_to_complex D.L y (R a)) (real_to_complex D.L y (R b) - real_to_complex D.L y (R a))).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (show _ ≤ (2 : ℝ) by linarith) 4) (pow_le_pow_left₀ (apply_nonneg _ _) choice_q_H_pi_bound 2) (sq_nonneg _) (by positivity))
    have v := (pow_le_pow_left₀ (apply_nonneg _ _) l1 2).trans ((m.sq _).trans_le ((m'.swap_sum_components y _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) 4) (sq_nonneg _))))
    rw [← map_sub] at u v
    rw [← m'.sq] at u
    rw [c0, norm_sub_rev, show coercion_difference D _ _ = _ from (m'.sq _).symm]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg K)],
      by nlinarith [pow_le_pow_left₀ (by positivity) choice_cp_log_q_bound 2]⟩
  · obtain ⟨b, k, rfl⟩ := surjectivity_onto_X hx.1 hy
    rw [c0, show coercion_difference D _ _ = _ from (m.sq _).symm] at l
    have d0 := apply_nonneg N (real_to_complex D.L y b - y)
    have d1 : N (real_to_complex D.L y b - y) ≤ 1 := sq_le_implies_le_seminorm_approximation_decomposition (by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ K ^ 2 by nlinarith) (sq_nonneg
      (N (real_to_complex D.L y b - y)))])
    have tb : t *ᵥ b = b := sub_eq_zero.1 (m.z _ (by
      have e := ad_expansion_identity r.1.2 ty k
      have e' := (cayley_transform_equation (z := y) k).1 rfl
      have p : eigenvector_equation D.L y (t *ᵥ b) := by
        have := congrArg (t *ᵥ ·) (anti_commutation_iff.1 k.1)
        simp only [parabolic_automorphism_structure.commutator_x r.1.2, ty, mulVec_neg] at this
        exact anti_commutation_iff.2 this
      have a := m.commutator_x (t *ᵥ b - b) (real_to_complex D.L y b - y)
      rw [show ad D.L ℝ (t *ᵥ b - b) *ᵥ (real_to_complex D.L y b - y) = (-2 : ℝ) • ad D.L ℝ (t *ᵥ b - b) *ᵥ y by
        simp only [hx.2, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub, add_mulVec, one_mulVec] at e e' ⊢
        linear_combination (norm := module) e' - e, map_smul_eq_mul, norm_neg, Real.norm_two,
        (m.pp _ (by rw [eigenvector_equation, mulVec_sub, p, k.1, neg_sub_neg, neg_sub])).1] at a
      nlinarith [apply_nonneg N (t *ᵥ b - b)]))
    obtain ⟨a, e⟩ := (t_is_divisible_by_p _).2 ⟨eigenvector_neg_I_pm (eigenvalue_neg_I_lie k.1), by rw [equivariant_cocycle_action r.1.2 ty, tb]⟩
    obtain rfl := xj ((bad_reduction_condition a).trans e)
    refine ⟨a, mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one ((galois_root_adjoin a).1.trans_lt ?_)), rfl⟩
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg _ _) (m.extract_witness_from_existential_bounded_field_degree_framework h k).2 2) (sq_nonneg K),
      mul_nonneg (sq_nonneg K) (sq_nonneg (N (real_to_complex D.L y (R a) - y)))]
  · have e := ad_expansion_identity (left_mult_matrix_is_invertible h.1) left_inverse_on_vector (m.submatrix_2 h (pair_relation_def a) (valuation_bounded_by_prime_power a ha)).1
    rw [pair_relation_def a, ← map_neg] at e
    exact ((cayley_transform_equation (m.submatrix_2 h (pair_relation_def _) (valuation_bounded_by_prime_power _ (by simpa using ha))).1).2 e).symm

end almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure

theorem fast_growing_bounds_algebraic.growth_bounds_and_global_properties.galois_approximation_bounds.implies_E (trace_norm_lt_one_implies_x_small : almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.domain_regular_axiom) : fast_growing_bounds_algebraic.growth_bounds_and_global_properties.def_energy_form := fun n R h =>
  ⟨le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h, by nlinarith, 8 * n + 4, by nlinarith, 32 * (16 * (n + 1)) ^ 2, by nlinarith, by omega,
    fun D l => ⟨almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure.bound_8n_plus_4 trace_norm_lt_one_implies_x_small n D l, almost_complex_lattice_automorphic.separation_and_homogeneous_bound_structure.bound_32_16n_sq trace_norm_lt_one_implies_x_small n D l⟩⟩
