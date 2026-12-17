import Proofs.fibonacci_growth_bounds
import Proofs.independence_tower_height
import Proofs.mat_intertwining_invariance

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli transcendental_witness has_good_index matrix_inverse_data)
variable {Fs : ℕ → ℕ} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure} {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {j l : ℕ} {f f' : T.R}

section
open MvPolynomial (aeval monomial)
def decision_tree_structure (m : T.main_structure_graded_algebra_evaluation_complex) (j : ℕ) (f : T.R) : Prop := ∃ μ : m.κ →₀ ℕ, (μ.sum fun _ e => e) ≤ j ∧ f = aeval m.z (monomial μ (1 : algebraic_closure_Q_in_C))
theorem generator_has_degree_one_power_series_valuation_galois (i : m.κ) : decision_tree_structure m 1 (m.z i) := ⟨.single i 1, by simp, (MvPolynomial.aeval_X _ _).symm⟩
theorem unit_has_degree_zero : decision_tree_structure m 0 1 := ⟨0, by simp, by simp⟩
theorem decision_tree_structure.mul : decision_tree_structure m j f → decision_tree_structure m l f' → decision_tree_structure m (j + l) (f * f') := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ =>
  ⟨μ + ν, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).trans_le (add_le_add a c), by
    rw [b, d, ← map_mul, MvPolynomial.monomial_mul, one_mul]⟩
theorem decision_tree_structure.pow (h : decision_tree_structure m j f) (n : ℕ) : decision_tree_structure m (j * n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact unit_has_degree_zero
  | succ n i => rw [pow_succ]; exact i.mul h
theorem rel_fin_equiv_vanishes {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r)) (A : Finset (Fin r)) (i : Fin r) : decision_tree_structure m r (filter_mul_step e A i) := by
  have : decision_tree_structure m A.card (∏ l ∈ A, m.z (one_2 e l i)) := by
    induction A using Finset.cons_induction with
    | empty => exact unit_has_degree_zero
    | cons a A h u => rw [Finset.prod_cons, Finset.card_cons, mul_comm]; exact u.mul (generator_has_degree_one_power_series_valuation_galois _)
  have := this.mul ((generator_has_degree_one_power_series_valuation_galois (one_2 e i i)).pow (r - A.card))
  rwa [one_mul, Nat.add_sub_cancel' ((Finset.card_le_univ A).trans_eq (Fintype.card_fin r))] at this
theorem monomial_integral_element_bounds {σ K : Type} [Field K] {R : ℕ} (b : 65536 ≤ R) {c : ℤ} (u : |c| ≤ 1) {μ : σ →₀ ℕ} (l : (μ.sum fun _ e => e) ≤ R) :
    fast_growing_bounds_algebraic.analytic_path_structure R (monomial μ (c : K)) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans l, fun ν => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [fast_growing_bounds_algebraic.M.bounded_small_int b u, fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.zero_bounded_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.K.P.iterate_R_ge_two b)]
theorem decision_tree_structure.closure_transfer_across_spans (h : decision_tree_structure m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) (c : ℤ) (u : |c| ≤ 1) (e : f' = c * f) : fast_growing_bounds_algebraic.M.multiplicative_submultiplicative m R f' := by
  obtain ⟨μ, v, w⟩ := h
  refine ⟨_, monomial_integral_element_bounds b u (v.trans l), ?_⟩
  rw [e, w, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, map_intCast]
theorem decision_tree_structure.sf (h : decision_tree_structure m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) : fast_growing_bounds_algebraic.M.bounded_moment_condition m R f := by
  refine ⟨_, Polynomial.monic_X_sub_C f, (Polynomial.natDegree_X_sub_C_le f).trans (by omega), fun i => ?_, by simp⟩
  rcases i with _ | _ | i
  · exact h.closure_transfer_across_spans l b (-1) (by simp) (by simp)
  · exact unit_has_degree_zero.closure_transfer_across_spans R.zero_le b 1 (by simp) (by simp)
  · exact h.closure_transfer_across_spans l b 0 (by simp) (by simp [Polynomial.coeff_X])
end

theorem main_dependent_result (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure Fs) (property_C_monotone : twist_bound_statement) (commutator_x : main_conjunction_property_power_series_valuation_galois) (inverse_determinant_scalar : fast_growing_bounds_algebraic.M.existence_claim_2 Fs automorphic_data_structure_automorphic_equivariance_bounds) (dep : fast_growing_bounds_algebraic.diophantine_approximation_and_covering.iterative_auxiliary_existence Fs automorphic_data_structure_automorphic_equivariance_bounds) (fin : fast_growing_bounds_algebraic.Z.exists_torsion_bound Fs)
    (homomorphism_lift_via_surjection : fast_growing_bounds_algebraic.M.unit_action_preservation Fs automorphic_data_structure_automorphic_equivariance_bounds) (transfer_prop_b : fast_growing_bounds_algebraic.M.universal_equivalence_and_implication_subgroup_valuation_equivalence Fs) (ball_norm_equivalence : fast_growing_bounds_algebraic.M.twist_bound_statement Fs) : fast_growing_bounds_algebraic.M.m_def_10 (fast_growing_bounds_algebraic.iterate_99 Fs) automorphic_data_structure_automorphic_equivariance_bounds := by
  intro D C normalized_valuation_ratio_diophantine_approximation_and_valuation inverse_twelve_k_sq s0
  have ch := to_onnf_abbrev.prod_pow_units s0.1
  obtain ⟨T, o, m, z⟩ := inverse_determinant_scalar.iterated_power_tower_bounded_height_finiteness inverse_twelve_k_sq s0 fast_growing_bounds_algebraic.M.compatible_structure_from_base
  have is := z.is
  have m0 := z.block_diag.1
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, -⟩ := commutator_x T D D o 1 C m (from_membership D) is
  obtain ⟨a, e, v, -⟩ := is.deriv_coefficient_vanishing
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (scaled_y0 o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, ql, q0, hd⟩ : fast_growing_bounds_algebraic.diophantine_approximation_and_covering.weight_comparison_diophantine_approximation_and_covering normalized_valuation_ratio_diophantine_approximation_and_valuation (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation) C := by rw [inverse_twelve_k_sq]; exact dep D normalized_valuation_ratio_diophantine_approximation_and_valuation _ s0 le_rfl
  obtain ⟨c, c0, hd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D.X, ∃ α, H.character_span_and_polynomial_separation D q α ∧
      c * H.product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) y ≤ H.product_norm_ratio_sum D (C.θ 3) (C.𝒯 3) (H.map_submodule_by_linear D α y) ^ 2 := by
    have p : (0 : ℝ) < Fs normalized_valuation_ratio_diophantine_approximation_and_valuation := Nat.cast_pos.2 (by omega)
    exact ⟨_, inv_pos.2 p, fun y h => (hd 2 (by omega) y h).imp fun _ k => ⟨k.1, (inv_mul_le_iff₀ p).2 k.2⟩⟩
  obtain ⟨M, n, 𝒜, coordinate_cell, -, f1, sq, f2⟩ := fin D (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation) _ z.sd le_rfl q ql q0
  choose d hk using fun i => lattice_hom_implies_scaled_hom (f1.2.1.choose_spec.2 i).1.1
  choose g hg using fun i => card_le_two_pow_T _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => bounded_ratio_of_integral m (rho_invariant (g := g t.1) (m.integer_matrix_one t.2))
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ y0_in_domain_X)
  obtain ⟨A₀, a0, -⟩ := B.model.Z_F_family _ y0_in_domain_X
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => property_C_monotone T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (filter_mul_step e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using mul_reverses_order (weighted_product_is_integral e t.1 t.2) (trace_power_mul_index (m.integer_matrix_one (one_2 e t.2 t.2)) (C.r 3)))
    (fun i => trace_power_mul_index (rho_invariant (weighted_product_is_integral _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (k_leq_R_bound x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := exists_index_with_bounded_ratios nnnormHom (B.model.ne _ (k_leq_R_bound x).1)
      obtain ⟨j', n', u'⟩ := exists_index_with_bounded_ratios nnnormHom (B.model.ne _ (k_leq_R_bound (g i • x)).1)
      obtain ⟨A, k', max_bound_bounded_arithmetic_instances_3_2⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (scaled_y0 o 1 (g i • x)) l / C.θ 3 (scaled_y0 o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [height_as_sum_over_subsets _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (height_as_sum_over_subsets _ ((B.sep _ (k_leq_R_bound (g i • x)).1 _ (k.1.2.2.2 _ (k_leq_R_bound x).1)).2
        ⟨δ, dl, (hom_composition_action _ _ _).trans (by rw [block_matrix_assembly _ _ x (hg i)]; exact hom_group_action_equiv _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ max_bound_bounded_arithmetic_instances_3_2) 2))
      have choice_q_H_pi_bound := (c2 (i, one_2 e j j) (g i • x) _ (norm_bounds_under_homomorphism (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have m_divisible_by_three : ‖T.ev x (filter_mul_step e t.1 t.2)‖ ≤ ‖T.ev x (m.z (one_2 e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (scaled_y0 o 1 x) k / C.θ 3 (scaled_y0 o 1 x) j‖ := by
        exact_mod_cast (norm_bounds_under_homomorphism (v x) n nnnormHom u).2 t.1 t.2
      have choice_cp_log_q_bound : ‖_‖ ≤ ‖T.ev x (m.z (one_2 e j j))‖ := (norm_bounds_under_homomorphism (v x) n nnnormHom u).1 (one_2 e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action] at choice_q_H_pi_bound
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, rho_ev_commute, inv_inv, mu_independent_on_E (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (m_divisible_by_three.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) choice_q_H_pi_bound _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (choice_cp_log_q_bound.trans choice_q_H_pi_bound) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have log2_color_count := fun i => (transfer_prop_b T m (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))) m0.up).1 m (g i) m0.up
    ((homomorphism_lift_via_surjection (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)) T D D o 1 3 m z.property_downward.up).1 D 1 3 m (g i) _ z.property_downward.up (sq i) (hg i).symm)
  have height_zero_real := f1.1
  have r1 : C.r 3 ≤ Fs normalized_valuation_ratio_diophantine_approximation_and_valuation := le_trans (by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_self_pow a.succ_ne_zero _) m0.2.1
  have r2 := ((Finset.card_le_univ (C.𝒯 3)).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (to_onnf_abbrev.pow (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation) (a := 2) (c := C.r 3))
  have minimum_exponential_sum_implies_zero_derivative := to_onnf_abbrev.mul (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation) (a := C.r 3) (c := 2)
  have fin24_to_fin4_integer_table := to_onnf_abbrev.mul (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))) (a := n + 1) (by omega) (to_onnf_abbrev.mul (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)) r2 (c := C.r 3))
  have etale_lifting_2 := to_onnf_abbrev.bounded_factorial_instance (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))) (a := (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))))
  replace key := fun t : C.𝒯 3 × Fin (C.r 3) => ball_norm_equivalence T m (Fs (Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation)))) m0.up (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _
    (fun i => T.ρ (g i.1)⁻¹ (filter_mul_step e i.2.1 i.2.2) ^ 2) (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using fin24_to_fin4_integer_table)
    (((rel_fin_equiv_vanishes e t.1 t.2).mul ((generator_has_degree_one_power_series_valuation_galois (one_2 e t.2 t.2)).pow (C.r 3))).sf (by omega) (by omega))
    (fun i => by rw [← map_pow]; exact (log2_color_count i.1).2.1 _ (((rel_fin_equiv_vanishes e _ _).pow 2).sf (by omega) (by omega))) _ rfl (key t)
  refine ⟨(Fs (Fs (Fs normalized_valuation_ratio_diophantine_approximation_and_valuation))).factorial, by omega, Nat.factorial_pos _, fast_growing_bounds_algebraic.M.predicate_implication_power_series_valuation_galois (fast_growing_bounds_algebraic.M.predicate_conjunction_power_series_valuation_galois (fast_growing_bounds_algebraic.M.finite_intersection_preserves_property key) (fast_growing_bounds_algebraic.M.finite_intersection_preserves_property fun i => (log2_color_count i).2.2.2)) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, integer_matrix_one⟩ : ∃ x, scaled_y0 o 1 x = y ∧ T.ev x (m.z (one_2 e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := bound_iterated y hy
    exact ⟨(Units.mk0 _ (diagonal_ev_nonzero (v x) n))⁻¹ • x, homogeneous_in_weights _ _, by simp [ev_smul_eq_mul_valuation_integral_closure_galois, diagonal_ev_nonzero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := exists_index_with_bounded_ratios V.valuation.toMonoidWithZeroHom (B.model.ne _ (k_leq_R_bound (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (scaled_y0 o 1 (g i • x)) l / C.θ 3 (scaled_y0 o 1 (g i • x)) j', fast_growing_bounds_algebraic.M.factorial_divisibility_preservation to_onnf_abbrev (fast_growing_bounds_algebraic.M.monotone_in_rank_bound s0) (sq i) (hk i), ?_⟩
  rw [← block_matrix_assembly _ _ x (hg i), ← (k_leq_R_bound _).2.2.2, ← (k_leq_R_bound _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.mapped_G_satisfies_condition _ _ _ ▸ t)⟩⟩
  have evaluate_over_D := (V.valuation_le_one_iff _).2 (ev_maps_into_valuation (fun i => by rw [ev_z_factorization (v x) n, integer_matrix_one, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (one_2 e j' j')))).1 (by rw [rho_inv]; exact m.integral_closure_top_le_B bot_le (m.z_in_A_V_K V _))))
  rw [rho_ev_commute, inv_inv] at evaluate_over_D
  rw [map_mul, map_pow, mu_independent_on_E (v x) n, integer_matrix_one, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, rho_ev_commute, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((norm_bounds_under_homomorphism (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' evaluate_over_D _))) 2)
end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
