import Proofs.diophantine_approx
import Proofs.eigenspace_filter_properties
import Proofs.polarization_existence
import Proofs.cartan_image_integer_matrix

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.cardinality_degree_inequality
open almost_complex_lattice_automorphic Matrix Finset tower_exp_and_integral_bounds K K.P almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A
open almost_complex_lattice_automorphic.Lie (root_data_structure matrix_entrywise_bounded_analytic W_x_T_l)
open almost_complex_lattice_automorphic.Top (filtration_structure_filtration_weight_decomposition)

theorem diophantine_approximation_existence_diophantine_approximation_main_3 {N M : ℝ} (t₀ : ℝ) (h : 2 ≤ N) (e : M = 2 * N ^ 3) : ∃ a : ℤ, |(a : ℝ)| ≤ M * |t₀| + 1 ∧
    (∀ κ, 1 ≤ N * κ → 1 < κ * (N / (M * t₀ - a)) ^ 2) ∧ ∀ t κ, |κ| ≤ N → 1 ≤ N * |t - t₀| → |κ * (N / (M * t - a)) ^ 2| < 1 := by
  obtain ⟨a, a1, a2⟩ : ∃ a : ℤ, -1 ≤ M * t₀ - a ∧ M * t₀ - a < 0 := ⟨⌊M * t₀⌋ + 1, by
    push_cast; linarith [Int.floor_le (M * t₀)], by push_cast; linarith [Int.lt_floor_add_one (M * t₀)]⟩
  have triangular_action_conditions : 0 < N := by linarith
  have p : 0 < M := by rw [e]; positivity
  refine ⟨a, ?_, fun κ k => ?_, fun t κ k d => ?_⟩
  · have u := abs_mul M t₀
    rw [abs_of_pos p] at u
    exact abs_le.2 ⟨by linarith [neg_abs_le (M * t₀)], by linarith [le_abs_self (M * t₀)]⟩
  · rw [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero a2.ne)]
    generalize M * t₀ - a = u at a1 a2
    nlinarith [mul_le_mul_of_nonneg_right k triangular_action_conditions.le]
  · have u := abs_sub_abs_le_abs_sub (M * (t - t₀)) (-(M * t₀ - a))
    rw [abs_mul, abs_of_pos p, abs_of_pos (neg_pos.2 a2), show M * (t - t₀) - -(M * t₀ - a) = M * t - a by ring] at u
    have v : 2 * N ^ 2 ≤ M * |t - t₀| := by rw [e]; nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg N)]
    have f := pow_le_pow_left₀ (sq_nonneg N) (by nlinarith : N ^ 2 ≤ |M * t - a|) 2
    rw [sq_abs] at f
    have g : |κ| * N ^ 2 < (M * t - a) ^ 2 :=
      ((mul_lt_mul_of_pos_right (k.trans_lt (by nlinarith : N < N ^ 2)) (by positivity)).trans_eq (sq _).symm).trans_le f
    rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) g)).2 g
theorem lift_matrix_invariance {α : Type} {S : ℕ → Set α} (B : Finset α) (m : ∀ k, S k ⊆ S (k + 1)) (h : ∀ k, S k ⊆ B) : ∃ k ≤ #B, S (k + 1) ⊆ S k := by
  by_contra! a
  have : ∀ k ≤ #B + 1, k ≤ (S k).ncard := fun k => k.rec (fun _ => Nat.zero_le _) fun k u l =>
    (u (by omega)).trans_lt (Set.ncard_lt_ncard ⟨m k, a k (by omega)⟩ (B.finite_toSet.subset (h _)))
  have := (this _ le_rfl).trans ((Set.ncard_le_ncard (h _) B.finite_toSet).trans_eq (Set.ncard_coe_finset B))
  omega

variable {s : K.Sc} {j n r : ℕ} {L : structure_alt_jac n} {E : filtration_structure_filtration_weight_decomposition} {A : main_hypothesis_structure_hypothesis_chains_and_bounded_existence r} {J : vec_2 n ℝ} {θ : ℂ} {F G : Sc}
theorem approximation_step_ten (c : choice_admissibility L (s.tower_10_pow_100 0)) {w v : vec_2 n ℂ} (a : vector_weight_support (s.tower_10_pow_100 j) w) (b : vector_weight_support (s.tower_10_pow_100 j) v) : vector_weight_support (s.tower_10_pow_100 (j + 10)) (X L w v) := fun k =>
  filter_add_step (up (filter_add_step (up (b k)) (eigenspace_filter_bilinear_step.filter_bilinear_form_step c a b k))) (filter_mul_step (property_preserved_under_inverse (q_nonneg (c := 2) (iterate_R_ge_two (s.f_preserves_bound _)))) (eigenspace_filter_bilinear_step.filter_bilinear_form_step c (fun i => up (a i)) (eigenspace_filter_bilinear_step.filter_bilinear_form_step c a b) k))
section
variable (cm : matrix_entrywise_bounded_analytic E) (h_lift_indep : θ ∈ E) (lift_component : star θ = θ) (theta_nonvanishing_teichmuller_lift_congruence : vanishing_ideal_cone_geometry (s.tower_10_pow_100 0) θ)
include cm h_lift_indep lift_component theta_nonvanishing_teichmuller_lift_congruence
theorem ghost_component_from_witt (σ : fixed_weight_structure) {c : ℂ} (c_i_in_E : c ∈ E) (cr : star c = c) (c0 : vanishing_ideal_cone_geometry (s.tower_10_pow_100 j) c) : ∃ x ∈ E, star x = x ∧ vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 7)) x ∧
    (0 < (σ c).re → 1 < (σ c).re * (σ x).re ^ 2) ∧ ∀ ρ : fixed_weight_structure, ρ θ ≠ σ θ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
  obtain ⟨N, hN⟩ : ∃ N, N = s.tower_10_pow_100 (j + 2) + 1 := ⟨_, rfl⟩
  have fiber_norm_scaling : ∀ (z : ℂ) (t : ℝ), t = z → vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 2)) z → |t| ≤ N ∧ (z ≠ 0 → 1 ≤ N * |t|) := by
    rintro _ t rfl u
    have := dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality _ _ u
    rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_succ, Nat.succ_eq_add_one, ← hN] at this
    exact ⟨this.1, this.2.1⟩
  have N2 : 4 ≤ s.tower_10_pow_100 (j + 2) := iterate_R_ge_two (s.f_preserves_bound _)
  have q : 2 * N ^ 3 * N + 1 ≤ s.tower_10_pow_100 (j + 3) := le_trans (by
    nlinarith [N.zero_le, (N ^ 2).zero_le, (N ^ 3).zero_le, (N ^ 4).zero_le, (N ^ 5).zero_le])
    ((two_pow_q_leq_C (a := N + 1) (b := 5) (by omega) (by omega)).trans (s.approx_star (j + 2) 1))
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * N ^ 3 := ⟨_, rfl⟩
  have mul_preservation_data := fun ρ => real_part_via_conjugate cm ρ h_lift_indep lift_component
  have rc := fun ρ : fixed_weight_structure => fiber_norm_scaling _ _ (real_part_via_conjugate cm ρ c_i_in_E cr) (up (algebraic_element_preserved_forward ρ.toRingHom c0))
  obtain ⟨a, a1, a2, a3⟩ := diophantine_approximation_existence_diophantine_approximation_main_3 (N := N) (M := M) (σ θ).re (by exact_mod_cast (by omega : 2 ≤ N)) (by exact_mod_cast hM)
  have M0 : 0 < M := hM ▸ Nat.mul_pos two_pos (Nat.pow_pos (by omega))
  rw [← hM] at q
  have k : ∀ ρ : fixed_weight_structure, (ρ (N / (M * θ - a))).re = N / (M * (ρ θ).re - a) := fun ρ => by
    rw [map_div₀, map_sub, map_mul, map_natCast, map_natCast, map_intCast, ← mul_preservation_data]; norm_cast
  refine ⟨N / (M * θ - a), div_mem (natCast_mem E N) (sub_mem (mul_mem (natCast_mem E M) h_lift_indep) (intCast_mem E a)), by simp [lift_component],
    filter_mul_step (up (q_nonneg (j := j + 3) (by nlinarith))) (property_preserved_under_inverse (block_extract_lower_right (filter_mul_step (q_nonneg (j := j + 3) (by nlinarith)) (up theta_nonvanishing_teichmuller_lift_congruence)) (up (twist_unit (j := j + 3) ?_)))),
    fun p => ?_, fun ρ d => ?_⟩
  · have := a1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (fiber_norm_scaling _ _ (mul_preservation_data σ) (up (algebraic_element_preserved_forward σ.toRingHom theta_nonvanishing_teichmuller_lift_congruence))).1 M.cast_nonneg) 1)
    exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 q)
  · rw [k]; exact a2 _ (abs_of_pos p ▸ (rc σ).2 fun z => p.ne' (congrArg Complex.re z))
  · rw [k]
    exact a3 _ _ (rc ρ).1 ((fiber_norm_scaling (ρ θ - σ θ) _ (by rw [Complex.ofReal_sub, mul_preservation_data, mul_preservation_data]) (block_extract_lower_right (up (algebraic_element_preserved_forward ρ.toRingHom theta_nonvanishing_teichmuller_lift_congruence))
      (up (algebraic_element_preserved_forward σ.toRingHom theta_nonvanishing_teichmuller_lift_congruence)))).2 (sub_ne_zero.2 d))
theorem approximate_function (h_alg_indep_2 : ∀ σ ρ : fixed_weight_structure, σ θ = ρ θ → LT.A.transcendental_witness E σ ρ) (c : choice_admissibility L (s.tower_10_pow_100 0)) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (P : root_data_structure L J E A ⊤) (f : P.normalization_structure)
    (h : ∀ i, vector_weight_support (s.tower_10_pow_100 j) (P.e i) ∧ vector_weight_support (s.tower_10_pow_100 j) (P.f i)) (σ₀ : fixed_weight_structure) (i : Fin r) : ∃ J' ∈ affine_set L J, ∃ P' : root_data_structure L J' E A ⊤, P'.normalization_structure ∧
      (∀ k, vector_weight_support (s.tower_10_pow_100 (j + 34)) (P'.e k) ∧ vector_weight_support (s.tower_10_pow_100 (j + 34)) (P'.f k)) ∧ (∀ k, P'.μ σ₀ k = P.μ σ₀ k - A k i * P.μ σ₀ i) ∧
      ∀ σ, ¬ LT.A.transcendental_witness E σ σ₀ → P'.μ σ = P.μ σ := by
  have t := three_way_shifted_sum P
  obtain ⟨k, o⟩ := Function.ne_iff.1 (t.f_i_nonzero i)
  have c0 : vanishing_ideal_cone_geometry (s.tower_10_pow_100 (j + 1)) (P.c i) := by
    rw [(eq_mul_inv_iff_mul_eq₀ o).2 (congrFun (P.mem i).2.2 k).symm]
    exact filter_mul_step (approx_star ((h i).1 k)) (property_preserved_under_inverse ((h i).2 k))
  obtain ⟨x, x1, c0_prime_bound, x0, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩ := ghost_component_from_witt cm h_lift_indep lift_component theta_nonvanishing_teichmuller_lift_congruence σ₀ (t.c_i_in_E i cm) (t.construct_H_from_e i) c0
  exact weight_modification_step cm left_kernel_of_one_minus_eps P f σ₀ i x1 c0_prime_bound n0_times_c0_cubed_bound (fun ρ p => delta_le_v0_times_two_pow_T ρ (mt (h_alg_indep_2 _ _) p)) h fun v u => ⟨fun k => up (u k),
    approximation_step_ten c (fun k => up (filter_mul_step (filter_mul_step (up c0) x0) (up ((h i).2 k)))) (approximation_step_ten c (fun k => filter_mul_step (filter_mul_step (up x0) (property_preserved_under_inverse (block_extract_lower_right one_le_I_one (filter_mul_step (up c0)
      (approx_pow_diophantine_approximation_main_3 x0 (iterate_R_ge_two (s.f_preserves_bound _))))))) (up ((h i).1 k))) fun k => up (u k))⟩
end

theorem move (h : separable_property F G) (normal_basis_exists : sc_algebraic_structure_property F) (pj : bounded_by_power_of_scheme F) : conjugate_symmetry_step G := fun D E r A P R ⟨b, c, _⟩ cm sp triple_y_one_one_y_inv μ w hμ => by
  classical
  obtain ⟨θ, h_lift_indep, theta_nonvanishing_teichmuller_lift_congruence, -, lift_component, h_alg_indep_2, T, spec_condition_a, T1, iterated_tower_bounds⟩ := ((normal_basis_exists R E b sp.1).2.2.2.2 cm).2.2
  let g := sc_from_growth h.1 b
  let s := sc_from_ack 0 (g.f_preserves_bound 1)
  have sl : ∀ j, bounded_by_s_class (g.tower_10_pow_100 j) D.L := fun j => ⟨g.f_preserves_bound j, c.1.trans (g.up j.zero_le), fun p q t =>
    (c.2 p q t).trans (Int.ofNat_le.2 (g.up j.zero_le))⟩
  let Q := fun k ν => ∃ y ∈ affine_set D.L D.y₀, ∃ P' : root_data_structure D.L y E A ⊤, P'.normalization_structure ∧
    (∀ i, vector_weight_support (s.tower_10_pow_100 (34 * k)) (P'.e i) ∧ vector_weight_support (s.tower_10_pow_100 (34 * k)) (P'.f i)) ∧ P'.μ = ν
  have ex : ∀ {y} (P' : root_data_structure D.L y E A ⊤) (ν : fixed_weight_structure → Fin r → ℤ), (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → ν σ' = -ν σ) →
      (∀ σ ∈ T, P'.μ σ = ν σ) → P'.μ = ν := fun P' ν u v => funext fun ρ => by
    obtain ⟨σ, m, p⟩ := T1 ρ
    rcases (h_alg_indep_2 _ _ p).iterate_R_ge_two cm with k | k
    · rw [mu_independent_on_E P' k, v σ m]
      exact neg_injective ((u σ (σ.trans matrix_conjugate) fun _ _ => rfl).symm.trans (u ρ _ fun u v => congrArg star (k u v).symm))
    · rw [mu_negates_under_star P' k, v σ m, u σ ρ k]
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := lift_matrix_invariance (S := fun k => (fun ν (p : T × Fin r) => ν p.1 p.2) '' {ν | Q k ν})
    (Fintype.piFinset fun _ => Icc (-1 : ℤ) 1) (fun k => Set.image_mono fun ν ⟨y, one_le_y_x, P', a, u, e⟩ =>
      ⟨y, one_le_y_x, P', a, fun i => ⟨fun l => up ((u i).1 l), fun l => up ((u i).2 l)⟩, e⟩) fun k => by
    rintro _ ⟨_, ⟨y, one_le_y_x, P', -, -, rfl⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun p => have := Top.U.box P' (connectedComponentIn_subset _ _ one_le_y_x) p.1
      mem_Icc.2 ⟨this.1 p.2, this.2 p.2⟩
  have word : ∀ ν, Q k ν → ∀ σ₀ ξ, W_x_T_l A (ν σ₀) ξ → ∃ ν', Q k ν' ∧ ν' σ₀ = ξ ∧ ∀ σ, ¬ LT.A.transcendental_witness E σ σ₀ → ν' σ = ν σ := by
    rintro ν q σ₀ _ ⟨m, o, rfl⟩
    induction o with
    | z => exact ⟨ν, q, by simp, fun _ _ => rfl⟩
    | s m i _ ih =>
      obtain ⟨_, ⟨y, one_le_y_x, P', a, u, rfl⟩, e, d⟩ := ih
      obtain ⟨z, integer_matrix_one, P'', a', u', b', c'⟩ := approximate_function (s := s) cm h_lift_indep lift_component theta_nonvanishing_teichmuller_lift_congruence h_alg_indep_2 (sl 1).2 (connectedComponentIn_subset _ _ one_le_y_x) P' a u σ₀ i
      obtain ⟨_, ⟨y', y2, P₃, a₃, u₃, rfl⟩, v⟩ := matrix_left_inverse ⟨_, ⟨z, membership_transitivity_in_order one_le_y_x integer_matrix_one, P'', a', u', rfl⟩, rfl⟩
      refine ⟨_, ⟨y', y2, P₃, a₃, u₃, ex P₃ P''.μ (fun _ _ => mu_negates_under_star P'') fun σ m => funext fun l => congrFun v (⟨σ, m⟩, l)⟩,
        funext fun j => ?_, fun σ p => (c' σ p).trans (d σ p)⟩
      rw [b', e, vecMul_transpose, mulVec_add, ← sub_sub]
      exact congrArg _ (dotProduct_single (A j) _ i).symm
  have p_adic_prime_nonzero : R ≤ s.tower_10_pow_100 (34 * k) := (g.up (i := 0) (j := 1)).trans (s.up (i := 0))
  have ind : ∀ T' ⊆ T, ∃ ν, Q k ν ∧ ∀ σ ∈ T, ν σ = if σ ∈ T' then μ σ else P.μ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨_, ⟨_, mem_connectedComponentIn D.mem, P, triple_y_one_one_y_inv, fun i => ⟨fun l => denominator_monotone ((sp.2 i).1 l) p_adic_prime_nonzero,
        fun l => denominator_monotone ((sp.2 i).2 l) p_adic_prime_nonzero⟩, rfl⟩, by simp⟩
    | insert σ T' d ih =>
      intro o
      obtain ⟨m, o⟩ := insert_subset_iff.1 o
      obtain ⟨ν, q, e⟩ := ih o
      obtain ⟨ν', q', b', c'⟩ := word ν q σ (μ σ) (by rw [e σ m, if_neg d]; exact w σ)
      refine ⟨ν', q', fun ρ k => ?_⟩
      obtain rfl | v := eq_or_ne ρ σ
      · rw [b', if_pos (mem_insert_self _ _)]
      · simp only [c' ρ fun p => v (iterated_tower_bounds ρ k σ m (p θ h_lift_indep lift_component)), e ρ k, mem_insert, v, false_or]
  obtain ⟨_, ⟨y, one_le_y_x, P', a, u, rfl⟩, e⟩ := ind T subset_rfl
  have l : s.tower_10_pow_100 (34 * k) ≤ g.tower_10_pow_100 3 := by
    have r1 : r ≤ g.tower_10_pow_100 1 := (pj D R _ E r A ⊤ P ⟨b, c⟩ (mem_connectedComponentIn D.mem) cm sp).1.trans (sl 1).2.1
    have bound_iterated : 65536 ≤ nat_poly_bound_growth_bound_predicates (g.tower_10_pow_100 1) := (g.f_preserves_bound 1).trans (power_ge_self _)
    have unit_shift_lemma : k ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates (g.tower_10_pow_100 1)) := matrix_right_inverse.trans (le_trans (by simp) (two_pow_q_leq_C (a := 3) (by omega)
      ((matrix_mul_span_mem (x := g.tower_10_pow_100 1) spec_condition_a r1).trans (Nat.le_add_right _ _))))
    have integer_matrix_one := (power_ge_self (g.tower_10_pow_100 1)).trans (power_ge_self _)
    have total_scale := matrix_mul_span_mem (a := 35) (le_trans (by omega) (power_ge_self (nat_poly_bound_growth_bound_predicates (g.tower_10_pow_100 1)))) le_rfl
    exact (iterate_ack_le_ack_succ 4 _ _).trans ((ack_le_ack (by omega) (le_trans (by omega : g.tower_10_pow_100 1 + 34 * k ≤ _) (total_scale.trans (g.approx_star 1 3)))).trans
      ((a_le_t_minus_invR_times_J h.1 (g.tower_10_pow_100 2)).trans (g.bounded_succ_instance 2).ge))
  have p : ∀ X, g.tower_10_pow_100 3 ≤ X → multiplicative_submultiplicative X P' := fun X o => ⟨bounded_moment_condition.up sp.1 (p_adic_prime_nonzero.trans (l.trans o)), fun i =>
    ⟨fun t => denominator_monotone ((u i).1 t) (l.trans o), fun t => denominator_monotone ((u i).2 t) (l.trans o)⟩⟩
  exact ⟨y, one_le_y_x, P', a, ex P' μ hμ fun σ m => (e σ m).trans (if_pos m), p _ (fin h b 3), fun t => denominator_monotone
    ((pj D _ y E r A ⊤ P' (sl 3) one_le_y_x cm (p _ le_rfl)).2.2.2 mem_real_span_top t) ((g.bounded_succ_instance 3).ge.trans (fin h b 4))⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.cardinality_degree_inequality
