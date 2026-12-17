import Proofs.bounded_field_elements
import Proofs.diophantine_approximation_bounds_5
import Proofs.galois_theta_symplectic

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.H
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.torus_fourier_theta_series hiding map_ofReal_formula over_morphism_component_properties cast_vec_int_to_rat
open conjecture_hypothesis_coercions conjecture_hypothesis_coercions.P
variable {g : ℕ}
theorem sub_2 (M : ℕ) {N : ℕ} (hN : 0 < N) : ∃ j : separating_model_data g M → separating_model_data g (M * N), ∀ τ i, rational_theta_series (M * N) τ (j i) = rational_theta_series M τ i :=
  ⟨fun i a => ⟨i a * N, Nat.mul_lt_mul_of_pos_right (i a).2 hN⟩, fun τ i => congrArg (matrix_quadratic_form_bounds.coefficient_true_branch τ) (funext fun a => by
    push_cast; exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hN.ne'))⟩
theorem shift_indicator_def {Q : ℕ} (q0 : (Q : ℚ) ≠ 0) {k t : ℤ} (h : k = 1 + 2 * Q ^ 2 * t) (y : Fin g ⊕ Fin g → ℤ) (l) :
    (((fromBlocks (k • 1) 0 0 1 *ᵥ y) l : ℤ) : ℚ) / Q = y l / Q + (Sum.elim (fun j => 2 * Q * t * y (.inl j)) 0 l : ℤ) := by
  rw [fromBlocks_mulVec, smul_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, h]
  obtain l | l := l
  · simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    push_cast
    field_simp
  · simp
theorem diagonal_torus_element_root_group_frobenius (base : matrix_quadratic_form_bounds.divisibility_base_property) (g1 : self_referential_minimal_divisor) : global_element_property := fun g => by
  classical
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, g1⟩ := g1 g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd τ hτ N hN => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM (dvd_of_mul_right_dvd hd)
  have Q_nonneg_diagonal := Nat.mul_pos hM hN
  obtain ⟨-, hl_bound, b'⟩ := H _ Q_nonneg_diagonal ((dvd_of_mul_right_dvd hd).mul_right N)
  replace g1 := g1 _ Q_nonneg_diagonal ((dvd_of_mul_left_dvd hd).mul_right N)
  obtain ⟨j, hj⟩ := sub_2 (g := g) M hN
  generalize M * N = Q at *
  have q0 : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne'
  have q_bracket_bound : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne'
  refine ⟨((Polynomial.nthRoots (8 * Q ^ 2) (1 : ℂ)).toFinset ×ˢ (.univ : Finset (separating_model_data g Q × separating_model_data g Q))).image fun p =>
    p.1 * (rational_theta_series Q τ p.2.1 / rational_theta_series Q τ p.2.2), Finset.card_image_le.trans ?_, fun σ f ⟨c, c0, e⟩ i i' => ?_⟩
  · rw [Finset.card_product, show 8 * Q ^ (4 * g + 2) = 8 * Q ^ 2 * (Q ^ (g + g) * Q ^ (g + g)) by ring]
    exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)) (by simp)
  obtain ⟨τ', u, mk, k, hu, hk⟩ := g1 σ τ hτ
  obtain ⟨t, ht⟩ := ex_eq_ad_exp (hk.symm.trans (f _ (K.exp_mul_eq_one 1 (by push_cast; field_simp))))
  replace ht : k = 1 + 2 * Q ^ 2 * t := by
    field_simp at ht
    exact_mod_cast ht
  obtain ⟨a, a0, v⟩ := mk.val
  replace v : ∀ i, σ (rational_theta_series Q τ i) = a * rational_theta_series Q τ' i := fun i => (v Q _ (by positivity) dvd_rfl fun l => (i l : ℕ)).trans (by
    rw [hu, show (fun l => (((fromBlocks (k • 1) 0 0 1 *ᵥ fun l => ((i l : ℕ) : ℤ)) l : ℤ) : ℚ) / Q) = fun l => ((i l : ℕ) : ℚ) / Q +
      (Sum.elim (fun j => 2 * Q * t * (i (.inl j) : ℕ)) 0 l : ℤ) from funext (shift_indicator_def q0 ht _), theta_shift_by_integer, ex_periodic_mod_two (b := 0) (∑ j, -(t * (i (.inr j) : ℕ) * (i (.inl j) : ℕ))) (by
          simp only [Finset.sum_div, Int.cast_sum, zero_add]
          exact Finset.sum_congr rfl fun j _ => by simp; field_simp), complex_exponential_at_zero_equals_one, one_mul, rational_theta_series])
  obtain ⟨γ, -, rfl⟩ := b.sep τ hτ τ' mk.tgt ⟨c / a, div_ne_zero c0 a0, funext fun i => by
    have := congrFun e i
    rw [Function.comp_apply, ← hj, v, hj] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]; exact this⟩
  obtain ⟨π, ζ, integer_matrix_one, -, total_scale⟩ := b'.mono γ
  obtain ⟨s, -, total_scale⟩ := total_scale τ hτ
  obtain ⟨l, hl⟩ := nonzero_coordinate_exists_symplectic_block_embedding b' mk.tgt
  have s0 : s ≠ 0 := fun z => hl (by rw [← π.apply_symm_apply l, total_scale, z, zero_mul, zero_mul])
  refine Finset.mem_image.2 ⟨(ζ (π.symm i) / ζ (π.symm i'), π.symm i, π.symm i'), Finset.mem_product.2 ⟨Multiset.mem_toFinset.2
    ((Polynomial.mem_nthRoots (by positivity)).2 (by rw [div_pow, integer_matrix_one, integer_matrix_one, div_one])), Finset.mem_univ _⟩, ?_⟩
  rw [map_div₀, v, v, mul_div_mul_left _ _ a0, div_mul_div_comm, ← mul_div_mul_left _ _ s0, ← mul_assoc, ← mul_assoc, ← total_scale, ← total_scale,
    π.apply_symm_apply, π.apply_symm_apply]
theorem option_set_cardinality_exponential_bound {R n : ℕ} (l : R ≤ n) (n0 : 0 < n) : (Fintype.card (Option (separating_model_data g R)) : ℝ) ≤ Real.exp ((2 * g + 1) * n) := by
  have a := (pow_le_pow_left₀ R.cast_nonneg (Nat.cast_le.2 l) _).trans (nat_pow_le_exp n (g + g))
  have b := Real.one_le_exp (x := (g + g : ℕ) * n) (by positivity)
  have c := Real.add_one_le_exp (n : ℝ)
  have d : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n0
  rw [show (2 * g + 1 : ℝ) * n = (g + g : ℕ) * n + n by push_cast; ring, Real.exp_add]
  simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Nat.cast_succ, Nat.cast_pow]
  nlinarith
theorem ring_equiv_mul_div_identity (σ : ℂ ≃+* ℂ) {x y s : ℂ} (h : σ (s * y) = s * y) (n : y ≠ 0) : 2 ^ g * (s * y) * σ (x / y) = σ (2 ^ g * s * x) := by
  rw [show 2 ^ g * s * x = 2 ^ g * (s * y) * (x / y) by field_simp, map_mul, map_mul σ (2 ^ g), h, map_pow, map_ofNat]
theorem pair_action_identity {M Q : ℕ} {τ : triplet_structure g} {s : ℂ} {B : ℝ} (l : M ≤ Q) (Q_nonneg_diagonal : 0 < Q) (hB : 0 ≤ B) (s0 : s ≠ 0) (hs : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (s * rational_theta_series M τ i))
    (a : holds_free_lattice_evaluation (2 ^ g * s) (6 * g + B) τ) {i₀ j₀} (e : rational_theta_series Q τ j₀ = rational_theta_series M τ i₀) (n0 : rational_theta_series M τ i₀ ≠ 0) {T : Finset ℂ}
    (c : T.card ≤ 8 * Q ^ (4 * g + 2)) (o : ∀ σ : ℂ ≃+* ℂ, (∀ z, z ^ (2 * Q ^ 2) = 1 → σ z = z) → valid_params_probabilistic_independence_bounds (rational_theta_series M τ) (σ ∘ rational_theta_series M τ) → ∀ i j,
      σ (rational_theta_series Q τ i / rational_theta_series Q τ j) ∈ T) : ∃ κ : K.cyclotomic_field_class, κ.Q = Q ∧ field_containment_structure (Real.exp ((14 * g + 13) * (2 * Q ^ 2 : ℕ) + B) - 1) κ.K ∧
        K.holds_free_lattice_evaluation (2 ^ g * s) (6 * g + B) τ := by
  classical
  have n1 : Q ≤ 2 * Q ^ 2 := by nlinarith
  have shift_two := Q_nonneg_diagonal.trans_le n1
  have : NeZero (2 * Q ^ 2) := ⟨shift_two.ne'⟩
  have p := isPrimitiveRoot_exp _ shift_two.ne'
  have u := root_of_unity_height_bounded_integral_element shift_two p.pow_eq_one
  have c1 := option_set_cardinality_exponential_bound (g := g) (l.trans n1) shift_two
  have c2 := option_set_cardinality_exponential_bound (g := g) n1 shift_two
  have degree_triple : (Q : ℝ) ≤ (2 * Q ^ 2 : ℕ) := Nat.cast_le.2 n1
  have square_cubic_bound : (1 : ℝ) ≤ (2 * Q ^ 2 : ℕ) := Nat.one_le_cast.2 shift_two
  replace p := fun z => p.eq_pow_of_pow_eq_one (ξ := z)
  generalize exp (2 * Real.pi * I / (2 * Q ^ 2 : ℕ)) = ζ, ((2 * Q ^ 2 : ℕ) : ℝ) = n at *
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have g1 := mul_le_mul_of_nonneg_left square_cubic_bound g_at_base
  have g2 := mul_le_mul_of_nonneg_left degree_triple g_at_base
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := finite_set_bounded_integral_element_module (B := (2 * g + 1) * n + (B + n) + (10 * g + 10) * n) (f := fun o : Option (separating_model_data g Q) =>
    o.elim ζ fun i => 2 ^ g * s * rational_theta_series Q τ i) .univ (fun i _ => i.rec (mono u (by linarith)) fun i => conjecture_hypothesis_coercions.P.jet_universe_contains_special_set (f := fun o : Option (separating_model_data g M) =>
      o.elim ζ fun i => s * rational_theta_series M τ i) (W.matrix_determinant_and_nullspace.mono (a _) (by linarith)) (Option.rec (mono u (by linarith)) fun i =>
        mono (hs i) (by linarith)) (by linarith) (by linarith) (by linarith) c1 (T.image (2 ^ g * (s * rational_theta_series M τ i₀) * ·))
      ((Nat.cast_le.2 (Finset.card_image_le.trans c)).trans (by
        rw [Nat.cast_mul, Nat.cast_pow]
        refine (mul_le_mul (show _ ≤ Real.exp 8 by linarith [Real.add_one_le_exp 8, Nat.cast_ofNat (R := ℝ) (n := 8)]) (nat_pow_le_exp Q _)
          (by positivity) (by positivity)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 ?_))
        push_cast; linarith)) fun σ f => Finset.mem_image.2 ⟨_, o σ (fun z h => by
          obtain ⟨k, -, rfl⟩ := p z h
          exact (map_pow σ ζ k).trans (congrArg (· ^ k) (f none))) ⟨s / σ s, div_ne_zero s0 ((map_ne_zero σ).2 s0), funext fun i => by
            rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 s0), mul_comm]
            exact (map_mul σ _ _).symm.trans (f (some i))⟩ i j₀, by
          rw [e]; exact ring_equiv_mul_div_identity σ (f (some i₀)) n0⟩) (by linarith) (by linarith) c2
  exact ⟨⟨L, Q, fun z h => let ⟨k, _, e⟩ := p z h; e ▸ pow_mem (choice_q_H_pi_bound none (Finset.mem_univ _)) k⟩, rfl,
    l1.mono (le_of_eq (by congr 2; ring)), K.all (κ := _) Q_nonneg_diagonal a fun i => choice_q_H_pi_bound (some i) (Finset.mem_univ _)⟩
theorem coefficient_true_branch (base : matrix_quadratic_form_bounds.divisibility_base_property) (diagonal_torus_element_root_group_frobenius : global_element_property) : conjecture_hypothesis_coercions.quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  obtain ⟨M₁, m1, diagonal_torus_element_root_group_frobenius⟩ := diagonal_torus_element_root_group_frobenius g
  refine ⟨_, Nat.mul_pos m0 m1, fun M hM hd => ⟨15 * g + 8 * g * M ^ 2 + 2 + 4 + ((14 * g + 13) * (8 * M ^ 4) + 1 + 8),
    fun τ hτ B N hB hN ⟨_, s, s0, hs⟩ => ?_⟩⟩
  obtain ⟨T, c, o⟩ := diagonal_torus_element_root_group_frobenius M hM (dvd_of_mul_left_dvd hd) τ hτ (2 * N ^ 4 * M) (by positivity)
  replace hd := dvd_of_mul_right_dvd hd
  obtain ⟨⟨m, hm⟩, 𝒯, b⟩ := H M hM hd
  obtain ⟨m', hl_bound, b'⟩ := H (M * N) (by positivity) (hd.mul_right N)
  have a : holds_free_lattice_evaluation (2 ^ g * s) (6 * g + B) τ := by
    obtain rfl : M = 2 * (2 * m) := by omega
    exact all (gaussian_sum_period_domain.period_domain_gaussian_sum_triple_product period_domain_axiom_holds_matrix_quadratic_form_bounds base (gaussian_sum_period_domain.D1_lt_d period_domain_axiom_holds_matrix_quadratic_form_bounds)) hτ (by omega) s0 fun i => (hs i).exists_witness_bounded_search_witness
  have s1 : 2 ^ g * s ≠ 0 := by simp [s0]
  have c0_prime_bound : 2 ≤ B + N + 2 := by have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have extract_witness_from_existential_bounded_field_degree_framework : 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * (6 * g + B) ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) := by
    refine le_trans ?_ (poly_eval_comp _ 4 c0_prime_bound)
    have h1 := le_self_pow₀ (one_le_two.trans c0_prime_bound) four_ne_zero
    have h2 := pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 4
    have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
    generalize (B + N + 2) ^ 4 = y at h1 h2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ g * M ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity),
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ g by positivity)]
  obtain ⟨i₀, n0⟩ := nonzero_coordinate_exists_symplectic_block_embedding b hτ
  obtain ⟨j, hj⟩ := sub_2 (g := g) M (N := 2 * N ^ 4 * M) (by positivity)
  obtain ⟨κ, hQ, fd, a⟩ := pair_action_identity (Nat.le_mul_of_pos_right M (by positivity)) (by positivity) hB s0 hs a (hj τ i₀) n0 c o
  replace hQ : κ.Q = 2 * N ^ 4 * M ^ 2 := hQ.trans (by ring)
  have mono : ∀ {x β}, K.bounded_integral_element_conjecture_hypothesis_coercions β x → β ≤ (B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4) → bounded_integral_element_conjecture_hypothesis_coercions ((B + N + 2) ^ (15 * g + 8 * g * M ^ 2 + 2 + 4 +
      ((14 * g + 13) * (8 * M ^ 4) + 1 + 8))) x := fun h l => .of_exists_and_bound (W.matrix_determinant_and_nullspace.mono h.1 (l.trans (pow_le_pow_right₀ (one_le_two.trans c0_prime_bound)
    le_self_add))) fd h.2 (sub_le_sub_right (Real.exp_le_exp.2 (le_trans (by
      have h1 := le_self_pow₀ (one_le_two.trans c0_prime_bound) (n := 8) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ N.cast_nonneg (show (N : ℝ) ≤ B + N + 2 by linarith) 8)
        (show (0 : ℝ) ≤ (14 * g + 13) * (8 * M ^ 4) by positivity)
      have h3 : (0 : ℝ) ≤ N := N.cast_nonneg
      generalize (B + N + 2) ^ 8 = y at h1 h2
      push_cast
      linarith) ((poly_eval_comp _ 8 c0_prime_bound).trans (pow_le_pow_right₀ (one_le_two.trans c0_prime_bound) le_add_self)))) 1)
  refine ⟨⟨Function.ne_iff.2 (nonzero_coordinate_exists_symplectic_block_embedding b' hτ), _, s1, fun i => mono (a _ (fun l => (i l : ℕ) * (2 * N ^ 3 * M)) fun l => by
    rw [hQ]; push_cast; field_simp) (le_trans ?_ extract_witness_from_existential_bounded_field_degree_framework)⟩, fun α hα hn => ?_⟩
  · have : (0 : ℝ) ≤ 3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + (6 * g + B) := by positivity
    linarith
  · obtain ⟨s', h0, h1⟩ := K.proportional_entries_from b hM hN hτ s1 a hQ hα hn
    obtain ⟨i, hi⟩ := nonzero_coordinate_exists_symplectic_block_embedding b (equivariance_of_embedding helper_lemma hα hτ).1
    exact ⟨Function.ne_iff.2 ⟨.inl i, pow_ne_zero 2 hi⟩, s', h0, fun i => mono (h1 i) extract_witness_from_existential_bounded_field_degree_framework⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.T.H
