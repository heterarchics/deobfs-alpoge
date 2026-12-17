import Proofs.weighted_degree_support

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem trivial_valuation_zero {Q : computable_with_exp_bound K (const_fin_fun 1 n)} {y : tree_truncation_data p (Fin 1) K} {θ : ℝ} (hθ : 0 < θ)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 0) (hy : Q ∈ comap_submodule_graded_ideal_witt_constructions _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra boolean_component_weight
    have h1 := mem_closed_sublevel_iff.1 hQ a ha
    have h2 : (a v : ℝ) * monomial_weight p v ≤ dual_vector_sum_formula p 1 a := by
      rw [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 boolean_component_weight
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * monomial_weight p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (weight_positive_graded_ideal_witt_constructions (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * monomial_weight p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero boolean_component_weight)) (weight_positive_graded_ideal_witt_constructions v)
    linarith
  have h0 := (ideal_membership_iff_vanishing_derivatives.1 hy) 0 (by simpa [dual_vector_sum_formula] using hθ.le)
  rw [diameter_zero, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem valuation_power_mul_weighted_degree_support {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound K dep} {γ : ℝ} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 ih h

private theorem valuation_strict_power_mul {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound K dep} {θ : ℝ} (h : Q ∈ weight_gt_submodule p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weight_gt_submodule p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 ih (mem_closed_superlevel_iff.2 fun a ha => (mem_open_superlevel_iff.1 h a ha).le)

theorem low_degree_case_vanishing : low_degree_case := by
  intro morphism_evaluation_at_points hI hL n M p _ hB K _ _ _ θ Q hθ hQ h_intro_var_25
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ bound_d_n_M 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (tree_node_tree_pullback_submodule (const_fin_fun 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine trivial_valuation_zero hθ (mem_closed_sublevel_iff.2 fun a _ => ?_) (h_intro_var_25 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [dual_vector_sum_formula]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact trivial_valuation_zero hθ (by simpa using hQ) (h_intro_var_25 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra h_log_height_nonneg_2
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have valuation_bound_submodule_2 : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ valuation_bound_submodule_2, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have h_descent_approx : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have h_delta_orthogonality : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have sub_one_lt_delta : x - 1 < δ := Nat.sub_one_lt_floor x
  have h_gamma_bound_4 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have bounded_shift_3 : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have h_delta_le_gamma : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast h_delta_orthogonality.trans (h1.trans (h_descent_approx.le.trans (h2.trans h_gamma_bound_4)))
  have h_gamma_remainder : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left sub_one_lt_delta (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← h_descent_approx]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : bound_d_n_M 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [bound_d_n_M, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ : ℝ) := by
    refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (valuation_power_mul_weighted_degree_support hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := h_gamma_bound_4
  obtain ⟨ρ, R, hρ, r_nonneg, hRs, h_aux_result_3, h_sign_order_bounds⟩ :=
    morphism_evaluation_at_points p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ h_log_height_nonneg_2) hQi hδ1 h_delta_le_gamma h_gamma_remainder hp
  refine r_nonneg (hL p K m (bound_d_n_M 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h_sign_order_bounds a ha).trans ?_
    have h_gamma_le_e_delta : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ bound_d_n_M 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (ev K (const_fin_fun 1 (m + 1)) (int_to_witt_vector p K ω)) with hq
    have pow_in_comap_submodule : Q ^ i ∈ comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact valuation_strict_power_mul (Submodule.mem_comap.1 (h_intro_var_25 ω hω)) hi1
    have h_mem_ideal_2 : ∀ c : ℝ, c ≤ i * θ → ideal_from_degree_bound p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((ideal_membership_iff_vanishing_derivatives.1 pow_in_comap_submodule) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left h_delta_orthogonality valuation_bound_submodule_2.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := h_descent_approx
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (h_mem_ideal_2 _ hc) h_aux_result_3
    exact ideal_membership_iff_vanishing_derivatives.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end bounded_height_framework.weighted_degree_support
