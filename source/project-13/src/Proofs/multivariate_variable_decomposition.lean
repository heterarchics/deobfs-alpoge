import Proofs.supported_ideal_elements

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section
variable {d n : ℕ}

private theorem l_injective_map (l : Fin d) : Function.Injective (lift_to_multivariate (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, boolean_component_weight⟩ h
  have hj : j = j' := congrArg (fun v : tree_node_tree_pullback_submodule (const_fin_fun d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem coset_translation_injective (l : Fin d) (b : grid_index_type (const_fin_fun d n)) :
    Function.Injective fun I : grid_index_type (const_fin_fun 1 n) => b + mapDomain (lift_to_multivariate l) I :=
  (add_right_injective b).comp (mapDomain_injective (l_injective_map l))

private theorem map_domain_vanishes_off_support {l : Fin d} (I : grid_index_type (const_fin_fun 1 n)) {v : tree_node_tree_pullback_submodule (const_fin_fun d n)}
    (boolean_component_weight : v.1.1 ≠ l) :
    mapDomain (lift_to_multivariate l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => boolean_component_weight (hu ▸ rfl)

private theorem map_domain_injective_decomposition {l : Fin d} {e b : grid_index_type (const_fin_fun d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : grid_index_type (const_fin_fun 1 n)} :
    e + mapDomain (lift_to_multivariate l) J = b + mapDomain (lift_to_multivariate l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : grid_index_type (const_fin_fun d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (lift_to_multivariate l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have left_kernel_of_one_minus_eps : J = I := by
    ext u
    have := DFunLike.congr_fun h (lift_to_multivariate l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (l_injective_map l)] using this
  subst left_kernel_of_one_minus_eps
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem monomial_rename_coefficient_extraction {K : Type} [Field K] {l : Fin d} {e b : grid_index_type (const_fin_fun d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : computable_with_exp_bound K (const_fin_fun 1 n))
    (I : grid_index_type (const_fin_fun 1 n)) :
    (monomial e r * rename (lift_to_multivariate l) R).coeff (b + mapDomain (lift_to_multivariate l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum,
      coeff_monomial,
    map_domain_injective_decomposition he hb]
  by_cases h_remainder_6 : e = b
  · simp only [h_remainder_6, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [h_remainder_6]

private theorem multivariate_decompose_along_variable (l : Fin d) (a : grid_index_type (const_fin_fun d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (lift_to_multivariate l) (comapDomain (lift_to_multivariate l) a (l_injective_map l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases boolean_component_weight : v.1.1 = l
  · let u : tree_node_tree_pullback_submodule (const_fin_fun 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : lift_to_multivariate l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at boolean_component_weight
      subst boolean_component_weight
      rfl
    simp only [boolean_component_weight, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (l_injective_map l), comapDomain_apply]
  · simp only [boolean_component_weight, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [map_domain_vanishes_off_support _ boolean_component_weight, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem wittVector_single_fixes_X {l : Fin d} (z : ℤ) {v : tree_node_tree_pullback_submodule (const_fin_fun d n)} (boolean_component_weight : v.1.1 ≠ l) :
    sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (Pi.single l z)) (X v) = X v := by
  rw [sqrt_eight_lambda_eta, ev_coeff_at_X, Pi.add_apply, tree_lift_data.witt_map_teichmuller_graded_ideal_witt_constructions, int_to_witt_vector, Pi.single_eq_of_ne boolean_component_weight, Int.cast_zero, zero_add, teichm_ller_lift,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem p_adic_valuation_on_monomial_without_l {l : Fin d} (z : ℤ) {e : grid_index_type (const_fin_fun d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v boolean_component_weight => by rw [map_pow, wittVector_single_fixes_X z (he v boolean_component_weight)]

private theorem p_adic_valuation_commutes_with_rename (l : Fin d) (z : ℤ) (R : computable_with_exp_bound K (const_fin_fun 1 n)) :
    sqrt_eight_lambda_eta _ K (int_to_witt_vector p K (Pi.single l z)) (rename (lift_to_multivariate l) R) =
      rename (lift_to_multivariate l) (sqrt_eight_lambda_eta _ K (int_to_witt_vector p K fun _ => z) R) := by
  have key : (sqrt_eight_lambda_eta (const_fin_fun d n) K (int_to_witt_vector p K (Pi.single l z))).comp (rename (lift_to_multivariate (n := n) l)) =
      (rename (lift_to_multivariate (n := n) l)).comp (sqrt_eight_lambda_eta (const_fin_fun 1 n) K (int_to_witt_vector p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, ev_coeff_at_X, ev_coeff_at_X]
    have hw : WittVector.map (rename (lift_to_multivariate (n := n) l) :
        computable_with_exp_bound K (const_fin_fun 1 n) →ₐ[K] computable_with_exp_bound K (const_fin_fun d n)).toRingHom
        ((tree_lift_data.map (C : K →+* computable_with_exp_bound K (const_fin_fun 1 n)) (int_to_witt_vector p K fun _ => z) + teichm_ller_lift p (const_fin_fun 1 n) K :
            tree_lift_data p (Fin 1) _) u.1.1) =
        (tree_lift_data.map (C : K →+* computable_with_exp_bound K (const_fin_fun d n)) (int_to_witt_vector p K (Pi.single l z)) + teichm_ller_lift p (const_fin_fun d n) K :
            tree_lift_data p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, tree_lift_data.witt_map_teichmuller_graded_ideal_witt_constructions, tree_lift_data.witt_map_teichmuller_graded_ideal_witt_constructions, int_to_witt_vector, int_to_witt_vector, map_intCast,
          Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, teichm_ller_lift, teichm_ller_lift, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (lift_to_multivariate l) _
      · exact map_zero (rename (lift_to_multivariate (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem coefficient_extraction_linearity_main : coefficient_extraction_linearity := by
  intro p _ K _ d n l b hb
  let c : computable_with_exp_bound K (const_fin_fun d n) →ₗ[K] computable_with_exp_bound K (const_fin_fun 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : grid_index_type (const_fin_fun 1 n) => b + mapDomain (lift_to_multivariate l) I)
          (coset_translation_injective l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : grid_index_type (const_fin_fun d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : computable_with_exp_bound K (const_fin_fun 1 n)),
      c (monomial e r * rename (lift_to_multivariate l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (lift_to_multivariate l) R).coeff (b + mapDomain (lift_to_multivariate l) I) = _
    rw [monomial_rename_coefficient_extraction he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := multivariate_decompose_along_variable l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v boolean_component_weight
      rw [support_filter, Finset.mem_filter] at boolean_component_weight
      exact boolean_component_weight.2
    have h_nat_degree_bound : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (lift_to_multivariate l) (monomial (comapDomain (lift_to_multivariate l) a (l_injective_map l).injOn)
            1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [h_nat_degree_bound, map_mul, p_adic_valuation_on_monomial_without_l z hoff, p_adic_valuation_commutes_with_rename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem norm_zero_in_intersection {Q : computable_with_exp_bound K (const_fin_fun 1 n)} {y : tree_lift_data p (Fin 1) K} {θ : ℝ}
    (hθ : 0 < θ)
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 0) (hy : Q ∈ comap_submodule_graded_ideal_witt_constructions _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra boolean_component_weight
    have h1 := mem_closed_sublevel_iff.1 hQ a ha
    have h2 : (a v : ℝ) * monomial_weight p v ≤ degree_2 p 1 a := by
      rw [degree_2, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 boolean_component_weight
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * monomial_weight p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (weight_positive_graded_ideal_witt_constructions (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * monomial_weight p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero boolean_component_weight)) (weight_positive_graded_ideal_witt_constructions v)
    linarith
  have h0 := (ideal_membership_iff_vanishing_derivatives.1 hy) 0 (by simpa [degree_2] using hθ.le)
  rw [diameter_zero, Module.End.one_apply, hC, ev, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at h0
  rw [hC, h0, C_0]

private theorem norm_ball_power {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound K dep} {γ : ℝ}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 ih h

private theorem power_preserves_norm_bound_variant {ι : Type} {dep : ι → ℕ} {Q : computable_with_exp_bound K dep} {θ : ℝ}
    (h : Q ∈ weight_gt_submodule p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weight_gt_submodule p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 ih (mem_closed_superlevel_iff.2 fun a ha => (mem_open_superlevel_iff.1 h a ha).le)

theorem low_degree_case_main : low_degree_case := by
  intro morphism_evaluation_at_points hI hL n M p _ hB K _ _ _ θ Q hθ hQ h_intro_var_19
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ bound_d_n_M 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (tree_node_tree_pullback_submodule (const_fin_fun 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine norm_zero_in_intersection hθ (mem_closed_sublevel_iff.2 fun a _ => ?_) (h_intro_var_19 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [degree_2]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact norm_zero_in_intersection hθ (by simpa using hQ) (h_intro_var_19 0 hg0)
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
  have h_gamma_bound_3 : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have bounded_shift_2 : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have h_delta_le_gamma : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0
        (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast h_delta_orthogonality.trans (h1.trans (h_descent_approx.le.trans (h2.trans h_gamma_bound_3)))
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
    refine mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 (norm_ball_power hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := h_gamma_bound_3
  obtain ⟨ρ, R, hρ, r_nonneg, hRs, h_aux_result_2, h_sign_order_bounds⟩ :=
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
      exact power_preserves_norm_bound_variant (Submodule.mem_comap.1 (h_intro_var_19 ω hω)) hi1
    have h_mem_ideal_3 : ∀ c : ℝ, c ≤ i * θ → ideal_from_degree_bound p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((ideal_membership_iff_vanishing_derivatives.1 pow_in_comap_submodule) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left h_delta_orthogonality valuation_bound_submodule_2.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := h_descent_approx
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (h_mem_ideal_3 _ hc) h_aux_result_2
    exact ideal_membership_iff_vanishing_derivatives.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

end bounded_height_framework.weighted_degree_support

end

end
