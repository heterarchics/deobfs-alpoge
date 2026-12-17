module

public import Proofs.artin_hasse_witt_vectors

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

open Polynomial

private def filtered_ring_from_filtered_module {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A) (h : Monotone (filtered_polynomial_submodule F) ∧ (1 : A[X]) ∈ filtered_polynomial_submodule F 0 ∧
      ∀ (m n : ℕ) (G H : A[X]), G ∈ filtered_polynomial_submodule F m → H ∈ filtered_polynomial_submodule F n →
        G * H ∈ filtered_polynomial_submodule F (m + n)) : filtered_ring_structure_polynomial_filtration_monotone_multiplicative_group k A[X] where
  level := filtered_polynomial_submodule F
  mono := h.1
  one_mem := h.2.1
  mul_mem := h.2.2 _ _ _ _

private theorem list_prod_flatMap {A α : Type} [CommRing A] (f : α → List A) (l : List α) :
    product_of_linear_factors (l.flatMap f) = (l.map fun x => product_of_linear_factors (f x)).prod := by
  induction l with
  | nil => simp [product_of_linear_factors]
  | cons x l ih => simp_all [product_of_linear_factors]

private theorem list_prod_map_ring_hom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (L : List A) :
    (product_of_linear_factors L).map f = product_of_linear_factors (L.map f) := by
  simp [product_of_linear_factors, Polynomial.map_list_prod, Function.comp_def]

private theorem witt_vector_sub_coeff_zero_polynomial_filtration_monotone_multiplicative_group {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (x y : WittVector p R) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 := by
  rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]

private theorem triple_index_nonzero {ι k : Type} [DecidableEq ι] [Field k]
    (r : ι × ι × ι × ι → k) (T : Finset ι) (i j l : ι) : branch_polynomial_from_map r T i j l ≠ 0 := by
  unfold branch_polynomial_from_map
  split_ifs
  · exact X_sub_C_ne_zero _
  · intro h
    simpa using congrArg (coeff · 0) h

theorem main_result_129 : main_theorem_hypotheses_chain_polynomial_filtration_monotone_multiplicative_group := by
  intro h_derivation_rule _ eigenvalue_ratio h_filter_eq h_bound_102 h_reg_2 H_product_rule house_pow_le_pow_house h_product_bound hsplit is_integral_poly eventually_near_zero p _ k _ _ ι _ _ Ω F
    a K _ _ t H res ub Q n hinj hres hQ select_local_pick_structure hL hG
  have hp : p.Prime := Fact.out
  set r := Fintype.card ι
  set N := n + (20 * r ^ 2 + 3) * p
  obtain ⟨hmono, -, hmul⟩ := h_bound_102 k (Ω → k) F
  have hC := (h_reg_2 k (Ω → k) F).2.1
  let core_existence_statement := filtered_ring_from_filtered_module F (h_bound_102 k (Ω → k) F)
  have h_witt_coeff_mem : fermat_quotient_sum p (X - 1 : (Ω → k)[X]) 1 ∈ filtered_polynomial_submodule F p := by
    have h := (h_reg_2 k (Ω → k) F).2.2.1 p _ ((h_derivation_rule p hp ℤ).2.2.2.2 1 1)
    rwa [← coe_mapRingHom, (h_derivation_rule p hp ℤ[X]).1, coe_mapRingHom, Polynomial.map_sub, map_X,
      map_C, map_one, C_1] at h
  have cross : ∀ (T A' : Finset ι) (i j : ι), A' ⊆ T → reduction_problem_data Q T i j → eventually_proj_converges Q T A' i j →
      (fun ω => ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0)
        (H ω * aeval (t ω) (witt_polynomial_from_coefficients p (a j ω) - witt_polynomial_from_coefficients p (a i ω)))) ∈ F.level N := by
    intro T A' i j hA hch hap
    obtain ⟨G, h_gap_strict, h_deriv_eq⟩ := hG T i j hch
    obtain ⟨hij, h_mem_subring, -, opaque_X_property_from_group_data, hout⟩ := hch
    let valuation_module : ι × ι × ι × ι → Ω → k := fun q ω => cross_ratio_quadruple (fun l => (a l ω).coeff 0) q
    let β : ι → Ω → k := fun l => valuation_module (l, i, j, i)
    let P : (Ω → k)[X] := ∏ l ∈ A', (X - C (β l))
    let rational_pauli_element : (Ω → k)[X] := ∏ l ∈ A'ᶜ, branch_polynomial_from_map valuation_module T i j l
    let ν : ι → Ω → k := fun l =>
      ∏ l' ∈ A'ᶜ, if l' ∈ T then valuation_module (j, i, l, l') else valuation_module (l', i, l', l)
    let ev : Ω → (Ω → k) →+* k := fun ω => Pi.evalRingHom (fun _ => k) ω
    have h_branch_poly_ev : ∀ ω l, (branch_polynomial_from_map valuation_module T i j l).map (ev ω) =
        branch_polynomial_from_map (cross_ratio_quadruple fun l => (a l ω).coeff 0) T i j l :=
      fun ω l => (eventually_near_zero ι).1 _ _ (ev ω) valuation_module T i j l
    have hβ : ∀ l ∈ A', β l ∈ F.level 1 := fun l hl => hQ _ (opaque_X_property_from_group_data l (hA hl))
    have hQp : rational_pauli_element ∈ filtered_polynomial_submodule F (2 * r) := by
      have h := (h_filter_eq k (Ω → k)[X] core_existence_statement).2.2 ι A'ᶜ _ (fun _ => 2)
        (fun l _ => (eventually_near_zero ι).2.2.2 k (Ω → k) F valuation_module T i j l (fun h => hQ _ (opaque_X_property_from_group_data l h))
          (fun h => hQ _ (hout l h)))
      refine hmono ?_ h
      simpa [mul_comm] using Finset.card_le_univ A'ᶜ
    have hν : ∀ l ∈ A', ν l ∈ F.level r := by
      intro l hl
      have h := (h_filter_eq k (Ω → k) F).2.2 ι A'ᶜ
        (fun l' => if l' ∈ T then valuation_module (j, i, l, l') else valuation_module (l', i, l', l)) (fun _ => 1)
        (fun l' hl' => by
          rw [Finset.mem_compl] at hl'
          split_ifs with hT
          · exact hQ _ ((hap l hl).1 l' (Finset.mem_sdiff.2 ⟨hT, hl'⟩))
          · exact hQ _ ((hap l hl).2 l' hT))
      refine F.mono ?_ h
      simpa using Finset.card_le_univ A'ᶜ
    have bounded_integral_power_and_root : ∀ l ∈ A', ν l * rational_pauli_element.eval (β l) = 1 := by
      intro l hl
      funext ω
      change ν l ω * ev ω (rational_pauli_element.eval (β l)) = 1
      rw [← eval_map_apply, Polynomial.map_prod, eval_prod]
      simp only [ν, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l' hl' => ?_
      rw [Finset.mem_compl] at hl'
      rw [h_branch_poly_ev, mul_comm, apply_ite (fun f : Ω → k => f ω)]
      exact (eventually_near_zero ι).2.1 k _ T i j l l' (hinj ω) hij h_mem_subring (by rintro rfl; exact hl' hl)
    obtain ⟨V, hV, hdvd⟩ := H_product_rule k (Ω → k) F ι A' β ν rational_pauli_element r (2 * r) r (Finset.card_le_univ _)
      hQp hν bounded_integral_power_and_root
    obtain ⟨V', hV', h_extra_59⟩ := house_pow_le_pow_house p k (Ω → k) F P rational_pauli_element V _ _ hV hQp hdvd
    let W : (Ω → k)[X] :=
      C (fun ω => ub ω * witt_vector_tate_ratio p (a j ω - a i ω)) + C ub * fermat_quotient_sum p (X - 1) 1
    have hW : W ∈ filtered_polynomial_submodule F (2 * p) :=
      add_mem (hC _ _ (hL i j hij)) (two_mul p ▸ hmul _ _ _ _ (hC _ _ select_local_pick_structure) h_witt_coeff_mem)
    let node_data_type : List (Ω → k) := A'.toList.flatMap fun l => List.replicate (p + 1) (β l)
    have h_in_level : ∀ b ∈ node_data_type, b ∈ F.level 1 := by
      intro b hb
      obtain ⟨l, hl, hb⟩ := List.mem_flatMap.1 hb
      rw [List.eq_of_mem_replicate hb]
      exact hβ l (Finset.mem_toList.1 hl)
    have min_reg_degree : product_of_linear_factors node_data_type = P ^ (p + 1) := by
      rw [list_prod_flatMap, ← Finset.prod_pow, ← Finset.prod_map_toList]
      simp [product_of_linear_factors, List.map_replicate, List.prod_replicate]
    have hPQ : teichmuller_polynomial valuation_module T i j = P * rational_pauli_element := by
      rw [teichmuller_polynomial, ← Finset.prod_mul_prod_compl A']
      congr 1
      exact Finset.prod_congr rfl fun l hl => ite_eq_left (hA hl)
    have h_sum_bound_11 := h_product_bound.1 k (Ω → k) F node_data_type (G * W * V') _ h_in_level
      (hmul _ _ _ _ (hmul _ _ _ _ h_gap_strict hW) hV')
    have hle : n + 2 * p + 4 * p * (r * (2 * r + r) + 2 * r) ≤ N := by
      have h := Nat.mul_le_mul_right p (Nat.le_mul_self r)
      simp only [N]
      nlinarith [h]
    convert F.mono hle h_sum_bound_11 using 1
    funext ω
    have hρ : (a j ω).coeff 0 - (a i ω).coeff 0 ≠ 0 := sub_ne_zero.2 fun h => hij (hinj ω h).symm
    have hR' := is_integral_poly k (K ω) ι (res ω) (t ω) (hres ω) (fun l => (a l ω).coeff 0) A'
      ((a i ω).coeff 0) _ (hinj ω).injOn hρ
    have omega_instance := h_deriv_eq ω
    set ρ := (a j ω).coeff 0 - (a i ω).coeff 0 with h_rho_def_3
    set x := (t ω - algebraMap k (K ω) ((a i ω).coeff 0)) / algebraMap k (K ω) ρ with hx
    set R' := ρ⁻¹ • ∑ l ∈ A', res ω ((a l ω).coeff 0) with r'_def
    have aeval_witt_diff : aeval (t ω) (witt_polynomial_from_coefficients p (a j ω) - witt_polynomial_from_coefficients p (a i ω)) =
        algebraMap k (K ω) ρ ^ p * (algebraMap k (K ω) (witt_vector_tate_ratio p (a j ω - a i ω)) +
          aeval x (fermat_quotient_sum p (X - 1 : k[X]) 1)) := by
      have h := eigenvalue_ratio p k (a i ω) (a j ω - a i ω) (by rwa [witt_vector_sub_coeff_zero_polynomial_filtration_monotone_multiplicative_group])
      rw [add_sub_cancel, witt_vector_sub_coeff_zero_polynomial_filtration_monotone_multiplicative_group, ← h_rho_def_3] at h
      have hxt : aeval (t ω) (C ρ⁻¹ * (X - C ((a i ω).coeff 0))) = x := by
        simp [hx, div_eq_inv_mul, map_inv₀]
      rw [h, map_mul, aeval_C, map_add, aeval_C, aeval_comp, hxt, map_pow]
    have hΛ : teichmuller_polynomial (cross_ratio_quadruple fun l => (a l ω).coeff 0) T i j =
        P.map (ev ω) * rational_pauli_element.map (ev ω) := by
      rw [← Polynomial.map_mul, ← hPQ, teichmuller_polynomial, teichmuller_polynomial, Polynomial.map_prod]
      exact Finset.prod_congr rfl fun l _ => (h_branch_poly_ev ω l).symm
    have aeval_ne_zero_2 : aeval x (P.map (ev ω)) * aeval x (rational_pauli_element.map (ev ω)) ≠ 0 := by
      rw [← map_mul, ← hΛ]
      refine fun h => hR'.transcendental ⟨_, ?_, h⟩
      rw [teichmuller_polynomial]
      exact Finset.prod_ne_zero_iff.2 fun l _ => triple_index_nonzero _ T i j l
    obtain ⟨h_ideal_neq, h_q_ne_bot⟩ := mul_ne_zero_iff.1 aeval_ne_zero_2
    have h_log_le_2 : ∀ c ∈ node_data_type.map (ev ω),
        c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι) := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l, hl, hd⟩ := List.mem_flatMap.1 hd
      rw [List.eq_of_mem_replicate hd]
      exact ⟨l, Finset.mem_toList.1 hl, rfl⟩
    have q_diagonal_mul_b : ∀ c ∈ (fun l => ((a l ω).coeff 0 - (a i ω).coeff 0) / ρ) '' (A' : Set ι),
        ((rational_pauli_element ^ (p + 1)).map (ev ω)).eval c ≠ 0 := by
      rintro _ ⟨l, hl, rfl⟩
      have h : ν l ω * ev ω (rational_pauli_element.eval (β l)) = 1 := congrFun (bounded_integral_power_and_root l hl) ω
      change ((rational_pauli_element ^ (p + 1)).map (ev ω)).eval (ev ω (β l)) ≠ 0
      rw [eval_map_apply, eval_pow, map_pow]
      exact pow_ne_zero _ (right_ne_zero_of_mul_eq_one h)
    have h_linear_factor_dvd : product_of_linear_factors (node_data_type.map (ev ω)) ∣ 1 - V'.map (ev ω) * (rational_pauli_element ^ (p + 1)).map (ev ω) := by
      rw [← list_prod_map_ring_hom, min_reg_degree, ← Polynomial.map_mul, ← Polynomial.map_one (ev ω),
        ← Polynomial.map_sub]
      exact Polynomial.map_dvd _ h_extra_59
    have hsplit_result := hsplit k (K ω) R' x _ hR' (node_data_type.map (ev ω)) ((G * W).map (ev ω))
      (V'.map (ev ω)) ((rational_pauli_element ^ (p + 1)).map (ev ω)) h_log_le_2 q_diagonal_mul_b h_linear_factor_dvd
    have h_poly_modular_eval : iterated_polynomial_modular_eval node_data_type (G * W * V') ω =
        iterated_polynomial_modular_eval (node_data_type.map (ev ω)) ((G * W * V').map (ev ω)) :=
      h_product_bound.2 _ _ (ev ω) node_data_type _
    have h_c_is_root : (fermat_quotient_sum p (X - 1 : (Ω → k)[X]) 1).map (ev ω) = fermat_quotient_sum p (X - 1) 1 := by
      rw [← coe_mapRingHom, (h_derivation_rule p hp _).1, map_sub, map_one, coe_mapRingHom, map_X]
    have hWx : aeval x (W.map (ev ω)) = algebraMap k (K ω) (ub ω * witt_vector_tate_ratio p (a j ω - a i ω)) +
        algebraMap k (K ω) (ub ω) * aeval x (fermat_quotient_sum p (X - 1 : k[X]) 1) := by
      simp only [W, Polynomial.map_add, Polynomial.map_mul, map_C, h_c_is_root, map_add, map_mul,
        aeval_C, ev, Pi.evalRingHom_apply]
    have h_ring_hom_apply : ∀ Z, R' (algebraMap k (K ω) (ub ω * ρ) * Z) =
        ub ω * ∑ l ∈ A', res ω ((a l ω).coeff 0) Z := by
      intro Z
      rw [← Algebra.smul_def, map_smul]
      simp only [r'_def, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      field_simp
    rw [h_poly_modular_eval, Polynomial.map_mul, ← hsplit_result, ← h_ring_hom_apply]
    congr 1
    rw [aeval_witt_diff, Polynomial.map_mul, map_mul (aeval x), hWx, ← list_prod_map_ring_hom, min_reg_degree,
      Polynomial.map_pow, Polynomial.map_pow, map_pow (aeval x), map_pow (aeval x), ← omega_instance, hΛ,
      map_mul (aeval x)]
    simp only [map_mul, mul_pow]
    field_simp
    ring
  intro T i hT
  induction hT with
  | leaf i =>
    convert (F.level N).zero_mem using 1
    funext ω
    simp
  | @node T A' i j hA _ _ hch hap _ _ ih₁ ih₂ =>
    convert add_mem (add_mem ih₁ ih₂) (cross T A' i j hA hch hap) using 1
    funext ω
    simp only [Pi.add_apply, ← mul_add]
    rw [← Finset.sum_sdiff hA, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← map_add, ← mul_add, ← map_add, sub_add_sub_cancel]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2
