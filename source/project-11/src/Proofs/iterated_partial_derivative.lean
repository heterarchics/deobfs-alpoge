import Proofs.diophantine_elimination

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.iterated_derivative_bounds_2
open bounded_height_framework bounded_height_framework.V MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {ι : Type}

theorem iterated_partial_deriv_coeff (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) (m : ι →₀ ℕ) :
    ((⇑(pderiv j))^[n] P).coeff m = P.coeff (m + Finsupp.single j n) *
        ((m j + n).descFactorial n : ℕ) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_pderiv, ih]
    have h1 : m + Finsupp.single j 1 + Finsupp.single j n = m + Finsupp.single j (n + 1) := by
      rw [add_assoc, ← Finsupp.single_add, add_comm 1 n]
    have h2 : (m + Finsupp.single j 1 : ι →₀ ℕ) j = m j + 1 := by simp
    rw [h1, h2, Nat.descFactorial_succ, show m j + (n + 1) - n = m j + 1 by omega,
      show m j + 1 + n = m j + (n + 1) by omega]
    push_cast
    ring

theorem iterated_deriv_support_subset {j : ι} {P : MvPolynomial ι ℤ} {n : ℕ} {m : ι →₀ ℕ}
    (hm : m ∈ ((⇑(pderiv j))^[n] P).support) : m + Finsupp.single j n ∈ P.support := by
  rw [mem_support_iff, iterated_partial_deriv_coeff] at hm
  exact mem_support_iff.2 (left_ne_zero_of_mul hm)

theorem iterated_deriv_total_degree_bound (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have h := le_totalDegree (iterated_deriv_support_subset hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  exact le_trans (Nat.le_add_right _ _) h

theorem iterated_deriv_vars_subset_iterated_derivative_bounds_2 (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    ((⇑(pderiv j))^[n] P).vars ⊆ P.vars := by
  classical
  intro i hi
  obtain ⟨d, hd, fiber_product_construction⟩ := (mem_vars_iff_mem_support i).1 hi
  refine (mem_vars_iff_mem_support i).2 ⟨d + Finsupp.single j n, iterated_deriv_support_subset hd, ?_⟩
  rw [Finsupp.mem_support_iff] at fiber_product_construction ⊢
  rw [Finsupp.add_apply]
  omega

theorem mv_polynomial_l1_norm_triangle (P : MvPolynomial ι ℤ) (c : ι →₀ ℕ) (s : Finset (ι →₀ ℕ))
    (hs : ∀ m ∈ s, m + c ∈ P.support) : ∑ m ∈ s, (P.coeff (m + c)).natAbs ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  have h : ∑ m ∈ s, (P.coeff (m + c)).natAbs = ∑ a ∈ s.map (addRightEmbedding c),
      (P.coeff a).natAbs := by
    rw [Finset.sum_map]
    rfl
  rw [h, mv_polynomial_l1_norm_polynomial_l1_norm_height]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 ha
  exact hs m hm

theorem iterated_derivative_l1_norm_bound (j : ι) (P : MvPolynomial ι ℤ) (n : ℕ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height ((⇑(pderiv j))^[n] P) ≤ P.totalDegree ^ n * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height ((⇑(pderiv j))^[n] P)
      = ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
          (P.coeff (m + Finsupp.single j n)).natAbs * (m j + n).descFactorial n := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [iterated_partial_deriv_coeff, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs * P.totalDegree ^ n := by
        refine Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ ?_
        have h1 := monomial_le_degreeOf j (iterated_deriv_support_subset hm)
        have h2 := degreeOf_le_totalDegree P j
        have h3 : (m + Finsupp.single j n : ι →₀ ℕ) j = m j + n := by simp
        rw [h3] at h1
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) n)
    _ = P.totalDegree ^ n * ∑ m ∈ ((⇑(pderiv j))^[n] P).support,
        (P.coeff (m + Finsupp.single j n)).natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ P.totalDegree ^ n * mv_polynomial_l1_norm_polynomial_l1_norm_height P :=
        Nat.mul_le_mul_left _ (mv_polynomial_l1_norm_triangle P _ _ fun _ hm => iterated_deriv_support_subset hm)

theorem eliminate_variable_via_derivative [DecidableEq ι] (j : ι) (P : MvPolynomial ι ℤ) (hP : P ≠ 0) (y : ι → ℚ)
    (hy : aeval y ((⇑(pderiv j))^[P.degreeOf j] P) = 0) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧ Q.vars ⊆ P.vars.erase j ∧ Q.totalDegree ≤ P.totalDegree ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height Q ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P ∧ aeval y Q = 0 := by
  set K := P.degreeOf j with hK
  set D := (⇑(pderiv j))^[K] P with hD
  have h_pow : ∀ m ∈ D.support, m + Finsupp.single j K ∈ P.support :=
      fun m hm => iterated_deriv_support_subset hm
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ m ∈ D.support, m j = 0 := by
    intro m hm
    have h := monomial_le_degreeOf j (h_pow m hm)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega
  let Q : MvPolynomial ι ℤ := ∑ m ∈ D.support, monomial m (P.coeff (m + Finsupp.single j K))
  have hcoeff : ∀ m, Q.coeff m = if m ∈ D.support then P.coeff (m + Finsupp.single j K) else 0 := by
    intro m
    simp only [Q, coeff_sum, coeff_monomial]
    simp
  have h_s_q_le_eta : Q.support ⊆ D.support := by
    intro m hm
    rw [mem_support_iff, hcoeff] at hm
    by_contra h
    exact hm (by simp [h])
  have h_diff_on_aeval : D = C ((K.factorial : ℕ) : ℤ) * Q := by
    ext m
    rw [coeff_C_mul, hcoeff]
    split_ifs with hm
    · rw [hD, iterated_partial_deriv_coeff, house_zero_eq_zero_house_function_and_theta_polynomials m hm, zero_add, Nat.descFactorial_self, mul_comm]
    · rw [notMem_support_iff.1 hm, mul_zero]
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, haK⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 hP) fun m => m j
    have haj : a j = K := by rw [hK, degreeOf_eq_sup, haK]
    obtain ⟨m, integrality_from_condition⟩ : ∃ m, m + Finsupp.single j K = a :=
      ⟨a - Finsupp.single j K, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 haj.ge)⟩
    have h_mul_bound : m ∈ D.support := by
      rw [mem_support_iff, hD, iterated_partial_deriv_coeff, integrality_from_condition]
      refine mul_ne_zero (mem_support_iff.1 ha) ?_
      exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_left K (m j))).ne'
    intro hQ
    have h := hcoeff m
    simp only [h_mul_bound, ↓reduceIte, integrality_from_condition, hQ] at h
    exact mem_support_iff.1 ha (by simpa using h.symm)
  · intro i hi
    obtain ⟨d, hd, fiber_product_construction⟩ := (mem_vars_iff_mem_support i).1 hi
    have h_finrank_pos := h_s_q_le_eta hd
    refine Finset.mem_erase.2 ⟨?_, iterated_deriv_vars_subset_iterated_derivative_bounds_2 j P K
        ((mem_vars_iff_mem_support i).2 ⟨d, h_finrank_pos, fiber_product_construction⟩)⟩
    rintro rfl
    exact Finsupp.mem_support_iff.1 fiber_product_construction (house_zero_eq_zero_house_function_and_theta_polynomials d h_finrank_pos)
  · refine le_trans ?_ (iterated_deriv_total_degree_bound j P K)
    exact Finset.sup_le fun d hd => le_totalDegree (h_s_q_le_eta hd)
  · calc mv_polynomial_l1_norm_polynomial_l1_norm_height Q = ∑ m ∈ Q.support, (P.coeff (m + Finsupp.single j K)).natAbs :=
          Finset.sum_congr rfl fun m hm => by simp [hcoeff, h_s_q_le_eta hm]
      _ ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := mv_polynomial_l1_norm_triangle P _ _ fun m hm => h_pow m (h_s_q_le_eta hm)
  · have h := hy
    rw [h_diff_on_aeval, map_mul, aeval_C] at h
    refine (mul_eq_zero.1 h).resolve_left ?_
    simp [Nat.factorial_ne_zero]

theorem vanishing_polynomial_implies_opaque_property (X b k : ℕ) (y : ι → ℚ) (t : Fin k ↪ ι) (P : MvPolynomial ι ℤ)
    (hP : P ≠ 0)
    (hd : P.totalDegree ≤ b) (hl : mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ X ^ b) (hy : aeval y P = 0)
    (boolean_component_weight : ∀ i ∈ P.vars, i ∈ Set.range t) :
    number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X b (y ∘ t) := by
  classical
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range P t t.injective fun i hi => boolean_component_weight i hi
  refine ⟨q, fun h => hP (by rw [h, map_zero]), ⟨?_, ?_⟩, ?_⟩
  · refine le_trans (Finset.sup_le fun d hd' => ?_) hd
    have hmem : d.mapDomain t ∈ (rename t q).support := by
      rw [mem_support_iff, coeff_rename_mapDomain t t.injective]
      exact mem_support_iff.1 hd'
    have h := le_totalDegree hmem
    rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h
  · refine le_trans (le_of_eq ?_) hl
    unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
    rw [support_rename_of_injective t.injective,
      Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective t.injective h]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain t t.injective]
  · rwa [aeval_rename] at hy

open Classical in
theorem few_vars_outside_range_dichotomy (X b k : ℕ) (hX : 2 ≤ X) (y : ι → ℚ) (t : Fin k ↪ ι) (n : ℕ) :
    ∀ P : MvPolynomial ι ℤ, (P.vars.filter (· ∉ Set.range t)).card ≤ n → P ≠ 0 → P.totalDegree ≤ b →
      mv_polynomial_l1_norm_polynomial_l1_norm_height P ≤ X ^ b → aeval y P = 0 → number_field_height_closure.exists_bounded_vanishing_polynomial_algebraic_height_bounds_5 X b (y ∘ t) ∨ ∃ j ∈ P.vars,
        j ∉ Set.range t ∧ ∃ R : MvPolynomial ι ℤ, number_field_height_closure.size_constraints X ((b + 1) ^ 2) R ∧ R.vars ⊆
            P.vars ∧
          aeval y R = 0 ∧ aeval y (pderiv j R) ≠ 0 := by
  induction n with
  | zero =>
    intro P hc hP hd hl hy
    refine Or.inl (vanishing_polynomial_implies_opaque_property X b k y t P hP hd hl hy fun i hi => ?_)
    by_contra is_match_at
    have hmem : i ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨hi, is_match_at⟩
    have h := Finset.card_pos.2 ⟨i, hmem⟩
    omega
  | succ n ih =>
    intro P hc hP hd hl hy
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ i ∈ P.vars, i ∈ Set.range t
    · exact Or.inl (vanishing_polynomial_implies_opaque_property X b k y t P hP hd hl hy cubic_diophantine_bound_for_helper_fn)
    push Not at cubic_diophantine_bound_for_helper_fn
    obtain ⟨j, index_bound, j_plus_one_le_t⟩ := cubic_diophantine_bound_for_helper_fn
    have h_compact_covering : P.degreeOf j ≤ b := (degreeOf_le_totalDegree P j).trans hd
    by_cases boolean_component_weight : ∃ i, i ≤ P.degreeOf j ∧ aeval y ((⇑(pderiv j))^[i] P) ≠ 0
    · refine Or.inr ⟨j, index_bound, j_plus_one_le_t, ?_⟩
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi := Nat.find_spec boolean_component_weight
      have exists_orthogonal_nilpotent_element := fun i (hi : i < Nat.find boolean_component_weight) => Nat.find_min boolean_component_weight hi
      have hpos : Nat.find boolean_component_weight ≠ 0 := by
        intro h0
        rw [h0] at kernel_preservation_bounded_height_polynomials_and_eigenform_exi
        exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi.2 (by simpa using hy)
      have hi : Nat.find boolean_component_weight - 1 ≤ b := by omega
      have b_bound : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
      refine ⟨(⇑(pderiv j))^[Nat.find boolean_component_weight - 1] P, ⟨?_, ?_⟩, iterated_deriv_vars_subset_iterated_derivative_bounds_2 j P _, ?_, ?_⟩
      · exact (iterated_deriv_total_degree_bound j P _).trans (hd.trans (by nlinarith))
      · calc mv_polynomial_l1_norm_polynomial_l1_norm_height ((⇑(pderiv j))^[Nat.find boolean_component_weight - 1] P)
            ≤ P.totalDegree ^ (Nat.find boolean_component_weight - 1) * mv_polynomial_l1_norm_polynomial_l1_norm_height P := iterated_derivative_l1_norm_bound j P _
          _ ≤ (X ^ b) ^ (Nat.find boolean_component_weight - 1) * X ^ b :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (hd.trans b_bound) _) hl
          _ ≤ (X ^ b) ^ b * X ^ b :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos (by omega) b) hi)
          _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
          _ ≤ X ^ ((b + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      · have h := exists_orthogonal_nilpotent_element (Nat.find boolean_component_weight - 1) (by omega)
        push Not at h
        exact h (by omega)
      · rw [← Function.iterate_succ_apply' (⇑(pderiv j)), Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega)]
        exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi.2
    · push Not at boolean_component_weight
      obtain ⟨Q, h_log_height_nonneg_2, h_q_exists_4, hq_exists, hQl, q_in_witt_ideal⟩ := eliminate_variable_via_derivative j P hP y (boolean_component_weight _ le_rfl)
      have hc' : (Q.vars.filter (· ∉ Set.range t)).card ≤ n := by
        have hsub : Q.vars.filter (· ∉ Set.range t) ⊆
            (P.vars.filter (· ∉ Set.range t)).erase j := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have h := h_q_exists_4 hi.1
          exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase h,
            Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase h, hi.2⟩⟩
        have differentiability_of_specific_matrix_map : j ∈ P.vars.filter (· ∉ Set.range t) := Finset.mem_filter.2 ⟨index_bound, j_plus_one_le_t⟩
        have h := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem differentiability_of_specific_matrix_map] at h
        omega
      have hQP : Q.vars ⊆ P.vars := fun i hi => Finset.mem_of_mem_erase (h_q_exists_4 hi)
      rcases ih Q hc' h_log_height_nonneg_2 (hq_exists.trans hd)
          (hQl.trans hl) q_in_witt_ideal with h | ⟨j', hj', h_root_bound, R, hR, mul_inv_cancel_2, r_nonneg, hR1⟩
      · exact Or.inl h
      · exact Or.inr ⟨j', hQP hj', h_root_bound, R, hR, mul_inv_cancel_2.trans hQP, r_nonneg, hR1⟩

theorem eliminate_variable_from_system [Fintype ι] [DecidableEq ι] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {y : ι → ℚ}
    (h : jacobian_nondegeneracy_algebraic_independence_bounding T ρ y) {j : ι} (hj : j ∈ T) {R : MvPolynomial ι ℤ} (hR : R.vars ⊆ T)
    (h0 : aeval y R = 0)
    (h1 : aeval y (pderiv j R) ≠ 0) : jacobian_nondegeneracy_algebraic_independence_bounding (T.erase j) (Function.update ρ j R) y := by
  have kernel_nonzero : ∀ i ∉ T, i ≠ j := fun i hi hij => hi (hij ▸ hj)
  refine ⟨fun i hi => ?_, fun v boolean_component_weight ht => ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa using h0
    · rw [Function.update_of_ne hij]
      exact h.1 i fun h_mem_subring => hi (Finset.mem_erase.2 ⟨hij, h_mem_subring⟩)
  · have h_j_bound : v j = 0 := by
      have hs := ht j (by simp)
      rw [Function.update_self, Finset.sum_eq_single j] at hs
      · exact (mul_eq_zero.1 hs).resolve_right h1
      · intro l _ hlj
        by_cases hl : l ∈ T
        · rw [boolean_component_weight l (Finset.mem_erase.2 ⟨hlj, hl⟩), zero_mul]
        · rw [pderiv_eq_zero_of_notMem_vars fun hm => hl (hR hm), map_zero, mul_zero]
      · simp
    refine h.2 v (fun l hl => ?_) fun i hi => ?_
    · by_cases hlj : l = j
      · rw [hlj]
        exact h_j_bound
      · exact boolean_component_weight l (Finset.mem_erase.2 ⟨hlj, hl⟩)
    · have h' := ht i fun h' => hi (Finset.mem_of_mem_erase h')
      rwa [Function.update_of_ne (kernel_nonzero i hi)] at h'

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.iterated_derivative_bounds_2

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V

theorem variable_elimination_step_variable_elimination_step_group_2 : iterated_derivative_bounds_2 := by
  intro X b k ι _ _ T ρ y t H hX hE hH hHT hS hy
  rcases minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.iterated_derivative_bounds_2.few_vars_outside_range_dichotomy X b k hX y t _ H le_rfl hH hS.1 hS.2 hy with
    h | ⟨j, hj, j_plus_one_le_t, R, hR, mul_inv_cancel_2, r_nonneg, hR1⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hHT hj, j_plus_one_le_t, R, hR,
      minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.iterated_derivative_bounds_2.eliminate_variable_from_system hE (hHT hj) (mul_inv_cancel_2.trans hHT) r_nonneg hR1⟩

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
