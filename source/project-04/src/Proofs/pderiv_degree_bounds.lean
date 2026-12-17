import Mathlib
import Proofs.fin_prefix_degree_bounds
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E

namespace iterated_derivative_bounds

open MvPolynomial elliptic_torsion_conjecture.G

section Deriv

variable {n : ℕ}

theorem pderiv_support_subset_iterated_derivative_bounds_3 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem pderiv_vars_subset_iterated_derivative_bounds_3 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, fiber_product_construction⟩ := hi
  refine ⟨d + Finsupp.single j 1, pderiv_support_subset_iterated_derivative_bounds_3 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at fiber_product_construction ⊢
  rw [Finsupp.add_apply]
  omega

theorem finsupp_sum_add_single_pderiv_degree_vanishing (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem pderiv_total_degree_le_polynomial_l1_norm_height (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (pderiv_support_subset_iterated_derivative_bounds_3 hd)
  rw [finsupp_sum_add_single_pderiv_degree_vanishing] at h
  omega

theorem pderiv_degree_exact {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : leading_var_condition j g)
    (h1 : 1 ≤ g.totalDegree) :
    leading_var_condition j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨fatou_component, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have total_coeff_degree : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (pderiv_total_degree_le_polynomial_l1_norm_height j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(pderiv_vars_subset_iterated_derivative_bounds_3 j g).trans fatou_component, ?_⟩, total_coeff_degree⟩
  rw [total_coeff_degree]
  exact hc'

theorem iterated_pderiv_degree_bound_iterated_derivative_bounds_3 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : leading_var_condition j g) :
    ∀ k, k ≤ g.totalDegree →
      leading_var_condition j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := iterated_pderiv_degree_bound_iterated_derivative_bounds_3 hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := pderiv_degree_exact h1 (by omega)
    exact ⟨h3, by omega⟩

theorem operator_iterate_bound (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    mv_polynomial_l1_norm_height_bounds_and_derivations ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * mv_polynomial_l1_norm_height_bounds_and_derivations g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := operator_iterate_bound j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := partial_derivative_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * mv_polynomial_l1_norm_height_bounds_and_derivations ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * mv_polynomial_l1_norm_height_bounds_and_derivations g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * mv_polynomial_l1_norm_height_bounds_and_derivations g := by ring

end Deriv

theorem linear_le_two_pow (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem delta_pow_lower_bound (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem tower_bound_by_2_pow_delta (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := delta_pow_lower_bound δ hδ
  have h2 := linear_le_two_pow (δ ^ 20000) (by omega)
  have h_pow_add : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem poly_exp_bound_by_2_pow_delta (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := delta_pow_lower_bound δ hδ
  have h2 := linear_le_two_pow (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem linear_factor_bound_by_2_pow_delta (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := delta_pow_lower_bound δ hδ
  have h2 := linear_le_two_pow (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have reduction_coordinate_height_dichotomy : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aeval_bind1_substitution_identity {F : Type} [Field F] (h1b : substitution_degree_bounds) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (minus_endomorphism j c i)) (bind₁ (upper_unipotent_3x3 j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (minus_endomorphism j c i)) (upper_unipotent_3x3 j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (minus_endomorphism j c) (upper_unipotent_3x3 j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem bind1_preserves_homogeneous_degree_one {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem is_homogeneous_one_iterated_derivative_bounds_3_2 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (upper_unipotent_3x3 j c i).IsHomogeneous 1 := by
  unfold upper_unipotent_3x3
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem is_homogeneous_one_iterated_derivative_bounds_3_3 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (minus_endomorphism j c i).IsHomogeneous 1 := by
  unfold minus_endomorphism
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem X_eq_one (i : Fin 10) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]
  rfl

theorem base_case_iterated_derivative_bounds_3 {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    good_hypothesis 0 δ ξ := by
  intro G hG fatou_component _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := fatou_component hi
      simp [fin_lt_prefix_10] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem borel_step (witness_exists_6 : nonvanishing_linear_combination_field_extension_existence_3) (h1b : substitution_degree_bounds) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : full_solution_conditions x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ)
    (hl : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ) (hng : ¬ good_hypothesis (z + 1) δ ξ) :
    ∃ (index_map_x : Fin 10 → F) (h_poly_witness mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      full_solution_conditions x z (δ ^ 50000) index_map_x h_poly_witness mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (h_poly_witness i) ≤ 2 ^ (δ ^ 50000) ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, h_house_bound_m, hlm, hml⟩, hx, distance_triangle_ineq, h_homogeneous_in_set⟩ := hS
  unfold good_hypothesis at hng
  push_neg at hng
  obtain ⟨G, h_min_spec, h_group, ⟨h_log_height_bound_10, h_gap_strict⟩, hGξ⟩ := hng
  have hT : V_sum δ = δ ^ 20000 := by unfold V_sum; rfl
  rw [hT] at h_log_height_bound_10 h_gap_strict
  have delta_pow_lower := delta_pow_lower_bound δ hδ
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ ring_int_embedding : Fin 10, ring_int_embedding.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have approx_comap_prop : G.vars ⊆ fin_le_prefix ring_int_embedding := by
    intro i hi
    have h := h_group hi
    simp only [fin_lt_prefix_10, fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := witness_exists_6 10 ring_int_embedding G h_min_spec approx_comap_prop ℚ 1 0 (Or.inl one_ne_zero)
  have h_coeff_bound_7 : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 ring_int_embedding c (δ ^ 20000 + 1) h_coeff_bound_7
  obtain ⟨index_map_x, neg_varpi_le_xi⟩ : ∃ index_map_x : Fin 10 → F, index_map_x = fun i => aeval ξ (minus_endomorphism ring_int_embedding c i) := ⟨_, rfl⟩
  have complex_sign_to_zmod2 : ∀ P, aeval index_map_x (bind₁ (upper_unipotent_3x3 ring_int_embedding c) P) = aeval ξ P := by
    intro P
    rw [neg_varpi_le_xi]
    exact aeval_bind1_substitution_identity h1b ring_int_embedding c _ h_coeff_bound_7 ξ P
  set H := bind₁ (upper_unipotent_3x3 ring_int_embedding c) G with h_height_def
  have h_property : H.totalDegree = G.totalDegree := (E G).1
  have term_vgwbbb : mv_polynomial_l1_norm_height_bounds_and_derivations H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul h_gap_strict (Nat.pow_le_pow_right (by omega) h_log_height_bound_10))
  have h_alg_indep_apply : aeval index_map_x H = 0 := by rw [complex_sign_to_zmod2]; exact hGξ
  have h_product_bound_3 : aeval index_map_x ((⇑(pderiv ring_int_embedding))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := iterated_pderiv_degree_bound_iterated_derivative_bounds_3 hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval index_map_x ((⇑(pderiv ring_int_embedding))^[k] H) ≠ 0 := ⟨_, h_product_bound_3⟩
  have h_find_spec := Nat.find_spec hex
  have find_le_degree : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex h_product_bound_3
  have find_ne_zero : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at h_find_spec
    exact h_find_spec h_alg_indep_apply
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have build_W_prime_M_F_from_E : ¬ (aeval index_map_x ((⇑(pderiv ring_int_embedding))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at build_W_prime_M_F_from_E
  rw [hk, Function.iterate_succ_apply'] at h_find_spec
  obtain ⟨cardinality_bound_3, hdk⟩ := iterated_pderiv_degree_bound_iterated_derivative_bounds_3 hlead k (by omega)
  have h_norm_bound_8 : mv_polynomial_l1_norm_height_bounds_and_derivations ((⇑(pderiv ring_int_embedding))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((operator_iterate_bound ring_int_embedding H k).1.trans ?_).trans (tower_bound_by_2_pow_delta δ hδ)
    refine Nat.mul_le_mul ?_ term_vgwbbb
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = ring_int_embedding then (⇑(pderiv ring_int_embedding))^[k] H else bind₁ (upper_unipotent_3x3 ring_int_embedding c) (m j) :=
    ⟨_, rfl⟩
  have h_m_ne_zero : m' ring_int_embedding = (⇑(pderiv ring_int_embedding))^[k] H := by rw [hm']; simp
  have h_one_le : ∀ j, j ≠ ring_int_embedding → m' j = bind₁ (upper_unipotent_3x3 ring_int_embedding c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ ring_int_embedding → ring_int_embedding < j ∧ z + 1 ≤ j.val := by
    intro j hj kernel_nonzero
    have : j.val ≠ z := fun h => kernel_nonzero (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have h_delta_bound_6 : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have h_t_upper_bound : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases kernel_nonzero : j = ring_int_embedding
    · rw [kernel_nonzero, h_m_ne_zero]
      exact h_norm_bound_8
    · rw [h_one_le j kernel_nonzero]
      obtain ⟨-, hdj, -⟩ := distance_triangle_ineq j (hlt j hj kernel_nonzero).2
      refine ((E (m j)).2.2.1.trans ?_).trans (poly_exp_bound_by_2_pow_delta δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj kernel_nonzero).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ (upper_unipotent_3x3 ring_int_embedding c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ mu (minus_endomorphism ring_int_embedding c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (linear_factor_bound_by_2_pow_delta δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (minus_endomorphism ring_int_embedding c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : mv_polynomial_l1_norm_height_bounds_and_derivations (minus_endomorphism ring_int_embedding c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, X_eq_one, one_mul, pow_one] at h
      have hsub := (bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (Fin 10) (minus_endomorphism ring_int_embedding c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (linear_factor_bound_by_2_pow_delta δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨index_map_x, fun i => bind₁ (upper_unipotent_3x3 ring_int_embedding c) (lam i), fun i => bind₁ mu (minus_endomorphism ring_int_embedding c i), m', ?_,
    hmn, hln⟩
  unfold full_solution_conditions inverse_polynomial_pair derivation_on_polynomial_ring
  refine ⟨by omega, ⟨fun i => ⟨bind1_preserves_homogeneous_degree_one _ _ (hlh i).1 (is_homogeneous_one_iterated_derivative_bounds_3_2 ring_int_embedding c), (hln i).1.trans hsq⟩,
    fun i => ⟨bind1_preserves_homogeneous_degree_one _ _ (is_homogeneous_one_iterated_derivative_bounds_3_3 ring_int_embedding c i) (fun k => (h_house_bound_m k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (upper_unipotent_3x3 ring_int_embedding c) (lam k)) (mu k')) = upper_unipotent_3x3 ring_int_embedding c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (minus_endomorphism ring_int_embedding c k)) (upper_unipotent_3x3 ring_int_embedding c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [complex_sign_to_zmod2]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases kernel_nonzero : j = ring_int_embedding
      · rw [kernel_nonzero, h_m_ne_zero]
        exact ⟨cardinality_bound_3, by omega⟩
      · rw [h_one_le j kernel_nonzero]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := distance_triangle_ineq j (hlt j hj kernel_nonzero).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj kernel_nonzero).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases kernel_nonzero : j = ring_int_embedding
      · rw [kernel_nonzero, h_m_ne_zero, hdk]
        omega
      · rw [h_one_le j kernel_nonzero, (E (m j)).1]
        exact (distance_triangle_ineq j (hlt j hj kernel_nonzero).2).2.1.trans h_delta_bound_6
  · intro j hj
    by_cases kernel_nonzero : j = ring_int_embedding
    · rw [kernel_nonzero, h_m_ne_zero]
      exact ⟨build_W_prime_M_F_from_E, h_find_spec⟩
    · rw [h_one_le j kernel_nonzero, ((E (m j)).2.2.2.2.2.2 j (hlt j hj kernel_nonzero).1).2, complex_sign_to_zmod2, complex_sign_to_zmod2]
      exact h_homogeneous_in_set j (hlt j hj kernel_nonzero).2

theorem main_iteration_to (witness_exists_6 : nonvanishing_linear_combination_field_extension_existence_3) (h1b : substitution_degree_bounds) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        full_solution_conditions x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ) →
        (∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            full_solution_conditions x z δ ξ lam mu m ∧ good_hypothesis z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → mv_polynomial_l1_norm_height_bounds_and_derivations (m j) ≤ 2 ^ δ) ∧
              ∀ i, mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ δ ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ h_symplectic_hypothesis hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, h_symplectic_hypothesis, hδ, ξ, lam, mu, m, hS, base_case_iterated_derivative_bounds_3 δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ h_symplectic_hypothesis hδ ξ lam mu m hS hm hl
    by_cases hg : good_hypothesis (z + 1) δ ξ
    · exact ⟨z + 1, δ, h_symplectic_hypothesis, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨index_map_x, h_poly_witness, mu', m', hS', hm', hl'⟩ :=
        borel_step witness_exists_6 h1b x z δ hz (hK.trans h_symplectic_hypothesis) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (h_symplectic_hypothesis.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        index_map_x h_poly_witness mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end iterated_derivative_bounds

open MvPolynomial elliptic_torsion_conjecture.G

theorem main_result_field_extension_existence_3_3 (witness_exists_6 : nonvanishing_linear_combination_field_extension_existence_3) (h1b : substitution_degree_bounds) : euclidean_plane := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine iterated_derivative_bounds.main_iteration_to witness_exists_6 h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold full_solution_conditions inverse_polynomial_pair derivation_on_polynomial_ring
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [iterated_derivative_bounds.X_eq_one]; exact hsq
    · rw [iterated_derivative_bounds.X_eq_one]; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [iterated_derivative_bounds.X_eq_one]
    exact ⟨hK1, hK1⟩

end elliptic_torsion_conjecture.E
