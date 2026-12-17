import Proofs.witt_poly_evaluation

noncomputable section
namespace bounded_height_framework.D
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem membership_monotone_in_upper_bound {ω : ι → ℝ} {x y : ℝ} {Q : computable_with_exp_bound K dep} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (hxy : x ≤ y) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h a ha).trans hxy

theorem constant_norm_zero (ω : ι → ℝ) (c : K) : (C c : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.dual_vector_sum_formula]
  · exact absurd rfl ha

theorem variable_power_norm_bound (v : tree_node_tree_pullback_submodule dep) (e : ℕ) : (X v ^ e : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K 1 (e * entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p v) := by
  classical
  refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem variable_norm_bound_root_height_bounds_3 (v : tree_node_tree_pullback_submodule dep) : (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p v) := by
  have h := variable_power_norm_bound (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).le

theorem product_norm_bound_root_height_bounds_3 {σ : Type} (f : σ → computable_with_exp_bound K dep) {γ : ℝ} (hf : ∀ i, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact constant_norm_zero 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hf i) _) ih

theorem homogeneous_poly_norm_bound_root_height_bounds_3 {σ : Type} (f : σ → computable_with_exp_bound K dep) {γ : ℝ} (hf : ∀ i, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact product_norm_bound_root_height_bounds_3 f hf s.support s

end degrees


section limit_of_primewise_limit
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem nat_mul_inv_cancel_root_height_bounds_3 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem teichmuller_coeff_norm (l : Fin 5) : (X (index_pair_to_var l 0) : computable_with_exp_bound K uniform_degree_two) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := variable_norm_bound_root_height_bounds_3 (p := p) (K := K) (index_pair_to_var l 0)
  have boolean_component_weight : entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p (index_pair_to_var l 0) = 1 / p := by
    simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight, index_pair_to_var, uniform_degree_two, Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [boolean_component_weight] at h

omit [Fact p.Prime] in
theorem frobenius_on_variable_root_height_bounds_3 : map_stab p uniform_degree_two K (X 0) = X (index_pair_to_var 0 0) ^ p := by
  rw [map_stab, aeval_X]
  simp [teichm_ller_lift, index_pair_to_var, WittVector.coeff_mk]

theorem coeff_power_in_ideal (r : Fin 2 → WittVector p (computable_with_exp_bound K uniform_degree_two)) {k : ℕ} (hk : 1 ≤ k)
    (v : tree_node_tree_pullback_submodule (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ evaluation_submodule_bounded_height_framework p K 2 k r := by
  have h := variable_power_norm_bound (p := p) (K := K) v e
  rw [he] at h
  rw [evaluation_submodule_bounded_height_framework, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).ge,
    mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem coeff_zero_and_one_in_ideal (r : Fin 2 → WittVector p (computable_with_exp_bound K uniform_degree_two)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ evaluation_submodule_bounded_height_framework p K 2 k r ∧ (r q).coeff 1 ∈ evaluation_submodule_bounded_height_framework p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨coeff_power_in_ideal r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := coeff_power_in_ideal r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.monomial_weight, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem monomial_decomposition_via_homogeneous_poly (hS : bivariate_homogeneous_decomposition_root_height_bounds_3_3) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (height_zero_one_bound : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : computable_with_exp_bound K uniform_degree_two, X (index_pair_to_var 0 0) ^ i * X (index_pair_to_var 2 0) ^ j =
      a * aeval ![X (index_pair_to_var 0 0), X (index_pair_to_var 2 0)] Δ ^ (p * T) + b * map_stab p uniform_degree_two K (X 0) ^ (n + 1) ∧
      a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ height_zero_one_bound hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (index_pair_to_var 0 0), X (index_pair_to_var 2 0)] : Fin 2 → computable_with_exp_bound K uniform_degree_two) l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using teichmuller_coeff_norm (p := p) (K := K) 0
    · simpa using teichmuller_coeff_norm (p := p) (K := K) 2
  refine ⟨aeval ![X (index_pair_to_var 0 0), X (index_pair_to_var 2 0)] A, aeval ![X (index_pair_to_var 0 0), X (index_pair_to_var 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (index_pair_to_var 0 0), X (index_pair_to_var 2 0)] : MvPolynomial (Fin 2) K →ₐ[K] computable_with_exp_bound K uniform_degree_two) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, frobenius_on_variable_root_height_bounds_3, ← pow_mul]
  · have := homogeneous_poly_norm_bound_root_height_bounds_3 _ hf hA
    rwa [nat_mul_inv_cancel_root_height_bounds_3] at this
  · have := homogeneous_poly_norm_bound_root_height_bounds_3 _ hf hB
    rwa [nat_mul_inv_cancel_root_height_bounds_3] at this


theorem binomial_power_decomposition_via_homogeneous_poly (hS : bivariate_homogeneous_decomposition_root_height_bounds_3_3) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (height_zero_one_bound : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : computable_with_exp_bound K uniform_degree_two, (X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (index_pair_to_var 0 0), X (index_pair_to_var 2 0)] Δ ^ (p * T) + b * map_stab p uniform_degree_two K (X 0) ^ (n + 1) ∧
      a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : computable_with_exp_bound K uniform_degree_two,
      y = a * aeval ![X (index_pair_to_var 0 0), X (index_pair_to_var 2 0)] Δ ^ (p * T) + b * map_stab p uniform_degree_two K (X 0) ^ (n + 1) ∧
      a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := monomial_decomposition_via_homogeneous_poly (p := p) hS hΔ height_zero_one_bound (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : computable_with_exp_bound K uniform_degree_two) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 0 := by
      rw [← map_natCast (C : K →+* computable_with_exp_bound K uniform_degree_two)]
      exact constant_norm_zero 1 _
    have hc := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hch (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (teichmuller_coeff_norm (p := p) (K := K) 3) i))
      (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (teichmuller_coeff_norm (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', nat_mul_inv_cancel_root_height_bounds_3] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hc ha, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : computable_with_exp_bound K uniform_degree_two) * X (index_pair_to_var 3 0) ^ i *
      X (index_pair_to_var 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem sum_of_pth_powers_in_ideal (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : computable_with_exp_bound K uniform_degree_two) ^ p) ^ i *
      ((X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p) ^ (L - 1 - i) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0) : computable_with_exp_bound K uniform_degree_two) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (teichmuller_coeff_norm 3) (teichmuller_coeff_norm 0))
      (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (teichmuller_coeff_norm 4) (teichmuller_coeff_norm 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : computable_with_exp_bound K uniform_degree_two) ^ p) ^ i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact constant_norm_zero 1 _
  have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hm (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hη p) (L - 1 - i))
  rw [h2] at h
  refine membership_monotone_in_upper_bound h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem ring_identity_m_p_decomposition {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end limit_of_primewise_limit

theorem submodule_membership_from_decomposition_root_height_bounds_3_3 : submodule_membership_from_decomposition_root_height_bounds_3_2 := by
  intro p hp K hK h_eta r m Δ P A schwarz_lemma_monotonicity weighted_finsupp_sum_def δ T n c k hS hm hr1 hΔ height_zero_one_bound hP hA h_e_eq_zero fourier_parity hrel from_membership hk
  have hL := binomial_power_decomposition_via_homogeneous_poly (p := p) (K := K) hS hΔ height_zero_one_bound (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := sum_of_pth_powers_in_ideal (p := p) m (T * δ + n + 1)
  have h1 : (C m : computable_with_exp_bound K uniform_degree_two) ^ p - (X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : computable_with_exp_bound K uniform_degree_two) ^ p)
    ((X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p) (T * δ + n + 1)
  have exp_nilpotent_intertiner : (C m : computable_with_exp_bound K uniform_degree_two) ^ (p * (T * δ + n + 1)) =
      (X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : computable_with_exp_bound K uniform_degree_two) ^ p) ^ i *
        ((X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : computable_with_exp_bound K uniform_degree_two) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m : computable_with_exp_bound K uniform_degree_two) ^ p) ^ i *
      ((X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have fiber_product_construction := ring_identity_m_p_decomposition exp_nilpotent_intertiner hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have term_fnhuzd : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_zero_and_one_in_ideal r from_membership 0
  have he := (coeff_zero_and_one_in_ideal r from_membership 1).1
  have hmem : (C m : computable_with_exp_bound K uniform_degree_two) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {map_stab p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 k := by
    rw [fiber_product_construction]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hA) ?_) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha h_e_eq_zero) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha fourier_parity) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (membership_monotone_in_upper_bound (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : computable_with_exp_bound K uniform_degree_two) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end bounded_height_framework.D
