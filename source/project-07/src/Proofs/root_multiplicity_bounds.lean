module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open Polynomial

namespace root_multiplicity_bounds

theorem root_multiplicity_le_degree_root_multiplicity_bounds (p : ℝ[X]) (a : ℝ) : p.rootMultiplicity a ≤ p.natDegree := by
  classical
  rw [← count_roots]
  exact (Multiset.count_le_card _ _).trans (card_roots' p)

theorem root_multiplicity_x_pow_minus_const_le_one {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : a ≠ 0) :
    (X ^ q - C (a ^ q)).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 : eval a (derivative (X ^ q - C (a ^ q))) = 0 := h.2
  rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem root_multiplicity_expand_bound {q : ℕ} (hq : 0 < q) {G : ℝ[X]} (hG : G ≠ 0) {a : ℝ}
    (ha : a ≠ 0) : (expand ℝ q G).rootMultiplicity a ≤ G.rootMultiplicity (a ^ q) := by
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG (a ^ q)
  have kernel_nonzero : (X ^ q - C (a ^ q) : ℝ[X]) ≠ 0 := X_pow_sub_C_ne_zero hq _
  have house_pow_le_pow_house : ∀ n : ℕ, ((X ^ q - C (a ^ q)) ^ n).rootMultiplicity a ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ kernel_nonzero) kernel_nonzero)]
      have := root_multiplicity_x_pow_minus_const_le_one hq ha
      omega
  have exp_nilpotent_intertiner : expand ℝ q G = (X ^ q - C (a ^ q)) ^ G.rootMultiplicity (a ^ q) * expand ℝ q H := by
    conv_lhs => rw [hGH]
    simp [map_mul, map_pow, map_sub, expand_X, expand_C]
  have h_alg_indep_apply : (expand ℝ q H).rootMultiplicity a = 0 := by
    refine rootMultiplicity_eq_zero fun hr => hH ?_
    rw [dvd_iff_isRoot]
    simpa [IsRoot, expand_eval] using hr
  have H_product_rule : (X ^ q - C (a ^ q)) ^ G.rootMultiplicity (a ^ q) * expand ℝ q H ≠ 0 := by
    rw [← exp_nilpotent_intertiner]
    exact (expand_ne_zero hq).2 hG
  rw [exp_nilpotent_intertiner, rootMultiplicity_mul H_product_rule, h_alg_indep_apply, add_zero]
  exact house_pow_le_pow_house _

theorem coeff_mod_q_root_multiplicity_degree_bound {p : ℝ[X]} {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : a ≠ 0)
    (h : ∀ n n', p.coeff n ≠ 0 → p.coeff n' ≠ 0 → n ≡ n' [MOD q]) :
    q * p.rootMultiplicity a ≤ p.natDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨t, ht, t_lt_length⟩ : ∃ t, p.coeff t ≠ 0 ∧ ∀ d < t, p.coeff d = 0 :=
    ⟨p.natTrailingDegree, trailingCoeff_eq_zero.not.2 hp,
      fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd⟩
  obtain ⟨p₁, rfl⟩ := X_pow_dvd_iff.2 t_lt_length
  have hp₁ : p₁ ≠ 0 := right_ne_zero_of_mul hp
  have hdvd : ∀ n, p₁.coeff n ≠ 0 → q ∣ n := by
    intro n hn
    have h1 : (X ^ t * p₁).coeff (n + t) ≠ 0 := by rwa [coeff_X_pow_mul]
    have h2 : n + t ≡ 0 + t [MOD q] := by simpa using h _ _ h1 ht
    exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' t h2)
  have exp_nilpotent_intertiner : expand ℝ q (contract q p₁) = p₁ := by
    ext n
    rw [coeff_expand hq, coeff_contract hq.ne']
    split_ifs with ext_implies_cohomological_dimension_growth_bound
    · rw [Nat.div_mul_cancel ext_implies_cohomological_dimension_growth_bound]
    · by_contra kernel_nonzero
      exact ext_implies_cohomological_dimension_growth_bound (hdvd n (Ne.symm kernel_nonzero))
  have hG : contract q p₁ ≠ 0 := by
    intro h0
    apply hp₁
    rw [← exp_nilpotent_intertiner, h0, map_zero]
  have hm : (X ^ t * p₁).rootMultiplicity a = p₁.rootMultiplicity a := by
    rw [rootMultiplicity_mul hp, rootMultiplicity_eq_zero (by simp [IsRoot, ha]), zero_add]
  rw [hm, natDegree_mul (pow_ne_zero _ X_ne_zero) hp₁, natDegree_X_pow, ← exp_nilpotent_intertiner, natDegree_expand]
  calc q * (expand ℝ q (contract q p₁)).rootMultiplicity a
      ≤ q * (contract q p₁).natDegree :=
        Nat.mul_le_mul_left q ((root_multiplicity_expand_bound hq hG ha).trans
          (root_multiplicity_le_degree_root_multiplicity_bounds _ _))
    _ = (contract q p₁).natDegree * q := Nat.mul_comm _ _
    _ ≤ t + (contract q p₁).natDegree * q := Nat.le_add_left _ _

theorem coeff_nonzero_witness_exists {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {n : ℕ}
    (hn : (of_option f lam μ).coeff n ≠ 0) : ∃ m : Fin 2 →₀ ℕ, wt lam m = μ ∧ m 0 = n := by
  unfold of_option at hn
  rw [finsetSum_coeff] at hn
  obtain ⟨m, hm, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_monomial] at kernel_nonzero
  exact ⟨m, (Finset.mem_filter.1 hm).2, by
    by_contra h
    simp [h] at kernel_nonzero⟩

theorem coeff_indices_congruent_mod_q {f : lie_adjoint_and_bilinear_forms} {q : ℕ} (hq : 0 < q) {μ : ℚ} {n n' : ℕ}
    (hn : (of_option f (1 / q) μ).coeff n ≠ 0) (hn' : (of_option f (1 / q) μ).coeff n' ≠ 0) :
    n ≡ n' [MOD q] := by
  obtain ⟨m, hm, rfl⟩ := coeff_nonzero_witness_exists hn
  obtain ⟨m', hm', rfl⟩ := coeff_nonzero_witness_exists hn'
  have zero_character_bounded_denominator : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : ((m 0 + q * m 1 : ℕ) : ℚ) = ((m' 0 + q * m' 1 : ℕ) : ℚ) := by
    unfold wt at hm hm'
    have := congrArg (fun x : ℚ => q * x) (hm.trans hm'.symm)
    push_cast
    field_simp at this
    linarith
  have e' : m 0 + q * m 1 = m' 0 + q * m' 1 := by exact_mod_cast e
  unfold Nat.ModEq
  rw [← Nat.add_mul_mod_self_left (m 0) q (m 1), e', Nat.add_mul_mod_self_left]

end root_multiplicity_bounds

open root_multiplicity_bounds in
theorem degree_bound_for_rational_exponent_instance : degree_bound_for_rational_exponent := by
  intro f q μ a _ hq ha
  have key :=
    coeff_mod_q_root_multiplicity_degree_bound (p := (of_option f (1 / q) μ).map (algebraMap ℚ ℝ)) hq ha.ne'
      fun n n' hn hn' => by
        rw [coeff_map] at hn hn'
        exact coeff_indices_congruent_mod_q hq (by simpa using hn) (by simpa using hn')
  rwa [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] at key

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
