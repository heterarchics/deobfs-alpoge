import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open MvPolynomial

private def finsupp_of_bounded_function_nonarchimedean_coefficient_bounds {r D : ℕ} (α : Fin r → Fin (D + 1)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)

private lemma finsupp_of_bounded_function_injective {r D : ℕ} : Function.Injective (finsupp_of_bounded_function_nonarchimedean_coefficient_bounds (r := r) (D := D)) := by
  intro α β h
  funext i
  apply Fin.ext
  have := DFunLike.congr_fun h i
  simpa [finsupp_of_bounded_function_nonarchimedean_coefficient_bounds] using this

private def mv_poly_from_coefficient_data {F : Type} [Field F] {r D : ℕ} (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    MvPolynomial (Fin r) (Polynomial F) :=
  ∑ c, monomial (finsupp_of_bounded_function_nonarchimedean_coefficient_bounds c.1) (Polynomial.monomial (c.2 : ℕ) (u c))

private lemma mv_poly_coefficient_extraction {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mv_poly_from_coefficient_data u).coeff α).coeff k = ∑ c, if finsupp_of_bounded_function_nonarchimedean_coefficient_bounds c.1 = α ∧ (c.2 : ℕ) = k then u c else 0 := by
  unfold mv_poly_from_coefficient_data
  rw [coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_monomial]
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_monomial]

private lemma singleton_sum_dichotomy {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p]
    (u : ι → M) (h : ∀ a b, p a → p b → a = b) :
    (∑ c, if p c then u c else 0) = 0 ∨ ∃ c, (∑ c, if p c then u c else 0) = u c := by
  by_cases hc : ∃ c, p c
  · obtain ⟨c, hc⟩ := hc
    refine Or.inr ⟨c, ?_⟩
    rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (h b c hp hc)) (by simp), ite_eq_left hc]
  · exact Or.inl (Finset.sum_eq_zero fun c _ => ite_eq_right fun hp => hc ⟨c, hp⟩)

private lemma index_pair_uniqueness {r D : ℕ} (α : Fin r →₀ ℕ) (k : ℕ) (a b : (Fin r → Fin (D + 1)) × Fin (D + 1)) :
    (finsupp_of_bounded_function_nonarchimedean_coefficient_bounds a.1 = α ∧ (a.2 : ℕ) = k) → (finsupp_of_bounded_function_nonarchimedean_coefficient_bounds b.1 = α ∧ (b.2 : ℕ) = k) → a = b := by
  rintro ⟨h1, h2⟩ ⟨h3, h4⟩
  exact Prod.ext (finsupp_of_bounded_function_injective (h1.trans h3.symm)) (Fin.ext (h2.trans h4.symm))

private lemma mv_poly_coefficient_zero_or_single {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (α : Fin r →₀ ℕ) (k : ℕ) :
    ((mv_poly_from_coefficient_data u).coeff α).coeff k = 0 ∨ ∃ c, ((mv_poly_from_coefficient_data u).coeff α).coeff k = u c := by
  rw [mv_poly_coefficient_extraction]
  exact singleton_sum_dichotomy _ u (index_pair_uniqueness α k)

private lemma mv_poly_nonzero_from_nonzero_data {F : Type} [Field F] {r D : ℕ}
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) (hu : u ≠ 0) : mv_poly_from_coefficient_data u ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hu
  intro h0
  apply hc
  have h := mv_poly_coefficient_extraction u (finsupp_of_bounded_function_nonarchimedean_coefficient_bounds c.1) c.2
  rw [Finset.sum_eq_single c (fun b _ hb => ite_eq_right fun hp => hb (index_pair_uniqueness _ _ b c hp ⟨rfl, rfl⟩))
    (by simp), ite_eq_left ⟨rfl, rfl⟩, h0] at h
  simpa using h.symm

private def monomial_times_variable_power {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (c : (Fin r → Fin (D + 1)) × Fin (D + 1)) : MvPolynomial (Fin r) F :=
  (∏ i, f i ^ (c.1 i : ℕ)) * X j ^ (c.2 : ℕ)

private lemma eval2_expansion_as_sum {F : Type} [Field F] {r D : ℕ} (f : Fin r → MvPolynomial (Fin r) F) (j : Fin r)
    (u : (Fin r → Fin (D + 1)) × Fin (D + 1) → F) :
    eval₂ (Polynomial.aeval (X j)).toRingHom f (mv_poly_from_coefficient_data u) = ∑ c, C (u c) * monomial_times_variable_power f j c := by
  unfold mv_poly_from_coefficient_data monomial_times_variable_power
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [finsupp_of_bounded_function_nonarchimedean_coefficient_bounds, Polynomial.aeval_monomial, algebraMap_eq]
  ring

private lemma aux_poly_total_degree_bound {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (total_coeff_degree : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1)) :
    (monomial_times_variable_power f j c).totalDegree ≤ scaled_power_r_n r n := by
  unfold monomial_times_variable_power scaled_power_r_n
  have norm_inv_two_complex_le_one : (c.2 : ℕ) ≤ power_r_n r n := Nat.lt_succ_iff.mp c.2.isLt
  have H_product_rule : (∏ i, f i ^ (c.1 i : ℕ)).totalDegree ≤ r * (power_r_n r n * n) := by
    refine (totalDegree_finsetProd _ _).trans ?_
    have : ∀ i ∈ (Finset.univ : Finset (Fin r)), (f i ^ (c.1 i : ℕ)).totalDegree ≤ power_r_n r n * n := by
      intro i _
      exact (totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.mp (c.1 i).isLt) (total_coeff_degree i))
    simpa using Finset.sum_le_sum this
  have hX : (X j ^ (c.2 : ℕ) : MvPolynomial (Fin r) F).totalDegree ≤ power_r_n r n := by
    rw [totalDegree_X_pow]; exact norm_inv_two_complex_le_one
  have hD : power_r_n r n ≤ n * power_r_n r n := Nat.le_mul_of_pos_left _ hn
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ r * (power_r_n r n * n) + n * power_r_n r n := Nat.add_le_add H_product_rule (hX.trans hD)
    _ = (r + 1) * n * power_r_n r n := by ring

private lemma aux_poly_coeff_vanishes_above_bound {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (total_coeff_degree : ∀ i, (f i).totalDegree ≤ n)
    (c : (Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1)) (γ : Fin r →₀ ℕ) (i : Fin r)
    (hi : scaled_power_r_n r n < γ i) : (monomial_times_variable_power f j c).coeff γ = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr (by omega)
  exact (aux_poly_total_degree_bound f j hn total_coeff_degree c).trans_lt
    (hi.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem))

private lemma aux_poly_linear_combination_zero {F : Type} [Field F] {r n : ℕ} (f : Fin r → MvPolynomial (Fin r) F)
    (j : Fin r) (hn : 1 ≤ n) (total_coeff_degree : ∀ i, (f i).totalDegree ≤ n)
    (u : (Fin r → Fin (power_r_n r n + 1)) × Fin (power_r_n r n + 1) → F)
    (h_mul_vec_zero : (coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)).mulVec u = 0) :
    ∑ c, C (u c) * monomial_times_variable_power f j c = 0 := by
  ext γ
  simp only [coeff_sum, coeff_C_mul]
  suffices hs : ∑ c, u c * (monomial_times_variable_power f j c).coeff γ = 0 by rw [hs]; simp
  by_cases height_product_bound_height_invariance_and_dependence : ∀ i, γ i ≤ scaled_power_r_n r n
  · let γ' : Fin r → Fin (scaled_power_r_n r n + 1) := fun i => ⟨γ i, Nat.lt_succ_of_le (height_product_bound_height_invariance_and_dependence i)⟩
    have hγ : Finsupp.equivFunOnFinite.symm (fun i => (γ' i : ℕ)) = γ := by
      ext i; simp [γ']
    have h := congrFun h_mul_vec_zero γ'
    simp only [Matrix.mulVec, dotProduct, coefficient_matrix_nonarchimedean_coefficient_bounds, Matrix.of_apply, Pi.zero_apply, hγ] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]; rfl
  · push Not at height_product_bound_height_invariance_and_dependence
    obtain ⟨i, hi⟩ := height_product_bound_height_invariance_and_dependence
    exact Finset.sum_eq_zero fun c _ => by rw [aux_poly_coeff_vanishes_above_bound f j hn total_coeff_degree c γ i hi, mul_zero]

theorem main_conjunction_prop_instance : main_conjunction_implication_chain := by
  intro h_transpose_commute hKM h_local_bound_3 F _ r n f a j hn total_coeff_degree homogeneous_form_eval_diophantine_approximation_main_2 det_ratio_eq
  have hcard : Fintype.card (Fin r → Fin (scaled_power_r_n r n + 1)) = tau_at_rho r n := by
    simp [tau_at_rho]
  obtain ⟨m, u, hm, hu, h_mul_vec_zero, exists_orthogonal_nilpotent_element⟩ := hKM _ _ F (coefficient_matrix_nonarchimedean_coefficient_bounds f j (power_r_n r n) (scaled_power_r_n r n)) (h_transpose_commute r n hn)
  have hP : eval₂ (Polynomial.aeval (X j)).toRingHom f (mv_poly_from_coefficient_data u) = 0 := by
    rw [eval2_expansion_as_sum]; exact aux_poly_linear_combination_zero f j hn total_coeff_degree u h_mul_vec_zero
  obtain ⟨α, hα, bounded_integral_power_and_root⟩ := h_local_bound_3 (Fin r) F f (X j) a (mv_poly_from_coefficient_data u) (mv_poly_nonzero_from_nonzero_data u hu) homogeneous_form_eval_diophantine_approximation_main_2 det_ratio_eq hP
  refine ⟨(mv_poly_from_coefficient_data u).coeff α, hα, by simpa using bounded_integral_power_and_root, fun k => ?_⟩
  rcases mv_poly_coefficient_zero_or_single u α k with h | ⟨c, hc⟩
  · exact Or.inl h
  · rw [hc]
    rcases exists_orthogonal_nilpotent_element c with h | ⟨prodLift_x, sup_map_matrix, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, prodLift_x, sup_map_matrix, hcard ▸ hm, h⟩

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
