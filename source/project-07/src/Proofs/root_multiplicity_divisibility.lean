module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open Polynomial

namespace support_root_multiplicity_divisibility

theorem support_of_image_bounded {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {j : ℕ} (hj : j ∈ (of_option f lam μ).support) :
    ∃ m₁ : ℕ, (j : ℚ) * lam + m₁ = μ := by
  classical
  rw [Polynomial.mem_support_iff, of_option, Polynomial.finsetSum_coeff] at hj
  obtain ⟨m, hm, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_monomial] at kernel_nonzero
  rw [Finset.mem_filter] at hm
  have h0 : m 0 = j := by
    by_contra h
    exact kernel_nonzero (by simp [h])
  exact ⟨m 1, by rw [← hm.2, wt, h0]⟩

theorem positive_rational_denominator_property {lam : ℚ} (h : 0 < lam) :
    ∃ P : ℕ, lam * lam.den = P ∧ Nat.Coprime lam.den P ∧ lam.num = P := by
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr h).le
  refine ⟨P, ?_, ?_, hP⟩
  · rw [Rat.mul_den_eq_num, hP]
    rfl
  · have := lam.reduced
    rw [hP] at this
    simpa using this.symm

theorem support_difference_divisible_by_denominator {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} {P : ℕ} (hP : lam * lam.den = P)
    (hcop : Nat.Coprime lam.den P) {i s : ℕ} (hi : i ∈ (of_option f lam μ).support)
    (hj : i + s ∈ (of_option f lam μ).support) : lam.den ∣ s := by
  obtain ⟨a, ha⟩ := support_of_image_bounded hi
  obtain ⟨b, hb⟩ := support_of_image_bounded hj
  have hq : ((s * P + b * lam.den : ℕ) : ℚ) = ((a * lam.den : ℕ) : ℚ) := by
    push_cast at hb ⊢
    linear_combination (lam.den : ℚ) * (hb - ha) - (s : ℚ) * hP
  have hq' : s * P + b * lam.den = a * lam.den := by exact_mod_cast hq
  have hdvd : lam.den ∣ s * P + b * lam.den := ⟨a, by rw [hq', mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd)

theorem polynomial_factorization_expansion {E : ℚ[X]} {q t : ℕ} (hq : 0 < q) (ideal_restriction_norm_bound : ∀ d < t, E.coeff d = 0)
    (homogeneous_submodule_as_span : ∀ j, E.coeff (j + t) ≠ 0 → q ∣ j) : ∃ G : ℚ[X], E = X ^ t * expand ℚ q G := by
  obtain ⟨E₁, h_approx_condition⟩ : X ^ t ∣ E := Polynomial.X_pow_dvd_iff.mpr ideal_restriction_norm_bound
  refine ⟨contract q E₁, ?_⟩
  rw [h_approx_condition]
  congr 1
  ext n
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra kernel_nonzero
    apply h
    apply homogeneous_submodule_as_span
    rw [h_approx_condition, coeff_X_pow_mul]
    exact kernel_nonzero

theorem root_multiplicity_binomial_bound {a : ℝ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (X ^ q - C (a ^ q) : ℝ[X]).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 := h.2
  simp only [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem root_multiplicity_power_bound {F : ℝ[X]} (hF : F ≠ 0) {a : ℝ} (h1 : F.rootMultiplicity a ≤ 1) :
    ∀ m : ℕ, (F ^ m).rootMultiplicity a ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) hF)]
    have := root_multiplicity_power_bound hF h1 m
    omega

theorem root_multiplicity_expand_bound {H : ℝ[X]} (hH : H ≠ 0) {a : ℝ} (ha : a ≠ 0) {q : ℕ}
    (hq : 0 < q) : (expand ℝ q H).rootMultiplicity a ≤ H.rootMultiplicity (a ^ q) := by
  have hH₁ := eval_divByMonic_pow_rootMultiplicity_ne_zero (a ^ q) hH
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq H (a ^ q)
  have exp_nilpotent_intertiner : expand ℝ q H = (X ^ q - C (a ^ q)) ^ H.rootMultiplicity (a ^ q) *
      expand ℝ q (H /ₘ (X - C (a ^ q)) ^ H.rootMultiplicity (a ^ q)) := by
    conv_lhs => rw [← hfac]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have kernel_nonzero : expand ℝ q H ≠ 0 := (expand_ne_zero hq).mpr hH
  rw [exp_nilpotent_intertiner] at kernel_nonzero ⊢
  rw [rootMultiplicity_mul kernel_nonzero, rootMultiplicity_eq_zero (p := expand ℝ q _), add_zero]
  · exact root_multiplicity_power_bound (X_pow_sub_C_ne_zero hq _) (root_multiplicity_binomial_bound ha hq) _
  · simpa [IsRoot] using hH₁

theorem integral_element_minpoly_divisibility {b : ℝ} (hb : IsIntegral ℚ b) :
    ∀ (k : ℕ) (G : ℚ[X]), G ≠ 0 → k ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity b →
      minpoly ℚ b ^ k ∣ G
  | 0, _, _, _ => by simp
  | k + 1, G, hG, hk => by
    have measurable_g : G.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG
    have bounded_integral_power_and_root : aeval b G = 0 := by
      have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity b := by omega
      rw [rootMultiplicity_pos measurable_g] at h0
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨G₁, rfl⟩ := minpoly.dvd ℚ b bounded_integral_power_and_root
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hsep : (minpoly ℚ b).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hb)
    have h1 := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) b
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left _ (integral_element_minpoly_divisibility hb k G₁ hG₁ (by omega))

theorem diophantine_approximation_bound_support_root_multiplicity_divisibility {lam μ : ℚ} {P q t D k d M₁ M₂ : ℕ} (h_lam_nonneg : 0 < lam) (sigmoid_lt_one_x : lam ≤ 1)
    (hP : lam * q = P) (hq : 0 < q) (hcop : Nat.Coprime q P) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (modular_difference_expression_derivative : P = 1 → 2 ≤ d)
    (factorial_divisibility_preservation : k * d ≤ D) (h₁ : (t : ℚ) * lam + M₁ = μ) (h₂ : ((t + D * q : ℕ) : ℚ) * lam + M₂ = μ) :
    lam + k * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ k = 2) ∨
      (lam = 1 ∧ μ = 2 * k + 1 ∧ (d = 2 ∨ d = 3)) ∨ (lam = 1 ∧ μ = 2 * k ∧ 2 ≤ k ∧ d = 2) ∨
      (μ = 2 ∧ k = 1 ∧ t = 0) := by
  have hM : ((M₁ : ℕ) : ℚ) = ((D * P + M₂ : ℕ) : ℚ) := by
    push_cast at h₂ ⊢
    linear_combination (h₁ - h₂) + (D : ℚ) * hP
  have h_power_ineq_3 : M₁ = D * P + M₂ := by exact_mod_cast hM
  have h_divides : P * k * d ≤ M₁ := by
    have : k * d * P ≤ D * P := Nat.mul_le_mul_right _ factorial_divisibility_preservation
    rw [h_power_ineq_3]
    calc P * k * d = k * d * P := by ring
      _ ≤ D * P + M₂ := by omega
  have h_mem_2 : (0 : ℚ) < q := by exact_mod_cast hq
  have hP1 : 1 ≤ P := by
    have : (0 : ℚ) < P := by rw [← hP]; positivity
    have : 0 < P := by exact_mod_cast this
    omega
  have h_pow_bound_2 : P ≤ q := by
    have : (P : ℚ) ≤ q := by rw [← hP]; nlinarith
    exact_mod_cast this
  have house_one_le_one_house_function_and_theta_polynomials : lam = 1 → P = 1 ∧ q = 1 := by
    intro h
    rw [h, one_mul] at hP
    have neg_j_tau_product : q = P := by exact_mod_cast hP
    rw [neg_j_tau_product] at hcop ⊢
    have h1 : P = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨h1, h1⟩
  have h_lower_bound_11 : 2 ≤ P * d := by
    rcases Nat.lt_or_ge P 2 with h | h
    · have h_pderiv_nonzero : P = 1 := by omega
      have := modular_difference_expression_derivative h_pderiv_nonzero
      rw [h_pderiv_nonzero]
      omega
    · nlinarith
  have h_int_approx_bound : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hμ : μ = M₁ := by rw [← h₁]; push_cast; ring
    rcases (show 2 * k + 2 ≤ M₁ ∨ M₁ = 2 * k + 1 ∨ M₁ ≤ 2 * k by omega) with h | h | h
    · left
      have : ((2 * k + 2 : ℕ) : ℚ) ≤ M₁ := by exact_mod_cast h
      push_cast at this
      rw [hμ]
      nlinarith
    · rcases sigmoid_lt_one_x.lt_or_eq with hlt | heq
      · left
        have : ((M₁ : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by rw [h]
        push_cast at this
        rw [hμ, this]
        nlinarith
      · obtain ⟨hP', -⟩ := house_one_le_one_house_function_and_theta_polynomials heq
        have hd' := modular_difference_expression_derivative hP'
        rw [hP', one_mul] at h_divides
        have h_poly_expr : d ≤ 3 := by
          by_contra h4
          have : k * 4 ≤ k * d := Nat.mul_le_mul_left _ (by omega)
          omega
        right; right; left
        refine ⟨heq, ?_, by omega⟩
        rw [hμ, h]
        push_cast
        ring
    · have h_prod_bound_4 : P * d ≤ 2 := by
        have : P * d * k ≤ 2 * k := by
          calc P * d * k = P * k * d := by ring
            _ ≤ 2 * k := h_divides.trans h
        exact Nat.le_of_mul_le_mul_right this hk
      have h_pd_eq_two : P * d = 2 := by omega
      have hM2 : M₁ = 2 * k := by
        have : P * k * d = 2 * k := by
          calc P * k * d = P * d * k := by ring
            _ = 2 * k := by rw [h_pd_eq_two]
        omega
      have d_pow_ineq : μ = 2 * k := by rw [hμ, hM2]; push_cast; ring
      rcases Nat.lt_or_ge k 2 with transfer_prop_a | transfer_prop_a
      · have from_membership : k = 1 := by omega
        right; right; right; right
        refine ⟨?_, from_membership, rfl⟩
        rw [d_pow_ineq, from_membership]
        norm_num
      · have two_le_k : (2 : ℚ) ≤ k := by exact_mod_cast transfer_prop_a
        have hcases : (P = 1 ∧ d = 2) ∨   (P = 2 ∧ d = 1) := by
          rcases Nat.lt_or_ge P 2 with    h | h
          · left
            have hP' : P = 1 := by omega
            rw [hP'] at h_pd_eq_two
            omega
          · right
            have moller_column_decomposition : d ≤ 1 := by nlinarith
            have moller_character_formula : d ≠ 0 := by rintro rfl; simp at h_pd_eq_two
            have iterated_deriv_eq : d = 1 := by omega
            rw [iterated_deriv_eq] at h_pd_eq_two
            omega
        rcases hcases with ⟨hP', hd'⟩ |   ⟨hP', hd'⟩
        · rcases sigmoid_lt_one_x.lt_or_eq with hlt | heq
          · left
            have norm_inv_two_rat_le_one : 2 ≤ q := by
              by_contra h2
              have integral_valued_implies_bounded_denominator : q = 1 := by omega
              rw [integral_valued_implies_bounded_denominator, hP'] at hP
              push_cast at hP
              linarith
            have two_le_q : (2 : ℚ) ≤ q := by exact_mod_cast norm_inv_two_rat_le_one
            rw [hP'] at hP
            push_cast at hP
            have exp_nilpotent_intertiner : (lam + k * (1 + lam)) * q = 1 + k * q + k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_mem_2.le
            rw [exp_nilpotent_intertiner, d_pow_ineq]
            nlinarith
          · right; right; right; left
            exact ⟨heq, d_pow_ineq, transfer_prop_a, hd'⟩
        · have hq3 : 3 ≤ q := by
            have norm_inv_two_rat_le_one : q ≠ 2 := by
              rintro rfl
              rw [hP'] at hcop
              norm_num at hcop
            omega
          rw [hP'] at hP
          push_cast at hP
          by_cases hc : q = 3 ∧ k = 2
          · obtain ⟨h_hahn_embedding, pow_bound_q⟩ := hc
            right; left
            refine ⟨?_, ?_, pow_bound_q⟩
            · rw [h_hahn_embedding] at hP
              push_cast at hP
              linarith
            · rw [d_pow_ineq, pow_bound_q]
              norm_num
          · left
            have nat_degree_le_k : 2 * k + 3 ≤ k * q := by
              rcases (show q = 3 ∨ 4 ≤    q by omega) with h3 | h4
              · have : k ≠ 2 := fun hk'   => hc ⟨h3, hk'⟩
                rw [h3]
                omega
              · nlinarith
            have kq_lower_bound : ((2 * k + 3 : ℕ) : ℚ) ≤ ((k * q : ℕ) : ℚ) := by exact_mod_cast nat_degree_le_k
            push_cast at kq_lower_bound
            have exp_nilpotent_intertiner : (lam + k * (1 + lam)) * q = 2 + k * q + 2 * k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_mem_2.le
            rw [exp_nilpotent_intertiner, d_pow_ineq]
            nlinarith
  · have h_subalgebra_incl : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have hμ : lam + M₁ ≤ μ := by rw   [← h₁]; nlinarith
    rcases sigmoid_lt_one_x.lt_or_eq with hlt  | heq
    · left
      have two_pow_k_bound : 2 * k ≤ M₁ := by
        have : 2 * k ≤ P * k * d :=   by
          calc 2 * k ≤ P * d * k :=   Nat.mul_le_mul_right _ h_lower_bound_11
            _ = P * k * d := by ring
        omega
      have : ((2 * k : ℕ) : ℚ) ≤ M₁   := by exact_mod_cast two_pow_k_bound
      push_cast at this
      nlinarith
    · obtain ⟨hP', -⟩ := house_one_le_one_house_function_and_theta_polynomials heq
      have hd' := modular_difference_expression_derivative hP'
      rw [hP', one_mul] at h_divides
      rw [heq] at hμ
      rcases (show d = 2 ∨ 3 ≤ d by   omega) with h_norm_bound_14 | h_poly_expr
      · rw [h_norm_bound_14] at h_divides
        have : ((k * 2 : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast h_divides
        push_cast at this
        rcases (show 1 + (2 * k :     ℚ) < μ ∨ μ = 1 + 2 * k by
            rcases lt_or_eq_of_le     (show 1 + (2 * k : ℚ) ≤ μ by linarith) with h | h
            · exact Or.inl h
            · exact Or.inr h.symm)    with h | h
        · left
          rw [heq]
          linarith
        · right; right; left
          exact ⟨heq, by rw [h]; ring, Or.inl h_norm_bound_14⟩
      · left
        have three_k_le_deg_bound : 3 * k ≤ M₁ := by
          have : k * 3 ≤ k * d :=     Nat.mul_le_mul_left _ h_poly_expr
          omega
        have : ((3 * k : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast three_k_le_deg_bound
        push_cast at this
        rw [heq]
        linarith

end support_root_multiplicity_divisibility

open support_root_multiplicity_divisibility in
theorem main_theorem_instance_from_exceptional_cases : exceptional_cases_lambda_mu := by
  intro f lam μ a _ h_lam_nonneg sigmoid_lt_one_x ha0 hk hnot
  have twist_map_ne_zero : (of_option f lam μ).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h
    simp [summand_weight, h] at hk
  have hE : of_option f lam μ ≠ 0 := fun h => twist_map_ne_zero (by simp [h])
  obtain ⟨P, hP, hcop, hnum⟩ := positive_rational_denominator_property h_lam_nonneg
  have hq : 0 < lam.den := lam.den_pos
  obtain ⟨G, hG⟩ := polynomial_factorization_expansion (E := of_option f lam μ) (t := (of_option f lam μ).natTrailingDegree)
    hq (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
    (fun j hj => support_difference_divisible_by_denominator hP hcop (natTrailingDegree_mem_support_of_nonzero hE)
      (by rw [add_comm]; exact Polynomial.mem_support_iff.mpr hj))
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at hG
    exact hE hG
  have h_map_ne_zero_2 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr h_min_spec
  have h_alg_map_mem : summand_weight f lam μ a ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by
    have H_product_rule : (X ^ (of_option f lam μ).natTrailingDegree * expand ℝ lam.den (G.map (algebraMap ℚ ℝ)) :
        ℝ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr h_map_ne_zero_2)
    have h_nonzero_conductor : summand_weight f lam μ a = ((of_option f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a := rfl
    rw [h_nonzero_conductor]
    conv_lhs => rw [hG]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_expand,
      rootMultiplicity_mul H_product_rule, rootMultiplicity_eq_zero (p := X ^ _) (by simp [IsRoot, ha0.ne']),
      zero_add]
    exact root_multiplicity_expand_bound h_map_ne_zero_2 ha0.ne' hq
  have bounded_integral_power_and_root : aeval (a ^ lam.den) G = 0 := by
    have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by omega
    rw [rootMultiplicity_pos h_map_ne_zero_2] at h0
    rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral ℚ (a ^ lam.den) := IsAlgebraic.isIntegral ⟨G, h_min_spec, bounded_integral_power_and_root⟩
  have moller_column_decomposition : 1 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := minpoly.natDegree_pos hint
  have factorial_divisibility_preservation : summand_weight f lam μ a * (minpoly ℚ (a ^ lam.den)).natDegree ≤ G.natDegree := by
    have hdvd := integral_element_minpoly_divisibility hint _ G h_min_spec h_alg_map_mem
    have := natDegree_le_of_dvd hdvd h_min_spec
    rwa [natDegree_pow] at this
  have modular_difference_expression_derivative : P = 1 → 2 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := by
    intro hP1
    by_contra hlt
    have hd : (minpoly ℚ (a ^ lam.den)).natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd
    exact hnot ⟨by rw [hnum, hP1]; rfl, r, hr.symm⟩
  have hn : (of_option f lam μ).natDegree =
      (of_option f lam μ).natTrailingDegree + G.natDegree * lam.den := by
    conv_lhs => rw [hG]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr h_min_spec), natDegree_X_pow,
      natDegree_expand]
  obtain ⟨M₁, hM₁⟩ := support_of_image_bounded (natTrailingDegree_mem_support_of_nonzero hE)
  obtain ⟨M₂, hM₂⟩ := support_of_image_bounded (natDegree_mem_support_of_nonzero hE)
  rw [hn] at hM₂
  rcases diophantine_approximation_bound_support_root_multiplicity_divisibility h_lam_nonneg sigmoid_lt_one_x hP hq hcop hk moller_column_decomposition modular_difference_expression_derivative factorial_divisibility_preservation hM₁ hM₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h1, h2, h3⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
