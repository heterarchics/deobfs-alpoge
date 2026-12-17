module
public import Proofs.linear_substitution_inverse

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace minpoly_binary_substitution
open MvPolynomial

variable {K : Type*} [Field K]

def pair_monomial_exponent (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem pair_monomial_exponent_first_component (i j : ℕ) : pair_monomial_exponent i j 0 = i := by simp [pair_monomial_exponent]

@[simp] theorem pair_monomial_exponent_second_component (i j : ℕ) : pair_monomial_exponent i j 1 = j := by simp [pair_monomial_exponent]

theorem pair_monomial_exponent_surjective (m : Fin 2 →₀ ℕ) : m = pair_monomial_exponent (m 0) (m 1) := by
  ext i; fin_cases i <;> simp

theorem monomial_from_product_powers (r : K) (n : ℕ) :
    C r * (X 0 * X 1 : MvPolynomial (Fin 2) K) ^ n = monomial (pair_monomial_exponent n n) r := by
  rw [mul_pow, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial,
    mul_one, mul_one]
  rfl

theorem linear_map_poly_total_degree (x y z : K) :
    (C x * X 0 + C y * X 1 + C z : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem inverse_substitution_degree_bound (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    (aeval_inverse_substitution α α' b b' G).totalDegree ≤ G.totalDegree := by
  apply aeval_degree_bound_linear_map_algebra
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · have : (C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹ * α') * X 0 + C (-((α' - α)⁻¹ * α)) * X 1 +
          C ((α' - α)⁻¹ * (α' * b - α * b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_zero]
    rw [this]; exact linear_map_poly_total_degree _ _ _
  · have : (C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b')) : MvPolynomial (Fin 2) K) =
        C ((α' - α)⁻¹) * X 0 + C (-(α' - α)⁻¹) * X 1 + C ((α' - α)⁻¹ * (b - b')) := by
      simp only [C_mul, C_neg, C_sub]; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [this]; exact linear_map_poly_total_degree _ _ _

theorem separation_bound_main [CharZero K] (τ : K →+* K) (α α' : K) (hαα' : α ≠ α') (h_tau_ne_zero_2 : τ α = α')
    (tau_in_coset : ∀ x, τ (τ x) = x) (hfix : ∀ x, τ x = x → x ∈ Set.range (algebraMap ℚ K))
    (f : lie_adjoint_and_bilinear_forms) (k : ℕ) (hk : 2 ≤ k) (c : ℚ) (hc : c ≠ 0) (R : MvPolynomial (Fin 2) K)
    (hR : R.totalDegree < 2 * k)
    (hf : map (algebraMap ℚ K) f =
      C (algebraMap ℚ K c) * ((X 0 - C α * X 1) * (X 0 - C α' * X 1)) ^ k + R) :
    degenerate_or_pell_form f ∨ ∃ (F : MvPolynomial (Fin 2) K) (b : K),
      map (algebraMap ℚ K) f = aeval_linear_substitution_minpoly_binary_substitution α α' b (τ b) F ∧
      (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
      (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1 := by
  set ι := algebraMap ℚ K with hι
  have hc' : ι c ≠ 0 := by simpa [hι] using hc
  have transition_matrix_existence : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_tau_eq_alpha : τ α' = α := by rw [← h_tau_ne_zero_2, tau_in_coset]
  set pair_relation_def := aeval_inverse_substitution α α' 0 0 R with pair_relation_def_2
  have r_nonneg : pair_relation_def.totalDegree < 2 * k := (inverse_substitution_degree_bound _ _ _ _ R).trans_lt hR
  set ackermann_13 := monomial (pair_monomial_exponent k k) (ι c) + pair_relation_def with h_adjoin_def
  have hF0 : aeval_linear_substitution_minpoly_binary_substitution α α' 0 0 ackermann_13 = map ι f := by
    rw [h_adjoin_def, map_add, pair_relation_def_2, substitution_inverse_left hαα', hf, ← monomial_from_product_powers]
    simp [aeval_linear_substitution_minpoly_binary_substitution]
  have total_degree_le : ackermann_13.totalDegree ≤ 2 * k := by
    refine (totalDegree_add _ _).trans (max_le ?_ r_nonneg.le)
    rw [totalDegree_monomial _ hc']
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, pair_monomial_exponent_first_component, pair_monomial_exponent_second_component]
    omega
  set ρ := pair_relation_def.coeff (pair_monomial_exponent (k - 1) k) with hρ
  set b : K := -ρ / (ι c * k) with hb
  set F := shift b (τ b) ackermann_13 with h_theta_zero_linear
  have hF : map ι f = aeval_linear_substitution_minpoly_binary_substitution α α' b (τ b) F := by rw [h_theta_zero_linear, transform_shift_invariance, hF0]
  have h_monomial_bound : ∀ m : Fin 2 →₀ ℕ, 2 * k ≤ m 0 + m 1 →
      F.coeff m = if pair_monomial_exponent k k = m then ι c else 0 := by
    intro m hm
    rw [h_theta_zero_linear, shift_coefficient_stability _ _ _ _ (total_degree_le.trans hm), h_adjoin_def,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      coeff_eq_zero_of_totalDegree_lt (r_nonneg.trans_le ?_), add_zero]
    change 2 * k ≤ m.degree
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have h_diophantine_result : F.coeff (pair_monomial_exponent (k - 1) k) = 0 := by
    rw [h_theta_zero_linear, h_adjoin_def, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, shift_monomial_coefficient,
      shift_coefficient_stability _ _ _ _ (by simp only [pair_monomial_exponent_first_component, pair_monomial_exponent_second_component]; omega)]
    simp only [pair_monomial_exponent_first_component, pair_monomial_exponent_second_component, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
    rw [show k - (k - 1) = 1 by omega, pow_one,
      Nat.choose_symm_of_eq_add (by omega : k = (k - 1) + 1), Nat.choose_one_right, ← hρ, hb]
    field_simp
    ring
  have h_map_tau_fixed : map τ (map ι f) = map ι f := by
    have h : τ.comp ι = ι := RingHom.ext_rat _ _
    rw [map_map, h]
  have hsym : F = rename (Equiv.swap 0 1) (map τ F) := by
    apply (show Function.Injective (aeval_linear_substitution_minpoly_binary_substitution α α' b (τ b)) from
      fun p q hpq => by
        simpa [inverse_transform_left hαα'] using congrArg (aeval_inverse_substitution α α' b (τ b)) hpq)
    have h := transform_commutes_with_ring_map τ α α' b (τ b) F
    rw [h_tau_ne_zero_2, h_tau_eq_alpha, tau_in_coset, ← hF, h_map_tau_fixed] at h
    rw [transform_swap_symmetry, ← hF, h]
  have hswap : ∀ m : Fin 2 →₀ ℕ,
      F.coeff (Finsupp.mapDomain (Equiv.swap 0 1) m) = τ (F.coeff m) := by
    intro m
    conv_lhs => rw [hsym]
    rw [coeff_rename_mapDomain _ (Equiv.injective _), coeff_map]
  have swap_finsupp_at_zero : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 0 = m 1 := by
    intro m
    simp
  have swap_finsupp : ∀ m : Fin 2 →₀ ℕ, Finsupp.mapDomain (Equiv.swap 0 1) m 1 = m 0 := by
    intro m
    simp
  have degree_le_x : F.coeff (pair_monomial_exponent k k) = ι c := by
    rw [h_monomial_bound _ (by simp only [pair_monomial_exponent_first_component, pair_monomial_exponent_second_component]; omega)]
    simp
  by_cases hlt : ∃ m ∈ F.support, m 0 < m 1
  · refine Or.inr ⟨F, b, hF, fun m hm => ⟨?_, ?_⟩, ⟨pair_monomial_exponent k k, ?_, by simp⟩, hlt⟩
    · by_contra hcon
      push Not at hcon
      have kernel_nonzero : pair_monomial_exponent k k ≠ m := fun h => by
        have := hcon.2; rw [← h] at this; simp at this
      rw [mem_support_iff, h_monomial_bound m hcon.1] at hm
      simp [kernel_nonzero] at hm
    · rintro ⟨h0, h1⟩
      rw [mem_support_iff, pair_monomial_exponent_surjective m, h1, show m 0 = k - 1 by omega, h_diophantine_result] at hm
      exact hm rfl
    · rw [mem_support_iff, degree_le_x]; exact hc'
  · left
    push Not at hlt
    have hdiag : ∀ m ∈ F.support, m 0 = m 1 := by
      intro m hm
      refine le_antisymm (not_lt.mp fun h => ?_) (hlt m hm)
      have hm' : Finsupp.mapDomain (Equiv.swap 0 1) m ∈ F.support := by
        rw [mem_support_iff, hswap]
        exact (map_ne_zero τ).mpr (mem_support_iff.mp hm)
      have := hlt _ hm'
      rw [swap_finsupp_at_zero, swap_finsupp] at this
      omega
    have h_martingale_sym : ∀ m ∈ F.support, τ (F.coeff m) = F.coeff m := by
      intro m hm
      rw [← hswap]
      congr 1
      ext i
      fin_cases i
      · simp [swap_finsupp_at_zero, hdiag m hm]
      · simp [swap_finsupp, hdiag m hm]
    set good_data : Polynomial K := ∑ m ∈ F.support, Polynomial.monomial (m 0) (F.coeff m) with hPK
    have aeval_eq_f : Polynomial.aeval (X 0 * X 1 : MvPolynomial (Fin 2) K) good_data = F := by
      rw [hPK, map_sum]
      conv_rhs => rw [← F.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm => ?_
      have e : pair_monomial_exponent (m 0) (m 0) = m := by
        ext i; fin_cases i <;> simp [hdiag m hm]
      rw [Polynomial.aeval_monomial, algebraMap_eq, monomial_from_product_powers, e]
    have h_coeff_fixed : ∀ n, τ (good_data.coeff n) = good_data.coeff n := by
      intro n
      rw [hPK, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.coeff_monomial]
      split_ifs <;> simp [h_martingale_sym m hm]
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℚ, P.map ι = good_data := by
      rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
      exact fun n => hfix _ (h_coeff_fixed n)
    have h_degree_bound_11 : good_data.coeff k = ι c := by
      rw [hPK, Polynomial.finsetSum_coeff, Finset.sum_eq_single (pair_monomial_exponent k k)]
      · simp [degree_le_x]
      · intro m hm kernel_nonzero
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact absurd (by ext i; fin_cases i <;> simp [← h, hdiag m hm]) kernel_nonzero
        · rfl
      · intro h
        exact absurd (mem_support_iff.mpr (by rw [degree_le_x]; exact hc')) h
    have hPdeg : 2 ≤ P.natDegree := by
      refine hk.trans (Polynomial.le_natDegree_of_ne_zero fun h0 => hc' ?_)
      rw [← h_degree_bound_11, ← hP, Polynomial.coeff_map, h0, map_zero]
    set st := aeval_linear_substitution_minpoly_binary_substitution α α' b (τ b) (X 0 * X 1) with hst
    have h_map_fix : map τ st = st := by
      rw [hst, transform_commutes_with_ring_map, h_tau_ne_zero_2, h_tau_eq_alpha, tau_in_coset]
      simp only [aeval_linear_substitution_minpoly_binary_substitution, map_mul, map_X, aeval_X]
      simp [mul_comm]
    obtain ⟨Q, hQ⟩ : st ∈ Set.range (map ι) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro x hx
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hx
      exact hfix _ (by rw [← coeff_map, h_map_fix])
    refine Or.inl ⟨P, Q, hPdeg, map_injective ι ι.injective ?_⟩
    rw [hF, ← aeval_eq_f, ← Polynomial.aeval_algHom_apply, ← hst, ← hQ, ← hP]
    exact (Polynomial.map_aeval_eq_aeval_map (RingHom.ext_rat _ _) P Q).symm

end minpoly_binary_substitution
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
