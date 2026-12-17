import Proofs.cross_product_height

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions

open NumberField Height MvPolynomial Module

namespace degree_of_modified_derivatives_bound

theorem log_height_bound_by_total_weight {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι] (k : ι → ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hk : ∀ i, k i ≤ N) :
    logHeight (fun i => (k i : K)) ≤ totalWeight K * Real.log N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key : mulHeight (fun i => (k i : K)) ≤ (N : ℝ) ^ totalWeight K := by
    rcases eq_or_ne (fun i => (k i : K)) 0 with h | h
    · rw [h, mulHeight_zero]
      exact one_le_pow₀ hN'
    have : Nonempty ι := (Function.ne_iff.mp h).nonempty
    rw [mulHeight_eq h]
    have gauss_theta_result : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ => ⨆ i, v (k i : K)).prod ≤
        (N : ℝ) ^ totalWeight K := by
      rw [totalWeight, ← Multiset.prod_replicate, ← Multiset.map_const']
      refine Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
        fun v _ => ciSup_le fun i => (v.apply_nat_le_self (k i)).trans (by exact_mod_cast hk i)
    have hnon : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (k i : K) ≤ 1 := by
      have hle (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) : ⨆ i, v.val (k i : K) ≤ 1 :=
        ciSup_le fun i => IsNonarchimedean.apply_natCast_le_one (by simp) (by simp)
          (AdmissibleAbsValues.isNonarchimedean v.val v.property)
      by_cases hs : (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
          ⨆ i, v.val (k i : K)).Finite
      · rw [finprod_eq_prod_of_mulSupport_subset _ hs.coe_toFinset.symm.subset]
        exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _) fun v _ => hle v
      · rw [finprod_of_infinite_mulSupport hs]
    calc _ ≤ (N : ℝ) ^ totalWeight K * 1 :=
          mul_le_mul gauss_theta_result hnon (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
            (by positivity)
      _ = _ := mul_one _
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (mulHeight_pos _) key


def derivative_degree_shift (Λ : Finset (Fin 3)) (c j : Fin 3) : Fin 3 →₀ ℕ :=
  (if c ∈ Λ then Finsupp.single c 1 else 0) + Finsupp.single j (Λ.erase c).card

theorem derivative_as_pderiv_times_monomial {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (c j : Fin 3) :
    row_add_scaled Λ G (c, j) = pderiv c G * monomial (derivative_degree_shift Λ c j) 1 := by
  unfold row_add_scaled derivative_degree_shift
  rw [X_pow_eq_monomial]
  split_ifs <;> simp [X, monomial_mul_monomial, mul_assoc]

def coefficient_index_transform (Λ : Finset (Fin 3)) (c j : Fin 3) (β : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  β - derivative_degree_shift Λ c j + Finsupp.single c 1

theorem derivative_coefficient_formula_exterior_power_generator_coefficient_bounds {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (c j : Fin 3)
    (β : Fin 3 →₀ ℕ) (hβ : (row_add_scaled Λ G (c, j)).coeff β ≠ 0) :
    (row_add_scaled Λ G (c, j)).coeff β = ((coefficient_index_transform Λ c j β c : ℕ) : F) * G.coeff (coefficient_index_transform Λ c j β) := by
  rw [derivative_as_pderiv_times_monomial, coeff_mul_monomial'] at hβ ⊢
  split_ifs at hβ ⊢ with h
  · rw [coeff_pderiv]
    simp [coefficient_index_transform, mul_comm]
  · exact absurd rfl hβ

theorem nonzero_coefficient_preserved {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F)
    (c j : Fin 3) (β : Fin 3 →₀ ℕ) (hβ : (row_add_scaled Λ G (c, j)).coeff β ≠ 0) :
    G.coeff (coefficient_index_transform Λ c j β) ≠ 0 := by
  have h := hβ
  rw [derivative_coefficient_formula_exterior_power_generator_coefficient_bounds Λ G c j β hβ] at h
  exact right_ne_zero_of_mul h

theorem homogeneous_coeff_degree_bound {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) {α : Fin 3 →₀ ℕ} (hα : G.coeff α ≠ 0) (c : Fin 3) : α c ≤ N := by
  have h := hG hα
  have h' : α.degree = N := by
    rw [← h, Finsupp.degree_eq_weight_one]
    rfl
  exact h' ▸ Finsupp.le_degree c α

end degree_of_modified_derivatives_bound

open degree_of_modified_derivatives_bound in
theorem degree_modified_derivatives_bound_main : degree_of_modified_derivatives_bound := by
  intro N F _ _ Λ G hN hG
  classical
  let y : (Σ _ : Unit, G.support) → F := fun p => G.coeff p.2
  let π : (Σ q, (row_add_scaled Λ G q).support) → Σ _ : Unit, G.support := fun p =>
    ⟨(), ⟨coefficient_index_transform Λ p.1.1 p.1.2 p.2, mem_support_iff.mpr
      (nonzero_coefficient_preserved Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2))⟩⟩
  let k : (Σ q, (row_add_scaled Λ G q).support) → ℕ := fun p => coefficient_index_transform Λ p.1.1 p.1.2 p.2 p.1.1
  have hx : (fun p : Σ q, (row_add_scaled Λ G q).support => (row_add_scaled Λ G p.1).coeff p.2) =
      (fun p => (k p : F)) * (y ∘ π) := by
    funext p
    exact derivative_coefficient_formula_exterior_power_generator_coefficient_bounds Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2)
  have hk (p : Σ q, (row_add_scaled Λ G q).support) : k p ≤ N :=
    homogeneous_coeff_degree_bound hG
      (nonzero_coefficient_preserved Λ G p.1.1 p.1.2 p.2 (mem_support_iff.mp p.2.2)) _
  unfold log_height_of_polynomial_family
  rw [hx]
  calc _ ≤ logHeight (fun p => (k p : F)) + logHeight (y ∘ π) := logHeight_mul_le _ _
    _ ≤ totalWeight F * Real.log N + logHeight y :=
        add_le_add (log_height_bound_by_total_weight k hN hk) (logHeight_comp_le _ _)
    _ = _ := by rw [totalWeight_eq_finrank, add_comm]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_theorems_and_valuation_conditions
