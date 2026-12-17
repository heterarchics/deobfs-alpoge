module
public import Proofs.polynomial_division_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

private theorem map_totalDegree_le_gaussian_theta_transformations_3 {σ R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

private theorem map_degreeOf_lt_of_degreeOf_lt {σ R S : Type} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {p : MvPolynomial σ R} {y : σ} {d : ℕ} (hd : 0 < d) (hp : p.degreeOf y < d) :
    (map φ p).degreeOf y < d := by
  rw [degreeOf_lt_iff hd] at hp ⊢
  exact fun m hm => hp m (support_map_subset φ p hm)

private theorem totalDegree_le_mul_X_sub {σ R : Type} [CommRing R] (x : σ)
    (p h : MvPolynomial σ R) (hx : x ∉ h.vars) : h.totalDegree ≤ (p * X x - h).totalDegree := by
  classical
  refine Finset.sup_le fun m hm => le_totalDegree ?_
  have hm0 : m x = 0 := mem_support_notMem_vars_zero hm hx
  rw [mem_support_iff, coeff_sub, coeff_mul_X']
  simpa [hm0] using mem_support_iff.mp hm

private theorem aeval_map_int_castRingHom_eq {σ K S : Type} [Field K] [Field S] [Algebra K S] (x : σ → S)
    (p : MvPolynomial σ ℤ) : aeval x (map (Int.castRingHom K) p) = aeval x p := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

private theorem totalDegree_pow_le {σ R : Type} [CommSemiring R] {p : MvPolynomial σ R}
    {b : ℕ} (k : ℕ) (hp : p.totalDegree ≤ b) : (p ^ k).totalDegree ≤ k * b :=
  (totalDegree_pow p k).trans (Nat.mul_le_mul_left k hp)

private theorem nat_arithmetic_bound (k e m s N : ℕ) (transition_bound : k + (e + m + 1) = N) :
    k * s + e * s + m * s + e * (s + 1) ≤ 8 * (s + 2) * N ∧
      k * s + e * s + m * s + e * s + (m + 1) * (s + 1) ≤ 8 * (s + 2) * N := by
  subst transition_bound
  constructor <;> nlinarith [Nat.zero_le (s * k), Nat.zero_le (s * e), Nat.zero_le (s * m)]

theorem combined_polynomial_properties_implication_gaussian_theta_transformations_3 : combined_polynomial_properties_implication_gaussian_theta_transformations_2 := by
  intro h_jacobian_comp h_intro_var_5 h_intro_var_49 ι _ _ V s hprim hsize K _ f hf
  obtain ⟨P⟩ := hprim
  obtain ⟨-, h_separation_5, h_degree_bound_42, -⟩ := hsize
  obtain ⟨D, hD⟩ : ∃ D, map (Int.castRingHom K) V.Δ = D := ⟨_, rfl⟩
  simp only [hD, bound_s_squared, bound_8cubed]
  set n := f.totalDegree with hn
  set N := (s + 2) ^ 2 * (n + 1) with hN
  by_cases hD0 : D = 0
  · refine ⟨0, fun i => by simp, ?_⟩
    rw [hD0, zero_pow (by positivity), zero_mul]
    simp
  have total_deg_le_d : D.totalDegree ≤ s := hD ▸ (map_totalDegree_le_gaussian_theta_transformations_3 _ _).trans h_degree_bound_42
  obtain ⟨α, hα⟩ := P.leading_dvd_discriminant
  obtain ⟨β, hβ⟩ := P.denominator_divides_discriminant
  set a := map (Int.castRingHom K) P.leading with ha
  set δ := map (Int.castRingHom K) P.denominator with hδ
  set α' := map (Int.castRingHom K) α with hα'
  set β' := map (Int.castRingHom K) β with hβ'
  have algebra_map_prod : D = a * α' := by rw [← hD, hα, map_mul]
  have h_param_power_bound : D = δ * β' := by rw [← hD, hβ, map_mul]
  have h_total_degree_le_s : a.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨α', algebra_map_prod⟩ hD0).trans total_deg_le_d
  have h_degree_le_s : δ.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨β', h_param_power_bound⟩ hD0).trans total_deg_le_d
  have total_degree_bound : α'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨a, by rw [algebra_map_prod, mul_comm]⟩ hD0).trans total_deg_le_d
  have h_degree_le_s_2 : β'.totalDegree ≤ s :=
    (totalDegree_le_of_dvd_of_isDomain ⟨δ, by rw [h_param_power_bound, mul_comm]⟩ hD0).trans total_deg_le_d
  set X' := V.dependent.erase P.sub_fin_succ with hX'
  set num : ι → MvPolynomial ι K := fun x => map (Int.castRingHom K) (P.cramer_vector x) with hnum
  have vars_not_dependent_2 : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ V.dependent ∨ v = P.sub_fin_succ := fun x hx v boolean_component_weight =>
    P.cramer_vars_bound x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) v (vars_map _ _ boolean_component_weight)
  have h_x_in_xprime : ∀ x (hx : x ∈ X'),
      map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩) = δ * X x - num x := by
    intro x hx
    rw [P.h_elimination ⟨x, Finset.mem_of_mem_erase hx⟩ (Finset.ne_of_mem_erase hx)]
    simp [hδ, hnum]
  have h_delta_v_le : ∀ v ∈ δ.vars, v ∉ X' := fun v boolean_component_weight hv_le_x =>
    P.non_dependent_vars v (vars_map _ _ boolean_component_weight) (Finset.mem_of_mem_erase hv_le_x)
  have h_vars_disjoint : ∀ x ∈ X', ∀ v ∈ (num x).vars, v ∉ X' := by
    intro x hx v boolean_component_weight hv_le_x
    rcases vars_not_dependent_2 x hx v boolean_component_weight with h | h
    · exact h (Finset.mem_of_mem_erase hv_le_x)
    · exact Finset.ne_of_mem_erase hv_le_x h
  have h_degree_bound_44 : ∀ x ∈ X', (num x).totalDegree ≤ s := by
    intro x hx
    have hxv : x ∉ (num x).vars := fun boolean_component_weight => by
      rcases vars_not_dependent_2 x hx x boolean_component_weight with h | h
      · exact h (Finset.mem_of_mem_erase hx)
      · exact Finset.ne_of_mem_erase hx h
    calc (num x).totalDegree ≤ (δ * X x - num x).totalDegree :=
          totalDegree_le_mul_X_sub x δ (num x) hxv
      _ = (map (Int.castRingHom K) (V.eqn ⟨x, Finset.mem_of_mem_erase hx⟩)).totalDegree := by
          rw [h_x_in_xprime x hx]
      _ ≤ s := (map_totalDegree_le_gaussian_theta_transformations_3 _ _).trans (h_separation_5 _).1
  obtain ⟨q₁, e, h_remainder_11, h_q_one, h_q1_exists, h_last_component_18⟩ :=
    h_jacobian_comp ι K X' δ num s h_delta_v_le h_vars_disjoint h_degree_le_s h_degree_bound_44 (D * f)
  set R₀ := map (Int.castRingHom K) P.remainder with hR₀
  have h_deriv_eq : map (Int.castRingHom K) (V.eqn ⟨P.sub_fin_succ, P.sequence_membership⟩) =
      a * X P.sub_fin_succ ^ P.degree + R₀ := by
    rw [P.eqn_decomp]
    simp [ha, hR₀]
  have find_spec_prop : (a * X P.sub_fin_succ ^ P.degree + R₀).totalDegree ≤ s :=
    h_deriv_eq ▸ (map_totalDegree_le_gaussian_theta_transformations_3 _ _).trans (h_separation_5 _).1
  have hav : ∀ v ∈ a.vars, v ≠ P.sub_fin_succ := fun v boolean_component_weight hvt =>
    P.h_vars_indep v (vars_map _ _ boolean_component_weight) (hvt ▸ P.sequence_membership)
  obtain ⟨Q, r, h_one_le_gr, h_r_bound, h_aeval_bound_2, -, -, h_last_component_27⟩ :=
    h_intro_var_5 ι K P.sub_fin_succ a R₀ P.degree s (map_degreeOf_lt_of_degreeOf_lt _ P.degree_pos P.remainder_degree_lt)
      hav h_total_degree_le_s find_spec_prop q₁
  have hr0 : r = 0 := by
    refine h_intro_var_49 ι V P K r ?_ h_r_bound (by rw [hD]; exact hD0) ?_
    · intro v boolean_component_weight
      rcases h_last_component_27 v boolean_component_weight with boolean_component_weight | boolean_component_weight
      · by_cases h_val_lt_one_10 : v ∈ V.dependent
        · by_cases hvt : v = P.sub_fin_succ
          · exact Or.inr hvt
          · exact absurd (Finset.mem_erase.mpr ⟨hvt, h_val_lt_one_10⟩) (h_remainder_11 v boolean_component_weight)
        · exact Or.inl h_val_lt_one_10
      · rw [← h_deriv_eq] at boolean_component_weight
        exact P.var_not_dependent v (vars_map _ _ boolean_component_weight)
    · intro S _ _ x hx
      have scaled_denominator_result : aeval x (a * X P.sub_fin_succ ^ P.degree + R₀) = 0 := by
        rw [← h_deriv_eq, aeval_map_int_castRingHom_eq]
        exact hx _
      have hsum : aeval x (∑ z ∈ X', e z * (δ * X z - num z)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [map_mul, ← h_x_in_xprime z hz, aeval_map_int_castRingHom_eq, hx, mul_zero]
      have hq : aeval x (D * f) = 0 := by
        by_cases rep_zero_witness : aeval x V.Δ = 0
        · rw [map_mul, ← hD, aeval_map_int_castRingHom_eq, rep_zero_witness, zero_mul]
        · rw [map_mul, hf S x hx rep_zero_witness, mul_zero]
      have hq₁ : q₁ = δ ^ (D * f).totalDegree * (D * f) - ∑ z ∈ X', e z * (δ * X z - num z) := by
        rw [← h_last_component_18]
        ring
      have aeval_q1_zero : aeval x q₁ = 0 := by
        rw [hq₁, map_sub, map_mul, hq, hsum, mul_zero, sub_zero]
      have hr : r = a ^ (q₁.totalDegree + 1) * q₁ - Q * (a * X P.sub_fin_succ ^ P.degree + R₀) := by
        rw [h_one_le_gr]
        ring
      rw [hr, map_sub, map_mul, map_mul, aeval_q1_zero, scaled_denominator_result, mul_zero, mul_zero, sub_zero]
  set m := (D * f).totalDegree with hm
  set partial_diag_product := q₁.totalDegree + 1 with hee
  have remainder_bound : m ≤ s + n := (totalDegree_mul D f).trans (Nat.add_le_add_right total_deg_le_d _)
  have diag_prod_bound : partial_diag_product ≤ m * (s + 1) + 1 := Nat.add_le_add_right h_q_one 1
  have hbound : partial_diag_product + m + 1 ≤ N := by
    have h1 := Nat.mul_le_mul_right (s + 2) remainder_bound
    rw [hN]
    nlinarith [Nat.zero_le (s * n)]
  set k := N - (partial_diag_product + m + 1) with hk
  have transition_bound : k + (partial_diag_product + m + 1) = N := Nat.sub_add_cancel hbound
  let c : V.dependent → MvPolynomial ι K := fun i =>
    if (i : ι) = P.sub_fin_succ then D ^ k * α' ^ partial_diag_product * β' ^ m * Q
    else D ^ k * α' ^ partial_diag_product * β' ^ m * a ^ partial_diag_product * e i
  refine ⟨c, ?_, ?_⟩
  · intro i
    have mul_ineq := totalDegree_pow_le k total_deg_le_d
    have total_degree_bound_6 := totalDegree_pow_le partial_diag_product total_degree_bound
    have h_beta_in_span := totalDegree_pow_le m h_degree_le_s_2
    have hae := totalDegree_pow_le partial_diag_product h_total_degree_le_s
    have h3 : (D ^ k * α' ^ partial_diag_product * β' ^ m).totalDegree ≤ k * s + partial_diag_product * s + m * s :=
      (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_mul _ _).trans (Nat.add_le_add mul_ineq total_degree_bound_6)) h_beta_in_span)
    have hA := nat_arithmetic_bound k partial_diag_product m s N transition_bound
    have z_sub_x_ne_zero : 8 * (s + 2) ^ 3 * (n + 1) = 8 * (s + 2) * N := by rw [hN]; ring
    rw [z_sub_x_ne_zero]
    simp only [c]
    split_ifs
    · have hQ : Q.totalDegree ≤ partial_diag_product * (s + 1) := h_aeval_bound_2
      calc (D ^ k * α' ^ partial_diag_product * β' ^ m * Q).totalDegree ≤ k * s + partial_diag_product * s + m * s + partial_diag_product * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add h3 hQ)
        _ ≤ 8 * (s + 2) * N := hA.1
    · calc (D ^ k * α' ^ partial_diag_product * β' ^ m * a ^ partial_diag_product * e i).totalDegree
            ≤ k * s + partial_diag_product * s + m * s + partial_diag_product * s + (m + 1) * (s + 1) :=
            (totalDegree_mul _ _).trans (Nat.add_le_add
              ((totalDegree_mul _ _).trans (Nat.add_le_add h3 hae)) (h_q1_exists _))
        _ ≤ 8 * (s + 2) * N := hA.2
  · let F : ι → MvPolynomial ι K := fun z =>
      if hz : z ∈ V.dependent then c ⟨z, hz⟩ * map (Int.castRingHom K) (V.eqn ⟨z, hz⟩) else 0
    have hF : ∑ i, c i * map (Int.castRingHom K) (V.eqn i) = ∑ z ∈ V.dependent, F z := by
      rw [← Finset.sum_coe_sort V.dependent F]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F, i.2, ↓reduceDIte]
    have chi_in_weighted_set : F P.sub_fin_succ = D ^ k * α' ^ partial_diag_product * β' ^ m * Q * (a * X P.sub_fin_succ ^ P.degree + R₀) := by
      simp only [F, P.sequence_membership, ↓reduceDIte, c, ↓reduceIte, h_deriv_eq]
    have h_nonzero_9 : ∀ z ∈ X', F z = D ^ k * α' ^ partial_diag_product * β' ^ m * a ^ partial_diag_product * (e z * (δ * X z - num z)) := by
      intro z hz
      simp only [F, Finset.mem_of_mem_erase hz, ↓reduceDIte, c, Finset.ne_of_mem_erase hz,
        ↓reduceIte, h_x_in_xprime z hz]
      ring
    rw [hF, ← Finset.add_sum_erase _ _ P.sequence_membership, chi_in_weighted_set, Finset.sum_congr rfl h_nonzero_9,
      ← Finset.mul_sum, ← h_last_component_18]
    have h_sigma_eval_sub : D ^ partial_diag_product = a ^ partial_diag_product * α' ^ partial_diag_product := by rw [algebra_map_prod, mul_pow]
    have h_sum_le_height : D ^ m = δ ^ m * β' ^ m := by rw [h_param_power_bound, mul_pow]
    have partial_diag_eq : a ^ partial_diag_product * q₁ = Q * (a * X P.sub_fin_succ ^ P.degree + R₀) := by
      rw [hee, h_one_le_gr, hr0, add_zero]
    rw [← transition_bound, pow_add, pow_add, pow_add, pow_one, h_sigma_eval_sub, h_sum_le_height]
    linear_combination (D ^ k * α' ^ partial_diag_product * β' ^ m) * partial_diag_eq

end bounded_height_framework.gaussian_theta_transformations
