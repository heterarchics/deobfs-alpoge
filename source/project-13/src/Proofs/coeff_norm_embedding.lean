import Proofs.witt_vector_filtration_4

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework.V
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)

section iterated_homogenization
variable {γ ι ω : Type}

private def polynomial_coefficient_norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_sum_over_superset {σ : Type} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : polynomial_coefficient_norm P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem coeff_norm_triangle_inequality {σ : Type} (P Q : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P + Q) ≤ polynomial_coefficient_norm P + polynomial_coefficient_norm Q := by
  classical
  rw [coeff_norm_sum_over_superset (support_add (p := P) (q := Q)),
    coeff_norm_sum_over_superset (Finset.subset_union_left (s₂ := Q.support)),
    coeff_norm_sum_over_superset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem coeff_norm_monomial {σ : Type} (m : σ →₀ ℕ) (a : ℤ) :
    polynomial_coefficient_norm (monomial m a) = a.natAbs := by
  classical
  unfold polynomial_coefficient_norm
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

private theorem coeff_norm_finset_sum_le {σ κ : Type} (s : Finset κ) (f : κ → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, polynomial_coefficient_norm (f j) := by
  classical
  refine Finset.induction_on s (by simp [polynomial_coefficient_norm]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_norm_triangle_inequality _ _).trans (Nat.add_le_add_left ih _)

private def sum_type_embedding : γ ⊕ ι → Option γ ⊕ Option ι ⊕ ω :=
  Sum.elim (fun g => .inl (some g)) fun l => .inr (.inl (some l))

private def left_component_sum (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => e) (fun _ => 0) v

private def right_component_sum_witt_vector_valuation_filtration_3 (s : γ ⊕ ι →₀ ℕ) : ℕ := s.sum fun v e => Sum.elim (fun _ => 0) (fun _ => e) v

private theorem component_sums_partition_total (s : γ ⊕ ι →₀ ℕ) :
    left_component_sum s + right_component_sum_witt_vector_valuation_filtration_3 s = s.sum fun _ e => e := by
  unfold left_component_sum right_component_sum_witt_vector_valuation_filtration_3
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases v <;> simp

private def pad_finsupp_to_total_degree (ω : Type) (K : ℕ) (s : γ ⊕ ι →₀ ℕ) : Option γ ⊕ Option ι ⊕ ω →₀ ℕ :=
  s.mapDomain sum_type_embedding + Finsupp.single (.inl none) (K - left_component_sum s) +
    Finsupp.single (.inr (.inl none)) (K - right_component_sum_witt_vector_valuation_filtration_3 s)

private def of_level_set_bound (ω : Type) (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ :=
  ∑ s ∈ P.support, monomial (pad_finsupp_to_total_degree ω K s) (P.coeff s)

private theorem aeval_monomial_formula_witt_vector_valuation_filtration_3 {κ μ R : Type} [CommRing R] (c : κ → R) (x : μ → R)
    (m : κ ⊕ μ →₀ ℕ) (a : ℤ) :
    eval_split_vars_hom c x (monomial m a) = a * m.prod fun v e => Sum.elim c x v ^ e := by
  simp [eval_split_vars_hom, eval₂_monomial]

private theorem constant_substitution_product {R : Type} [CommRing R] (N M : R) (s : γ ⊕ ι →₀ ℕ) :
    (s.prod fun v e => Sum.elim (fun _ => N) (fun _ => M) v ^ e) =
      N ^ left_component_sum s * M ^ right_component_sum_witt_vector_valuation_filtration_3 s := by
  unfold left_component_sum right_component_sum_witt_vector_valuation_filtration_3 Finsupp.sum Finsupp.prod
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases v <;> simp

private theorem padded_polynomial_evaluation (K : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hK : P.totalDegree ≤ K)
    {R : Type} [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R)
    (hc : ∀ g, c' (some g) = c' none * c g) (hx : ∀ l, x (.inl (some l)) = x (.inl none) * t l) :
    eval_split_vars_hom c' x (of_level_set_bound ω K P) = (c' none * x (.inl none)) ^ K * eval_split_vars_hom c t P := by
  have boolean_component_weight : ∀ v, Sum.elim c' x (sum_type_embedding (ω := ω) v) =
      Sum.elim (fun _ => c' none) (fun _ => x (.inl none)) v * Sum.elim c t v := by
    rintro (g | l) <;> simp [sum_type_embedding, hc, hx]
  have h_nat_degree_bound : ∀ s ∈ P.support, eval_split_vars_hom c' x (monomial (pad_finsupp_to_total_degree ω K s) (P.coeff s)) =
      (c' none * x (.inl none)) ^ K * eval_split_vars_hom c t (monomial s (P.coeff s)) := by
    intro s hs
    have hd := (le_totalDegree hs).trans hK
    have hlr := component_sums_partition_total s
    have e1 : c' none ^ left_component_sum s * c' none ^ (K - left_component_sum s) = c' none ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have e2 :
        x (.inl none) ^ right_component_sum_witt_vector_valuation_filtration_3 s * x (.inl none) ^ (K - right_component_sum_witt_vector_valuation_filtration_3 s) = x (.inl none) ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [aeval_monomial_formula_witt_vector_valuation_filtration_3, aeval_monomial_formula_witt_vector_valuation_filtration_3, pad_finsupp_to_total_degree,
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_mapDomain_index (by simp) (fun _ _ _ => pow_add _ _ _)]
    simp only [boolean_component_weight, mul_pow, Finsupp.prod_mul, constant_substitution_product, Sum.elim_inl, Sum.elim_inr]
    rw [← e1, ← e2]
    ring
  simp only [of_level_set_bound, map_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h_nat_degree_bound

private theorem transform_doubles_degree_bound (K : ℕ) {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : main_estimates_and_descent K P) :
    main_estimates_and_descent (2 * K) (of_level_set_bound ω K P) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_), ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hd := (le_totalDegree hs).trans hP.1
    have hlr := component_sums_partition_total s
    rw [pad_finsupp_to_total_degree, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    change (s.sum fun _ e => e) + _ + _ ≤ _
    simp only [id_eq]
    omega
  · have h : polynomial_coefficient_norm (of_level_set_bound ω K P) ≤ polynomial_coefficient_norm P :=
      (coeff_norm_finset_sum_le _ _).trans_eq (by simp only [coeff_norm_monomial]; rfl)
    exact h.trans (hP.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

end iterated_homogenization

theorem mv_poly_evaluation_scaling {γ ι κ ω : Type} (ρ : κ → MvPolynomial (γ ⊕ ι) ℤ) (K : ℕ)
    (hρ : ∀ i, main_estimates_and_descent K (ρ i)) :
    ∃ ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ ω) ℤ, (∀ i, main_estimates_and_descent (2 * K) (ρ' i)) ∧
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R) (c : γ → R) (t : ι → R),
        (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
        ∀ i, eval_split_vars_hom c' x (ρ' i) = (c' none * x (.inl none)) ^ K * eval_split_vars_hom c t (ρ i) :=
  ⟨fun i => of_level_set_bound ω K (ρ i), fun i => transform_doubles_degree_bound K (hρ i),
    fun _ _ c' x c t hc hx i => padded_polynomial_evaluation K (ρ i) (hρ i).1 c' x c t hc hx⟩

end bounded_height_framework.witt_vector_valuation_filtration
