module
public import Proofs.polynomial_division_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R] {X' : Finset ι}
  {δ : MvPolynomial ι R} {h : ι → MvPolynomial ι R} {s : ℕ}

private def reduction_property_gaussian_theta_transformations (X' : Finset ι) (δ : MvPolynomial ι R) (h : ι → MvPolynomial ι R)
    (s k : ℕ) (p : MvPolynomial ι R) : Prop :=
  p.totalDegree ≤ k ∧ ∃ (q₁ : MvPolynomial ι R) (e : ι → MvPolynomial ι R),
    (∀ v ∈ q₁.vars, v ∉ X') ∧ q₁.totalDegree ≤ k * (s + 1) ∧
      (∀ x, (e x).totalDegree ≤ k * (s + 1)) ∧
      δ ^ k * p - q₁ = ∑ x ∈ X', e x * (δ * X x - h x)

private lemma variable_poly_total_degree_le_one (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
  calc (X i : MvPolynomial ι R).totalDegree
      = (monomial (Finsupp.single i 1) (1 : R)).totalDegree := rfl
    _ ≤ (Finsupp.single i 1).sum fun _ e => e := totalDegree_monomial_le _ _
    _ = 1 := by simp [Finsupp.sum_single_index]

private lemma var_vars_singleton {i v : ι} (boolean_component_weight : v ∈ (X i : MvPolynomial ι R).vars) : v = i := by
  classical
  rw [vars_def, Multiset.mem_toFinset] at boolean_component_weight
  exact Multiset.mem_singleton.mp (Multiset.mem_of_le (degrees_X' i) boolean_component_weight)

private lemma reduction_const (hδ : ∀ v ∈ δ.vars, v ∉ X') (h_comp_witness : δ.totalDegree ≤ s) (c : R)
    (k : ℕ) : reduction_property_gaussian_theta_transformations X' δ h s k (C c) := by
  classical
  refine ⟨by simp [totalDegree_C], δ ^ k * C c, 0, ?_, ?_, fun x => by simp, by simp⟩
  · intro v boolean_component_weight
    have hv' := vars_mul (δ ^ k) (C c) boolean_component_weight
    rw [vars_C, Finset.union_empty] at hv'
    exact hδ v (vars_pow δ k hv')
  · calc (δ ^ k * C c).totalDegree ≤ (δ ^ k).totalDegree + (C c).totalDegree :=
          totalDegree_mul _ _
      _ ≤ k * s + 0 := by
          rw [totalDegree_C]
          exact Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_comp_witness)) _
      _ ≤ k * (s + 1) := by nlinarith

private lemma reduction_variable (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_total_degree : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_comp_witness : δ.totalDegree ≤ s) (i : ι) : reduction_property_gaussian_theta_transformations X' δ h s 1 (X i) := by
  classical
  refine ⟨variable_poly_total_degree_le_one i, ?_⟩
  by_cases hi : i ∈ X'
  · refine ⟨h i, fun x => if x = i then 1 else 0, hh i hi, by linarith [h_total_degree i hi], ?_, ?_⟩
    · intro x
      beta_reduce
      split_ifs <;> simp
    · simp [Finset.sum_ite_eq', hi]
  · refine ⟨δ * X i, 0, ?_, ?_, fun x => by simp, by simp⟩
    · intro v boolean_component_weight
      rcases Finset.mem_union.mp (vars_mul _ _ boolean_component_weight) with boolean_component_weight | boolean_component_weight
      · exact hδ v boolean_component_weight
      · rw [var_vars_singleton boolean_component_weight]
        exact hi
    · calc (δ * X i).totalDegree ≤ δ.totalDegree + (X i).totalDegree := totalDegree_mul _ _
        _ ≤ 1 * (s + 1) := by linarith [variable_poly_total_degree_le_one (R := R) i]

private lemma reduction_zero_gaussian_theta_transformations (k : ℕ) : reduction_property_gaussian_theta_transformations X' δ h s k 0 :=
  ⟨by simp, 0, 0, by simp, by simp, fun x => by simp, by simp⟩

private lemma reduction_add_gaussian_theta_transformations {k : ℕ} {p p' : MvPolynomial ι R}
    (hp : reduction_property_gaussian_theta_transformations X' δ h s k p) (hp' : reduction_property_gaussian_theta_transformations X' δ h s k p') :
    reduction_property_gaussian_theta_transformations X' δ h s k (p + p') := by
  classical
  obtain ⟨hpk, q₁, e, boolean_component_weight, hq, he, heq⟩ := hp
  obtain ⟨hp'_decomp, q₁', e', hv', hq', coroot_commutes_with_other_e, heq'⟩ := hp'
  refine ⟨(totalDegree_add p p').trans (max_le hpk hp'_decomp), q₁ + q₁', fun x => e x + e' x, ?_,
    (totalDegree_add _ _).trans (max_le hq hq'),
    fun x => (totalDegree_add _ _).trans (max_le (he x) (coroot_commutes_with_other_e x)), ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv'') with hv'' | hv''
    exacts [boolean_component_weight v hv'', hv' v hv'']
  · beta_reduce
    simp only [add_mul, Finset.sum_add_distrib, ← heq, ← heq']
    ring

private lemma pred_mul_closed (h_comp_witness : δ.totalDegree ≤ s) {k l : ℕ} {p p' : MvPolynomial ι R}
    (hp : reduction_property_gaussian_theta_transformations X' δ h s k p) (hp' : reduction_property_gaussian_theta_transformations X' δ h s l p') :
    reduction_property_gaussian_theta_transformations X' δ h s (k + l) (p * p') := by
  classical
  obtain ⟨hpk, q₁, e, boolean_component_weight, hq, he, heq⟩ := hp
  obtain ⟨intertwining_structured_decomposition_partition_3, q₁', e', hv', hq', coroot_commutes_with_other_e, heq'⟩ := hp'
  have hB : (δ ^ l * p').totalDegree ≤ l * s + l :=
    (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ h_comp_witness)) intertwining_structured_decomposition_partition_3)
  refine ⟨(totalDegree_mul p p').trans (add_le_add hpk intertwining_structured_decomposition_partition_3), q₁ * q₁',
    fun x => e x * (δ ^ l * p') + q₁ * e' x, ?_, ?_, ?_, ?_⟩
  · intro v hv''
    rcases Finset.mem_union.mp (vars_mul _ _ hv'') with hv'' | hv''
    exacts [boolean_component_weight v hv'', hv' v hv'']
  · calc (q₁ * q₁').totalDegree ≤ q₁.totalDegree + q₁'.totalDegree := totalDegree_mul _ _
      _ ≤ (k + l) * (s + 1) := by nlinarith
  · intro x
    beta_reduce
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · calc (e x * (δ ^ l * p')).totalDegree
          ≤ (e x).totalDegree + (δ ^ l * p').totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [he x]
    · calc (q₁ * e' x).totalDegree ≤ q₁.totalDegree + (e' x).totalDegree := totalDegree_mul _ _
        _ ≤ (k + l) * (s + 1) := by nlinarith [coroot_commutes_with_other_e x]
  · beta_reduce
    have hsplit : ∑ x ∈ X', (e x * (δ ^ l * p') + q₁ * e' x) * (δ * X x - h x) =
        (∑ x ∈ X', e x * (δ * X x - h x)) * (δ ^ l * p') +
          q₁ * ∑ x ∈ X', e' x * (δ * X x - h x) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, ← heq, ← heq']
    ring

private lemma pred_pow_variable (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_total_degree : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_comp_witness : δ.totalDegree ≤ s) (i : ι) (n : ℕ) : reduction_property_gaussian_theta_transformations X' δ h s n (X i ^ n) := by
  induction n with
  | zero => simpa using reduction_const (h := h) hδ h_comp_witness (1 : R) 0
  | succ n ih =>
    rw [pow_succ]
    exact pred_mul_closed h_comp_witness ih (reduction_variable hδ hh h_total_degree h_comp_witness i)

private lemma pred_product_powers (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_total_degree : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_comp_witness : δ.totalDegree ≤ s) (n : ι → ℕ) (S : Finset ι) :
    reduction_property_gaussian_theta_transformations X' δ h s (∑ i ∈ S, n i) (∏ i ∈ S, X i ^ n i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using reduction_const (h := h) hδ h_comp_witness (1 : R) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact pred_mul_closed h_comp_witness (pred_pow_variable hδ hh h_total_degree h_comp_witness i (n i)) ih

private lemma pred_monomial (hδ : ∀ v ∈ δ.vars, v ∉ X')
    (hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X') (h_total_degree : ∀ x ∈ X', (h x).totalDegree ≤ s)
    (h_comp_witness : δ.totalDegree ≤ s) {m : ℕ} (a : ι →₀ ℕ) (c : R)
    (ha : (a.sum fun _ e => e) ≤ m) : reduction_property_gaussian_theta_transformations X' δ h s m (monomial a c) := by
  have hD : ∑ i ∈ a.support, a i ≤ m := ha
  have hmul := pred_mul_closed h_comp_witness (reduction_const hδ h_comp_witness c (m - ∑ i ∈ a.support, a i))
    (pred_product_powers hδ hh h_total_degree h_comp_witness a a.support)
  rw [Nat.sub_add_cancel hD] at hmul
  rw [monomial_eq]
  exact hmul

theorem multivariate_division_by_delta_decomposition : multivariate_division_by_delta_property := by
  intro ι _ R _ X' δ h s hδ hh h_comp_witness h_total_degree q
  have key : reduction_property_gaussian_theta_transformations X' δ h s q.totalDegree (∑ v ∈ q.support, monomial v (q.coeff v)) :=
    Finset.sum_induction _ (reduction_property_gaussian_theta_transformations X' δ h s q.totalDegree)
      (fun _ _ => reduction_add_gaussian_theta_transformations) (reduction_zero_gaussian_theta_transformations _)
      fun v boolean_component_weight => pred_monomial hδ hh h_total_degree h_comp_witness v _ (le_totalDegree boolean_component_weight)
  rw [← q.as_sum] at key
  obtain ⟨-, q₁, e, boolean_component_weight, hq, he, heq⟩ := key
  exact ⟨q₁, e, boolean_component_weight, hq, fun x => (he x).trans (Nat.mul_le_mul_right _ (Nat.le_succ _)), heq⟩

end bounded_height_framework.gaussian_theta_transformations
