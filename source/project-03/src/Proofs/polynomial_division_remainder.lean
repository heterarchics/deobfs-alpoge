module
public import Proofs.polynomial_division_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

variable {ι : Type} {R : Type} [CommRing R]

private def division_remainder_property_gaussian_theta_transformations (y : ι) (a G : MvPolynomial ι R) (d k B : ℕ) (V : Finset ι)
    (q : MvPolynomial ι R) : Prop :=
  ∃ Q r : MvPolynomial ι R, a ^ k * q = Q * G + r ∧ r.degreeOf y < d ∧
    Q.totalDegree ≤ B ∧ r.totalDegree ≤ B ∧ Q.vars ⊆ V ∧ r.vars ⊆ V

private theorem finsupp_degree_eq_sum_gaussian_theta_transformations (m : ι →₀ ℕ) : m.degree = m.sum fun _ e => e := rfl

private theorem division_property_zero_polynomial {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} (hd : 0 < d) : division_remainder_property_gaussian_theta_transformations y a G d k B V 0 :=
  ⟨0, 0, by simp, by simpa using hd, by simp, by simp, by simp, by simp⟩

private theorem division_remainder_property_gaussian_theta_transformations.add {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} {p q : MvPolynomial ι R} (hp : division_remainder_property_gaussian_theta_transformations y a G d k B V p)
    (hq : division_remainder_property_gaussian_theta_transformations y a G d k B V q) :
    division_remainder_property_gaussian_theta_transformations y a G d k B V (p + q) := by
  classical
  obtain ⟨Q₁, r₁, e₁, h₁, hQ₁, hr₁, h_factor_bound_2, h_extra_20⟩ := hp
  obtain ⟨Q₂, r₂, e₂, h₂, hQ₂, hr₂, h_r2_bound, h_last_component_2⟩ := hq
  refine ⟨Q₁ + Q₂, r₁ + r₂, by rw [mul_add, e₁, e₂]; ring, ?_, ?_, ?_, ?_, ?_⟩
  · exact (degreeOf_add_le y r₁ r₂).trans_lt (max_lt h₁ h₂)
  · exact (totalDegree_add Q₁ Q₂).trans (max_le hQ₁ hQ₂)
  · exact (totalDegree_add r₁ r₂).trans (max_le hr₁ hr₂)
  · exact (vars_add_subset Q₁ Q₂).trans (Finset.union_subset h_factor_bound_2 h_r2_bound)
  · exact (vars_add_subset r₁ r₂).trans (Finset.union_subset h_extra_20 h_last_component_2)

private theorem division_property_of_monomials {y : ι} {a G : MvPolynomial ι R} {d k B : ℕ}
    {V : Finset ι} (hd : 0 < d) (q : MvPolynomial ι R)
    (h : ∀ m ∈ q.support, division_remainder_property_gaussian_theta_transformations y a G d k B V (monomial m (q.coeff m))) :
    division_remainder_property_gaussian_theta_transformations y a G d k B V q := by
  rw [← support_sum_monomial_coeff q]
  exact Finset.sum_induction _ (division_remainder_property_gaussian_theta_transformations y a G d k B V)
    (fun _ _ => division_remainder_property_gaussian_theta_transformations.add) (division_property_zero_polynomial hd) h

private theorem degree_of_power_without_var {y : ι} {a : MvPolynomial ι R}
    (ha : ∀ v ∈ a.vars, v ≠ y) (k : ℕ) : (a ^ k).degreeOf y = 0 := by
  by_contra h
  exact ha y (vars_pow a k (mem_vars_iff_degreeOf_ne_zero.mpr h)) rfl

private theorem monomial_vars_subset_support (m : ι →₀ ℕ) (c : R) :
    (monomial m c).vars ⊆ m.support := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [vars_monomial hc]

private theorem monomial_degree_of_le_exponent (y : ι) (m : ι →₀ ℕ) (c : R) :
    (monomial m c).degreeOf y ≤ m y := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [degreeOf_monomial_eq _ _ hc]

private theorem monomial_total_degree_le_degree (m : ι →₀ ℕ) (c : R) :
    (monomial m c).totalDegree ≤ m.degree :=
  (totalDegree_monomial_le m c).trans_eq rfl

private theorem division_property_monomial {y : ι} {a G : MvPolynomial ι R}
    {d k B s : ℕ} {V : Finset ι} (ha : ∀ v ∈ a.vars, v ≠ y) (map_4 : a.totalDegree ≤ s)
    (vars_subset_v : a.vars ⊆ V) (m : ι →₀ ℕ) (c : R) (hm : m y < d) (hB : m.degree + k * s ≤ B)
    (h_support_subset_3 : m.support ⊆ V) : division_remainder_property_gaussian_theta_transformations y a G d k B V (monomial m c) := by
  classical
  refine ⟨0, a ^ k * monomial m c, by ring, ?_, by simp, ?_, by simp, ?_⟩
  · have h₁ := degreeOf_mul_le y (a ^ k) (monomial m c)
    have h₂ := monomial_degree_of_le_exponent y m c
    rw [degree_of_power_without_var ha] at h₁
    omega
  · have h₁ := totalDegree_mul (a ^ k) (monomial m c)
    have h₂ := (totalDegree_pow a k).trans (Nat.mul_le_mul_left k map_4)
    have h₃ := monomial_total_degree_le_degree m c
    omega
  · exact (vars_mul _ _).trans (Finset.union_subset ((vars_pow a k).trans vars_subset_v)
      ((monomial_vars_subset_support m c).trans h_support_subset_3))

private theorem inductive_step_for_monomial {y : ι}
    {a R₀ : MvPolynomial ι R} {d k B s : ℕ} {V : Finset ι} (map_4 : a.totalDegree ≤ s)
    (vars_subset_v : a.vars ⊆ V) (hR : R₀.degreeOf y < d) (hRs : R₀.totalDegree ≤ s)
    (h_vars_subset : R₀.vars ⊆ V)
    (ih : ∀ q : MvPolynomial ι R, q.degreeOf y < d + k → q.totalDegree + k * s ≤ B →
      q.vars ⊆ V → division_remainder_property_gaussian_theta_transformations y a (a * X y ^ d + R₀) d k B V q)
    (m : ι →₀ ℕ) (c : R) (hdm : d ≤ m y) (hm : m y < d + (k + 1))
    (hB : m.degree + (k + 1) * s ≤ B) (h_support_subset_3 : m.support ⊆ V) :
    division_remainder_property_gaussian_theta_transformations y a (a * X y ^ d + R₀) d (k + 1) B V (monomial m c) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + Finsupp.single y d :=
    ⟨m - Finsupp.single y d, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hdm)).symm⟩
  have hy : (n + Finsupp.single y d) y = n y + d := by simp
  have total_coeff_degree : (n + Finsupp.single y d).degree = n.degree + d := by simp
  rw [hy] at hm
  rw [total_coeff_degree] at hB
  have h_support_subset_6 : n.support ⊆ V := fun i hi => h_support_subset_3 (by
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at hi ⊢
    omega)
  have homomorphism_lift_via_surjection : (k + 1) * s = k * s + s := add_one_mul k s
  have hsplit : monomial (n + Finsupp.single y d) c = monomial n c * X y ^ d := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hneg : monomial n (-c) = -monomial n c := map_neg _ c
  obtain ⟨Q, r, e, hr, hQ, h_ih_result_2, term_dkuqtr, vr⟩ := ih (monomial n (-c) * R₀) (by
      have h₁ := degreeOf_mul_le y (monomial n (-c)) R₀
      have h₂ := monomial_degree_of_le_exponent y n (-c)
      omega) (by
      have h₁ := totalDegree_mul (monomial n (-c)) R₀
      have h₂ := monomial_total_degree_le_degree n (-c)
      omega)
    ((vars_mul _ _).trans (Finset.union_subset
      ((monomial_vars_subset_support n _).trans h_support_subset_6) h_vars_subset))
  refine ⟨a ^ k * monomial n c + Q, r, ?_, hr, ?_, h_ih_result_2, ?_, vr⟩
  · rw [hsplit]
    rw [hneg] at e
    linear_combination e
  · have h₁ := totalDegree_add (a ^ k * monomial n c) Q
    have h₂ := totalDegree_mul (a ^ k) (monomial n c)
    have h₃ := (totalDegree_pow a k).trans (Nat.mul_le_mul_left k map_4)
    have h₄ := monomial_total_degree_le_degree n c
    omega
  · exact (vars_add_subset _ _).trans (Finset.union_subset ((vars_mul _ _).trans
      (Finset.union_subset ((vars_pow a k).trans vars_subset_v)
        ((monomial_vars_subset_support n c).trans h_support_subset_6))) term_dkuqtr)

private theorem induction_on_degree_of_y {y : ι} {a R₀ : MvPolynomial ι R} {d s : ℕ}
    {V : Finset ι} (hd : 0 < d) (ha : ∀ v ∈ a.vars, v ≠ y) (map_4 : a.totalDegree ≤ s)
    (vars_subset_v : a.vars ⊆ V) (hR : R₀.degreeOf y < d) (hRs : R₀.totalDegree ≤ s)
    (h_vars_subset : R₀.vars ⊆ V) (k B : ℕ) (q : MvPolynomial ι R) (hq : q.degreeOf y < d + k)
    (hB : q.totalDegree + k * s ≤ B) (hV : q.vars ⊆ V) :
    division_remainder_property_gaussian_theta_transformations y a (a * X y ^ d + R₀) d k B V q := by
  induction k generalizing q with
  | zero => exact ⟨0, q, by simp, by simpa using hq, by simp, by simpa using hB, by simp, hV⟩
  | succ k ih =>
    refine division_property_of_monomials hd q fun m hm => ?_
    have monomial_degree_lt : m y < d + (k + 1) := (monomial_le_degreeOf y hm).trans_lt hq
    have h_degree_bound_18 : m.degree + (k + 1) * s ≤ B := by
      have := le_totalDegree hm
      rw [← finsupp_degree_eq_sum_gaussian_theta_transformations] at this
      omega
    have h_support_subset_3 : m.support ⊆ V := fun i hi => hV ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)
    rcases lt_or_ge (m y) d with h | h
    · exact division_property_monomial ha map_4 vars_subset_v m _ h h_degree_bound_18 h_support_subset_3
    · exact inductive_step_for_monomial map_4 vars_subset_v hR hRs h_vars_subset ih m _ h monomial_degree_lt h_degree_bound_18 h_support_subset_3

theorem main_result_2 : univariate_division_by_monic_property := by
  intro ι _ R _ y a R₀ d s hR ha map_4 h_q_2 q
  have hd : 0 < d := (Nat.zero_le _).trans_lt hR
  by_cases ha0 : a = 0
  · exact ⟨0, 0, by simp [ha0], by simpa using hd, by simp, by simp, by simp, by simp⟩
  have hcoeff : ∀ n : ι →₀ ℕ, (a * X y ^ d + R₀).coeff n =
      (if Finsupp.single y d ≤ n then a.coeff (n - Finsupp.single y d) else 0) +
        R₀.coeff n := by
    intro n
    have hsum : (a * X y ^ d + R₀).coeff n = (a * X y ^ d).coeff n + R₀.coeff n := by simp
    rw [hsum, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs <;> simp
  have support_subset_2 : R₀.support ⊆ (a * X y ^ d + R₀).support := by
    intro n hn
    have hny := (monomial_le_degreeOf y hn).trans_lt hR
    have hle : ¬ Finsupp.single y d ≤ n := fun h => by
      have := Finsupp.single_le_iff.mp h
      omega
    rw [mem_support_iff] at hn ⊢
    rw [hcoeff]
    simpa [hle] using hn
  have haG : ∀ n ∈ a.support, n + Finsupp.single y d ∈ (a * X y ^ d + R₀).support := by
    intro n hn
    have r_nonneg : R₀.coeff (n + Finsupp.single y d) = 0 :=
      notMem_support_iff.mp (notMem_support_of_degreeOf_lt y (by simp; omega))
    rw [mem_support_iff] at hn ⊢
    rw [hcoeff, r_nonneg, add_zero, ite_eq_left_of_eq_true _ _ (eq_true le_add_self),
      add_tsub_cancel_right]
    exact hn
  have vars_subset_v : a.vars ⊆ (a * X y ^ d + R₀).vars := by
    intro i hi
    obtain ⟨n, hn, opaque_X_property_from_group_data⟩ := (mem_vars_iff_mem_support i).mp hi
    refine (mem_vars_iff_mem_support i).mpr ⟨_, haG n hn, ?_⟩
    simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at opaque_X_property_from_group_data ⊢
    omega
  have h_vars_subset : R₀.vars ⊆ (a * X y ^ d + R₀).vars := by
    intro i hi
    obtain ⟨n, hn, opaque_X_property_from_group_data⟩ := (mem_vars_iff_mem_support i).mp hi
    exact (mem_vars_iff_mem_support i).mpr ⟨n, support_subset_2 hn, opaque_X_property_from_group_data⟩
  have hRs : R₀.totalDegree ≤ s := (totalDegree_le_of_support_subset support_subset_2).trans h_q_2
  have hq : q.degreeOf y < d + (q.totalDegree + 1) := by
    have : q.degreeOf y ≤ q.totalDegree := degreeOf_le_iff.mpr fun m hm =>
      (Finsupp.le_degree y m).trans ((finsupp_degree_eq_sum_gaussian_theta_transformations m).trans_le (le_totalDegree hm))
    omega
  have hB : q.totalDegree + (q.totalDegree + 1) * s ≤ (q.totalDegree + 1) * (s + 1) := by
    rw [Nat.mul_succ]
    omega
  obtain ⟨Q, r, e, hr, hQ, h_ih_result_2, term_dkuqtr, vr⟩ := induction_on_degree_of_y
    (V := q.vars ∪ (a * X y ^ d + R₀).vars) hd ha map_4
    (vars_subset_v.trans Finset.subset_union_right) hR hRs (h_vars_subset.trans Finset.subset_union_right)
    (q.totalDegree + 1) _ q hq hB Finset.subset_union_left
  exact ⟨Q, r, e, hr, hQ, h_ih_result_2, fun v boolean_component_weight => Finset.mem_union.mp (term_dkuqtr boolean_component_weight),
    fun v boolean_component_weight => Finset.mem_union.mp (vr boolean_component_weight)⟩

end bounded_height_framework.gaussian_theta_transformations
