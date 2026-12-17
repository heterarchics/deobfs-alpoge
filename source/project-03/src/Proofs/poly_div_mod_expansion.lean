module
public import Proofs.sparse_poly_complexity
public import Proofs.coeff_sum_trace

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace subadditive_monotone_functional

section Division

variable {R : Type} [CommRing R] (ν : subadditive_monotone_functional R)

private theorem nontrivial_of_poly_degree_ge_one {q : R[X]} (hd : 1 ≤ q.natDegree) : Nontrivial R := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  rw [Subsingleton.elim q 0, natDegree_zero] at hd
  omega

private theorem poly_coeff_expansion (p : R[X]) :
    p = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X : R[X]) ^ j := by
  simp only [smul_eq_C_mul]
  exact as_sum_range_C_mul_X_pow p

private theorem mod_distributes_over_sum (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) %ₘ q = ∑ j ∈ s, f j • (X ^ j %ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_modByMonic, smul_modByMonic, ih]

private theorem div_distributes_over_sum (q : R[X]) (f : ℕ → R) (s : Finset ℕ) :
    (∑ j ∈ s, f j • (X : R[X]) ^ j) /ₘ q = ∑ j ∈ s, f j • (X ^ j /ₘ q) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_divByMonic]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_divByMonic, smul_divByMonic, ih]

private theorem mod_expansion_by_coefficients (p q : R[X]) :
    p %ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j %ₘ q) := by
  conv_lhs => rw [poly_coeff_expansion p]
  exact mod_distributes_over_sum q _ _

private theorem div_expansion_by_coefficients (p q : R[X]) :
    p /ₘ q = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (X ^ j /ₘ q) := by
  conv_lhs => rw [poly_coeff_expansion p]
  exact div_distributes_over_sum q _ _

private theorem monomial_div_mod_recurrence {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) (j : ℕ) :
    X ^ (j + 1) /ₘ q = C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) + X * (X ^ j /ₘ q) ∧
      X ^ (j + 1) %ₘ q = X * (X ^ j %ₘ q) - C ((X ^ j %ₘ q).coeff (q.natDegree - 1)) * q := by
  have := nontrivial_of_poly_degree_ge_one hd
  have monic_root_height_bound : X ^ j %ₘ q + q * (X ^ j /ₘ q) = X ^ j := modByMonic_add_div _ q
  have h_fourth_component_3 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
  have hrd : (X ^ j %ₘ q).degree < q.degree := degree_modByMonic_lt _ hq
  refine div_modByMonic_unique _ _ hq ⟨by linear_combination X * monic_root_height_bound, ?_⟩
  rw [h_fourth_component_3, degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases Nat.lt_or_ge m q.natDegree with h | h
  · have hm' : m = q.natDegree - 1 := by omega
    have h1 : m + 1 = q.natDegree := by omega
    rw [h1, hq.coeff_natDegree, hm', mul_one, sub_self]
  · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by rw [h_fourth_component_3]; exact_mod_cast h)),
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 1), mul_zero, sub_zero]

private theorem valuation_bound_monomial_div_mod {q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {e : ℕ}
    (he : ∀ k, ν.size (q.coeff k) ≤ e) (j k : ℕ) :
    ν.size ((X ^ j %ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) ∧
      ν.size ((X ^ j /ₘ q).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
  have := nontrivial_of_poly_degree_ge_one hd
  induction j generalizing k with
  | zero =>
    have h_fourth_component_3 : q.degree = (q.natDegree : WithBot ℕ) := degree_eq_natDegree hq.ne_zero
    have h1 : (1 : R[X]).degree < q.degree := by
      rw [degree_one, h_fourth_component_3]
      exact_mod_cast (by omega : 0 < q.natDegree)
    obtain ⟨log_height_division_bound, infimum_related_value⟩ := div_modByMonic_unique (f := (1 : R[X])) 0 1 hq ⟨by ring, h1⟩
    rw [pow_zero, log_height_division_bound, infimum_related_value, coeff_one, coeff_zero]
    split_ifs <;> simp
  | succ j ih =>
    obtain ⟨log_height_division_bound, infimum_related_value⟩ := monomial_div_mod_recurrence hq hd j
    have hA : 2 ^ (j + 1) * (e + 1) = 2 * (2 ^ j * (e + 1)) := by ring
    have hpos : e + 1 ≤ 2 ^ j * (e + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
    have hc := (ih (q.natDegree - 1)).1
    rw [log_height_division_bound, infimum_related_value, hA]
    constructor
    · rw [coeff_sub, coeff_C_mul]
      have h1 := ν.size_sub_inequality ((X * (X ^ j %ₘ q)).coeff k) ((X ^ j %ₘ q).coeff (q.natDegree - 1) * q.coeff k)
      have h2 := ν.degree_bound_mul_number_field_approximation_and_witt_vectors ((X ^ j %ₘ q).coeff (q.natDegree - 1)) (q.coeff k)
      have h3 := he k
      have h4 : ν.size ((X * (X ^ j %ₘ q)).coeff k) + (e + 1) ≤ 2 ^ j * (e + 1) := by
        cases k with
        | zero => simpa using hpos
        | succ k => rw [coeff_X_mul]; exact (ih k).1
      generalize 2 ^ j * (e + 1) = A at *
      omega
    · cases k with
      | zero =>
        simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]
        generalize 2 ^ j * (e + 1) = A at *
        omega
      | succ k =>
        simp only [coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
        have h5 := (ih k).2
        generalize 2 ^ j * (e + 1) = A at *
        omega

private theorem valuation_bound_poly_div_mod {p q : R[X]} (hq : q.Monic) (hd : 1 ≤ q.natDegree) {a e : ℕ}
    (ha : ∀ k, ν.size (p.coeff k) ≤ a) (he : ∀ k, ν.size (q.coeff k) ≤ e) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) ∧
      ν.size ((p /ₘ q).coeff k) ≤ (p.natDegree + 1) * (a + 2 ^ p.natDegree * (e + 1) + 1) := by
  have hj : ∀ j ∈ Finset.range (p.natDegree + 1), 2 ^ j * (e + 1) ≤ 2 ^ p.natDegree * (e + 1) :=
    fun j hj => Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  constructor
  · rw [mod_expansion_by_coefficients, finsetSum_coeff]
    refine (ν.size_sum_bound (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.degree_bound_mul_number_field_approximation_and_witt_vectors (p.coeff j) ((X ^ j %ₘ q).coeff k)
    have h2 := (valuation_bound_monomial_div_mod ν hq hd he j k).1
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega
  · rw [div_expansion_by_coefficients, finsetSum_coeff]
    refine (ν.size_sum_bound (a := a + 2 ^ p.natDegree * (e + 1)) fun j hj' => ?_).trans (by rw [Finset.card_range])
    rw [coeff_smul, smul_eq_mul]
    have h1 := ν.degree_bound_mul_number_field_approximation_and_witt_vectors (p.coeff j) ((X ^ j /ₘ q).coeff k)
    have h2 := (valuation_bound_monomial_div_mod ν hq hd he j k).2
    have h3 := ha j
    have h4 := hj j hj'
    generalize 2 ^ j * (e + 1) = A at *
    generalize 2 ^ p.natDegree * (e + 1) = B at *
    omega

end Division

variable {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b n m : ℕ} {p q : R[X]}
include hG

private theorem valuation_bound_iterated_growth (hm : q.Monic) (hd : 1 ≤ q.natDegree) (hp : ν.poly_height_instance.size p ≤ G^[i] b)
    (hq : ν.poly_height_instance.size q ≤ G^[i] b) (k : ℕ) :
    ν.size ((p %ₘ q).coeff k) ≤ G^[i + 6] b ∧ ν.size ((p /ₘ q).coeff k) ≤ G^[i + 6] b := by
  have hN : p.natDegree ≤ G^[i] b := ν.natDegree_bounded_by_family hG hp
  have h1 : 1 ≤ G^[i + 1] b := le_trans (by omega) (hG.iterate_G_sum_bound (i + 1) b)
  have h2 : 2 ^ p.natDegree ≤ G^[i + 1] b := hG.two_pow_le_next_iterate hN
  have h3 : G^[i + 1] b + 1 ≤ G^[i + 2] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings le_rfl h1
  have h4 : 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 3] b := hG.dual_scalar_mul_le (hG.up h2 (by omega)) h3
  have h5 : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) ≤ G^[i + 4] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up (le_refl (G^[i + 1] b)) (by omega)) h4
  have reduction_coordinate_height_dichotomy : G^[i + 1] b + 2 ^ p.natDegree * (G^[i + 1] b + 1) + 1 ≤ G^[i + 5] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h5 (hG.up h1 (by omega))
  have h7 : p.natDegree + 1 ≤ G^[i + 5] b := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up hN (by omega)) (hG.up h1 (by omega))
  have hB := hG.dual_scalar_mul_le h7 reduction_coordinate_height_dichotomy
  have hc := valuation_bound_poly_div_mod ν hm hd (fun k => ν.coeff_bound_via_house hG hp k) (fun k => ν.coeff_bound_via_house hG hq k) k
  exact ⟨hc.1.trans hB, hc.2.trans hB⟩

theorem valuation_bound_poly_mod_iterated (hp : ν.poly_height_instance.size p ≤ G^[i] b) (hq : ν.poly_height_instance.size q ≤ G^[i] b) :
    ν.poly_height_instance.size (p %ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.poly_size_bound_from_degree_and_coeffs hG (i := i + 6) ?_
        fun k => (valuation_bound_iterated_growth ν hG hm hd hp hq k).1) (by omega)
      exact hG.up ((natDegree_modByMonic_le p hm).trans (ν.natDegree_bounded_by_family hG hq)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), modByMonic_one]
      exact ν.poly_height_instance.size_zero_le_iterated_bound hG
  · rw [modByMonic_eq_of_not_monic p hm]
    exact hG.up hp (by omega)

theorem size_div_bound (hp : ν.poly_height_instance.size p ≤ G^[i] b) (hq : ν.poly_height_instance.size q ≤ G^[i] b) :
    ν.poly_height_instance.size (p /ₘ q) ≤ G^[i + 8] b := by
  by_cases hm : q.Monic
  · by_cases hd : 1 ≤ q.natDegree
    · refine hG.up (ν.poly_size_bound_from_degree_and_coeffs hG (i := i + 6) ?_
        fun k => (valuation_bound_iterated_growth ν hG hm hd hp hq k).2) (by omega)
      rw [natDegree_divByMonic p hm]
      exact hG.up ((Nat.sub_le _ _).trans (ν.natDegree_bounded_by_family hG hp)) (by omega)
    · rw [eq_one_of_monic_natDegree_zero hm (by omega), divByMonic_one]
      exact hG.up hp (by omega)
  · rw [divByMonic_eq_of_not_monic p hm]
    exact ν.poly_height_instance.size_zero_le_iterated_bound hG

theorem size_of_constructed_element_bound (hn : n ≤ G^[i] b) (hq : ν.poly_height_instance.size q ≤ G^[i] b) (hp : ν.poly_height_instance.size p ≤ G^[i] b) :
    ν.size (coeff_sum_mod_reduce n q p) ≤ G^[i + 13] b := by
  unfold coeff_sum_mod_reduce
  refine hG.up (ν.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (i := i + 12) ?_ fun j hj => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up hn (by omega)
  · have hj' : j ≤ G^[i + 1] b := hG.up ((Finset.mem_range.mp hj).le.trans hn) (by omega)
    have hX : ν.poly_height_instance.size ((X : R[X]) ^ j) ≤ G^[i + 2] b := ν.poly_height_instance.two_pow_q_le_C hG (ν.indeterminate_size_bound hG (i := i)) hj'
    have hpX : ν.poly_height_instance.size (p * X ^ j) ≤ G^[i + 3] b := ν.poly_height_instance.dual_scalar_mul_le hG (hG.up hp (by omega)) hX
    have infimum_related_value := ν.valuation_bound_poly_mod_iterated hG hpX (hG.up hq (by omega))
    exact hG.up (ν.coeff_bound_via_house hG infimum_related_value j) (by omega)

theorem size_of_polynomial_construction_bound {E P : R[X][Y]} (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hE : ν.half_module.size E ≤ G^[i] b)
    (hq : ν.poly_height_instance.size q ≤ G^[i] b) (hP : ν.half_module.size P ≤ G^[i] b) :
    ν.poly_height_instance.size (iterated_coeff_sum n m E q P) ≤ G^[i + 26] b := by
  unfold iterated_coeff_sum
  have h1 : ν.poly_height_instance.size (coeff_sum_mod_reduce n E P) ≤ G^[i + 13] b := ν.poly_height_instance.size_of_constructed_element_bound hG hn hE hP
  have h2 := ν.map_C_size_bound hG h1
  have h3 : ν.half_module.size (q.map C) ≤ G^[i + 1] b := ν.map_C_size_bound hG (hG.up hq (by omega))
  have h4 : ν.half_module.size (C (X : R[X])) ≤ G^[i + 1] b := ν.poly_height_instance.constant_poly_size_bound hG (ν.indeterminate_size_bound hG (i := i) (b := b))
  have h5 := ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG h3 h4
  have reduction_coordinate_height_dichotomy := ν.poly_height_instance.size_of_constructed_element_bound hG (hG.up hm (by omega : i ≤ i + 13)) (hG.up h5 (by omega)) h2
  exact hG.up reduction_coordinate_height_dichotomy (by omega)

end subadditive_monotone_functional

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
