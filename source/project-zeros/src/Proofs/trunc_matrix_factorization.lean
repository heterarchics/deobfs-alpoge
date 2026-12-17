module
public import Proofs.coeff_vector_degree_bound

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
variable {K : Type} [Field K]

theorem surjective_mulvec_from_factorization {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := Submodule.finrank_mono (show LinearMap.ker t.mulVecLin ≤ LinearMap.range s.mulVecLin from h)
  have h3 := LinearMap.finrank_range_le s.mulVecLin
  have h4 := Submodule.finrank_le (LinearMap.range t.mulVecLin)
  simp only [finrank_fintype_fun_eq_card] at h1 h3 h4
  exact (LinearMap.range_eq_top (f := t.mulVecLin)).1 (Submodule.eq_top_of_finrank_eq (by rw [finrank_fintype_fun_eq_card]; omega))

theorem kernel_image_factorization {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [mulVec_mulVec, h₀]
  have h1 := LinearMap.finrank_range_add_finrank_ker t.mulVecLin
  have h2 := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot' (f := s.mulVecLin)).2 hs))
  rw [LinearMap.range_eq_top.2 ht, finrank_top] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h2
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega) ▸ hx : x ∈ LinearMap.range s.mulVecLin)

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem trunc_factorization_via_invertible (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    trunc_times_inverse g q e *ᵥ (matrix_from_poly_coeffs g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [trunc_times_inverse, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e)),
    Matrix.mul_one]

theorem trunc_mulvec_eq_zero_iff {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  constructor
  · intro h j hj
    simpa [trunc, mulVec, dotProduct, Fin.val_inj] using congrFun h ⟨j, hj⟩
  · intro h
    funext i
    show ∑ j, trunc K q e i j * y j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [trunc]
    split_ifs with hij
    · rw [h j (by have := i.2; omega), mul_zero]
    · rw [zero_mul]

theorem invertible_matrix_surjective (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = matrix_from_poly_coeffs g e *ᵥ y :=
  ⟨(matrix_from_poly_coeffs g e)⁻¹ *ᵥ x, by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hg e)), one_mulVec]⟩

theorem degree_bound_of_polynomial_sum (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j))).degree < e := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (monomial_product_degree_lt g j))

private theorem trunc_shift_factorization {m q : ℕ} (y : Fin (m + q) → K) (hy : ∀ j : Fin (m + q), j < q → y j = 0) :
    ∑ i, C (y i) * (matrix_row_to_poly g 0 ^ (i : ℕ) * matrix_row_to_poly g 1 ^ (m + q - 1 - i)) =
      matrix_row_to_poly g 0 ^ q * ∑ j : Fin m, C (y (j.addNat q)) * (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (m - 1 - j)) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (Fin.addNat · q) (fun a b hab => by simpa [Fin.ext_iff] using hab) _ _
    (fun i hi => ?_) fun j => ?_).symm
  · have := i.2
    rw [hy i (by by_contra h; exact hi ⟨⟨i - q, by omega⟩, Fin.ext (by simp; omega)⟩), C_0, zero_mul]
  · simp only [Fin.val_addNat, show m + q - 1 - ((j : ℕ) + q) = m - 1 - j by omega, pow_add]
    ring

theorem annihilator_factorization_existence (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : trunc_times_inverse g q (m + q) *ᵥ polynomial_logarithmic_cost_expression (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = matrix_row_to_poly g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := invertible_matrix_surjective hg (polynomial_logarithmic_cost_expression (m + q) f)
  have hz := (trunc_mulvec_eq_zero_iff (q := q)).1 (by rw [← trunc_factorization_via_invertible hg, ← hy, h])
  exact ⟨_, degree_bound_of_polynomial_sum g _, (injective_charpoly_coeff_vector_truncation hf (degree_bound_of_polynomial_sum g y) (by rw [hy, charpoly_vec_mul_formula])).trans (trunc_shift_factorization y hz)⟩

theorem annihilator_factorization_sufficient (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    trunc_times_inverse g q (m + q) *ᵥ polynomial_logarithmic_cost_expression (m + q) (matrix_row_to_poly g 0 ^ q * u) = 0 := by
  obtain ⟨z, hz⟩ := invertible_matrix_surjective hg (polynomial_logarithmic_cost_expression m u)
  let y : Fin (m + q) → K := fun i => if h : q ≤ (i : ℕ) then z ⟨i - q, by have := i.2; omega⟩ else 0
  have hy : ∀ j : Fin (m + q), j < q → y j = 0 := fun j hj => by simp [y, show ¬ q ≤ (j : ℕ) by omega]
  have key : matrix_row_to_poly g 0 ^ q * u = ∑ i, C (y i) * (matrix_row_to_poly g 0 ^ (i : ℕ) * matrix_row_to_poly g 1 ^ (m + q - 1 - i)) := by
    rw [trunc_shift_factorization y hy, injective_charpoly_coeff_vector_truncation hu (degree_bound_of_polynomial_sum g z) (by rw [hz, charpoly_vec_mul_formula])]
    simp [y]
  rw [key, ← charpoly_vec_mul_formula, trunc_factorization_via_invertible hg, trunc_mulvec_eq_zero_iff]
  exact hy

theorem polynomial_power_nonzero (hg : g.det ≠ 0) : matrix_row_to_poly g 0 ≠ 0 := fun h => hg <| by
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp [matrix_row_to_poly] at h0 h1
  simp [det_fin_two, h0, h1]

theorem polynomial_power_coprime {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (matrix_row_to_poly g 0) (matrix_row_to_poly g' 0) := by
  set c := g' 0 0 * g 0 1 - g 0 0 * g' 0 1 with hc'
  have hc : c ≠ 0 := fun h0 => h (by rw [hc'] at h0; linear_combination -h0)
  refine ⟨C (g' 0 0 / c), C (-g 0 0 / c), ?_⟩
  have e1 := congrArg C (show g' 0 0 / c * g 0 0 + -g 0 0 / c * g' 0 0 = 0 by ring)
  have e2 := congrArg C (show g' 0 0 / c * g 0 1 + -g 0 0 / c * g' 0 1 = 1 by rw [← div_self hc, hc']; ring)
  simp only [map_add, map_mul, map_zero, map_one] at e1 e2
  simp only [matrix_row_to_poly]
  linear_combination X * e1 + e2
end One

section section_ctx_2
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem product_degree_bound_charpoly_coeff_vector_truncation_2 (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, matrix_row_to_poly (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => matrix_entry_polynomial_power_degree_bound _ _ _)

include hg in
theorem product_annihilator_sufficient {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    trunc_times_inverse (g v) (q v) (e + ∑ w, q w) *ᵥ polynomial_logarithmic_cost_expression _ ((∏ w, matrix_row_to_poly (g w) 0 ^ q w) * u) = 0 := by
  have hs : e + ∑ w, q w = (e + ∑ w ∈ Finset.univ.erase v, q w) + q v := by
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  rw [hs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc]
  exact annihilator_factorization_sufficient (hg v) (q v) (product_degree_bound_charpoly_coeff_vector_truncation_4 (product_degree_bound_charpoly_coeff_vector_truncation_2 q v) hu)

include hg in
theorem product_annihilator_factorization (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, trunc_times_inverse (g v) (q v) (e + ∑ w, q w) *ᵥ polynomial_logarithmic_cost_expression _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, matrix_row_to_poly (g w) 0 ^ q w) * u := by
  classical
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · exact ⟨0, by simp, by simp [rational_in_zmultiples_implies_zero]⟩
  have log_height_division_bound : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = matrix_row_to_poly (g v) 0 ^ q v * u := by
    intro v
    have hN : e + ∑ w ∈ Finset.univ.erase v, q w + q v = e + ∑ w, q w := by
      rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    exact annihilator_factorization_existence (hg v) (q := q v) (m := e + ∑ w ∈ Finset.univ.erase v, q w)
      (hN ▸ hf) (hN ▸ h v)
  obtain ⟨u, hu⟩ : (∏ w, matrix_row_to_poly (g w) 0 ^ q w) ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (polynomial_power_coprime (reduced_matrix_construction hvw)).pow)
      fun v => let ⟨u, _, hu⟩ := log_height_division_bound v; ⟨u, hu⟩
  refine ⟨u, ?_, hu⟩
  have hP : ∀ w, matrix_row_to_poly (g w) 0 ^ q w ≠ 0 := fun w => pow_ne_zero _ (polynomial_power_nonzero (hg w))
  have hu0 : u ≠ 0 := by rintro rfl; exact rational_in_zmultiples_implies_zero (by rw [hu, mul_zero])
  have total_coeff_degree : ∀ w, (matrix_row_to_poly (g w) 0).natDegree = if g w 0 0 = 0 then 0 else 1 := fun w => by
    split_ifs with h0 <;> simp [matrix_row_to_poly, h0]
  have hfd : f.natDegree = ∑ w, q w * (matrix_row_to_poly (g w) 0).natDegree + u.natDegree := by
    rw [hu, natDegree_mul (Finset.prod_ne_zero_iff.2 fun w _ => hP w) hu0, natDegree_prod _ _ fun w _ => hP w]
    simp only [natDegree_pow]
  rw [← natDegree_lt_iff_degree_lt hu0]
  have hlt := (natDegree_lt_iff_degree_lt rational_in_zmultiples_implies_zero).2 hf
  by_cases hinf : ∃ v, g v 0 0 = 0
  · obtain ⟨v, boolean_component_weight⟩ := hinf
    obtain ⟨u', hu', h_deriv_eval_eq_one⟩ := log_height_division_bound v
    have h_u_prime_ne_zero : u' ≠ 0 := by rintro rfl; exact rational_in_zmultiples_implies_zero (by rw [h_deriv_eval_eq_one, mul_zero])
    have h1 : f.natDegree = u'.natDegree := by
      simp [h_deriv_eval_eq_one, natDegree_mul (hP v) h_u_prime_ne_zero, total_coeff_degree, boolean_component_weight]
    have h2 := (natDegree_lt_iff_degree_lt h_u_prime_ne_zero).2 hu'
    have h3 : ∑ w, q w * (matrix_row_to_poly (g w) 0).natDegree = ∑ w ∈ Finset.univ.erase v, q w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), total_coeff_degree, if_pos boolean_component_weight, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun w hw => ?_
      have kernel_nonzero_2 : g w 0 0 ≠ 0 := fun h0 => reduced_matrix_construction (Finset.ne_of_mem_erase hw) (by simp [h0, boolean_component_weight])
      rw [total_coeff_degree, if_neg kernel_nonzero_2, mul_one]
    omega
  · push Not at hinf
    have h3 : ∑ w, q w * (matrix_row_to_poly (g w) 0).natDegree = ∑ w, q w :=
      Finset.sum_congr rfl fun w _ => by rw [total_coeff_degree, if_neg (hinf w), mul_one]
    omega
end section_ctx_2

end entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
