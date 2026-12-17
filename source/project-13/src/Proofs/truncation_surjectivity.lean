module

public import Proofs.coeff_vector_poly_degree

@[expose] public section

open Polynomial Matrix Module
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
variable {K : Type} [Field K]

theorem surjective_mulvec_from_rank_bound {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h : ∀ x, t *ᵥ x = 0 → ∃ y, s *ᵥ y = x) (hc : Fintype.card ι + Fintype.card μ ≤ Fintype.card κ) :
    Function.Surjective t.mulVec := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂ : finrank K (LinearMap.ker t.mulVecLin) ≤ finrank K (LinearMap.range s.mulVecLin) :=
    Submodule.finrank_mono fun x hx => h x hx
  have h₃ := s.mulVecLin.finrank_range_le
  have h₄ := (LinearMap.range t.mulVecLin).finrank_le
  rw [finrank_fintype_fun_eq_card] at h₁ h₃ h₄
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range t.mulVecLin) ?_)
  rw [finrank_fintype_fun_eq_card]
  omega

theorem factorization_from_exact_sequence {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix κ ι K} {t : Matrix μ κ K}
    (h₀ : t * s = 0) (hs : ∀ y, s *ᵥ y = 0 → y = 0) (ht : Function.Surjective t.mulVec)
    (hc : Fintype.card κ ≤ Fintype.card ι + Fintype.card μ) (x : κ → K) (hx : t *ᵥ x = 0) : ∃ y, s *ᵥ y = x := by
  have h₁ := t.mulVecLin.finrank_range_add_finrank_ker
  have h₂ := s.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 ht, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at h₁
  rw [LinearMap.ker_eq_bot'.2 hs, finrank_bot, finrank_fintype_fun_eq_card] at h₂
  have hle : LinearMap.range s.mulVecLin ≤ LinearMap.ker t.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    change t *ᵥ (s *ᵥ y) = 0
    rw [mulVec_mulVec, h₀, zero_mulVec]
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).ge hx

section One
variable {g : Matrix (Fin 2) (Fin 2) K}

theorem trunc_composition_identity (hg : g.det ≠ 0) (q : ℕ) {e : ℕ} (y : Fin e → K) :
    truncated_inverse_product g q e *ᵥ (matrix_to_companion_matrix g e *ᵥ y) = trunc K q e *ᵥ y := by
  rw [truncated_inverse_product, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (charpoly_det_nonzero hg e).isUnit, Matrix.mul_one]

theorem trunc_kernel_characterization {q e : ℕ} {y : Fin e → K} : trunc K q e *ᵥ y = 0 ↔ ∀ j : Fin e, j < q → y j = 0 := by
  simp only [funext_iff, mulVec, dotProduct, trunc, ite_mul, one_mul, zero_mul, Pi.zero_apply]
  constructor
  · intro h j hj
    simpa [Fin.val_inj] using h ⟨j, hj⟩
  · exact fun h i => Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun hij => h j (hij ▸ i.2)

theorem surjective_charpoly_coeff_vector_truncation (hg : g.det ≠ 0) {e : ℕ} (x : Fin e → K) : ∃ y, x = matrix_to_companion_matrix g e *ᵥ y :=
  ⟨(matrix_to_companion_matrix g e)⁻¹ *ᵥ x, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (charpoly_det_nonzero hg e).isUnit, one_mulVec]⟩

theorem degree_bound_polynomial_sum (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (y : Fin e → K) :
    (∑ j, C (y j) * (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j))).degree < e := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun j _ => ?_)
  exact product_degree_bound_charpoly_coeff_vector_truncation_3 (m := 0) (natDegree_C (y j)).le (mixed_power_degree_bound g j)

theorem divisibility_from_truncation_vanishing (hg : g.det ≠ 0) {q m : ℕ} {f : K[X]} (hf : f.degree < (m + q : ℕ))
    (h : truncated_inverse_product g q (m + q) *ᵥ dual_coefficient_eval (m + q) f = 0) : ∃ u : K[X], u.degree < m ∧ f = matrix_row_to_poly g 0 ^ q * u := by
  obtain ⟨y, hy⟩ := surjective_charpoly_coeff_vector_truncation hg (dual_coefficient_eval (m + q) f)
  rw [hy, trunc_composition_identity hg, trunc_kernel_characterization] at h
  rw [charpoly_vec_mul_formula] at hy
  refine ⟨_, degree_bound_polynomial_sum g fun j : Fin m => y (Fin.addNat j q), ?_⟩
  rw [coeff_vector_injective hf (degree_bound_polynomial_sum g y) hy, Finset.mul_sum, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.map (Fin.addNatEmb q))), Finset.sum_map]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.addNatEmb_apply, Fin.val_addNat, show m + q - 1 - (j + q) = m - 1 - j by omega]
    ring
  · intro j _ hj
    rw [h j, map_zero, zero_mul]
    by_contra hq
    exact hj (Finset.mem_map.2 ⟨⟨j - q, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)

theorem truncation_annihilates_low_degree_multiple (hg : g.det ≠ 0) (q : ℕ) {m : ℕ} {u : K[X]} (hu : u.degree < m) :
    truncated_inverse_product g q (m + q) *ᵥ dual_coefficient_eval (m + q) (matrix_row_to_poly g 0 ^ q * u) = 0 := by
  obtain ⟨y, hy⟩ := surjective_charpoly_coeff_vector_truncation hg (dual_coefficient_eval m u)
  rw [charpoly_vec_mul_formula] at hy
  rw [coeff_vector_injective hu (degree_bound_polynomial_sum g y) hy, Finset.mul_sum]
  have : dual_coefficient_eval (m + q) (∑ j : Fin m, matrix_row_to_poly g 0 ^ q * (C (y j) * (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (m - 1 - j)))) =
      ∑ j : Fin m, matrix_to_companion_matrix g (m + q) *ᵥ Pi.single (Fin.addNat j q) (y j) := by
    funext i
    rw [dual_coefficient_eval, finsetSum_coeff, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, coeff_C_mul, ← mul_assoc, ← pow_add, add_comm q, mulVec_single, Pi.smul_apply]
    simp [matrix_to_companion_matrix, show m + q - 1 - (j + q) = m - 1 - j by omega, mul_comm]
  rw [this, mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [trunc_composition_identity hg, trunc_kernel_characterization]
  exact fun i hi => Pi.single_eq_of_ne (fun h => by simp [h] at hi) _

theorem g_zero_zero_nonzero (hg : g.det ≠ 0) : matrix_row_to_poly g 0 ≠ 0 := fun h => by
  have h₀ := congrArg (coeff · 0) h
  have h₁ := congrArg (coeff · 1) h
  simp [matrix_row_to_poly] at h₀ h₁
  simp [det_fin_two, h₀, h₁] at hg

theorem coprime_from_determinant_condition {g' : Matrix (Fin 2) (Fin 2) K} (h : g 0 0 * g' 0 1 ≠ g 0 1 * g' 0 0) :
    IsCoprime (matrix_row_to_poly g 0) (matrix_row_to_poly g' 0) := by
  have hc := inv_mul_cancel₀ (sub_ne_zero.2 h)
  refine ⟨-C ((g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * g' 0 0), C ((g 0 0 * g' 0 1 - g 0 1 * g' 0 0)⁻¹ * g 0 0), ?_⟩
  rw [← C_1, ← hc]
  simp only [matrix_row_to_poly, map_mul, map_sub]
  ring
end One

section section_ctx
variable {k : ℕ} {g : Fin k → Matrix (Fin 2) (Fin 2) K} (hg : ∀ v, (g v).det ≠ 0) (q : Fin k → ℕ)

theorem product_degree_bound_charpoly_coeff_vector_truncation_2 (v : Fin k) :
    (∏ w ∈ Finset.univ.erase v, matrix_row_to_poly (g w) 0 ^ q w).natDegree ≤ ∑ w ∈ Finset.univ.erase v, q w :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => matrix_entry_power_degree_bound _ _ _)

include hg in
theorem vanishing_of_scaled_polynomial {e : ℕ} {u : K[X]} (hu : u.degree < e) (v : Fin k) :
    truncated_inverse_product (g v) (q v) (e + ∑ w, q w) *ᵥ dual_coefficient_eval _ ((∏ w, matrix_row_to_poly (g w) 0 ^ q w) * u) = 0 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc,
    mul_assoc]
  exact truncation_annihilates_low_degree_multiple (hg v) _ (product_degree_bound_charpoly_coeff_vector_truncation_3 (product_degree_bound_charpoly_coeff_vector_truncation_2 q v) hu)

include hg in
theorem factorization_from_vanishing (reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < (e + ∑ w, q w : ℕ)) (h : ∀ v, truncated_inverse_product (g v) (q v) (e + ∑ w, q w) *ᵥ dual_coefficient_eval _ f = 0) :
    ∃ u : K[X], u.degree < e ∧ f = (∏ w, matrix_row_to_poly (g w) 0 ^ q w) * u := by
  have boolean_component_weight : ∀ v, ∃ u : K[X], u.degree < (e + ∑ w ∈ Finset.univ.erase v, q w : ℕ) ∧ f = matrix_row_to_poly (g v) 0 ^ q v * u := by
    intro v
    have h' := h v
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ← add_assoc] at h' hf
    exact divisibility_from_truncation_vanishing (hg v) hf h'
  obtain ⟨u, rfl⟩ : ∏ w, matrix_row_to_poly (g w) 0 ^ q w ∣ f :=
    Fintype.prod_dvd_of_coprime (fun v w hvw => (coprime_from_determinant_condition (reduced_matrix_construction hvw)).pow) fun v =>
      let ⟨u, _, hu⟩ := boolean_component_weight v; ⟨u, hu⟩
  refine ⟨u, ?_, rfl⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hP : ∀ s : Finset (Fin k), (∀ w ∈ s, g w 0 0 ≠ 0) → (∏ w ∈ s, matrix_row_to_poly (g w) 0 ^ q w).degree = (∑ w ∈ s, q w : ℕ) :=
    fun s hs => by
      rw [degree_prod, Nat.cast_sum]
      exact Finset.sum_congr rfl fun w hw => by rw [degree_pow, matrix_row_to_poly, degree_linear (hs w hw)]; simp
  have key : ∀ n : ℕ, (n : WithBot ℕ) + u.degree < (e + n : ℕ) → u.degree < e := fun n hn => by
    rw [degree_eq_natDegree hu] at hn ⊢
    norm_cast at hn ⊢
    omega
  by_cases h₀ : ∀ v, g v 0 0 ≠ 0
  · rw [degree_mul, hP _ fun w _ => h₀ w] at hf
    exact key _ hf
  · obtain ⟨v, hv₀⟩ : ∃ v, g v 0 0 = 0 := by simpa using h₀
    obtain ⟨u', hu', e'⟩ := boolean_component_weight v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), mul_assoc] at e'
    rw [← mul_left_cancel₀ (pow_ne_zero _ (g_zero_zero_nonzero (hg v))) e', degree_mul,
      hP _ fun w hw hw₀ => reduced_matrix_construction (Finset.ne_of_mem_erase hw) (by rw [hv₀, hw₀, zero_mul, mul_zero])] at hu'
    exact key _ hu'
end section_ctx

end entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation
