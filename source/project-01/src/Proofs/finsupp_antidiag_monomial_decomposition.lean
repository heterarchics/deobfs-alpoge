module

public import Proofs.jordan_block_gauss_sum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace poly3
open matrix_step_filtration_foundations MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem fin3_sum_eq_n (m : spanning_communicator_condition n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : spanning_communicator_condition n := ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def finsupp_of_fin_function (m : spanning_communicator_condition n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem to_finsupp_apply (m : spanning_communicator_condition n) (i : Fin 3) : finsupp_of_fin_function m i = m.1 i := rfl

theorem to_finsupp_injective : Function.Injective (finsupp_of_fin_function : spanning_communicator_condition n → _) := fun _ _ h =>
  Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

theorem to_finsupp_degree_eq_n (m : spanning_communicator_condition n) : (finsupp_of_fin_function m).degree = n := by
  rw [Finsupp.degree_eq_sum]; exact fin3_sum_eq_n m

theorem perm_sum_eq_n_linear_form_product_coefficients_2 (σ : Equiv.Perm (Fin 3)) (m : spanning_communicator_condition n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  have := fin3_sum_eq_n m
  rwa [← Equiv.sum_comp σ, Fin.sum_univ_three] at this

theorem homogeneous_poly_monomial_expansion_projective_line_submodule_rank {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : spanning_communicator_condition n, monomial (finsupp_of_fin_function m) (f.coeff (finsupp_of_fin_function m)) := by
  ext a
  rw [coeff_sum]
  by_cases ha : a.degree = n
  · let m : spanning_communicator_condition n := mk a (by rw [← ha, Finsupp.degree_eq_sum])
    have hm : finsupp_of_fin_function m = a := Finsupp.ext fun _ => rfl
    rw [Finset.sum_eq_single m (fun m' _ h => ?_) (by simp), hm, coeff_monomial, ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun e => h (to_finsupp_injective (e.trans hm.symm))]
  · rw [hf.coeff_eq_zero ha]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    rw [coeff_monomial, ite_eq_right fun e => ha (by rw [← e, to_finsupp_degree_eq_n])]

def linear_map_preserves_reduction (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def mod_index (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K := ∏ r, linear_map_preserves_reduction g r ^ a r

theorem coeff_of_product_of_linear_forms (g : Matrix (Fin 3) (Fin 3) K) (m m' : spanning_communicator_condition n) :
    matrix_to_mv_poly_matrix g n m m' = (mod_index g m'.1).coeff (finsupp_of_fin_function m) := rfl

theorem linear_form_is_homogeneous_projective_line_submodule_rank_2 (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : (linear_map_preserves_reduction g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X K i).C_mul _

theorem product_of_linear_forms_is_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : spanning_communicator_condition n) : (mod_index g m.1).IsHomogeneous n := by
  have := IsHomogeneous.prod Finset.univ (fun r => linear_map_preserves_reduction g r ^ m.1 r) m.1 fun r _ => by
    simpa using (linear_form_is_homogeneous_projective_line_submodule_rank_2 g r).pow (m.1 r)
  rwa [fin3_sum_eq_n] at this

theorem linear_form_of_single_row {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) : linear_map_preserves_reduction g r = X i := by
  rw [linear_map_preserves_reduction, Finset.sum_eq_single i (fun k _ hk => by simp [h, hk]) (by simp)]
  simp [h]

theorem monomial_product_equals_monomial (m : spanning_communicator_condition n) : (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (finsupp_of_fin_function m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem identity_matrix_coeff_is_one : matrix_to_mv_poly_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  have : ∀ r, linear_map_preserves_reduction (1 : Matrix (Fin 3) (Fin 3) K) r = X r := fun r =>
    linear_form_of_single_row (funext fun i => by simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  simp [coeff_of_product_of_linear_forms, mod_index, this, monomial_product_equals_monomial, coeff_monomial, Matrix.one_apply, to_finsupp_injective.eq_iff, eq_comm]

theorem aeval_linear_form_mul (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : aeval (linear_map_preserves_reduction γ) (linear_map_preserves_reduction g r) = linear_map_preserves_reduction (g * γ) r := by
  simp only [linear_map_preserves_reduction, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    algebraMap_eq, mul_assoc]
  exact Finset.sum_comm

theorem coeff_mul_decomposition (g γ : Matrix (Fin 3) (Fin 3) K) : matrix_to_mv_poly_matrix (g * γ) n = matrix_to_mv_poly_matrix γ n * matrix_to_mv_poly_matrix g n := by
  ext m m'
  have e : mod_index (g * γ) m'.1 = aeval (linear_map_preserves_reduction γ) (mod_index g m'.1) := by simp only [mod_index, map_prod, map_pow, aeval_linear_form_mul]
  rw [coeff_of_product_of_linear_forms, e, homogeneous_poly_monomial_expansion_projective_line_submodule_rank (product_of_linear_forms_is_homogeneous g m'), map_sum, coeff_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (by simp), mul_comm]
  rfl

def up (i : Fin 3) (m : spanning_communicator_condition n) : spanning_communicator_condition (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, fin3_sum_eq_n])

theorem up_component_formula (i : Fin 3) (m : spanning_communicator_condition n) (k : Fin 3) : (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem up_map_injective_on_fin_module (i : Fin 3) : Function.Injective (up i : spanning_communicator_condition n → _) := fun _ _ h =>
  Subtype.ext (add_right_cancel (congrArg Subtype.val h))

theorem up_surjective_onto_divisible {i : Fin 3} {m : spanning_communicator_condition (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hs := fin3_sum_eq_n m
  rw [Fin.sum_univ_three] at hs
  refine ⟨mk (fun k => m.1 k - if k = i then 1 else 0) ?_, Subtype.ext (funext fun k => ?_)⟩
  · rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · rw [up_component_formula]
    by_cases hk : k = i
    · subst hk
      simp only [mk, ite_true]
      omega
    · simp [mk, hk]

theorem coeff_up_reduction {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) (m m' : spanning_communicator_condition n) :
    matrix_to_mv_poly_matrix g (n + 1) (up i m) (up r m') = matrix_to_mv_poly_matrix g n m m' := by
  have e₁ : mod_index g (up r m').1 = X i * mod_index g m'.1 := by
    simp only [mod_index, up_component_formula, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, linear_form_of_single_row h, mul_comm]
  have e₂ : finsupp_of_fin_function (up i m) = Finsupp.single i 1 + finsupp_of_fin_function m := Finsupp.ext fun k => by
    simp [up_component_formula, Finsupp.single_apply, eq_comm, add_comm]
  rw [coeff_of_product_of_linear_forms, coeff_of_product_of_linear_forms, e₁, e₂, coeff_X_mul]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem sum_reduction_via_up {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) {y : spanning_communicator_condition (n + 1) → W}
    (hy : ∀ m, m.1 r = 0 → y m = 0) : H_det_one W (matrix_to_mv_poly_matrix g (n + 1)) y ∘ up i = H_det_one W (matrix_to_mv_poly_matrix g n) (y ∘ up r) := by
  funext m
  rw [Function.comp_apply, mulVec_apply_x, mulVec_apply_x]
  refine (Fintype.sum_of_injective (up r) (up_map_injective_on_fin_module r) _ _ (fun m' hm' => ?_) fun m' => ?_).symm
  · rw [hy m' (by_contra fun h => hm' (up_surjective_onto_divisible h)), smul_zero]
  · rw [coeff_up_reduction h]; rfl

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : spanning_communicator_condition n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    have := r.2
    simp
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_at_sigma_zero : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_at_sigma_one : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_at_sigma_two : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem slice_eq_of_endpoints (σ : Equiv.Perm (Fin 3)) {m m' : spanning_communicator_condition n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have := perm_sum_eq_n_linear_form_product_coefficients_2 σ m
  have := perm_sum_eq_n_linear_form_product_coefficients_2 σ m'
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨k, rfl⟩ := σ.surjective i
  fin_cases k
  exacts [h₀, by simp only [Fin.mk_one]; omega, h₂]

theorem slice_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) : Function.Injective (slice σ hd) :=
  fun r r' h => Fin.ext (by rw [← slice_at_sigma_zero σ hd r, h, slice_at_sigma_zero])

theorem slice_surjective_onto (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : spanning_communicator_condition n} (h : m.1 (σ 2) = n - d) :
    ∃ r, slice σ hd r = m := by
  have := perm_sum_eq_n_linear_form_product_coefficients_2 σ m
  exact ⟨⟨m.1 (σ 0), by omega⟩, slice_eq_of_endpoints σ (slice_at_sigma_zero ..) (by rw [slice_at_sigma_two, h])⟩

open Polynomial in
def map_aeval_to_polynomial (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

theorem coeff_extraction_via_alg_hom (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) (m : spanning_communicator_condition n) :
    ((map_aeval_to_polynomial K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (finsupp_of_fin_function m) := by
  have e : ∀ (a : spanning_communicator_condition n) (c : K), map_aeval_to_polynomial K τ (monomial (finsupp_of_fin_function a) c) =
      Polynomial.monomial (a.1 (τ 2)) (Polynomial.monomial (a.1 (τ 0)) c) := fun a c => by
    rw [map_aeval_to_polynomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp τ, Fin.prod_univ_three]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
  conv_lhs => rw [homogeneous_poly_monomial_expansion_projective_line_submodule_rank hf]
  simp only [map_sum, e, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m (fun a _ h => ?_) (by simp)]
  · simp
  · split_ifs with h₂
    · rw [Polynomial.coeff_monomial, ite_eq_right fun h₀ => h (slice_eq_of_endpoints τ h₀ h₂)]
    · rfl

def submatrix_block_form (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3)) (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem submatrix_block_form.monomial_image_under_block_submatrix (hg : submatrix_block_form g σ τ h) (a : Fin 3 → ℕ) : map_aeval_to_polynomial K τ (mod_index g a) =
    Polynomial.monomial (a (σ 2)) (matrix_row_to_poly h 0 ^ a (σ 0) * matrix_row_to_poly h 1 ^ a (σ 1)) := by
  have e : ∀ r, map_aeval_to_polynomial K τ (linear_map_preserves_reduction g (σ r)) = ![Polynomial.C (matrix_row_to_poly h 0), Polynomial.C (matrix_row_to_poly h 1), Polynomial.X] r := by
    intro r
    have hr : ∀ i, g (σ r) (τ i) = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1] r i := fun i =>
      congrFun (congrFun hg r) i
    rw [linear_map_preserves_reduction, ← Equiv.sum_comp τ, Fin.sum_univ_three, hr, hr, hr]
    fin_cases r <;> simp [map_aeval_to_polynomial, matrix_row_to_poly]
  rw [mod_index, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp [e, ← Polynomial.C_mul_X_pow_eq_monomial]

theorem submatrix_block_form.slice_compatibility_block_matrix (hg : submatrix_block_form g σ τ h) {d : ℕ} (hd : d ≤ n) (y : spanning_communicator_condition n → W) :
    H_det_one W (matrix_to_mv_poly_matrix g n) y ∘ slice τ hd = H_det_one W (left_J_negation h (d + 1)) (y ∘ slice σ hd) := by
  funext r
  have e : ∀ m', matrix_to_mv_poly_matrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (matrix_row_to_poly h 0 ^ m'.1 (σ 0) * matrix_row_to_poly h 1 ^ m'.1 (σ 1)).coeff r else 0 := fun m' => by
    rw [coeff_of_product_of_linear_forms, ← coeff_extraction_via_alg_hom τ (product_of_linear_forms_is_homogeneous g m'), hg.monomial_image_under_block_submatrix, slice_at_sigma_zero, slice_at_sigma_two,
      Polynomial.coeff_monomial]
    split_ifs <;> rfl
  rw [Function.comp_apply, mulVec_apply_x, mulVec_apply_x]
  refine (Fintype.sum_of_injective (slice σ hd) (slice_injective σ hd) _ _ (fun m' hm' => ?_) fun r' => ?_).symm
  · rw [e, ite_eq_right fun h => hm' (slice_surjective_onto σ hd h), zero_smul]
  · rw [e, ite_eq_left (slice_at_sigma_two ..), slice_at_sigma_zero, slice_at_sigma_one]
    rfl

end poly3
end entropy_decomposition_determinant.probabilistic_independence_bounds
