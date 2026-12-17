module

public import Proofs.jordan_block_expansion

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace poly3
open matrix_step_filtration_foundations MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem fin3_sum_eq_n (m : spanning_communicator_condition n) : ∑ i, m.1 i = n := (Finset.mem_piAntidiag.1 m.2).1

def mk (a : Fin 3 → ℕ) (h : ∑ i, a i = n) : spanning_communicator_condition n :=
  ⟨a, Finset.mem_piAntidiag.2 ⟨h, fun _ _ => Finset.mem_univ _⟩⟩

def finsupp_of_fin_function (m : spanning_communicator_condition n) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm m.1

@[simp] theorem to_finsupp_apply (m : spanning_communicator_condition n) (i : Fin 3) : finsupp_of_fin_function m i = m.1 i := rfl

theorem coeff_map_injective : Function.Injective (finsupp_of_fin_function : spanning_communicator_condition n → _) := fun m m' h =>
  Subtype.ext <| funext fun i => by simpa using DFunLike.congr_fun h i

theorem monomial_degree_eq_n (m : spanning_communicator_condition n) : (finsupp_of_fin_function m).degree = n := by
  simp [Finsupp.degree_eq_sum, fin3_sum_eq_n]

theorem perm_sum_eq_n_linear_form_product_coefficients_3 (σ : Equiv.Perm (Fin 3)) (m : spanning_communicator_condition n) : m.1 (σ 0) + m.1 (σ 1) + m.1 (σ 2) = n := by
  simpa [Fin.sum_univ_three] using (Equiv.sum_comp σ m.1).trans (fin3_sum_eq_n m)

theorem homogeneous_decomposition_projective_line_submodule_rank {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n) :
    f = ∑ m : spanning_communicator_condition n, monomial (finsupp_of_fin_function m) (f.coeff (finsupp_of_fin_function m)) := by
  ext d
  simp only [coeff_sum, coeff_monomial]
  by_cases hd : d.degree = n
  · have he : finsupp_of_fin_function (mk d (by rw [← Finsupp.degree_eq_sum, hd])) = d := by ext; rfl
    rw [← he]
    simp [coeff_map_injective.eq_iff]
  · rw [hf.coeff_eq_zero hd]
    exact (Finset.sum_eq_zero fun m _ =>
      ite_eq_right_iff.2 fun hm => absurd (hm ▸ monomial_degree_eq_n m) hd).symm

def linear_combination_of_evaluations (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) : MvPolynomial (Fin 3) K := ∑ i, C (g r i) * X i
def vec_single_of_vanishing (g : Matrix (Fin 3) (Fin 3) K) (a : Fin 3 → ℕ) : MvPolynomial (Fin 3) K :=
  ∏ r, linear_combination_of_evaluations g r ^ a r

theorem coeff_of_product_of_linear_forms (g : Matrix (Fin 3) (Fin 3) K) (m m' : spanning_communicator_condition n) :
    matrix_to_mv_poly_matrix g n m m' = (vec_single_of_vanishing g m'.1).coeff (finsupp_of_fin_function m) := rfl

theorem row_poly_is_homogeneous_degree_one (g : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    (linear_combination_of_evaluations g r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem matrix_row_monomial_product_is_homogeneous (g : Matrix (Fin 3) (Fin 3) K) (m : spanning_communicator_condition n) :
    (vec_single_of_vanishing g m.1).IsHomogeneous n := by
  simpa [fin3_sum_eq_n, vec_single_of_vanishing] using IsHomogeneous.prod Finset.univ (fun r => linear_combination_of_evaluations g r ^ m.1 r) _
    fun r _ => (row_poly_is_homogeneous_degree_one g r).pow (m.1 r)

theorem row_poly_of_single_row {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1) :
    linear_combination_of_evaluations g r = X i := by
  simp [linear_combination_of_evaluations, h, Pi.single_apply]

theorem product_X_powers_eq_monomial_linear_form_product_coefficients (m : spanning_communicator_condition n) :
    (∏ r, X r ^ m.1 r : MvPolynomial (Fin 3) K) = monomial (finsupp_of_fin_function m) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

private theorem monomial_eq_C_times_X_powers (k : spanning_communicator_condition n) (c : K) :
    monomial (finsupp_of_fin_function k) c = C c * ∏ r, (X r : MvPolynomial (Fin 3) K) ^ k.1 r := by
  rw [product_X_powers_eq_monomial_linear_form_product_coefficients, C_mul_monomial, mul_one]

theorem matrix_poly_of_identity_eq_one : matrix_to_mv_poly_matrix (1 : Matrix (Fin 3) (Fin 3) K) n = 1 := by
  ext m m'
  simp [coeff_of_product_of_linear_forms, vec_single_of_vanishing, linear_combination_of_evaluations, Matrix.one_apply, product_X_powers_eq_monomial_linear_form_product_coefficients, coeff_monomial,
    coeff_map_injective.eq_iff, eq_comm]

theorem aeval_row_poly_mul (g γ : Matrix (Fin 3) (Fin 3) K) (r : Fin 3) :
    aeval (linear_combination_of_evaluations γ) (linear_combination_of_evaluations g r) = linear_combination_of_evaluations (g * γ) r := by
  simp only [linear_combination_of_evaluations, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem matrix_poly_mul_composition (g γ : Matrix (Fin 3) (Fin 3) K) :
    matrix_to_mv_poly_matrix (g * γ) n = matrix_to_mv_poly_matrix γ n * matrix_to_mv_poly_matrix g n := by
  ext m m'
  have hc : vec_single_of_vanishing (g * γ) m'.1 = ∑ k : spanning_communicator_condition n, C ((vec_single_of_vanishing g m'.1).coeff (finsupp_of_fin_function k)) * vec_single_of_vanishing γ k.1 := by
    simpa only [map_sum, monomial_eq_C_times_X_powers, map_mul, aeval_C, algebraMap_eq, map_prod, map_pow,
      aeval_X, aeval_row_poly_mul, vec_single_of_vanishing] using congrArg (aeval (linear_combination_of_evaluations γ)) (homogeneous_decomposition_projective_line_submodule_rank (matrix_row_monomial_product_is_homogeneous g m'))
  simp only [coeff_of_product_of_linear_forms, hc, coeff_sum, coeff_C_mul, Matrix.mul_apply]
  simp [mul_comm]

def up (i : Fin 3) (m : spanning_communicator_condition n) : spanning_communicator_condition (n + 1) :=
  mk (m.1 + Pi.single i 1) (by simp [Finset.sum_add_distrib, fin3_sum_eq_n])

theorem up_increases_degree_at_index (i : Fin 3) (m : spanning_communicator_condition n) (k : Fin 3) :
    (up i m).1 k = m.1 k + if k = i then 1 else 0 := by
  simp [up, mk, Pi.single_apply]

theorem shift_embedding_injective (i : Fin 3) : Function.Injective (up i : spanning_communicator_condition n → _) := fun m m' h =>
  Subtype.ext <| funext fun k => by simpa [up_increases_degree_at_index] using congrFun (congrArg Subtype.val h) k

theorem up_surjective_x {i : Fin 3} {m : spanning_communicator_condition (n + 1)} (h : m.1 i ≠ 0) : ∃ m', up i m' = m := by
  have hle : Pi.single i 1 ≤ m.1 := fun k => by
    rcases eq_or_ne k i with rfl | hk <;> simp [*, Nat.one_le_iff_ne_zero]
  have hs : ∑ k, (m.1 - Pi.single i 1 : Fin 3 → ℕ) k = n := by
    simp [Finset.sum_tsub_distrib _ fun k _ => hle k, fin3_sum_eq_n]
  exact ⟨mk _ hs, Subtype.ext (funext fun k => Nat.sub_add_cancel (hle k))⟩

theorem matrix_poly_single_row_degree_shift {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    (m m' : spanning_communicator_condition n) : matrix_to_mv_poly_matrix g (n + 1) (up i m) (up r m') = matrix_to_mv_poly_matrix g n m m' := by
  have hcol : vec_single_of_vanishing g (up r m').1 = vec_single_of_vanishing g m'.1 * X i := by
    simp only [vec_single_of_vanishing, up_increases_degree_at_index, pow_add, Finset.prod_mul_distrib]
    simp [← row_poly_of_single_row h, pow_ite]
  have he : finsupp_of_fin_function (up i m) = finsupp_of_fin_function m + Finsupp.single i 1 := by
    ext k
    simp [up_increases_degree_at_index, Finsupp.single_apply, eq_comm]
  rw [coeff_of_product_of_linear_forms, coeff_of_product_of_linear_forms, hcol, he, coeff_mul_X]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem matrix_poly_single_row_sum_reduction {g : Matrix (Fin 3) (Fin 3) K} {r i : Fin 3} (h : g r = Pi.single i 1)
    {y : spanning_communicator_condition (n + 1) → W} (hy : ∀ m, m.1 r = 0 → y m = 0) :
    multiplicative_action_instance W (matrix_to_mv_poly_matrix g (n + 1)) y ∘ up i = multiplicative_action_instance W (matrix_to_mv_poly_matrix g n) (y ∘ up r) := by
  funext m
  simp only [Function.comp_apply, mulVec_apply_x]
  refine (Fintype.sum_of_injective (up r) (shift_embedding_injective r) _ _ (fun x hx => ?_) fun x => ?_).symm
  · rw [hy x (not_ne_iff.1 fun h0 => hx (up_surjective_x h0)), smul_zero]
  · rw [matrix_poly_single_row_degree_shift h]

def slice (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1)) : spanning_communicator_condition n :=
  mk (fun i => ![(r : ℕ), d - r, n - d] (σ.symm i)) (by
    have := r.isLt
    rw [Equiv.sum_comp σ.symm ![(r : ℕ), d - r, n - d], Fin.sum_univ_three]
    change (r : ℕ) + (d - r) + (n - d) = n
    omega)

section
variable (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) (r : Fin (d + 1))
theorem slice_at_sigma_zero : (slice σ hd r).1 (σ 0) = r := by simp [slice, mk]
theorem slice_at_sigma_one : (slice σ hd r).1 (σ 1) = d - r := by simp [slice, mk]
theorem slice_at_sigma_two : (slice σ hd r).1 (σ 2) = n - d := by simp [slice, mk]
end

theorem multi_index_eq_of_two_coords (σ : Equiv.Perm (Fin 3)) {m m' : spanning_communicator_condition n} (h₀ : m.1 (σ 0) = m'.1 (σ 0))
    (h₂ : m.1 (σ 2) = m'.1 (σ 2)) : m = m' := by
  have h₁ : m.1 (σ 1) = m'.1 (σ 1) := by
    have := perm_sum_eq_n_linear_form_product_coefficients_3 σ m
    have := perm_sum_eq_n_linear_form_product_coefficients_3 σ m'
    omega
  refine Subtype.ext (funext fun k => ?_)
  obtain ⟨j, rfl⟩ := σ.surjective k
  fin_cases j <;> assumption

theorem slice_perm_injective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) :
    Function.Injective (slice σ hd) := fun r r' h =>
  Fin.ext (by rw [← slice_at_sigma_zero σ hd r, ← slice_at_sigma_zero σ hd r', h])

theorem slice_perm_surjective (σ : Equiv.Perm (Fin 3)) {d : ℕ} (hd : d ≤ n) {m : spanning_communicator_condition n}
    (h : m.1 (σ 2) = n - d) : ∃ r, slice σ hd r = m := by
  have hs := perm_sum_eq_n_linear_form_product_coefficients_3 σ m
  refine ⟨⟨m.1 (σ 0), by omega⟩, multi_index_eq_of_two_coords σ ?_ ?_⟩
  · rw [slice_at_sigma_zero]
  · rw [slice_at_sigma_two, h]

open Polynomial in
def eval_option_to_var (K : Type) [Field K] (τ : Equiv.Perm (Fin 3)) : MvPolynomial (Fin 3) K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval fun i => ![Polynomial.C Polynomial.X, 1, Polynomial.X] (τ.symm i)

private theorem perm_monomial_commute (τ : Equiv.Perm (Fin 3)) (k : spanning_communicator_condition n) (c : K) :
    eval_option_to_var K τ (monomial (finsupp_of_fin_function k) c) =
      Polynomial.monomial (k.1 (τ 2)) (Polynomial.monomial (k.1 (τ 0)) c) := by
  rw [monomial_eq_C_times_X_powers, map_mul, map_prod, ← Equiv.prod_comp τ, Fin.prod_univ_three]
  simp [eval_option_to_var, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.algebraMap_apply]
  ring

theorem perm_coeff_monomial (τ : Equiv.Perm (Fin 3)) {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous n)
    (m : spanning_communicator_condition n) : ((eval_option_to_var K τ f).coeff (m.1 (τ 2))).coeff (m.1 (τ 0)) = f.coeff (finsupp_of_fin_function m) := by
  conv_lhs => rw [homogeneous_decomposition_projective_line_submodule_rank hf]
  simp only [map_sum, perm_monomial_commute, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    by_cases h2 : k.1 (τ 2) = m.1 (τ 2) <;> simp [Polynomial.coeff_monomial, h2]
    exact fun h0 => absurd (multi_index_eq_of_two_coords τ h0 h2) hk

def matrix_submatrix_block_form (g : Matrix (Fin 3) (Fin 3) K) (σ τ : Equiv.Perm (Fin 3))
    (h : Matrix (Fin 2) (Fin 2) K) : Prop :=
  g.submatrix σ τ = !![h 0 0, h 0 1, 0; h 1 0, h 1 1, 0; 0, 0, 1]

variable {g : Matrix (Fin 3) (Fin 3) K} {σ τ : Equiv.Perm (Fin 3)} {h : Matrix (Fin 2) (Fin 2) K}

theorem matrix_submatrix_block_form.block_submatrix_monomial_eval (hg : matrix_submatrix_block_form g σ τ h) (a : Fin 3 → ℕ) : eval_option_to_var K τ (vec_single_of_vanishing g a) =
    Polynomial.monomial (a (σ 2)) (matrix_row_to_poly h 0 ^ a (σ 0) * matrix_row_to_poly h 1 ^ a (σ 1)) := by
  have e : ∀ j k, g (σ j) (τ k) = _ := fun j k => congrFun (congrFun hg j) k
  have hl : ∀ j, eval_option_to_var K τ (linear_combination_of_evaluations g (σ j)) =
      ![Polynomial.C (matrix_row_to_poly h 0), Polynomial.C (matrix_row_to_poly h 1), Polynomial.X] j := by
    intro j
    rw [linear_combination_of_evaluations, ← Equiv.sum_comp τ, Fin.sum_univ_three]
    fin_cases j <;> simp [e, eval_option_to_var, matrix_row_to_poly, Polynomial.algebraMap_apply]
  rw [vec_single_of_vanishing, map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_three]
  simp only [map_pow, hl]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp

theorem matrix_submatrix_block_form.block_submatrix_slice_compatibility (hg : matrix_submatrix_block_form g σ τ h) {d : ℕ} (hd : d ≤ n) (y : spanning_communicator_condition n → W) :
    multiplicative_action_instance W (matrix_to_mv_poly_matrix g n) y ∘ slice τ hd = multiplicative_action_instance W (left_J_negation h (d + 1)) (y ∘ slice σ hd) := by
  have hT : ∀ (r : Fin (d + 1)) (m' : spanning_communicator_condition n), matrix_to_mv_poly_matrix g n (slice τ hd r) m' =
      if m'.1 (σ 2) = n - d then (matrix_row_to_poly h 0 ^ m'.1 (σ 0) * matrix_row_to_poly h 1 ^ m'.1 (σ 1)).coeff (r : ℕ)
      else 0 := by
    intro r m'
    rw [coeff_of_product_of_linear_forms, ← perm_coeff_monomial τ (matrix_row_monomial_product_is_homogeneous g m') (slice τ hd r), hg.block_submatrix_monomial_eval,
      slice_at_sigma_two, slice_at_sigma_zero, Polynomial.coeff_monomial]
    split_ifs <;> simp
  funext r
  simp only [Function.comp_apply, mulVec_apply_x, hT, ite_smul, zero_smul]
  refine (Fintype.sum_of_injective (slice σ hd) (slice_perm_injective σ hd) _ _
    (fun x hx => ite_eq_right_iff.2 fun h2 => absurd (slice_perm_surjective σ hd h2) hx) fun x => ?_).symm
  simp [slice_at_sigma_zero, slice_at_sigma_one, slice_at_sigma_two, left_J_negation]

end poly3
end entropy_decomposition_determinant.probabilistic_independence_bounds
