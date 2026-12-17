module
public import Proofs.determinant_positivity_identities
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

namespace spectral_character_approximation.Filter.tensor_product_polynomials

def equiv_prod (p q : ℝ[X]) : Polynomial ℝ[X] := q.map (C : ℝ →+* ℝ[X]) * Polynomial.C p

theorem tensorProduct_coeff (p q : ℝ[X]) (i j : ℕ) : ((equiv_prod p q).coeff j).coeff i = p.coeff i * q.coeff j := by
  rw [equiv_prod, coeff_mul_C, coeff_map, coeff_C_mul, mul_comm]

theorem tensorProduct_mul (p p' q q' : ℝ[X]) : equiv_prod (p * p') (q * q') = equiv_prod p q * equiv_prod p' q' := by
  simp only [equiv_prod, Polynomial.map_mul, map_mul]
  ring

theorem tensorProduct_pow (p q : ℝ[X]) (n : ℕ) : equiv_prod (p ^ n) (q ^ n) = equiv_prod p q ^ n := by
  simp only [equiv_prod, Polynomial.map_pow, map_pow]
  ring

theorem tensorProduct_C (a b : ℝ) : equiv_prod (C a) (C b) = C (C (a * b)) := by
  simp only [equiv_prod, map_C, map_mul]
  ring

def eval_pair_hom (σ τ : ℝ) : Polynomial ℝ[X] →+* ℝ := (evalRingHom σ).comp (evalRingHom (C τ))

theorem eval_pair_hom_tensorProduct (σ τ : ℝ) (p q : ℝ[X]) : eval_pair_hom σ τ (equiv_prod p q) = p.eval σ * q.eval τ := by
  simp only [eval_pair_hom, equiv_prod, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_C, eval_map,
    eval₂_at_apply]
  ring

theorem eval_pair_hom_C (σ τ a : ℝ) : eval_pair_hom σ τ (C (C a)) = a := by
  simp [eval_pair_hom]

theorem eval_pair_hom_special_element (σ τ : ℝ) : eval_pair_hom σ τ quadratic_poly_sieve_constructions = cross_coefficient_bilinear_form σ τ := by
  simp [eval_pair_hom, quadratic_poly_sieve_constructions, cross_coefficient_bilinear_form]
  ring

theorem eval_pair_hom_injective {P Q : Polynomial ℝ[X]} (h : ∀ σ τ, eval_pair_hom σ τ P = eval_pair_hom σ τ Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℝ)))
  rintro _ ⟨τ, rfl⟩
  exact Polynomial.funext fun σ => h σ τ

theorem special_element_decomposition (v : Fin 3) : quadratic_poly_sieve_constructions = equiv_prod (linear_poly_sieve_constructions v) (linear_poly_sieve_constructions v) + equiv_prod (shifted_poly v) (shifted_poly v) :=
  eval_pair_hom_injective fun σ τ => by
    rw [map_add, eval_pair_hom_tensorProduct, eval_pair_hom_tensorProduct, eval_pair_hom_special_element]
    exact determinant_and_rescaling_identities.bilinear_form_decomposition_sieve_constructions v σ τ

theorem weighted_sum_tensor_decomposition : ∑ v, C (C (complement_weight v)) * equiv_prod (linear_poly_sieve_constructions v) (linear_poly_sieve_constructions v) = quadratic_poly_sieve_constructions :=
  eval_pair_hom_injective fun σ τ => by
    rw [map_sum, eval_pair_hom_special_element]
    simp only [map_mul, eval_pair_hom_C, eval_pair_hom_tensorProduct]
    exact determinant_and_rescaling_identities.sum_eval_equals σ τ

def Sub_scaled (r : ℕ) (v : Fin 3) (l : ℕ) : ℝ[X] :=
  C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * linear_poly_sieve_constructions v ^ (r - l) * shifted_poly v ^ l

theorem binomial_component_coeff (r : ℕ) (v : Fin 3) (k l : Fin (r + 1)) : scaled_power_matrix r v k l = (Sub_scaled r v l).coeff k := rfl

theorem tensorProduct_binomial_component (r : ℕ) (v : Fin 3) (l : ℕ) :
    equiv_prod (Sub_scaled r v l) (Sub_scaled r v l) =
      (r.choose l : Polynomial ℝ[X]) * equiv_prod (linear_poly_sieve_constructions v) (linear_poly_sieve_constructions v) ^ (r - l) * equiv_prod (shifted_poly v) (shifted_poly v) ^ l := by
  rw [Sub_scaled, tensorProduct_mul, tensorProduct_mul, tensorProduct_C, tensorProduct_pow, tensorProduct_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [map_natCast]

theorem binomial_theorem {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), (n.choose l : R) * x ^ (n - l) * y ^ l = (x + y) ^ n := by
  rw [add_comm x y, add_pow]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem binomial_derivative_identity {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n : R) - l) * ((n.choose l : R) * x ^ (n - l) * y ^ l) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ, Nat.add_sub_cancel, ← binomial_theorem x y m, mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq m l)
    push_cast [Nat.cast_sub (by omega : l ≤ m + 1)] at h
    rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
    push_cast
    linear_combination (-(x ^ (m - l) * x * y ^ l)) * h

theorem matrix_power_as_sum_of_entries (r : ℕ) (v : Fin 3) :
    quadratic_poly_sieve_constructions ^ r = ∑ l ∈ range (r + 1), equiv_prod (Sub_scaled r v l) (Sub_scaled r v l) := by
  rw [special_element_decomposition v, ← binomial_theorem]
  exact sum_congr rfl fun l _ => (tensorProduct_binomial_component r v l).symm

theorem matrix_times_transpose_identity (r : ℕ) (v : Fin 3) : scaled_power_matrix r v * (scaled_power_matrix r v)ᵀ = power_matrix_sieve_constructions r := by
  ext i j
  show ∑ l, scaled_power_matrix r v i l * scaled_power_matrix r v j l = ((quadratic_poly_sieve_constructions ^ r).coeff j).coeff i
  rw [matrix_power_as_sum_of_entries r v, finset_sum_coeff, finset_sum_coeff, Finset.sum_range]
  simp only [tensorProduct_coeff, binomial_component_coeff]

theorem weighted_sum_equals_scalar_times_power (r : ℕ) (v : Fin 3) :
    ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * equiv_prod (Sub_scaled r v l) (Sub_scaled r v l) =
      C (C (r : ℝ)) * equiv_prod (linear_poly_sieve_constructions v) (linear_poly_sieve_constructions v) * quadratic_poly_sieve_constructions ^ (r - 1) := by
  simp only [map_sub, map_natCast]
  rw [special_element_decomposition v, ← binomial_derivative_identity]
  exact sum_congr rfl fun l _ => by rw [tensorProduct_binomial_component]

theorem sum_over_v_weighted_equals_scalar_power (r : ℕ) :
    ∑ v, C (C (complement_weight v)) * ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * equiv_prod (Sub_scaled r v l) (Sub_scaled r v l) =
      C (C (r : ℝ)) * quadratic_poly_sieve_constructions ^ r := by
  simp only [weighted_sum_equals_scalar_times_power]
  have e : ∀ v, C (C (complement_weight v)) * (C (C (r : ℝ)) * equiv_prod (linear_poly_sieve_constructions v) (linear_poly_sieve_constructions v) * quadratic_poly_sieve_constructions ^ (r - 1)) =
      (C (C (r : ℝ)) * quadratic_poly_sieve_constructions ^ (r - 1)) * (C (C (complement_weight v)) * equiv_prod (linear_poly_sieve_constructions v) (linear_poly_sieve_constructions v)) := fun v => by ring
  simp only [e, ← mul_sum, weighted_sum_tensor_decomposition]
  rcases r with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem weighted_matrix_sum_identity (r : ℕ) :
    ∑ v, complement_weight v • (scaled_power_matrix r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (scaled_power_matrix r v)ᵀ) = (r : ℝ) • power_matrix_sieve_constructions r := by
  ext i j
  have key := congrArg (fun P : Polynomial ℝ[X] => (P.coeff j).coeff i) (sum_over_v_weighted_equals_scalar_power r)
  simp only [finset_sum_coeff, coeff_C_mul, tensorProduct_coeff, Finset.sum_range] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [binomial_component_coeff]
  ring

end spectral_character_approximation.Filter.tensor_product_polynomials
