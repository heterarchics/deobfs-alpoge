import Proofs.weighted_poly_irreducibility_2
import Proofs.weighted_homogeneous_rename

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial
open D (complex_p_adic_instances rename_to_fin3_fin2_root_height_bounds_3 defining_derivation nnreal_weighted_index eval_polynomial_at_pair)

namespace homogeneity_and_nonvanishing

variable {K : Type} [Field K]

theorem weighted_homogeneous_preserved_under_map {ω : Fin 3 → ℕ} {p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (ω j : ℤ)) e) :
    (rename_to_fin3_fin2_root_height_bounds_3 K h).IsWeightedHomogeneous (fun v => (tag_of ω p v : ℤ)) e :=
  D.rename_preserves_weighted_homogeneity_root_height_bounds_3_2 (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [tag_of])

theorem support_degree_bound_fin2 {a N : ℕ} {G : K[X][X]} (hG : nnreal_weighted_index a (a * N) G) {i j : ℕ}
    (hj : j ∈ (G.coeff i).support) : j + a * i ≤ a * N := by
  have hc : G.coeff i ≠ 0 := by
    intro h
    simp [h] at hj
  have h1 := hG i hc
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by exact_mod_cast h1
  omega

theorem weighted_homogeneity_of_construction {a N : ℕ} {G : K[X][X]} (hG : nnreal_weighted_index a (a * N) G) :
    (weighted_homogenization_irreducibility_height_bounds a N G).IsWeightedHomogeneous (weight_vector_irreducibility_height_bounds_3 a N) (2 * N * (a * N)) := by
  rw [weighted_homogenization_irreducibility_height_bounds, Polynomial.sum_def]
  refine D.weighted_homogeneous_finset_sum_root_height_bounds_3 _ _ fun i _ => ?_
  rw [Polynomial.sum_def]
  refine D.weighted_homogeneous_finset_sum_root_height_bounds_3 _ _ fun j hj => ?_
  have hle := support_degree_bound_fin2 hG hj
  have h := (((MvPolynomial.isWeightedHomogeneous_C (weight_vector_irreducibility_height_bounds_3 a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (weight_vector_irreducibility_height_bounds_3 a N) 0).pow j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (weight_vector_irreducibility_height_bounds_3 a N) 1).pow i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (weight_vector_irreducibility_height_bounds_3 a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hs : a * N - a * i - j = r := by omega
  rw [hs, hr]
  simp only [weight_vector_irreducibility_height_bounds_3, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_add, mul_one]
  ring

theorem algebraic_identity_powers (m a i j e : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ e) :
    k * x ^ j * y ^ i * w ^ (m * (e - a * i - j)) = w ^ (m * e) * (k * (x / w ^ m) ^ j * (y / w ^ (m * a)) ^ i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j + a * i + r - a * i - j = r by omega, div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem eval_transformed_polynomial_formula_weighted_homogenization_evaluation {a N : ℕ} {G : K[X][X]} (hG : nnreal_weighted_index a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (weighted_homogenization_irreducibility_height_bounds a N G) =
      ξ 2 ^ (2 * N * (a * N)) * eval_polynomial_at_pair G (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [eval_polynomial_at_pair, Polynomial.eval_eq_sum (p := G), Polynomial.sum_def G, Polynomial.eval_finset_sum, weighted_homogenization_irreducibility_height_bounds,
    Polynomial.sum_def G, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [algebraic_identity_powers (2 * N) a i j (a * N) hw (support_degree_bound_fin2 hG hj)]

theorem partial_deriv_monomial (k : K) (i j E : ℕ) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ E : MvPolynomial (Fin 3) K) =
      MvPolynomial.C k * MvPolynomial.X 0 ^ j * ((i : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 ^ (i - 1)) *
        MvPolynomial.X 2 ^ E := by
  simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_apply]
  ring

theorem derivative_monomial_rescaling_identity (m a N i j : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ a * N) :
    k * x ^ j * ((i : K) * y ^ (i - 1)) * w ^ (m * (a * N - a * i - j)) =
      w ^ (m * (a * (N - 1))) * (k * (x / w ^ m) ^ j * (i : K) * (y / w ^ (m * a)) ^ (i - 1)) := by
  rcases i with _ | i
  · simp
  have hle : j + a * i ≤ a * (N - 1) := by
    rw [Nat.mul_sub_one]
    rw [Nat.mul_succ] at h
    omega
  have hx : a * N - a * (i + 1) - j = a * (N - 1) - a * i - j := by
    rw [Nat.mul_sub_one, Nat.mul_succ]
    rw [Nat.mul_succ] at h
    omega
  rw [hx, Nat.add_sub_cancel]
  have := algebraic_identity_powers m a i j (a * (N - 1)) (k := k * (i + 1 : ℕ)) (x := x) (y := y) hw hle
  push_cast at this ⊢
  linear_combination this

theorem eval_partial_deriv_transformed_formula {a N : ℕ} {G : K[X][X]} (hG : nnreal_weighted_index a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (MvPolynomial.pderiv 1 (weighted_homogenization_irreducibility_height_bounds a N G)) =
      ξ 2 ^ (2 * N * (a * (N - 1))) * eval_polynomial_at_pair (derivative G) (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [eval_polynomial_at_pair, Polynomial.derivative_apply, Polynomial.sum_def G, Polynomial.eval_finset_sum, Polynomial.eval_finset_sum,
    weighted_homogenization_irreducibility_height_bounds, Polynomial.sum_def G, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, map_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_natCast]
  rw [Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [partial_deriv_monomial]
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact derivative_monomial_rescaling_identity (2 * N) a N i j hw (support_degree_bound_fin2 hG hj)

theorem eval_homogenization_weighted_homogenization_evaluation (ξ : Fin 3 × Fin 2 → K) (f : MvPolynomial (Fin 3) K) :
    MvPolynomial.eval ξ (rename_to_fin3_fin2_root_height_bounds_3 K f) = MvPolynomial.eval (fun j => ξ (j, 0)) f := by
  rw [D.rename_to_fin3_fin2_root_height_bounds_3, MvPolynomial.eval_rename]
  rfl

end homogeneity_and_nonvanishing

open homogeneity_and_nonvanishing in
theorem lift_implies_module_exists : homogeneity_and_nonvanishing := by
  intro p _ K _ _ a N G b Δ C0 hA hC
  have hN : 1 ≤ N := by have := hA.N2; omega
  have hf := (D.weighted_homogeneous_nat_cast_equiv _ _ _).2 (weighted_homogeneity_of_construction hA.coeff_of_eval2_result)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [tree_eval_degree_bound]
    exact D.sum_identity_root_height_bounds_3 p _ C0 hC.discriminant_of_z
  · rw [D.commutes_with_pderiv, ← D.weighted_homogeneous_nat_cast_equiv]
    have h := weighted_homogeneous_preserved_under_map (p := p) (D.weighted_homogeneous_partial_derivative hf 1)
    convert h using 1
    simp only [weight_vector_irreducibility_height_bounds_3, Matrix.cons_val_one, Matrix.head_cons]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [← D.weighted_homogeneous_nat_cast_equiv]
    exact weighted_homogeneous_preserved_under_map hf
  · rw [tree_eval_degree_bound, ← D.weighted_homogeneous_nat_cast_equiv]
    refine MvPolynomial.IsWeightedHomogeneous.add (D.weighted_homogeneous_finset_sum_root_height_bounds_3 _ _ fun j _ => ?_) ?_
    · have h := (weighted_homogeneous_preserved_under_map (p := p) ((D.weighted_homogeneous_partial_derivative hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p v : ℤ)) (j, 1))
      convert h using 1
      simp [tag_of, smul_eq_mul]
      ring
    · exact weighted_homogeneous_preserved_under_map ((D.weighted_homogeneous_nat_cast_equiv _ _ _).2 hC.hom)
  · intro ξ h0 hw hΔ
    have hw' : (fun j => ξ (j, 0)) 2 ≠ 0 := hw
    rw [eval_homogenization_weighted_homogenization_evaluation, eval_transformed_polynomial_formula_weighted_homogenization_evaluation hA.coeff_of_eval2_result _ hw'] at h0
    have hat : eval_polynomial_at_pair G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 :=
      (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hw)
    refine ⟨hat, ?_⟩
    rw [D.commutes_with_pderiv, eval_homogenization_weighted_homogenization_evaluation, eval_partial_deriv_transformed_formula hA.coeff_of_eval2_result _ hw']
    refine mul_ne_zero (pow_ne_zero _ hw) ?_
    obtain ⟨q, hq⟩ := hA.hb
    have hE := congrArg (fun u : K[X][X] => eval_polynomial_at_pair u (ξ (0, 0) / ξ (2, 0) ^ (2 * N))
      (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a))) hq
    simp only [eval_polynomial_at_pair, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hΔ hE

end bounded_height_framework.irreducibility_height_bounds
