module
public import Proofs.diophantine_height_bounds
public import Proofs.bivariate_poly_degree_bounds_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds
open Polynomial

namespace common_zeros_bound

variable {k : Type} [Field k] [CharZero k]

theorem monomial_sum_coeff_eq {R : Type} [Semiring R] (f : ℕ → R) (d : ℕ) (hf : ∀ j, d < j → f j = 0) (m : ℕ) :
    (∑ j ∈ Finset.range (d + 1), monomial j (f j)).coeff m = f m := by
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hf m (by simpa [Nat.lt_succ_iff] using h)).symm

def apply_linear_map_to_poly_coeffs (φ : k →ₗ[ℚ] ℚ) (p : k[X]) : ℚ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (φ (p.coeff j))

theorem apply_linear_map_coeff_spec (φ : k →ₗ[ℚ] ℚ) (p : k[X]) (j : ℕ) : (apply_linear_map_to_poly_coeffs φ p).coeff j = φ (p.coeff j) :=
  monomial_sum_coeff_eq _ _ (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]) j

def apply_linear_map_to_bivariate_poly (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (H.natDegree + 1), monomial i (apply_linear_map_to_poly_coeffs φ (H.coeff i))

theorem apply_linear_map_bivariate_coeff_spec (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i j : ℕ) :
    ((apply_linear_map_to_bivariate_poly φ H).coeff i).coeff j = φ ((H.coeff i).coeff j) := by
  rw [apply_linear_map_to_bivariate_poly, monomial_sum_coeff_eq, apply_linear_map_coeff_spec]
  intro i hi
  ext j
  rw [apply_linear_map_coeff_spec, coeff_eq_zero_of_natDegree_lt hi]
  simp

theorem bivariate_evalEval_sum_field {R : Type} [CommRing R] (p : R[X][X]) (x y : R) {N M : ℕ} (hN : p.natDegree < N)
    (hM : ∀ i, (p.coeff i).natDegree < M) :
    p.evalEval x y = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (p.coeff i).coeff j * x ^ j * y ^ i := by
  rw [evalEval, eval_eq_sum_range' hN]
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_eq_sum_range' (hM i), Finset.sum_mul]

theorem apply_linear_map_natDegree_bound (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) : (apply_linear_map_to_bivariate_poly φ H).natDegree ≤ H.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    ext j
    rw [apply_linear_map_bivariate_coeff_spec, coeff_eq_zero_of_natDegree_lt hi]
    simp

theorem apply_linear_map_coeff_natDegree_bound (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) (i : ℕ) :
    ((apply_linear_map_to_bivariate_poly φ H).coeff i).natDegree ≤ (H.coeff i).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
    rw [apply_linear_map_bivariate_coeff_spec, coeff_eq_zero_of_natDegree_lt hj, map_zero]

theorem apply_linear_map_commutes_with_evalEval (φ : k →ₗ[ℚ] ℚ) (H : k[X][X]) {n : ℕ} (hn : ∀ i, (H.coeff i).natDegree ≤ n)
    (a b : ℚ) : (apply_linear_map_to_bivariate_poly φ H).evalEval a b = φ (H.evalEval (a : k) (b : k)) := by
  rw [bivariate_evalEval_sum_field H _ _ (N := H.natDegree + 1) (M := n + 1) (Nat.lt_succ_self _)
      (fun i => Nat.lt_succ_of_le (hn i)),
    bivariate_evalEval_sum_field (apply_linear_map_to_bivariate_poly φ H) a b (N := H.natDegree + 1) (M := n + 1)
      (Nat.lt_succ_of_le (apply_linear_map_natDegree_bound φ H))
      (fun i => Nat.lt_succ_of_le ((apply_linear_map_coeff_natDegree_bound φ H i).trans (hn i)))]
  simp only [map_sum, apply_linear_map_bivariate_coeff_spec]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (H.coeff i).coeff j * (a : k) ^ j * (b : k) ^ i = (a ^ j * b ^ i) • (H.coeff i).coeff j := by
    rw [Rat.smul_def]
    push_cast
    ring
  rw [h, map_smul, smul_eq_mul]
  ring

theorem bounded_bivariate_height_bound {Q : ℚ[X][X]} {n : ℕ} (hQ : Q.natDegree ≤ n) (hc : ∀ i, (Q.coeff i).natDegree ≤ n) :
    bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations.bivariate_poly_degree_bound_bivariate_poly_degree_shift Q (2 * n) := by
  intro i j hij
  by_cases hi : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hi)]
    simp
  · exact coeff_eq_zero_of_natDegree_lt (by have := hc i; omega)

end common_zeros_bound

open common_zeros_bound in
theorem common_zeros_bound_instance : common_zeros_bound := by
  intro k _ _ n P H _ hP h_find_spec hH h_sum_bound_14 term_plrxrs
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := apply_linear_map_to_bivariate_poly φ H with h_zero
  have h_min_spec : G ≠ 0 := fun h => hφ (by rw [← apply_linear_map_bivariate_coeff_spec, ← h_zero, h]; simp)
  have find_spec_prop : G.natDegree ≤ H.natDegree := apply_linear_map_natDegree_bound φ H
  have h_continuous_on_2 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (apply_linear_map_coeff_natDegree_bound φ H i).trans (term_plrxrs i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h h_min_spec
    omega
  have key := bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations.bivariate_common_zero_main (2 * n) P G hP hdvd (bounded_bivariate_height_bound h_find_spec.1 h_find_spec.2)
    (bounded_bivariate_height_bound (by have := h_find_spec.1; omega) h_continuous_on_2)
  let f : (Fin 2 → ℤ) → ℚ × ℚ := fun z => ((z 0 : ℚ), (z 1 : ℚ))
  have hinj : Set.InjOn f {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0} :=
    fun z _ w _ h => by
      simp only [f, Prod.mk.injEq, Int.cast_inj] at h
      funext a
      fin_cases a
      exacts [h.1, h.2]
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro _ ⟨z, ⟨coordinate_satisfies_H, hz2⟩, rfl⟩
    refine ⟨coordinate_satisfies_H, ?_⟩
    simp only [f, h_zero, apply_linear_map_commutes_with_evalEval φ H term_plrxrs, Rat.cast_intCast, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end valuation_height_bounds_4.diophantine_counting_height_bounds
