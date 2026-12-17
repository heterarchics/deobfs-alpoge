module
public import Proofs.approximation_transfer_bounds
public import Proofs.poly_div_mod_expansion
public import Proofs.adjoin_integral_degree
import all Proofs.monic_truncation_bivariate_kernel

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial
open scoped Polynomial.Bivariate
open Matrix

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {E : F[X][Y]}
  (hE : transcendental_pair_structure x y E) (h_trans : (make_size_from_height_scaled F J).half_module.size E ≤ G^[i] b)
include hG hE h_trans

theorem transcendental_pair_structure.linear_independence_matrix_representation {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, approximable_by_bounded_polys F J x y (G^[i] b) (u a)) :
    ∃ (N : ℕ) (M : Matrix (Fin N × Fin N) ι F), (∀ k l, (make_size_from_height_scaled F J).size (M k l) ≤ G^[i + 14] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ M *ᵥ c = 0 := by
  classical
  obtain ⟨P, Q, hP, -, h_log_height_nonneg_2, hPQ⟩ := approximable_by_bounded_polys.clear_rational_denominators hG hι hu
  let R : ι → F[X][Y] := fun a => P a %ₘ E
  have hRs : ∀ a, (make_size_from_height_scaled F J).half_module.size (R a) ≤ G^[i + 10] b := fun a =>
    (make_size_from_height_scaled F J).poly_height_instance.valuation_bound_poly_mod_iterated hG (hP a) (hG.up h_trans (by omega))
  obtain ⟨B, hB⟩ := box_existence R
  refine ⟨B, Matrix.of fun p a => ((R a).coeff p.1).coeff p.2, fun p a => ?_, fun c => ?_⟩
  · exact hG.up ((make_size_from_height_scaled F J).coeff_bound_via_house hG ((make_size_from_height_scaled F J).poly_height_instance.coeff_bound_via_house hG (hRs a) p.1) p.2) (by omega)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ a, u a * aevalAeval x y Q = aevalAeval x y (R a) := fun a => by
    rw [hPQ a]
    conv_lhs => rw [← modByMonic_add_div (P a) E]
    rw [map_add, map_mul, hE.aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ a, c a • R a with h_s_def_3
  have hS : (∑ a, c a • u a) * aevalAeval x y Q = aevalAeval x y S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, homogeneous_form_eval_diophantine_approximation_main_2, map_sum, map_smul]
  have total_coeff_degree : S.degree < E.natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun a _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [← degree_eq_natDegree hE.monic.ne_zero]
    exact degree_modByMonic_lt _ hE.monic
  have h1 : ∑ a, c a • u a = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact hE.power_basis_linear_independence total_coeff_degree (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ a, c a • u a) * aevalAeval x y Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right h_log_height_nonneg_2
  have hc : ∀ j k, (S.coeff j).coeff k = ∑ a, ((R a).coeff j).coeff k * c a := fun j k => by
    simp [S, finsetSum_coeff, mul_comm]
  rw [h1]
  constructor
  · intro h0
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hc, h0]
    simp
  · intro h0
    ext j k
    rw [hc]
    simp only [coeff_zero]
    by_cases hjk : j < B ∧ k < B
    · simpa [Matrix.mulVec, dotProduct] using congrFun h0 (⟨j, hjk.1⟩, ⟨k, hjk.2⟩)
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [show ((R a).coeff j).coeff k = 0 from by_contra fun kernel_nonzero => hjk (hB _ _ _ kernel_nonzero)]
      simp

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
