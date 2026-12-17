import Proofs.witt_vector_p_adic_approx
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace p_adic_approximation_decay

variable {p : ℕ} [Fact p.Prime]

theorem inverse_frobenius_power_identity (j : ℕ) (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : (frobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem iterated_frobenius_coeff (k j : ℕ) (x : witt_vector_over_Zp p) :
    ((WittVector.frobenius : witt_vector_over_Zp p →+* witt_vector_over_Zp p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem frobenius_coefficient_bound_frobenius_iterate_coefficient {m D j : ℕ} (hj : j ≤ m) {x z : witt_vector_over_Zp p}
    (hx : (WittVector.frobenius : witt_vector_over_Zp p →+* witt_vector_over_Zp p)^[D + m] x = z) :
    inverse_iterate_frobenius D ((frobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [inverse_iterate_frobenius, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    iterated_frobenius_coeff, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, inverse_frobenius_power_identity]

theorem zmod_pow_val_eq_nat_pow {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : witt_vector_over_Zp p) = (p : witt_vector_over_Zp p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem of_witt_vector_fundamentals_2 [NeZero p] (y : witt_vector_over_Zp p) : matrix_submodule_retraction (embedding_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [embedding_matrix] at h0

variable [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : encoding_function_type W n} {V : Bool → product_finite_type → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → filtration_pair W.M}

theorem asymptotic_approximation_bound_frobenius_iterate_coefficient (hU : teichmuller_addition_condition ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (y : witt_vector_over_Zp p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, witt_congruence_pair (units_to_order_iso (l.map fun q => conjugated_toral_element L D q.1 (inverse_iterate_frobenius D q.2)).prod • ξ V (embedding_matrix y) a)
      (ξ V (embedding_matrix (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_over_Zp p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using witt_congruence_pair.Le_refl _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_over_Zp p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D obtain_extra d_bound
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : witt_vector_over_Zp p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (obtain_extra.smul _).trans d_bound

end p_adic_approximation_decay

open p_adic_approximation_decay in
theorem p_adic_approximation_decay_holds : p_adic_approximation_decay := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p := fun j => (frobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := asymptotic_approximation_bound_frobenius_iterate_coefficient hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : witt_vector_over_Zp p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_over_Zp p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zmod_pow_val_eq_nat_pow j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : witt_vector_over_Zp p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have basis_vector_as_linear_combination : ξ V (embedding_matrix (y + z)) a = ξ V (embedding_matrix (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : witt_vector_over_Zp p) ^ i)) a := by
    refine hT.congr V _ _ a hV (of_witt_vector_fundamentals_2 _) fun _ b => ?_
    cases b
    · simp [embedding_matrix]
    · simpa [embedding_matrix, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [basis_vector_as_linear_combination, ← sum_eq]
  convert hD using 3
  rw [witt_vector_unit, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobenius_coefficient_bound_frobenius_iterate_coefficient (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
