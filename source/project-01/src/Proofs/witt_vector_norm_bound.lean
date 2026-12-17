import Proofs.witt_vector_truncation_2
import Proofs.witt_filtration_frobenius

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace entropy_structure
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.paulson_type_abbreviation

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant S} {m : ℕ} {σ : Type}

theorem eval2_valuation_bound_nonneg (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, valuation_weight_filtration.coeff_in_filter_scaled Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : valuation_weight_filtration.coeff_in_filter_scaled Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine valuation_weight_filtration.coeff_in_filter_scaled.G_sum fun a ha => ?_
  have H_product_rule : ∀ s : Finset σ, valuation_weight_filtration.coeff_in_filter_scaled Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using valuation_weight_filtration.coeff_in_filter_scaled.one_2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).computable_rep_preserved_under_eq (by push_cast; ring)
  have hc : valuation_weight_filtration.coeff_in_filter_scaled Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (H_product_rule a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem finsupp_weight_int_nat_cast_eq {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : spanning_communicator_condition dep) :
    Finsupp.weight (fun v => (indicator_nonneg_real p n T v : ℤ)) a = (Finsupp.weight (indicator_nonneg_real p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end entropy_structure

open entropy_structure paulson_type_abbreviation in
theorem norm_bound_preservation_under_truncated_evaluation : norm_bound_preservation := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_stabilizer_3 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F := valuation_weight_filtration.weight_filtration_monotone _
  have h : ev K dep (witt_truncation_eval p n K dep Ξ) R ∈
      (graded_ideal_generator p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine filtration_bound_from_coefficients _ hm (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frobenius_coeff_filtration_frobenius_twist_weight_rename (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : Fin d => n) K) (Ξ l)) l
        (eval2_valuation_bound_nonneg hm (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero _ c) zero_le_one (fun i => ?_) (h_stabilizer_3 l)) (le_refl j)
      simpa using graded_ideal_coefficient_property (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_equals_finsupp_weight_finsupp_weight_graded_submodule hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_closed_sublevel_iff.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have h1 := valuation_weight_filtration.weight_filtration_mem_iff.1 h a ha
  rw [finsupp_weight_int_nat_cast_eq, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, uniform_weight_times_p_identity] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end bounded_height_framework_2.algebraic_number_theory_minkowski.extended_hypotheses_spectral_sl2_analytic_3.witt_truncation_evaluation
