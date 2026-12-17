module
public import Proofs.derivative_constraint_submodule
public import Proofs.frobenius_lift_filtration
import Proofs.artin_schreier_witt_valuation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def pair_shift : computable_with_exp_bound K (const_fin_fun 2 (m + 1)) →ₐ[K] computable_with_exp_bound K (special_index_seq (m + 1)) :=
  ev K _ ![teichm_ller_lift p (special_index_seq (m + 1)) K 0, teichm_ller_lift p (special_index_seq (m + 1)) K 1]

def submodule_inf_intersection (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (computable_with_exp_bound K (special_index_seq (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (sig v e z)) (indicator_function_graded_ideal_witt_constructions multiset_nil) θ

def submodule_inf_two_index (v : Fin 3) (θ : ℝ) : Submodule K (computable_with_exp_bound K (special_index_seq (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, comap_submodule_graded_ideal_witt_constructions _ K (int_to_witt_vector p K (element_construction_module_map_teichmuller v z)) (indicator_function_graded_ideal_witt_constructions Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem eval_map_explicit_form : pair_shift p K m = ev K _ fun k => teichm_ller_lift p (special_index_seq (m + 1)) K (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) := by
  rw [pair_shift]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem maps_into_target_set {ω : Fin 7 → ℝ} {γ : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))} (h : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ![ω 0, ω 1] γ) :
    pair_shift p K m P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (witt_filtration_valuation_bound.index_map_fin2_to_fin7 k) := by funext k; fin_cases k <;> rfl
  rw [eval_map_explicit_form, witt_filtration_valuation_bound.evaluation_rename_compatibility_witt_filtration_valuation_bound (witt_filtration_valuation_bound.witt_poly_two_eq_eval (m + 1))]
  exact witt_filtration_valuation_bound.witt_vector_rename_preserves_valuation_bound _ (hω ▸ h)

theorem product_decomposition_bound_graded_ideal_witt_constructions [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))}
    {R : computable_with_exp_bound K (special_index_seq (m + 1))} (hP : P ∈ derivative_constraint_submodule p K m v e g₀) (hδ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 δ) (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    pair_shift p K m P * R ∈ (submodule_inf_intersection p K m v e θ ⊓ filtration_submodule_graded_ideal_witt_constructions p _ K N) ⊔ (weight_gt_submodule p _ K (indicator_function_graded_ideal_witt_constructions {6}) g ⊓ filtration_submodule_graded_ideal_witt_constructions p _ K N) := by
  rw [eval_map_explicit_form, witt_filtration_valuation_bound.polynomial_decomposition_formula v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have total_coeff_degree := witt_filtration_valuation_bound.mem_set_c_with_larger_gamma (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (witt_filtration_valuation_bound.evaluation_bound_monomial_membership v e hδ I) hR) hN
  by_cases hI : θ < dual_vector_sum_formula p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, total_coeff_degree⟩
    rw [mul_comm (witt_filtration_valuation_bound.alg_hom_rename K m v _), mul_assoc]
    exact ideal_closed_under_multiplication_graded_ideal_witt_constructions (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound _) (witt_filtration_valuation_bound.monomial_eval_in_ball v e z hI) _
  ·
    obtain ⟨B, hB⟩ := witt_filtration_valuation_bound.divisibility_from_level_set v (mem_derivative_constraint_iff.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * dual_vector_sum_formula p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * dual_vector_sum_formula p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * dual_vector_sum_formula p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at total_coeff_degree ⊢
    exact witt_filtration_valuation_bound.split v e hk total_coeff_degree

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
