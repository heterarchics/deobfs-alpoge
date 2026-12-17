import Proofs.submodule_weight_bounds
import Proofs.parametric_integral_rename

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open submodule_weight_bounds

namespace theory_with_continuous_lub
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def witt_poly_var (l : L) (h : 0 < dep l) : tree_node_tree_pullback_submodule dep := ⟨(l, 0), h⟩

theorem witt_poly_coeff_zero_is_X (l : L) (h : 0 < dep l) : (teichm_ller_lift p dep K l).coeff 0 = X (witt_poly_var l h) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  exact dif_pos h

theorem power_of_variable_in_ideal {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (witt_poly_var l h) ^ p ^ m) ^ j : computable_with_exp_bound K dep) ∈ weight_eq_submodule p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := witt_filtration_valuation_bound.witt_vector_power_in_valuation_set (p := p) (K := K) (ω := ω) (witt_poly_var l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * monomial_weight p (witt_poly_var l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact pow_mem_valuation_set_graded_ideal_witt_constructions_4 (e ▸ h1) j

theorem ideal_membership_power_multiple [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : tree_lift_data p L K} {Q : computable_with_exp_bound K dep}
    (h : sqrt_eight_lambda_eta dep K y Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : computable_with_exp_bound K dep) : R * Q ^ a * R' ∈ comap_submodule_graded_ideal_witt_constructions dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine ideal_closed_under_multiplication_graded_ideal_witt_constructions hω ?_ _
  rw [comap_submodule_graded_ideal_witt_constructions, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact witt_filtration_valuation_bound.strict_gamma_subset (pow_mem_valuation_set_graded_ideal_witt_constructions_3 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end theory_with_continuous_lub
open theory_with_continuous_lub

end bounded_height_framework.hilbert_nullstellensatz_core
