import Proofs.filtration_weight_decomposition
import Proofs.witt_filtration_level
import Proofs.witt_vector_filtration

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)
open witt_filtration_ideal_properties

private theorem sum_equals_finsupp_weight_finsupp_weight_graded_submodule {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : spanning_communicator_condition fun _ : ι => m + 1) :
    ∑ l, iterated_power_tower_bounded_height_finiteness p I l = Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sum_bound_by_index_under_size_condition {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : spanning_communicator_condition fun _ : κ => m + 1) : 2 * ∑ k, iterated_power_tower_bounded_height_finiteness p I k ≤ index p m Γ I := by
  rw [sum_equals_finsupp_weight_finsupp_weight_graded_submodule, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem main_result_part_three_holds : main_result_part_three := by
  intro sl_condition hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [coeff_monomial_witt_poly ρ x v A I' I]
  refine coeff_in_supremum_submodule ρ x v A _ _ _ fun d hd => ⟨⟨count_with_offset hSub hΓ ρ x v A I' I d hd,
    weight_bound_from_coeff_nonzero hSub ρ x v A I' I d hd⟩, evaluation_coefficient_bound sl_condition hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := count_with_offset hSub hΓ ρ x v A I' I d hd
  have h2 := weight_bound_from_coeff_nonzero hSub ρ x v A I' I d hd
  have h3 := sum_bound_by_index_under_size_condition (p := p) hΓ I
  have h4 := sum_bound_by_index_under_size_condition (p := p) hΓ I'
  rw [sum_equals_finsupp_weight_finsupp_weight_graded_submodule] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => iterated_power_tower_bounded_height_finiteness p I a)
  have reduction_coordinate_height_dichotomy : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI reduction_coordinate_height_dichotomy
  generalize k * p ^ m = C at reduction_coordinate_height_dichotomy ⊢
  omega

end bounded_height_framework_2.witt_vector_valuation_filtration
