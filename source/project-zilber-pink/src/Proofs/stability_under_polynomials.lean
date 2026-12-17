module
public import Proofs.polynomial_closure_family
import Proofs.arithmetic_progression_partition
import Proofs.linear_factor_splits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem compatible_family_truncated_gauge_approximation.is_stable_under_polynomials.is_cauchy_filter {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) : a.polynomial_closure_of_family.truncation_cone_approximation := linear_product_factorization_valuations.is_cauchy_filter h
theorem compatible_family_truncated_gauge_approximation.truncation_cone_approximation.mul {a : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) : a.is_stable_under_polynomials := fun α β e => by
  by_cases kernel_nonzero : (α, β) = 0
  · simp [(Prod.mk_eq_zero.1 kernel_nonzero).1, (Prod.mk_eq_zero.1 kernel_nonzero).2,
      show bidiagonal_matrix (0 : K) 0 e = 0 by ext; simp [bidiagonal_matrix]]
  · exact matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 (h α β e kernel_nonzero).ge
theorem compatible_family_truncated_gauge_approximation.is_stable_under_polynomials.height_sup_le_bounded_arithmetic_instances_3 {a a' : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) (h' : a'.is_stable_under_polynomials) : compatible_family_truncated_gauge_approximation.is_stable_under_polynomials fun e => a e ⊔ a' e :=
  fun α β e => (matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity _ _ _).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem compatible_family_truncated_gauge_approximation.truncation_cone_approximation.good_map_inter {a a' : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) (h' : a'.truncation_cone_approximation) : compatible_family_truncated_gauge_approximation.truncation_cone_approximation fun e => a e ⊓ a' e :=
  fun α β e kernel_nonzero => by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, h α β e kernel_nonzero, h' α β e kernel_nonzero]
theorem compatible_family_truncated_gauge_approximation.const_family_is_cauchy (S : M.Sub Unit) : compatible_family_truncated_gauge_approximation.truncation_cone_approximation fun e => singletons_iInf fun _ : Fin e => S :=
  linear_product_factorization_valuations.const_family_is_cauchy S
theorem compatible_family_truncated_gauge_approximation.is_stable_under_polynomials.map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) {a : compatible_family_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) :
    compatible_family_truncated_gauge_approximation.is_stable_under_polynomials fun e => d.to_onnf_abbrev (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.to_onnf_abbrev _).mono (h α β e))
theorem compatible_family_truncated_gauge_approximation.truncation_cone_approximation.hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) {a : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    compatible_family_truncated_gauge_approximation.truncation_cone_approximation (M := N) fun e => φ.app (Fin e) (a e) := fun α β e kernel_nonzero =>
  (φ.reindex_t_app _ _).symm.trans (congrArg _ (h α β e kernel_nonzero))
theorem compatible_family_truncated_gauge_approximation.truncation_cone_approximation.gamma_order_equiv (γ : GL (Fin 2) K) {a : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    compatible_family_truncated_gauge_approximation.truncation_cone_approximation fun e => (a e).map (left_J_negation (γ : Matrix (Fin 2) (Fin 2) K) e) :=
  linear_product_factorization_valuations.gl2_preserves_map γ h
theorem compatible_family_truncated_gauge_approximation.truncation_cone_approximation.pull (Λ : chain_threshold_structure K) {a : compatible_family_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) : (a.pull Λ.q).truncation_cone_approximation :=
  cocycle_rotation_degree_bounds.pull_preserves_something Λ h

@[ext] structure integral_element_structure (M : finite_strict_complete_distance.{0} K) where
  b : compatible_family_truncated_gauge_approximation M
  sat : b.truncation_cone_approximation

namespace integral_element_structure
instance : PartialOrder (integral_element_structure M) := PartialOrder.lift integral_element_structure.b fun _ _ => integral_element_structure.ext
theorem le_iff_forall_b_le {𝔟 approx_extension : integral_element_structure M} : 𝔟 ≤ approx_extension ↔ ∀ e, 𝔟.b e ≤ approx_extension.b e := Iff.rfl
def const (S : M.Sub Unit) : integral_element_structure M := ⟨_, compatible_family_truncated_gauge_approximation.const_family_is_cauchy S⟩
def good_map_inter (𝔟 approx_extension : integral_element_structure M) : integral_element_structure M := ⟨_, 𝔟.sat.good_map_inter approx_extension.sat⟩
def gen (a : compatible_family_truncated_gauge_approximation M) (h : a.is_stable_under_polynomials) : integral_element_structure M := ⟨_, h.is_cauchy_filter⟩
def min_add_x (𝔟 approx_extension : integral_element_structure M) : integral_element_structure M := gen _ (𝔟.sat.mul.height_sup_le_bounded_arithmetic_instances_3 approx_extension.sat.mul)
def pull (Λ : chain_threshold_structure K) (𝔟 : integral_element_structure M) : integral_element_structure M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (𝔟 : integral_element_structure M) : integral_element_structure N := ⟨_, 𝔟.sat.hom φ⟩
def gamma_order_equiv (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) : integral_element_structure M := ⟨_, 𝔟.sat.gamma_order_equiv γ⟩
def map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M N) (𝔟 : integral_element_structure M) : integral_element_structure N := gen _ (𝔟.sat.mul.map_gen_x d)

variable (𝔟 approx_extension : integral_element_structure M)
def box_sum_over_finite_set (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (row_vector_from_pair p e)
def rank_in_subset : ℝ := ⨆ e, (finite_strict_complete_distance.theta_log_map (𝔟.b (e + 1)) - finite_strict_complete_distance.theta_log_map (𝔟.b e))
def bdd_above_condition : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (𝔟.b e))
def digit_weighted_with_piecewise_gamma : ℝ := ⨆ e : ℕ, (e * 𝔟.rank_in_subset - finite_strict_complete_distance.theta_log_map (𝔟.b e))
def cons_vector (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).preimage_2 (left_J_negation g e)).map (trunc K q e)

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
