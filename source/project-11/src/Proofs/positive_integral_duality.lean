module

public import Proofs.polynomial_closure_family
import Proofs.ceil_div_offset
import Proofs.linear_factor_decomposition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem good_tuple_structure_truncated_gauge_approximation.is_stable_under_polynomials.sup_isCompleteLattice {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) : a.polynomial_closure_of_family.truncation_cone_approximation := linear_product_factorization_valuations.sup_isCompleteLattice h
theorem good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation.mul {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) : a.is_stable_under_polynomials := cocycle_rotation_degree_bounds.implies_cocycle_rotation_degree_bounds h
theorem good_tuple_structure_truncated_gauge_approximation.is_stable_under_polynomials.sup_2 {a a' : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) (h' : a'.is_stable_under_polynomials) : good_tuple_structure_truncated_gauge_approximation.is_stable_under_polynomials fun e => a e ⊔ a' e :=
  fun α β e => (matroid_structure_entropy_decomposition_determinant_2.Sub.map_sup_2 ..).trans_le (sup_le_sup (h α β e) (h' α β e))
theorem good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation.combine_x {a a' : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) (h' : a'.truncation_cone_approximation) : good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation fun e => a e ⊓ a' e :=
  fun α β e h₀ => by rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_inf, h α β e h₀, h' α β e h₀]
theorem good_tuple_structure_truncated_gauge_approximation.const_seq_isCompleteLattice (S : M.Sub Unit) : good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation fun e => singletons_iInf fun _ : Fin e => S := linear_product_factorization_valuations.const_seq_isCompleteLattice S
theorem good_tuple_structure_truncated_gauge_approximation.is_stable_under_polynomials.map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.is_stable_under_polynomials) :
    good_tuple_structure_truncated_gauge_approximation.is_stable_under_polynomials fun e => d.full_step_window_sub (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.full_step_window_sub _).monotone (h α β e))
theorem good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation.hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation (M := N) fun e => φ.app (Fin e) (a e) :=
  fun α β e h₀ => by rw [← φ.reindex_t_app, h α β e h₀]
theorem good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation.F_gl_action_compat (γ : GL (Fin 2) K) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) :
    good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation fun e => (a e).map (matrix_to_companion_matrix (γ : Matrix (Fin 2) (Fin 2) K) e) := linear_product_factorization_valuations.gl2_preserves_map γ h
theorem good_tuple_structure_truncated_gauge_approximation.truncation_cone_approximation.pull (Λ : chain_threshold_structure K) {a : good_tuple_structure_truncated_gauge_approximation M} (h : a.truncation_cone_approximation) : (a.pull Λ.q).truncation_cone_approximation := cocycle_rotation_degree_bounds.pull_preserves_property_under_frobenius Λ h

@[ext] structure integral_element_structure (M : finite_strict_complete_distance.{0} K) where
  b : good_tuple_structure_truncated_gauge_approximation M
  sat : b.truncation_cone_approximation

namespace integral_element_structure
instance : PartialOrder (integral_element_structure M) := PartialOrder.lift integral_element_structure.b fun _ _ => integral_element_structure.ext
theorem le_iff_forall_b_le {𝔟 approx_extension : integral_element_structure M} : 𝔟 ≤ approx_extension ↔ ∀ e, 𝔟.b e ≤ approx_extension.b e := Iff.rfl
def const (S : M.Sub Unit) : integral_element_structure M := ⟨_, good_tuple_structure_truncated_gauge_approximation.const_seq_isCompleteLattice S⟩
def combine_x (𝔟 approx_extension : integral_element_structure M) : integral_element_structure M := ⟨_, 𝔟.sat.combine_x approx_extension.sat⟩
def gen (a : good_tuple_structure_truncated_gauge_approximation M) (h : a.is_stable_under_polynomials) : integral_element_structure M := ⟨_, h.sup_isCompleteLattice⟩
def merge_two_families (𝔟 approx_extension : integral_element_structure M) : integral_element_structure M := gen _ (𝔟.sat.mul.sup_2 approx_extension.sat.mul)
def pull (Λ : chain_threshold_structure K) (𝔟 : integral_element_structure M) : integral_element_structure M := ⟨_, 𝔟.sat.pull Λ⟩
def hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (𝔟 : integral_element_structure M) : integral_element_structure N := ⟨_, 𝔟.sat.hom φ⟩
def F_gl_action_compat (γ : GL (Fin 2) K) (𝔟 : integral_element_structure M) : integral_element_structure M := ⟨_, 𝔟.sat.F_gl_action_compat γ⟩
def map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) (𝔟 : integral_element_structure M) : integral_element_structure N := gen _ (𝔟.sat.mul.map_gen_x d)

variable (𝔟 approx_extension : integral_element_structure M)
def support_pair (p : K × K) : M.Sub Unit := ⨆ e, (𝔟.b e).map (pair_to_monomial_matrix p e)
def rank_in_subset : ℝ := ⨆ e, (finite_strict_complete_distance.log_cubed_bound (𝔟.b (e + 1)) - finite_strict_complete_distance.log_cubed_bound (𝔟.b e))
def bdd_above_condition : Prop := BddAbove (Set.range fun e : ℕ => e * 𝔟.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (𝔟.b e))
def sup_value : ℝ := ⨆ e : ℕ, (e * 𝔟.rank_in_subset - finite_strict_complete_distance.log_cubed_bound (𝔟.b e))
def truncation_submodule (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).reindex_T (matrix_to_companion_matrix g e)).map (trunc K q e)

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
