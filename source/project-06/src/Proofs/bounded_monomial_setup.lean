module

public import Proofs.unitary_approximation_setup
public import Proofs.weighted_finsupp_ideal
import Proofs.finsupp_weight_bounds

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev alg_hom_rename : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ := fun β => β.1.2
variable {dep}
def gen_set_at_j (dep : ι → ℕ) (T : Finset ι) : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := Finset.univ.filter fun β => β.1.1 ∈ T
def extended_index_type_sieve_bilinear_intersection_axioms (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : graded_ideal_witt_constructions.grid_index_type dep // graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N}
theorem finiteness_of_bounded_monomials (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (extended_index_type_sieve_bilinear_intersection_axioms p dep N) :=
  ((graded_ideal_witt_constructions.bounded_weight_set_finite_partition_series_bounds (w := fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (1 : ι → ℝ) β.1.1 / (p : ℝ) ^ β.1.2)
    (fun _ => div_pos one_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) N).subset
    fun a (ha : graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N) => ha.le).to_subtype
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (extended_index_type_sieve_bilinear_intersection_axioms p dep N) := @Fintype.ofFinite _ (finiteness_of_bounded_monomials p N)

structure lifted_basis_structure (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (alg_closure_zmod_p_unitary_approximation_setup p) A] (T : graded_ideal_witt_constructions.grid_index_type (graded_ideal_witt_constructions.shifted_j dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, graded_ideal_witt_constructions.computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₗ[alg_closure_zmod_p_unitary_approximation_setup p] graded_ideal_witt_constructions.filtration_dual p dep (alg_closure_zmod_p_unitary_approximation_setup p) N
  e : (ι → ℤ) → graded_ideal_witt_constructions.computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep
  ϱ : graded_ideal_witt_constructions.computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₐ[alg_closure_zmod_p_unitary_approximation_setup p] A
  μ : graded_ideal_witt_constructions.computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₐ[alg_closure_zmod_p_unitary_approximation_setup p] A
  dist : graded_ideal_witt_constructions.lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π e
  lift : graded_ideal_witt_constructions.Lift p (alg_closure_zmod_p_unitary_approximation_setup p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (extended_index_type_sieve_bilinear_intersection_axioms p dep N) (alg_closure_zmod_p_unitary_approximation_setup p) (graded_ideal_witt_constructions.filtration_dual p dep (alg_closure_zmod_p_unitary_approximation_setup p) N)
  ad_action_injective_on_basis : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure full_setup_structure (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)
  κ : ℝ
  X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ
  P : sieve_parameter_conditions
  ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ
  generator_difference : ℕ
  m : cell_lifting_data X P generator_difference
  cut : P.R + P.Δ + 3 ≤ p
  h : lifted_basis_structure p (dep := dep) m.a.T generator_difference P.N
attribute [instance] full_setup_structure.hp

namespace full_setup_structure
variable (S : full_setup_structure dep)
def weighted_product_of_powers : ℝ := ∏ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, (S.p : ℝ) ^ β.1.2
def ceiling_of_N : ℕ := ⌈S.P.N⌉₊
def cons_bit (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) := {d | ∀ β, d β / S.p ^ S.generator_difference = t β}
def stab_sup_pi (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.sub_2 (S.cons_bit t)
def row_op_closed_property (s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (f : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.generator_difference • s) * f
def frobenius_element (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def psi_bot_comap : S.m.N.Sub Unit := Sub.comap_algEndo (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.ceiling_of_N))) ⊥
structure span_relation_weighted_sum_generators (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.weighted_product_of_powers * log_cubed_bound (S.stab_sup_pi t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.weighted_product_of_powers * log_cubed_bound (S.stab_sup_pi t ⊓ S.psi_bot_comap) ≤ C * S.P.ε * S.P.r
def evaluated_function : Matrix Unit (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) S.m.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def sub_with_lift (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
  (S.stab_sup_pi t).pow _ ⊓ Sub.sub_matrix_comap S.evaluated_function (S.m.lift Z)
def submodule_from_submodule (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (b : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N)) : S.m.N.Sub (extended_index_type_sieve_bilinear_intersection_axioms S.p dep S.P.N) :=
  rel_prod_x (b.map S.h.bas.equivFun.toLinearMap) (S.stab_sup_pi t)
def sub_from_integer_weights (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (finset_sum_zf (gen_set_at_j dep T)) 0 ((gen_set_at_j dep T).card * S.P.A - θ) ⊔ S.X.computable_with_exp_bound S.P
def submodule_from_integer_weights_linear (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N) :=
  graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.int_to_witt_vector S.p (alg_closure_zmod_p_unitary_approximation_setup S.p) z) (graded_ideal_witt_constructions.indicator_function_graded_ideal_witt_constructions T) θ)
def sub_from_real_weights (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.computable_with_exp_bound S.P
def submodule_from_real_weights_linear (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (alg_closure_zmod_p_unitary_approximation_setup S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N) :=
  graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) S.P.N (graded_ideal_witt_constructions.weight_lt_submodule_graded_ideal_witt_constructions_2 S.p dep (alg_closure_zmod_p_unitary_approximation_setup S.p) (fun l => ω l) γ)
end full_setup_structure

def uniformly_eventually_holds_unitary_approximation_setup (dep : ι → ℕ) (Q : full_setup_structure dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : full_setup_structure dep, S.P.ε ≤ ε₀ → Q S C

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
