module

public import Proofs.unitary_approximation_setup
public import Proofs.weighted_finsupp_ideal
import Proofs.weight_bound_finitely_supported

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
open finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_4

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev alg_hom_rename : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ := fun β => β.1.2
variable {dep}
def gen_set_at_j (dep : ι → ℕ) (T : Finset ι) : Finset (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) :=
  Finset.univ.filter fun β => β.1.1 ∈ T
def separating_model_data (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type :=
  {a : graded_ideal_witt_constructions.spanning_communicator_condition dep // graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N}
theorem bounded_weight_finite (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (separating_model_data p dep N) :=
  Set.Finite.to_subtype (s := {a | graded_ideal_witt_constructions.weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N})
    ((graded_ideal_witt_constructions.bounded_weight_set_finite_partition_series_bounds
      (w := fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => 1 / (p : ℝ) ^ β.1.2)
      (fun _ => one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.Prime.pos Fact.out)) _)) N).subset
      (Set.setOf_subset_setOf.2 fun _ => le_of_lt))
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (separating_model_data p dep N) :=
  @Fintype.ofFinite _ (bounded_weight_finite p N)

structure p_adic_hodge_data (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (peirce_condition p) A]
    (T : graded_ideal_witt_constructions.spanning_communicator_condition (graded_ideal_witt_constructions.shifted_j dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (peirce_condition p) dep →ₗ[peirce_condition p] graded_ideal_witt_constructions.filtration_dual p dep (peirce_condition p) N
  e : (ι → ℤ) → graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (peirce_condition p) dep
  ϱ : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (peirce_condition p) dep →ₐ[peirce_condition p] A
  μ : graded_ideal_witt_constructions.main_hypotheses_bundle_automorphic_transfer_framework_2 (peirce_condition p) dep →ₐ[peirce_condition p] A
  dist : graded_ideal_witt_constructions.lifting_structure_graded_ideal_witt_constructions p dep (peirce_condition p) π e
  lift : graded_ideal_witt_constructions.Lift p (peirce_condition p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (separating_model_data p dep N) (peirce_condition p) (graded_ideal_witt_constructions.filtration_dual p dep (peirce_condition p) N)
  ad_action_injective_on_basis : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure full_setup_structure (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : finite_strict_complete_distance.{0} (peirce_condition p)
  κ : ℝ
  X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ
  P : valid_params_probabilistic_independence_bounds
  ok : P.base_change_data (alg_hom_rename dep) κ
  indicator_vec : ℕ
  m : cell_lifting_data X P indicator_vec
  cut : P.R + P.Δ + 3 ≤ p
  h : p_adic_hodge_data p (dep := dep) m.a.T indicator_vec P.N
attribute [instance] full_setup_structure.hp

namespace full_setup_structure
variable (S : full_setup_structure dep)
def weighted_product_of_powers : ℝ := ∏ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, (S.p : ℝ) ^ β.1.2
def exists_le_A_k_R : ℕ := ⌈S.P.N⌉₊
def cons_bit (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) : Set (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) :=
  {d | ∀ β, d β / S.p ^ S.indicator_vec = t β}
def div_nat_map (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.sub_2 (S.cons_bit t)
def row_op_closed_property (s : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (f : S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.indicator_vec • s) * f
def sc_reaches_class (β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) : S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def equiv_extension_pointwise_iff : S.m.N.Sub Unit := Sub.sub_comap_by_endomorphism (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.exists_le_A_k_R))) ⊥
structure field_data (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.weighted_product_of_powers * theta_log_map (S.div_nat_map t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.weighted_product_of_powers * theta_log_map (S.div_nat_map t ⊓ S.equiv_extension_pointwise_iff) ≤ C * S.P.ε * S.P.r
def evaluated_function : Matrix Unit (separating_model_data S.p dep S.P.N) S.m.N.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def sub_with_lift (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (separating_model_data S.p dep S.P.N) :=
  (S.div_nat_map t).pow _ ⊓ Sub.sub_comap_matrix S.evaluated_function (S.m.lift Z)
def minimal_sub_object (t : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep → ℕ)
    (b : Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N)) :
    S.m.N.Sub (separating_model_data S.p dep S.P.N) :=
  pair_map_from_product (b.map S.h.bas.equivFun.toLinearMap) (S.div_nat_map t)
def omega_sub_with_z (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (Z_F_family (gen_set_at_j dep T)) 0 ((gen_set_at_j dep T).card * S.P.A - θ) ⊔
    S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P
def submodule_from_z_T_theta (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N) :=
  graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (peirce_condition S.p) S.P.N
    (graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (peirce_condition S.p) (graded_ideal_witt_constructions.int_to_witt_vector S.p (peirce_condition S.p) z)
      (graded_ideal_witt_constructions.coefficients_small_mod_p T) θ)
def omega_sub_with_weights (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.main_hypotheses_bundle_automorphic_transfer_framework_2 S.P
def submodule_from_weights_gamma (ω : ι → ℝ≥0) (γ : ℝ) :
    Submodule (peirce_condition S.p) (graded_ideal_witt_constructions.filtration_dual S.p dep (peirce_condition S.p) S.P.N) :=
  graded_ideal_witt_constructions.dual_annihilator_of_submodule S.p dep (peirce_condition S.p) S.P.N
    (graded_ideal_witt_constructions.weight_lt_submodule_graded_ideal_witt_constructions_2 S.p dep (peirce_condition S.p) (fun l => ω l) γ)
end full_setup_structure

def uniformly_eventually_holds_unitary_approximation_setup (dep : ι → ℕ) (Q : full_setup_structure dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : full_setup_structure dep, S.P.ε ≤ ε₀ → Q S C

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup
