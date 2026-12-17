module

public import Proofs.empty_module_placeholder_2
public import Proofs.realization_type_nonempty
public import Proofs.matroid_lift_structure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

structure valuation_data_entropy_decomposition_determinant_2 (Q : path_x N → Prop) (f : functional_on_states_type N) where
  T : ring_like_structure_on_relation
  U : path_x N → T.Sub Unit
  U_zero : U path_x.integrable_zero_2 = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.field_data fun p : {x // Q x} × ℝ => T.nat_poly_bound_growth_bound_predicates p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ), s.is_basis_x Q →
    T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image s.v fun i => T.nat_poly_bound_growth_bound_predicates (-s.β i) (U (s.x i))) = f s

structure is_upper_bound_valuation (Q : path_x N → Prop) (J f : functional_on_states_type N) : Prop where
  f_prime_additive : entropy_admissibility Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ), s.is_basis_x Q → f s ≤ J s

variable {Q : path_x N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}
theorem entropy_axioms_full.derivative_region (h : entropy_axioms_full Q J Δ) : is_upper_bound_valuation Q J J :=
  ⟨h.f_prime_additive, fun _ _ => le_rfl⟩
theorem entropy_axioms_full.relation_Q_J_Delta_prime_holds (h : entropy_axioms_full Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : is_upper_bound_valuation Q J (Δ ℓ) :=
  ⟨h.limit_of_primewise_limit.f_prime_additive ℓ hℓ, h.limit_of_primewise_limit.le ℓ hℓ⟩
def additive_on_segments (Q : path_x N → Prop) (f : functional_on_states_type N) : Prop :=
  ∀ (I : Finset N) (x x' : path_x N) (ϑ : ℝ), Q x → Q x' → path_x.comparable_admissible_path_inner_product I x x' →
    f (zeta_measure_structure.pair_height_add x x' ϑ) = ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f)
def valuation_sub_level_set (x : path_x N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.nat_poly_bound_growth_bound_predicates (Real.exp t * β) (R.U (x.scaling (Real.exp t)))
def zero_t (x : path_x N) (β : ℝ) : R.T.Sub Unit := R.T.sup_of_set_or_bot (Set.range (R.valuation_sub_level_set x β))
def scaled_y0_plus_theta {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : zeta_measure_structure N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image s.v fun i => R.zero_t (s.x i) (b - s.β i)

end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
