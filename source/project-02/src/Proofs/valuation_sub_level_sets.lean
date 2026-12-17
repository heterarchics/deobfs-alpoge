module

public import Proofs.empty_module_placeholder
public import Proofs.matroid_realization
public import Proofs.matroid_lift_construction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N]

structure valuation_data_entropy_decomposition_determinant_2 (Q : path_2 N → Prop) (f : functional_on_states_type N) where
  T : ring_like_structure_on_relation
  U : path_2 N → T.Sub Unit
  U_zero : U path_2.zero_2 = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.tonorm_structure_entropy_decomposition_determinant.good_element_structure_derivation_valuation_approximation fun p : {x // Q x} × ℝ => T.power_2 p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ), s.good_hypotheses Q →
    T.tonorm_structure_entropy_decomposition_determinant.atom_2 (matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed s.v fun i => T.power_2 (-s.β i) (U (s.x i))) = f s

structure is_upper_bound_valuation (Q : path_2 N → Prop) (J f : functional_on_states_type N) : Prop where
  f_is_additive : entropy_admissibility Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure N ρ κ), s.good_hypotheses Q → f s ≤ J s

variable {Q : path_2 N → Prop} {J f : functional_on_states_type N} {Δ : ℕ → functional_on_states_type N}
theorem full_reduction_structure_axioms.derivative_region (h : full_reduction_structure_axioms Q J Δ) : is_upper_bound_valuation Q J J := ⟨h.f_is_additive, fun _ _ => le_rfl⟩
theorem full_reduction_structure_axioms.prime_power_valuation_bound (h : full_reduction_structure_axioms Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : is_upper_bound_valuation Q J (Δ ℓ) :=
  ⟨h.limit_of_primewise_limit.f_is_additive ℓ hℓ, h.limit_of_primewise_limit.le ℓ hℓ⟩

def additive_on_segments (Q : path_2 N → Prop) (f : functional_on_states_type N) : Prop :=
  ∀ (I : Finset N) (x x' : path_2 N) (ϑ : ℝ), Q x → Q x' → path_2.comparable_admissible_path_inner_product I x x' →
    f (zeta_function_structure.prod_mk_2 x x' ϑ) = ϑ + gaussian_truncated_expectation (path_2.distance_x I x x') ϑ

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f)
def valuation_sub_level_set (x : path_2 N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.power_2 (Real.exp t * β) (R.U (x.loc_scale (Real.exp t)))
def upper_set (x : path_2 N) (β : ℝ) : R.T.Sub Unit := R.T.sup_of_set_or_bot (Set.range (R.valuation_sub_level_set x β))
def scaled_y0_plus_theta {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : zeta_function_structure N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed s.v fun i => R.upper_set (s.x i) (b - s.β i)

end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
