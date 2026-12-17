module

public import Proofs.simple_func_measurable
public import Proofs.submodule_index_structure
import Proofs.co_ideal_hyperplane_complement

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section integral_data
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)
theorem equivariant_zeta_structure.zeta_span_commutes_with_hyp (v : finsupp_zmod_p_pow p m) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (.span _ {single_finsupp_probabilistic_independence_bounds 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c : IsCompl (.span _ {single_finsupp_probabilistic_independence_bounds 0 + v.erase 0}) (hyp (1 : transfer_structure_congruence p m) 0) := co_ideal_hyperplane_decomposition.span_one_compl_hyperplane (by simp)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, X.f_is_additive.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inr (co_ideal_hyperplane_decomposition.hyperplane_eventually_in_submodule 0)), c.sup_eq_top,
    c.inf_eq_bot, X.f_is_additive.top, X.f_is_additive.bot, infop_zero_right]
def equivariant_zeta_structure.conditional_on_K_parameters (v : finsupp_zmod_p_pow p m) : filtration_pair Ω := ⟨_, _, X.zeta_span_commutes_with_hyp v⟩
def equivariant_zeta_structure.half_module (z : ZMod (p ^ (m + 1))) : filtration_pair Ω := X.conditional_on_K_parameters (z • single_finsupp_probabilistic_independence_bounds 1)
theorem equivariant_zeta_structure.element_up_equals_zeta (z : ZMod (p ^ (m + 1))) : (X.half_module z).up = X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1) (m + 1)) := by
  simp [equivariant_zeta_structure.half_module, equivariant_zeta_structure.conditional_on_K_parameters, span_scaled_element]
theorem equivariant_zeta_structure.element_equals_zeta_hyp (z : ZMod (p ^ (m + 1))) : (X.half_module z).eval_composed_with_w_nonzero = X.ζ (hyp 1 0) := rfl
end integral_data

variable {p n : ℕ}
def witt_coefficient_product (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K := ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure filtration_data_structure_module_map_teichmuller (N : filtration_pair M) (D : ℕ) (f : WittVector p K → weighted_family M) (co : (Fin n →₀ ℕ) → weighted_family M) : Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.probability_x p D a * co I = co I * N.probability_x p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.probability_x p D a * f ξ * N.probability_x p D b = 0
  poly : ∀ ξ a (k : ℕ), N.probability_x p D a * f ξ * N.probability_x p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, witt_coefficient_product ξ I • (co I * N.probability_x p D (a + k))

structure unitary_approximation_data [Fact p.Prime] (L : ZMod (p ^ n) → filtration_pair M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (weighted_family M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → weighted_family M
  weighted_homog_coeff_homogeneous : (Fin n →₀ ℕ) → weighted_family M
  submodule_pi_construction : filtration_data_structure_module_map_teichmuller (L 0) D (fun ξ => (U ξ).1) co
  filtration_data : filtration_data_structure_module_map_teichmuller (L 0) D (fun ξ => (U ξ)⁻¹.1) weighted_homog_coeff_homogeneous
  cond_exp_invariant_under_equivalence : ∀ φ, (∀ z, (L z).commutes_with_all_tovs φ) → (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (weighted_homog_coeff_homogeneous I)
  stab_u : ∀ T, (∀ z, (L z).is_orthogonal_at_level T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (weighted_homog_coeff_homogeneous I) T
  conjugation_element_witt_ring_over_predicate_3 : ∀ ξ ε, witt_congruence_pair (units_to_order_iso ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, witt_congruence_pair (units_to_order_iso (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end entropy_decomposition_determinant.module_map_teichmuller
