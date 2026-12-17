module

public import Proofs.measurable_function_basics
public import Proofs.submodule_index_structure
import Proofs.hyperplane_complement

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section integral_data
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)
theorem equivariant_zeta_structure.span_orthogonality_in_finsupp_zmod (v : localization_at_prime_derivation_existence_localization p m) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (.span _ {single_finsupp_probabilistic_independence_bounds 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c := co_ideal_hyperplane_decomposition.span_v_compl_hyp (a := 0) (v := single_finsupp_probabilistic_independence_bounds 0 + v.erase 0) (by simp)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, X.f_prime_additive.mod _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (co_ideal_hyperplane_decomposition.hyp_one_is_principal 0)), c.sup_eq_top, c.inf_eq_bot, X.f_prime_additive.top, X.f_prime_additive.bot,
    op_zero_right]
def equivariant_zeta_structure.tower_10_pow_100 (v : localization_at_prime_derivation_existence_localization p m) : filtration_pair Ω := ⟨_, _, X.span_orthogonality_in_finsupp_zmod v⟩
def equivariant_zeta_structure.lift_additivity_formula (z : ZMod (p ^ (m + 1))) : filtration_pair Ω := X.tower_10_pow_100 (z • single_finsupp_probabilistic_independence_bounds 1)
theorem equivariant_zeta_structure.up_lift_formula (z : ZMod (p ^ (m + 1))) :
    (X.lift_additivity_formula z).up = X.ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1) (m + 1)) := by
  simp [equivariant_zeta_structure.lift_additivity_formula, equivariant_zeta_structure.tower_10_pow_100, height_inv_real_le_two, Finsupp.erase_single_ne]
theorem equivariant_zeta_structure.element_equals_zeta_hyp (z : ZMod (p ^ (m + 1))) : (X.lift_additivity_formula z).bounded_of_succ = X.ζ (hyp 1 0) := rfl
end integral_data

variable {p n : ℕ}
def monomial_product_module_map_teichmuller (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K :=
  ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure growth_data_exponential_sum_lattice_energy (N : filtration_pair M) (D : ℕ) (f : WittVector p K → weighted_family M) (co : (Fin n →₀ ℕ) → weighted_family M) :
    Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.probability_x p D a * co I = co I * N.probability_x p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.probability_x p D a * f ξ * N.probability_x p D b = 0
  poly : ∀ ξ a (k : ℕ), N.probability_x p D a * f ξ * N.probability_x p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, monomial_product_module_map_teichmuller ξ I • (co I * N.probability_x p D (a + k))

structure approximate_lift_structure [Fact p.Prime] (L : ZMod (p ^ n) → filtration_pair M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (weighted_family M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → weighted_family M
  weighted_homog_coeff_homogeneous : (Fin n →₀ ℕ) → weighted_family M
  adjusted_value : growth_data_exponential_sum_lattice_energy (L 0) D (fun ξ => (U ξ).1) co
  filtration_data : growth_data_exponential_sum_lattice_energy (L 0) D (fun ξ => (U ξ)⁻¹.1) weighted_homog_coeff_homogeneous
  mapped_G_satisfies_condition : ∀ φ, (∀ z, (L z).commutes_with_all_tovs φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (weighted_homog_coeff_homogeneous I)
  lift_matrix_invariance : ∀ T, (∀ z, (L z).is_orthogonal_at_level T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (weighted_homog_coeff_homogeneous I) T
  cocycle_property : ∀ ξ ε, witt_congruence_pair (units_to_order_iso_sub ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, witt_congruence_pair (units_to_order_iso_sub (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end entropy_decomposition_determinant.module_map_teichmuller
