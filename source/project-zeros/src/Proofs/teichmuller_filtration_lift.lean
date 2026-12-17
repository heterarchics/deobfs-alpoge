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
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)
theorem equivariant_zeta_structure.span_orthogonality_in_finsupp_zmod (v : finsupp_zmod_p_pow p m) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (.span _ {single_finsupp_probabilistic_independence_bounds 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c := co_ideal_hyperplane_decomposition.span_v_compl_hyp (a := 0) (v := single_finsupp_probabilistic_independence_bounds 0 + v.erase 0) (by simp)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, X.f_prime_additive.mod _ _ (.inl (Submodule.fg_span_singleton _))
    (.inr (co_ideal_hyperplane_decomposition.hyp_one_is_principal 0)), c.sup_eq_top, c.inf_eq_bot, X.f_prime_additive.top, X.f_prime_additive.bot,
    op_zero_right]
def equivariant_zeta_structure.step_function_neg_half (v : finsupp_zmod_p_pow p m) : filtration_pair Ω := ⟨_, _, X.span_orthogonality_in_finsupp_zmod v⟩
def equivariant_zeta_structure.span_abbrev (z : ZMod (p ^ (m + 1))) : filtration_pair Ω := X.step_function_neg_half (z • single_finsupp_probabilistic_independence_bounds 1)
theorem equivariant_zeta_structure.up_lift_formula (z : ZMod (p ^ (m + 1))) :
    (X.span_abbrev z).up = X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0 + z • single_finsupp_probabilistic_independence_bounds 1) (m + 1)) := by
  simp [equivariant_zeta_structure.span_abbrev, equivariant_zeta_structure.step_function_neg_half, span_scaled_element, Finsupp.erase_single_ne]
theorem equivariant_zeta_structure.element_equals_zeta_hyp (z : ZMod (p ^ (m + 1))) : (X.span_abbrev z).eval_composed_with_w_nonzero = X.ζ (hyp 1 0) := rfl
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
  submodule_pi_construction : growth_data_exponential_sum_lattice_energy (L 0) D (fun ξ => (U ξ).1) co
  filtration_data : growth_data_exponential_sum_lattice_energy (L 0) D (fun ξ => (U ξ)⁻¹.1) weighted_homog_coeff_homogeneous
  averaging_transitivity : ∀ φ, (∀ z, (L z).commutes_with_all_tovs φ) →
    (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (weighted_homog_coeff_homogeneous I)
  stab_u_alpha : ∀ T, (∀ z, (L z).is_orthogonal_at_level T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (weighted_homog_coeff_homogeneous I) T
  conjugation_element_witt_ring_over_predicate_3 : ∀ ξ ε, corner_distance_structure (units_to_order_iso_sub ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, corner_distance_structure (units_to_order_iso_sub (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end entropy_decomposition_determinant.module_map_teichmuller
