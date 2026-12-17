module
public import Proofs.binomial_cone_transform
public import Proofs.level_set_submodule
public import Proofs.finsupp_indicator_linear
public import Proofs.norm_scaling_ramified
public import Proofs.zeta_cone_valuation
public import Proofs.zeta_cone_embedding
public import Proofs.tor_inverse_pairing

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ)

theorem zeta_multiplicativity (k : ℕ →₀ ℤ) (w : finsupp_zmod_p_pow p m) (j : ℕ) : eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : Unit) => X.ζ (span_scaled_element w j) := by
  exact finsupp_indicator_and_diagonal_map.zeta_multiplicativity X k w j

theorem ramified_product_expansion (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → finsupp_zmod_p_pow p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    eventually_bounded_family (X.sum_inr_zero_extension k) p fun _ (_ : Unit) => span_of_finset_pairwise Finset.univ fun i => a i • X.ζ (span_scaled_element (w i) (j i)) := by
  exact norm_scaling_ramified_product.ramified_product_expansion X k w j a

theorem up_vanishes_on_singleton (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.sum_inr_zero_extension k).up.pushforward_measure {a} = 0 := by
  exact zeta_cone_embedding.up_vanishes_on_singleton X hκ hk a

theorem up_of_additive (k k' : ℕ →₀ ℤ) : (X.sum_inr_zero_extension (k + k')).up = (X.sum_inr_zero_extension k).up ⊞₂ (X.sum_inr_zero_extension k').up := by
  exact lp_embedding_properties.up_of_additive X k k'

theorem up_of_nonneg {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.sum_inr_zero_extension k).up = span_of_finset_pairwise k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p m)) := by
  exact lp_embedding_properties.up_of_nonneg X hk

theorem tor_inverse_pairing_2 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : eventually_bounded_family (X.sum_inr_zero_extension k) p y) (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    approx_convergence p (fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D (t i)) • y D i := by
  exact tor_inverse_pairing.tor_inverse_pairing_2 X h t

end spectral_character_approximation.cone_evaluation_bounds
