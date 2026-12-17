import Proofs.shifted_submodule_measure
import Proofs.rational_approximation_shadow
import Proofs.sieve_approximation_bounds_4
import Proofs.schanuel_constants
import Proofs.good_regime_eventual_bounds
import Proofs.rational_approximation_asymptotics
import Proofs.power_ordering_triple_approx
import Proofs.probabilistic_approximation
import Proofs.dense_subgroup_approximation
import Proofs.probabilistic_approximation_base

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.schanuel_constants_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

section step_finite_decomposition
variable [K : growth_parameters] {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ}

theorem g_lift_monotone {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in sc_filter,
    (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [seqs_positive_antitone, ordering_chain_eventually] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem eventually_rational_approximation_property_probabilistic_independence_bounds_2.mono {j a a' c c' : ℕ} (h : eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a' c' := by
  filter_upwards [h, g_lift_monotone ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem eventually_approx_in_range.mono {C₁ : ℝ} {j a c c' : ℕ} (h : eventually_approx_in_range d n C₀ C₁ j a c) (hc : c ≤ c') :
    eventually_approx_in_range d n C₀ C₁ j a c' := by
  filter_upwards [h, g_lift_monotone (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [bounded_by_m (n : ℝ)] [bounded_by_m (C₀ : ℝ)] [bounded_by_m C]

end step_finite_decomposition

open Classical in
def sieving_main_condition {A : adelic_structure} (d : entropy_structure A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        combinatorial_structure_probabilistic_independence_bounds_2 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').variance_and_distance_property ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : product_finite_type → ℤ), C * t ≤ z → z ≤ C₁ * J → distribution_approximation J z L →
        ∃ (y : A.M.F) (option_condition : Finset ℕ), A.finite_step_range_condition y ∧ y.step_mean = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * eval_option_pl_u (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (option_condition.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ option_condition → ∀ (E : product_finite_type → ZMod ((p : ℕ) ^ n)) (I : Finset pair_index_type_entropy_decomposition_determinant),
              uniform_random_variable E →
            tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker E) I → tree_node_tree_pullback_submodule.is_pull_family (Setoid.ker L) I →
            approx_probability I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.fiber_map_x p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
                (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end bounded_height_framework.schanuel_constants_2
