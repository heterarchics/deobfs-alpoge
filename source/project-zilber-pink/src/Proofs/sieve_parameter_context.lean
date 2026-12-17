module
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

structure Parameters where
  β : ℝ
  η : ℝ
  K : ℕ
  beta_pos_x : 0 < β
  h_eta_pos_3 : 0 < η
  eta_bound_5 : η ≤ 1 / 50

namespace Parameters

def scaled_indicator (g : Parameters) (i : ℕ) : Set ℝ := Set.Ioc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))

end Parameters

structure CoefficientData (g : Parameters) where
  φ : ℕ → ℝ≥0
  f : ℕ → ℕ
  phi_le_one : ∀ i, φ i ≤ 1
  φ_one : ∀ i, 2 ≤ f i → φ i = 1

namespace CoefficientData
variable {g : Parameters} (s : CoefficientData g)

def iterative_join : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range g.K, if m < s.f i then s.φ i * (g.scaled_indicator i).indicator 1 μ else 0

def weighted_sum_phi (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.φ i : ℝ) * (g.scaled_indicator i).indicator 1 μ

def weighted_sum_f (μ : ℝ) : ℝ := ∑ i ∈ Finset.range g.K, (s.f i : ℝ) * (g.scaled_indicator i).indicator 1 μ

def morphism_structure (hi : ℝ) : Prop := ∀ i < g.K, s.φ i ≠ 0 → s.f i ≠ 0 → g.β * Real.exp ((i + 1) * g.η) ≤ hi

end CoefficientData

structure sieve_parameter_context where
  ω : prime_weight_structure
  n : ℕ
  T : ℝ
  e : ℝ
  τ : ℝ
  G : ℝ
  lo : ℝ
  Y : ℝ
  scaled_component_has : ω.bounded_support_step lo Y
  n_at_least_one : 1 ≤ n
  log_bound_13 : n * Real.log Y ≤ T
  sc_T_lower_bound : 100 ≤ T
  t_upper_bound : T ≤ G
  chain_edge_lengths_positive : 0 < e
  degree_bound_under_map_over_morphism : e ≤ 1 / T
  tau_positive : 0 < τ
  tau_le_bound_2 : τ ≤ (e / T) ^ 4
  scale_bound : (G / e) ^ 20 ≤ ω.Λ

def field_setup (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) (T' : ℝ) : Prop :=
  (g.K : ℝ) ≤ T' ∧ Real.exp (g.K * g.η) ≤ T' ∧ T' ^ c ≤ g.β ∧ (g.β * T') ^ c ≤ sc.lo ∧
    (g.β * T') ^ c ≤ sc.ω.Λ ∧ sc.lo = (⌊sc.lo⌋₊ : ℝ) ∧ sc.ω.frame_prop_condition ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ sc.Y ≤ 2 * sc.lo

def parameter_constraints_main_result_estimates (c : ℕ) (sc : sieve_parameter_context) (g : Parameters) : Prop := (sc.e ≤ (sc.T ^ c)⁻¹ ∧ g.β⁻¹ ≤ sc.τ) ∧ field_setup c sc g sc.T

structure flat_sequence (g : Parameters) (L : ℕ) where
  amf_construction : ℕ → ℕ
  anti : Antitone amf_construction
  flat : ∀ i < L, amf_construction i = amf_construction 0
  zero : ∀ i, g.K ≤ i → amf_construction i = 0

namespace flat_sequence
variable {g : Parameters} {L : ℕ} (t : flat_sequence g L)

def n : ℕ := t.amf_construction 0

def min_remainder (i : ℕ) : ℕ := t.amf_construction i - t.amf_construction (i + L)

def flat_sequence_weight (μ : ℝ) : ℝ :=
  if μ ≤ g.β then (t.amf_construction 0 : ℝ) else ∑ i ∈ Finset.range g.K, (t.amf_construction i : ℝ) * (g.scaled_indicator i).indicator 1 μ

def truncated_indicator_sum (iA : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  ∑ i ∈ Finset.range iA, if m < t.min_remainder i then (g.scaled_indicator i).indicator 1 μ else 0

end flat_sequence

def Parameters.interval_indicator_sum (g : Parameters) (i₀ i₁ : ℕ) : ℕ → ℝ → ℝ≥0 := fun m μ =>
  if m = 0 then ∑ i ∈ Finset.Ico i₀ i₁, (g.scaled_indicator i).indicator 1 μ else 0

namespace main_construction_data_additive_combinatorics_sieve
variable (w : main_construction_data_additive_combinatorics_sieve)

structure field_sieve_data (sc : sieve_parameter_context) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.approximation_structure_field_sieve_construction sc.ω q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  iterative_join : decreasing_truncated_sequence_prop sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * sc.Y ^ sc.n ≤ sc.τ * q
  log_q_le_t : Real.log q ≤ sc.T

theorem field_sieve_data.scale_module {sc sc' : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ) (height_product_bound_height_invariance_and_dependence : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.field_sieve_data sc' q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ height_product_bound_height_invariance_and_dependence ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.iterative_join, J.le_one, J.supp, height_product_bound_height_invariance_and_dependence,
    J.log_q_le_t.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy.mono hG hG, hd.trans he⟩
  · have h := J.names X hX
    unfold permutation_encoding_structure prime_weight_structure.weight_exception_sum_bound at h ⊢
    classical
    refine le_trans ?_ (h.trans he)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hP
      simp only [Finset.mem_filter] at hP ⊢
      exact ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
    · intro P _ _
      exact sc.ω.nonneg P

variable {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def multi_sieve_apply {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (X : ∀ α, saturation_set → ZMod (q α)) : w.A.M.F :=
  span_of_finset_pairwise Finset.univ fun α => (J α).Y (X α)

def multi_sieve_quality {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, saturation_set → ZMod (q α), proper_analytic_action_data (fun ω α => X α ω) →
    w.approximation_sequence (w.multi_sieve_apply J X) R D (ε * Real.sqrt (Fintype.card σ))

def good_reduction_element (sc : sieve_parameter_context) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → saturation_set → ℤ) (x : w.A.M.F) : Prop :=
  x.step_mean = 0 ∧ w.approximation_sequence x sc.G sc.G sc.e ∧ sc.ω.weight_exception_sum_bound (1 / 10) fun P =>
    ∀ E : σ → saturation_set → ZMod ((P : ℕ) ^ sc.n), proper_analytic_action_data (fun ω α => E α ω) →
      (∀ α, probability_x (fun ω => E α ω ≠ real_span_lie _ (V α) ω) ≤ sc.τ) →
      dist (w.A.field_map P x) (span_of_finset_pairwise Finset.univ fun α => w.span_membership_set P sc.n (a α) (E α)) ≤ sc.e

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve
