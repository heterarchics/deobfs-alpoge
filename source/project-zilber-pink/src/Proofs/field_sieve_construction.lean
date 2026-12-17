module
public import Proofs.galois_field_data_construction
public import Proofs.sieve_parameter_context

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

structure field_sieve_data (sc : sieve_parameter_context) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends
    w.approximation_structure_field_sieve_construction sc.ω β q sc.n a sc.G sc.G sc.e sc.τ sc.e where
  omega_is_valid : w.monotone_predicate_le sc.ω
  iterative_join : decreasing_truncated_sequence_prop sc.n a
  le_one : ∀ m μ, a m μ ≤ 1
  supp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo
  hat : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q
  log_q_le_t : (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T

theorem field_sieve_data.scale_module {sc sc' : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q a) (hω : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hlo : sc'.lo = sc.lo) (hY : sc'.Y = sc.Y)
    (hT : sc.T ≤ sc'.T) (he : sc.e ≤ sc'.e) (hG : sc.G ≤ sc'.G) (hτ : sc'.τ ≤ sc.τ)
    (height_product_bound_height_invariance_and_dependence : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * q) :
    ∃ J' : w.field_sieve_data sc' β q a, J'.Y = J.Y := by
  obtain ⟨ω', n', T', e', τ', G', lo', Y', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩ := sc'
  dsimp only at hω hn hlo hY hT he hG hτ height_product_bound_height_invariance_and_dependence ⊢
  subst hω hn hlo hY
  refine ⟨⟨⟨J.Y, J.eqv, J.valid_implies_well_formed, J.fix, fun X hX => ?_, fun X hX => ?_⟩, J.omega_is_valid, J.iterative_join, J.le_one, J.supp,
    height_product_bound_height_invariance_and_dependence, J.log_q_le_t.trans hT⟩, rfl⟩
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hG⟩, hd.trans he⟩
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

variable {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

def multi_sieve_apply {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc β (q α) (a α)) (X : ∀ α, saturation_set → uniform_ball w.D (q α)) :
    w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun α => (J α).Y (X α)

def multi_sieve_quality {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc β (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, saturation_set → uniform_ball w.D (q α), proper_analytic_action_data (fun o α => X α o) →
    w.approximation_sequence (w.multi_sieve_apply J X) R D (ε * Real.sqrt (Fintype.card σ))

open Classical in
def evasion_condition_field_sieve_construction_2 {ν : Type} [Fintype ν] (P : Nat.Primes) (n : ℕ) (ε : ℝ)
    (E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n)) (V : ν → saturation_set → 𝓞 L) : Prop :=
  proper_analytic_action_data (fun o i => E i o) ∧ ∀ α τ', probability_x (fun o => E (α, τ') o ≠ w.gamma_existence_2 P n (τ' • V α o)) ≤ ε

open Classical in
def good_reduction_element {ν : Type} [Fintype ν] (sc : sieve_parameter_context) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → saturation_set → 𝓞 L) (x : w.W.M.F) : Prop :=
  x.step_mean = 0 ∧ w.approximation_sequence x sc.G sc.G sc.e ∧ sc.ω.weight_exception_sum_bound (1 / 10) fun P =>
    ∀ E : ν × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n), w.evasion_condition_field_sieve_construction_2 P sc.n sc.τ E V →
      dist (w.truncated_composition_in_kernel P x) (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.span_membership_set P sc.n (a i) (E i)) ≤ sc.e

end main_construction_data_additive_combinatorics_sieve

end additive_combinatorics_sieve.Field.field_galois_approximation
