import Proofs.algebraic_closure_quotient
import Proofs.frobenius_transcendence_degree
import Proofs.valuation_transcendence_extension
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

theorem node_image [IsAlgClosed k] [Algebra k Ω] (E : IntermediateField k Ω) [PerfectField E] (y : ι → Ω) (n : ℕ)
    (hn : trace_and_rank_formula k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), witt_ideal E y' = witt_ideal E y → valuation_ideal_condition O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b :=
  valuation_dominance_algebraic_independence.node_image E y n hn

variable [IsAlgClosed k] [CharZero k]

theorem zeta_function_exists [Algebra k Ω] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0) (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d)
    [FiniteDimensional (adjoin k (quotient_set_of_family a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O (φ ∘ a) = value_group_of_family O a ^ d * O.valuation g) :
    ∃ (T : graded_system k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (quotient_set_of_family q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.ack_le_add_iter q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ value_group_of_family O a ^ r :=
  existence_of_special_tuple_with_valuation_control φ a ha g hg d hd h

namespace graded_system
variable (S : graded_system k) [Algebra k Ω]
theorem quotient_property : S.chain_and_tails_property := fun p hp h => absurd (Nat.cast_eq_zero.1 h) hp.ne_zero

theorem quotient_extension_existence {y : S.ι → Ω} (hy : S.span_relation_weighted_sum_generators y) (φ : S.subfield_gen y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.ack_le_add_iter y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (quotient_set_of_family y) : Set Ω))
    (hst : ∀ a : S.subfield_gen y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ witt_ideal k (Sum.elim y q) ∧ trace_and_rank_formula k (s : Set Ω) + 1 = Q.T.n ∧
      trace_and_rank_formula k (quotient_set_of_family q) + 1 = Q.T.n ∧ ∀ a ∈ quotient_set_of_family q, IsAlgebraic (adjoin k (s : Set Ω)) a :=
  algebraic_closure_transfer.quotient_extension_existence S hy φ hφ s hs hst

theorem quotient_iteration_bound [IsAlgClosed Ω] (w : ℕ → S.ι → Ω) (hw : ∀ u, S.is_pull_family (w u) ∧ w u ≠ 0 ∧ S.ack_le_add_iter (w (u + 1)) = w u)
    (h_ideal_membership_3 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → multivariate_ideal_membership {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ multivariate_ideal_membership s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (pred_trace : ∀ u ∈ s, trace_and_rank_formula (E u) (quotient_set_of_family (w u)) = m)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (quotient_set_of_family (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, multivariate_ideal_membership {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ multivariate_ideal_membership s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ witt_ideal k (Sum.elim (w u) q) ∧ (∀ a ∈ quotient_set_of_family q, IsAlgebraic (E u) a) ∧ (S.span_relation_weighted_sum_generators (w u) → quotient_set_of_family q ⊆ E u) :=
  algebraic_closure_transfer.quotient_iteration_bound S w hw h_ideal_membership_3 s hs E m β pred_trace nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hb hle
end graded_system

namespace Quot
variable {S : graded_system k} (Q : Quot S)
theorem submodule_filter_set {x : S.ι → k} (hx : S.strong_nondegeneracy x) : ∃ (A : Finset (ℕ × (Q.T.ι → k))) (n₀ : ℕ), (∀ p ∈ A, Q.T.strong_nondegeneracy p.2) ∧
    ∀ n ≥ n₀, ∀ q : Q.T.ι → k, q ≠ 0 → Q.D ≤ witt_ideal k (Sum.elim (S.ack_le_add_iter^[n] x) q) →
      ∃ p ∈ A, ∃ (j : ℕ) (c : k), n = p.1 + Q.b * j ∧ q = c • Q.T.ack_le_add_iter^[j] p.2 :=
  frobenius_degree_bound.submodule_filter_set Q hx

theorem node_image : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), witt_ideal k (Sum.elim y q) = Q.D → S.is_good_prime D → D ∉ C → valuation_ideal_condition O y D →
    (∃ a ∈ adjoin k (quotient_set_of_family q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      valuation_cover O (S.subfield_gen y) (adjoin k (quotient_set_of_family q)) ∧ valuation_cover O (adjoin k (quotient_set_of_family q)) (S.subfield_gen y) :=
  valuation_dominance_algebraic_independence.finite_exceptional_ideal_valuation_equivalence Q

end Quot

end
end reduction_valuation_roth
