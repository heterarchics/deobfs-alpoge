import Proofs.shafarevich_tate_conjecture
import Proofs.ramification_finiteness_2
import Proofs.integral_points_abelian_variety

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec elimination_height_bounds NumberField Height Matrix Module ring_automorphism_lifting.K

def period_domain_hypothesis : Prop := ∀ g, ∃ (n : ℕ) (K : field_structure_def) (_ : NumberField K) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (S : Finset (rule_entry K))
  (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _) (u : _ →+ valuation_ring_structure X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ (∀ w ∉ S, ramification_condition_ramification_uniformization X w) ∧ (∀ (w : rule_entry K) (E : padic_data w), n < E.p → ramification_condition_ramification_uniformization X w) ∧ schematization_data (U := U) t u ∧ symmetric_positive_definite_imaginary Ω ∧
    N.det ≠ 0 ∧ ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

theorem period_domain_hypothesis_proved : period_domain_hypothesis := fun g => by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, a, b⟩ := integral_points_condition_holds g
  obtain ⟨⟨n, hn⟩, S, hS⟩ := ramification_finiteness_proved K X
  exact ⟨n, K, inferInstance, X, S, σ, U, t, u, Ω, N, a, hS, hn, b⟩

def computable_bound_hypothesis : Prop := ∃ (M : ℕ → ℕ) (D A : ℕ × ℕ × ℕ → ℕ), Computable M ∧ Computable D ∧ Computable A ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d k, k ≠ 0 → bounded_height_point_with_matrix g (M g) d k (D (g, d, k)) (A (g, d, k))

theorem computable_pair_implies_bound_hypothesis (h : exists_computable_pair_relation_with_computability) : computable_bound_hypothesis := by
  obtain ⟨e, C, he, hC, gauss_norm⟩ := h
  obtain ⟨M, C, hM, hC, h⟩ := (formal_system_implies e C gauss_norm).2 he hC
  obtain ⟨D, hD, p⟩ := computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_3
  have add := Primrec.nat_add.to_comp
  have n : Computable fun x : ℕ × ℕ × ℕ => D (x.1 + M x.1 + x.2.1 + x.2.2) :=
    hD.comp (add.comp (add.comp (add.comp .fst (hM.comp .fst)) (Computable.fst.comp .snd)) (Computable.snd.comp .snd))
  let s (g k : ℕ) : ℕ := k.rec 0 fun i r => r + C g i
  have le (g k) : ∀ i < k, C g i ≤ s g k := by
    induction k with
    | zero => exact nofun
    | succ k r =>
      exact fun i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => (r i l).trans le_self_add) fun q => q ▸ le_add_self
  refine ⟨M, _, fun x => D (x.1 + M x.1 + x.2.1 + x.2.2) * s x.1 (D (x.1 + M x.1 + x.2.1 + x.2.2) + 1), hM, n,
    Primrec.nat_mul.to_comp.comp n (Computable.nat_rec (Computable.succ.comp n) (.const 0)
      (add.comp (Computable.snd.comp .snd) (hC.comp (Computable.fst.comp .fst)
        (Computable.fst.comp .snd))).to₂), fun g => ?_⟩
  obtain ⟨a, b, c⟩ := h g
  exact ⟨a, b, fun d k z => p g _ d k _ _ a b z c fun i l => le g _ i (Nat.lt_succ_of_le l)⟩

end matrix_quadratic_forms_2
