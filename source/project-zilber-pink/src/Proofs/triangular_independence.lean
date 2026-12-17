import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

namespace bilinear_form_shift_operator

open Submodule

section permutation_matching

variable {K T : Type} [Field K] {r : ℕ} (col : T → Fin r → K) (S : ℕ → Set T)

private def triangular_independence_condition {m : ℕ} (p : Fin m → T) (t : Fin m → ℕ) : Prop :=
  LinearIndependent K (fun j => col (p j)) ∧ (∀ j, p j ∈ S (t j)) ∧
    ∀ j n, t j = n + 1 → ∀ q ∈ S n, col q ∈ span K ((fun i => col (p i)) '' {i | i < j})

private lemma exists_column_not_in_span (hS : span K (col '' ⋃ t, S t) = ⊤) {m : ℕ} (hm : m < r)
    (v : Fin m → Fin r → K) : ∃ t, ∃ q ∈ S t, col q ∉ span K (Set.range v) := by
  by_contra h
  push Not at h
  have hle : span K (col '' ⋃ t, S t) ≤ span K (Set.range v) := by
    rw [span_le]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hq
    exact h t q ht
  rw [hS, top_le_iff] at hle
  have hcard := finrank_range_le_card (R := K) v
  unfold Set.finrank at hcard
  rw [hle, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hcard
  omega

private lemma exists_triangular_independent_selection (hS : span K (col '' ⋃ t, S t) = ⊤) :
    ∀ m ≤ r, ∃ (p : Fin m → T) (t : Fin m → ℕ), triangular_independence_condition col S p t := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun j => j.elim0, fun j => j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, t, hli, hmem, exists_orthogonal_nilpotent_element⟩ := ih (by omega)
    classical
    have hex := exists_column_not_in_span col S hS (by omega : m < r) (fun i => col (p i))
    obtain ⟨q, hq, hqW⟩ := Nat.find_spec hex
    refine ⟨Fin.snoc p q, Fin.snoc t (Nat.find hex), ?_, ?_, ?_⟩
    · have h_sum_elim_eq : (fun j => col ((Fin.snoc p q : Fin (m + 1) → T) j)) =
          Fin.snoc (fun i => col (p i)) (col q) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [h_sum_elim_eq, linearIndependent_finSnoc]
      exact ⟨hli, hqW⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hq
      · simpa using hmem i
    · intro j n
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro hn q' hq'
        simp only [Fin.snoc_last] at hn
        have diag_conjugator_low_eigenvalue := Nat.find_min hex (by omega : n < Nat.find hex)
        push Not at diag_conjugator_low_eigenvalue
        refine span_mono ?_ (diag_conjugator_low_eigenvalue q' hq')
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
      · intro hn q' hq'
        simp only [Fin.snoc_castSucc] at hn
        refine span_mono ?_ (exists_orthogonal_nilpotent_element i n hn q' hq')
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨k.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hk, by simp⟩

end permutation_matching

theorem nonvanishing_and_symmetry_condition : etale_lifting := by
  intro K T _ r col S hS
  exact exists_triangular_independent_selection col S hS r le_rfl

end bilinear_form_shift_operator
