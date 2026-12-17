import Proofs.main_approximation_statement

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem
open scoped Classical

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (N : ℕ)

def frame_point_condition (Q : valuation_subring_data_reduced_basis_valuation k K) : Prop := Q.upper_tail_sup 0 X.x ∧ ∃ (i j : Fin s) (l : ℕ), l ≤ N ∧ Q.val X.x = b i + l * (b j - b i)

def sup_weighted_function_def (w : ℕ) (f : Fin r → K) : ℝ := ⨆ Q : {Q : Fin r → valuation_subring_data_reduced_basis_valuation k K // ∀ j, frame_point_condition X b N (Q j)}, local_weight_scheme_height_bounds v X b w f Q.1

end

def diophantine_approximation_main_3 {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (X : Frame dual_algebraic_closure_Q K) {s : ℕ} (b : Fin s → dual_algebraic_closure_Q) (g N : ℕ) (V : ℝ) :
    Prop := ∃ (f : Fin g → K) (Z : Finset dual_algebraic_closure_Q), LinearIndependent dual_algebraic_closure_Q f ∧ Submodule.span dual_algebraic_closure_Q (.range f) = X.R 1 0 ∧
  universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, is_rational_over E a) →
    finrank ℚ E * V ≤ T.sum_phi fun v => -Real.log (sup_weighted_function_def v X b N 1 f)

def main_conjecture_statement_scheme_height_bounds_3 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n), genus_2 dual_algebraic_closure_Q K = g →
    ∃ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      MainHypothesis C g n₀ n₁ N₀ X b e A₀ ∧ diophantine_approximation_main_3 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → dual_algebraic_closure_Q), has_rational_expansion p b u → ∀ ε > 0,
        MainConclusion g n₀ n₁ N₀ m X b e u ε (V + ε * (C.H + 1) + A m s n' p ε)

def uniform_height_bound_statement_scheme_height_bounds : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
    (C : integral_data F K n), finrank ℚ F ≤ d → genus_2 dual_algebraic_closure_Q K = g → ∃ (Y : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V : ℝ),
      frame_branch_points_bound C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ diophantine_approximation_main_3 Y b g ((N₀ + 1) ^ 2) V ∧ universally_over_number_fields fun E _ _ _ =>
        ∀ (X : Frame dual_algebraic_closure_Q K) (R : FinitePlace F →₀ ℕ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          is_rational_over F ≤ is_rational_over E → C.is_fixed F X.x → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, special_place_condition C X g l ν ∧ 3 * ν ≤ R l) →
          LinearIndependent dual_algebraic_closure_Q f → Submodule.span dual_algebraic_closure_Q (.range f) = X.R m 0 → good_reduction_structure_main_approximation_theorem C X m f γ γ' →
            atom_2 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * index_shift_fn l) + (2 * g - 2 + ε) * safe_pair_index F) / finrank ℚ F + ε * C.H) + A)

end bounded_height_framework.scheme_height_bounds
