import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

section

variable {F E K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field E] [NumberField E] [Algebra E dual_algebraic_closure_Q] [Field K]
  [Algebra dual_algebraic_closure_Q K] {n N : ℕ} (C : integral_data F K n) (X : Frame dual_algebraic_closure_Q K) (m : ℕ) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E)

structure good_reduction_structure_main_approximation_theorem : Prop where
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : dual_algebraic_closure_Q →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    trace_integral_bound C X σ m (∑ j, up (γ v i j) • f j)
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue dual_algebraic_closure_Q ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    valuation_subring_iff_abs_val_le_one V v' → element_has_weight_w_form X V m (∑ j, up (γ' v i j) • f j)
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

def atom_2 : ℝ :=
  ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det)

variable (g n₀ n₁ N₀ : ℕ) {s r : ℕ} (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F)

def local_small_valuation_existence (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (y : ℝ) : Prop := (2 * g - 2) * sup_det_log_bound v b u r ≤ y ∨
  v (N₀.factorial : dual_algebraic_closure_Q) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ), 0 ≤ θ ∧ step_case v X b n₀ n₁ (map_4 e (c ν)) (up q) ν u 0 θ ∧
    (2 * g - 2) * (θ + sup_det_log_bound v b u r - sup_det_log_bound v b u 1) + 3 * ν * power_ring_hom v (up q) ≤ y

def noncontracting_embedding (h : ℝ) : Prop := q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ h ∧
  ∀ k, ∀ w ∈ weight_set n₀ n₁, (c k w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c k w i j)) ≤ h

end

def main_inductive_statement_main_approximation_theorem : Prop := induction_on_degree fun F K _ _ _ _ _ _ C => ∀ (g n₀ n₁ N₀ s : ℕ) (X : Frame dual_algebraic_closure_Q K) (b : Fin s → dual_algebraic_closure_Q)
  (e : ∀ w, Fin (dim g w) → K) (A₀ : ℝ), MainHypothesis C g n₀ n₁ N₀ X b e A₀ → frame_branch_points_bound C X b N₀ ∧
    stewart_theorem_identity F X b (weight_set n₀ n₁) e N₀ (finrank ℚ F * (finrank ℚ F * (A₀ * (C.H + 1))))
def implies_main_statement_main_approximation_theorem : Prop := main_hypotheses_bundle_main_approximation_theorem → main_inductive_statement_main_approximation_theorem

def local_determinant_bound : Prop := universal_quantification_over_frames_main_approximation_theorem fun K _ _ X _ b => ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (m r : ℕ) (f : Fin r → K)
  (γ : Matrix (Fin r) (Fin r) dual_algebraic_closure_Q) (A : ℝ), 0 < m → 0 ≤ A → (∀ j, f j ∈ X.R m 0) →
  (∀ i (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K), Q.upper_tail_sup 0 X.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ v (Q.val X.x - b j)) →
    v (Q.val (∑ j, γ i j • f j)) * ρ ^ m ≤ A) → ∀ Q : Fin r → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ j, (Q j).upper_tail_sup 0 X.x) →
    v γ.det * local_weight_scheme_height_bounds v X b m f Q ≤ r.factorial * A ^ r ∧ (IsNonarchimedean v → v γ.det * local_weight_scheme_height_bounds v X b m f Q ≤ A ^ r)
def local_bound_implication : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_recurrence_for_frame_elements → local_determinant_bound

def auxiliary_height_bound_main_approximation_theorem : Prop := ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, induction_on_degree fun _ K _ _ _ _ _ _ C => universally_over_number_fields fun E _ _ _ =>
  universally_over_number_fields fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  is_rational_over E ≤ is_rational_over E' → frame_branch_points_bound C Y b N₀ → (∀ j, f j ∈ X.R m 0) → good_reduction_structure_main_approximation_theorem C X m f γ γ' → ∃ l : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ j, (Q j).upper_tail_sup 0 Y.x) →
      Real.exp (l v) * local_weight_scheme_height_bounds v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (atom_2 γ γ' / finrank ℚ E - A) ≤ T.sum_phi l
def auxiliary_bound_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → frame_extension_data_bundle → local_determinant_bound → auxiliary_height_bound_main_approximation_theorem

def galois_representation_bound : Prop := ∀ d N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧ induction_on_degree fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : minkowski_data F)
  (X : Frame dual_algebraic_closure_Q K) (s r g n₀ n₁ : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℕ), frame_branch_points_bound C X b N₀ → galois_compatible_bounded_structure F b u η → genus_2 dual_algebraic_closure_Q K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ weight_set n₀ n₁, ∀ j, C.is_fixed F (e w j)) →
  stewart_theorem_identity F X b (weight_set n₀ n₁) e N₀ B → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, special_place_condition C X g l ν ∧ 3 * ν ≤ R l) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    noncontracting_embedding g n₀ n₁ c q (A * (B + ht b + safe_pair_index F + 1)) ∧ ∀ (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) → local_small_valuation_existence X g n₀ n₁ N₀ b u e c q v
        (t * (R l * index_shift_fn l + (2 * g - 2) * (P.restricted_degree l - Real.log (l N₀.factorial))))
def galois_bound_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → delta_bound_property → galois_representation_bound

def divisor_height_bound_main_approximation_theorem : Prop := universally_over_number_fields fun F _ _ _ => universally_over_number_fields fun E _ _ _ => ∀ (P : minkowski_data F) (T : Ext E) (D : equiv_structure F T)
  (R : FinitePlace F →₀ ℕ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * index_shift_fn (D.fin v) + χ * (P.restricted_degree (D.fin v) - Real.log (D.fin v n)))) ∧
    T.sum_phi y ≤ finrank ℚ E * ((R.sum (fun l k => k * index_shift_fn l) + χ * safe_pair_index F) / finrank ℚ F + χ * Real.log n + a)
def divisor_bound_implication : Prop := main_hypotheses_bundle_main_approximation_theorem → divisor_height_bound_main_approximation_theorem

def Core : Prop := ∀ g d N₀ : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, induction_on_degree fun F K _ _ _ _ _ _ C =>
  universally_over_number_fields fun E _ _ _ => ∀ (X Y : Frame dual_algebraic_closure_Q K) (n₀ n₁ s r : ℕ) (b : Fin s → dual_algebraic_closure_Q) (u : Fin r → Fin s → dual_algebraic_closure_Q)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℕ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), is_rational_over F ≤ is_rational_over E → finrank ℚ F ≤ d →
  genus_2 dual_algebraic_closure_Q K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → C.is_fixed F X.x → MainHypothesis C g n₀ n₁ N₀ Y b e A₀ →
  galois_compatible_bounded_structure F b u η → MainConclusion g n₀ n₁ N₀ m Y b e u ε B →
  (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, special_place_condition C X g l ν ∧ 3 * ν ≤ R l) → Submodule.span dual_algebraic_closure_Q (.range f) = X.R m 0 →
  good_reduction_structure_main_approximation_theorem C X m f γ γ' → atom_2 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * index_shift_fn l) + (2 * g - 2) * safe_pair_index F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + safe_pair_index F + 1))
def implies_core : Prop := main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → frame_extension_data_bundle → main_inductive_statement_main_approximation_theorem → auxiliary_height_bound_main_approximation_theorem → galois_representation_bound → divisor_height_bound_main_approximation_theorem → Core

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
