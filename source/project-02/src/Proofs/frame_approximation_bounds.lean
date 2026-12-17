import Proofs.genus_asymptotic_bounds
import Proofs.diophantine_valuation_frame
import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem

def height_degree_inequality : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => 4 * (genus_2 Ω F - 1) * C.la ≤ genus_2 Ω F * C.scaled_la_minus_delta

def frame_span_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (X : Frame k K), 2 ≤ genus_2 k K →
  X.R 32 0 ≤ Submodule.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, ∃ c ∈ X.R 17 0, φ = (a * X.D a' - a' * X.D a) * c}

def index_type_resolution_approximation_system : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (β : ring_hom_data L t) (r : ℕ) (e : Fin r → F), ∀ η > (0 : ℝ),
  Submodule.span Ω (.range e) = C.X.R 32 0 → orthogonal_basis β.1 (C.ν 32 β) e → ∃ γ : Matrix (Fin r) (Fin r) Ω, γ.det ≠ 0 ∧
    neg_log (β.1 γ.det) ≤ delta L C.X β.1 + η ∧
      ∀ i, ∑ j, γ i j • e j ∈ bounded_hull (Val.weight_function_sieve_bilinear_intersection_axioms β.1) (Loc.cross_product_finset (Loc.derivative_span_set C.X β.1) (Loc.bounded_degree_set C.X β.1 17))

section

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (g : ℕ) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (X : Frame dual_algebraic_closure_Q K) {s : ℕ}
  (b : Fin s → dual_algebraic_closure_Q) (N : ℕ)

def bracket_expression (a : K × K × K) : K := (a.1 * X.D a.2.1 - a.2.1 * X.D a.1) * a.2.2

def eventually_rat_approximation_pow4 (p : ℕ → K → Prop) (a : K × K × K) : Prop :=
  (a.1 ∈ X.R 7 0 ∧ p 7 a.1) ∧ (a.2.1 ∈ X.R 7 0 ∧ p 7 a.2.1) ∧ a.2.2 ∈ X.R 17 0 ∧ p 17 a.2.2

def thin_condition (y : ℝ) : Prop := ∀ a : Fin (dim g 32) → K × K × K, (∀ i, eventually_rat_approximation_pow4 X (diophantine_approximation_main_3.tree_truncation_data v X b N) (a i)) →
  Real.exp y * sup_weighted_function_def v X b N 32 (fun i => bracket_expression X (a i)) ≤ 1

def basis_change_with_det_bound (y : ℝ) : Prop := ∀ (a : Fin (dim g 32) → K × K × K) (U : Finset K),
  (∀ i, eventually_rat_approximation_pow4 X (fun w φ =>
    ∀ V : ValuationSubring K, valuation_subring_iff_abs_val_le_one V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) (a i)) →
    ∃ (e : Fin (dim g 32) → K) (γ : Matrix (Fin (dim g 32)) (Fin (dim g 32)) dual_algebraic_closure_Q),
      (∀ j, e j ∈ X.R 32 0 ∧ ∀ V : ValuationSubring K, valuation_subring_iff_abs_val_le_one V v → element_has_weight_w_form X V 32 (e j)) ∧
      (∀ i, bracket_expression X (a i) = ∑ j, γ i j • e j) ∧
        Real.exp y * v γ.det ≤ 1

def bounded_by_Q (w : ℕ) (V : ℝ) : Prop := ∃ (r : ℕ) (f : Fin r → K) (Z : Finset dual_algebraic_closure_Q), LinearIndependent dual_algebraic_closure_Q f ∧
  Submodule.span dual_algebraic_closure_Q (.range f) = X.R w 0 ∧ universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, is_rational_over E a) →
    T.sum_phi (fun v => -Real.log (sup_weighted_function_def v X b N w f)) = finrank ℚ E * V

end

def MainConclusion : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n), genus_2 dual_algebraic_closure_Q K = g →
  ∃ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V₁ V₂ : ℝ) (Z : Finset dual_algebraic_closure_Q), frame_branch_points_bound C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ bounded_by_Q X b (33 * N₀ ^ 2) 1 V₁ ∧ bounded_by_Q X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ universally_over_number_fields fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, is_rational_over E a) → (∀ v ∈ S, thin_condition g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def nonarchimedean_shift_property : Prop := ∀ g N₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ induction_on_degree fun _ K _ _ _ _ _ _ C => ∀ (X : Frame dual_algebraic_closure_Q K) (s : ℕ)
  (b : Fin s → dual_algebraic_closure_Q) (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (y : ℝ), frame_branch_points_bound C X b N₀ → IsNonarchimedean v → basis_change_with_det_bound g v X y →
    thin_condition g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def minimal_prime_valuation_bound : Prop := diophantine_approximation_main_3.frame_invariant_predicate fun E K _ _ _ _ _ C j => ∀ (X : Frame dual_algebraic_closure_Q K) (l : FinitePlace E) (n : ℕ) (q : E)
  (v : AbsoluteValue dual_algebraic_closure_Q ℝ), 2 ≤ genus_2 dual_algebraic_closure_Q K → X.x ∈ Set.range j → main_approximation_theorem.weighted_homogeneous_support_condition v l → q ≠ 0 → l q < 1 →
    (∀ a, l a < 1 → l a ≤ l q) →
    height_one_spectrum_bound_condition_scheme_height_bounds C (l.maximalIdeal.valuation E).valuationSubring n →
      basis_change_with_det_bound (genus_2 dual_algebraic_closure_Q K) v X (-(n * Real.log (v (up q))))

def subst_degree_bounds : Prop := ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ,
  diophantine_approximation_main_3.frame_invariant_predicate fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : integral_data F K n) (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q)
    (V : ℝ), genus_2 dual_algebraic_closure_Q K = g → (∀ y, P.is_fixed F y ↔ y ∈ Set.range j) → frame_branch_points_bound P X b N₀ → bounded_by_Q X b N w V →
      finrank ℚ F * (V + A) ∈ height_one_set C w ∧ ∀ h ∈ height_one_set C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results
