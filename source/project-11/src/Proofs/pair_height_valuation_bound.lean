import Proofs.wronskian_height_approximation

section

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller

open diophantine_approximation_height_bounds NumberField Height Real Module MvPolynomial

def eval_ratio_polynomial (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.bounded_height_framework.V.height_bound_specialization.pair_expansion_data (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  finsupp_from_box : ℕ
  pseudo_rank_sum : ℕ
  adjoin_subalgebra : Fin finsupp_from_box → Fin (P.M + 1)
  s : Fin finsupp_from_box → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin finsupp_from_box → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  denominator_positivity_upper_half_plane : 0 < den
  partition : ∀ b, ∑ t with adjoin_subalgebra t = b, eval_ratio_polynomial P b (r t * s t) = den
  c : Fin finsupp_from_box → Fin N → Fin pseudo_rank_sum → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin finsupp_from_box → Fin pseudo_rank_sum → Fin m → Fin P.n → P.K
  expand : ∀ t i, eval_ratio_polynomial P (adjoin_subalgebra t) (s t) * (f i / P.x (adjoin_subalgebra t) ^ k) =
    ∑ a, eval_ratio_polynomial P (adjoin_subalgebra t) (c t i a) * ∏ l, P.determinant_ratio (u t a l)
  u_ne_zero_2 : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      eval_ratio_polynomial P (adjoin_subalgebra t) (s t * P.g j ^ n) * u t a l i = eval_ratio_polynomial P (adjoin_subalgebra t) p ∧
      eval_ratio_polynomial P (adjoin_subalgebra t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = eval_ratio_polynomial P (adjoin_subalgebra t) p'

def _root_.bounded_height_framework.V.height_bound_specialization.log_abs_norm_weil_height_bounds {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.bounded_height_framework.V.height_bound_specialization.pair_violation_place (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.bounded_height_framework.V.height_bound_specialization.bounded_height_condition_height_bound_existence {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (option_condition : FinitePlace F → Prop)
    (indicator_threshold_function : Fin m → InfinitePlace F → B) (hb_result : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (indicator_threshold_function l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (hb_result l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ option_condition w → ∀ l i, w (U (hb_result l w) i) = 1

def product_absolute_values : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (option_condition : FinitePlace F → Prop) (indicator_threshold_function : Fin m → InfinitePlace F → B)
  (hb_result : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | option_condition w}.Finite →
  bounded_height_framework.V.height_bound_specialization.bounded_height_condition_height_bound_existence k R y x J U option_condition indicator_threshold_function hb_result →
  logHeight y ≤ k * logHeight x + ∑ l, bounded_height_framework.V.weighted_log_height J U (indicator_threshold_function l) (hb_result l) +
    m * (∑ᶠ (w) (_ : option_condition w), bounded_height_framework.V.height_bound_specialization.log_abs_norm_weil_height_bounds w) + (m + 2) * finrank ℚ F * log R

def pair_height_formula : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.height_from_valuations y = (∑ᶠ (w) (_ : bounded_height_framework.V.height_bound_specialization.pair_violation_place P y w), bounded_height_framework.V.height_bound_specialization.log_abs_norm_weil_height_bounds w) /
      finrank ℚ F ∧
    0 ≤ P.height_from_valuations y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | bounded_height_framework.V.height_bound_specialization.pair_violation_place P y w}.Finite)

end multivariate_polynomial_homogeneous.approximation_teichmuller
