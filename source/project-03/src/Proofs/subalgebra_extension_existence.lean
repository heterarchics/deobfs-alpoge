import Proofs.derivative_height_conjecture
import Proofs.jacobian_chart_compatibility

noncomputable section

open NumberField Module MeasureTheory Metric
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.subalgebra_extension_existence
open integral_covering_and_lifting integral_covering_and_lifting.jacobian_chart_compatibility_lifting

def subalgebra_order_gap_count {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def valuation_bounded_pair_condition {E : Type} [Field E] (A : Subalgebra E E⸨X⸩) (S : Set E) (k : ℕ) (y z : E⸨X⸩) : Prop := y ∈ A ∧ z ∈ A ∧
  leading_term_at_k k y ∧ leading_term_at_k (k + 1) z ∧ bounded_support_step S y ∧ bounded_support_step S z ∧ ∀ a ∈ A, IsIntegral (Algebra.adjoin E {y}) a ∧
    ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z}

def coprime_polynomial_existence : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E), 0 < g → subalgebra_order_gap_count g A → absolute_value_embedding_condition g v ι μ →
  ∃ (Ψ : F⸨X⸩ →+* E⸨X⸩) (J y z : E⸨X⸩), (∀ a : A, Ψ a.1 = ι a) ∧
    (∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) ∧
    (∀ (m : ℕ) (f : F⸨X⸩), (∀ n < 0, f.coeff n = 0) → (∀ n < 0, (Ψ f * J ^ m).coeff n = 0) ∧
      (Ψ f * J ^ m).coeff 0 = μ ^ m * algebraMap F E (f.coeff 0)) ∧
    valuation_bounded_pair_condition (Algebra.adjoin E (Set.range ι)) {a | v a ≤ 1} (2 * g) y z

def valuation_coefficients : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : FinitePlace E),
  ∃ (B : Subalgebra E E⸨X⸩) (O : ValuationSubring E⸨X⸩), (∀ f, f ∈ B ↔ ∃ c, bounded_support_step {a | w a ≤ c} f) ∧
    (∀ f ∈ B, f ∈ O ↔ bounded_support_step {a | w a ≤ 1} f) ∧ (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧
    (∀ f ∈ B, LaurentSeries.derivative E f ∈ B) ∧
    ∀ u ∈ Subfield.closure (B : Set E⸨X⸩), LaurentSeries.derivative E u / u ∈ O

def finite_place_bound_subalgebra_extension_existence : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g m : ℕ)
  (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g →
  0 < m → subalgebra_order_gap_count g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → absolute_value_embedding_condition g w.1 ι μ → laurent_series_derivative_span_condition m A η →
    valuation_derivative_bound_condition m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def valuation_hahn_evaluation : Prop := ∃ (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ), (∀ f, bounded_support_step {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (ball 0 1))

def evaluation_uniqueness_small_ball : Prop := ∀ (k : ℕ) (y z : ℂ⸨X⸩) (s s' a b : ℂ), leading_term_at_k k y → leading_term_at_k (k + 1) z →
  bounded_support_step {a | ‖a‖ ≤ 1} y → bounded_support_step {a | ‖a‖ ≤ 1} z → (∀ t ∈ ({s, s'} : Set ℂ), t ∈ ball (0 : ℂ) (1 / 50) \ {0} ∧
    HasSum (fun n : ℤ => y.coeff n * t ^ n) a ∧ HasSum (fun n : ℤ => z.coeff n * t ^ n) b) → s = s'

def complex_integral_inequalities : Prop := (∀ (f : ℂ → ℂ) (r p : ℝ), 0 < r → 0 < p → DifferentiableOn ℂ f (ball 0 r) →
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p) ∧
  ∀ (φ : ℂ → ℂ) (G : ℂ → ENNReal) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U → AEMeasurable G (volume.restrict U) →
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s

def infinite_place_norm_bound_subalgebra_extension_existence : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g m : ℕ) (A : Subalgebra F F⸨X⸩)
  (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → subalgebra_order_gap_count g A →
  absolute_value_embedding_condition g (InfinitePlace.mk σ).1 ι μ → laurent_series_derivative_span_condition m A η → complex_integral_derivative_condition m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def ramification_filtration : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  (∀ a : InfinitePlace F → ℝ, ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
    finrank F E * ∑ v : InfinitePlace F, v.mult * a v) ∧ ∃ r : FinitePlace E → FinitePlace F,
    (∀ w a, w (algebraMap F E a) ≤ 1 ↔ r w a ≤ 1) ∧ ∀ a : FinitePlace F → F, {v : FinitePlace F | v (a v) ≠ 1}.Finite →
      {w : FinitePlace E | w (algebraMap F E (a (r w))) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a (r w)))) = finrank F E * ∑ᶠ v : FinitePlace F, Real.log (v (a v))

def BaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (h : ℝ), subalgebra_order_gap_count g A → subalgebra_order_gap_count g (embedding_difference_extension A E) ∧
    (adelic_height_bound_condition_height_bound_conjectures_3 g A h → adelic_height_bound_condition_height_bound_conjectures_3 g (embedding_difference_extension A E) (finrank F E * h))

def growth_bound_propagation_subalgebra_extension_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ), 0 < g →
  0 < m → subalgebra_order_gap_count g A → adelic_height_bound_condition_height_bound_conjectures_3 g A h → height_bound_for_derivative_data m A (m * (h + 4 * finrank ℚ F))

def parameter_shift_bound : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → uniform_height_bound_statement_height_bound_conjectures_3_2 g r ε B → derivative_height_conjecture_statement g r ε (B + 4 * r)

def theorem_chain_1_subalgebra_extension_existence : Prop := pair_with_step_bound → coprime_polynomial_existence

def theorem_chain_2 : Prop := coprime_polynomial_existence → valuation_coefficients → finite_place_bound_subalgebra_extension_existence

def theorem_chain_3_subalgebra_extension_existence : Prop := coprime_polynomial_existence → valuation_hahn_evaluation → evaluation_uniqueness_small_ball → complex_integral_inequalities → infinite_place_norm_bound_subalgebra_extension_existence

def base_change_from_pair_bound_and_valuation_structure : Prop := pair_with_step_bound → ramification_filtration → BaseChange

def triple_hypothesis_genus_bound_extension : Prop := finite_place_bound_subalgebra_extension_existence → infinite_place_norm_bound_subalgebra_extension_existence → ramification_filtration → growth_bound_propagation_subalgebra_extension_existence

def base_change_and_genus_bound_imply_parameter_shift : Prop := BaseChange → growth_bound_propagation_subalgebra_extension_existence → parameter_shift_bound

structure main_theorem_structure_entropy_axioms_and_sumset_bounds : Prop where
  val_coefficients : valuation_coefficients
  convergent : valuation_hahn_evaluation
  evaluation_uniqueness : evaluation_uniqueness_small_ball
  local_existence_main : complex_integral_inequalities
  option_eval_helper : ramification_filtration
  pull : theorem_chain_1_subalgebra_extension_existence
  theorem_chain : theorem_chain_2
  subalg_ext_exists : theorem_chain_3_subalgebra_extension_existence
  baseChange : base_change_from_pair_bound_and_valuation_structure
  genus_g_bound_extension_theorem : triple_hypothesis_genus_bound_extension
  base_change_genus_bound : base_change_and_genus_bound_imply_parameter_shift

theorem main_theorem_structure_entropy_axioms_and_sumset_bounds.top (s : main_theorem_structure_entropy_axioms_and_sumset_bounds) (c : pair_with_step_bound) :
    parameter_shift_bound := by
  have pull := s.pull c
  have theorem_chain := s.theorem_chain pull s.val_coefficients
  have subalg_ext_exists := s.subalg_ext_exists pull s.convergent s.evaluation_uniqueness s.local_existence_main
  have baseChange := s.baseChange c s.option_eval_helper
  have genus_g_bound_extension_theorem := s.genus_g_bound_extension_theorem theorem_chain subalg_ext_exists s.option_eval_helper
  have base_change_genus_bound := s.base_change_genus_bound baseChange genus_g_bound_extension_theorem
  exact base_change_genus_bound

end bounded_height_framework.height_bound_conjectures_2.subalgebra_extension_existence
