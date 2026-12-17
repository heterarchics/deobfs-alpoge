import Proofs.integral_submodule_height
import Proofs.smooth_curve_function_field

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module IntermediateField NumberField
open scoped LaurentSeries

section
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def transcendental_extension_field_extension_valuation : Prop := ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K

def purely_transcendental : Prop := transcendental_extension_field_extension_valuation k K ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def intermediate_submodule_field_extension_valuation : Submodule k Ω[K⁄k] := ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), kaehler_submodule_span_bounded_height_framework k O

def option_eval_helper : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

end

def place_order_condition {F : Type} [Field F] {C : smooth_proper_integral_curve F} (x : C.valuation_data_diophantine_approximation_framework_2) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ stalk_subring_function_field x.sequence_term

def evaluation_continuity_factorization : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F), purely_transcendental F C.field ∧
  C.triple_from_pair = intermediate_submodule_field_extension_valuation F C.field ∧ transcendental_growth_condition F C.field C.complexity_degree ∧
    ∃ e : C.valuation_data_diophantine_approximation_framework_2 ≃ option_eval_helper F C.field, ∀ x, (e x).1.toSubring = stalk_subring_function_field x.sequence_term

def valuation_subring_coatom : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F),
  (∀ x : C.valuation_data_diophantine_approximation_framework_2, ∃ j, place_order_condition x j) ∧ (∀ j : C.field →ₐ[F] F⸨X⸩, (∃ t, (j t).order = 1) → ∃ x, place_order_condition x j) ∧
    ∀ x : C.valuation_data_diophantine_approximation_framework_2, ∃ U : C.X.Opens, (U : Set C.X) = {x.sequence_term}ᶜ ∧
      ∀ j, place_order_condition x j → (valuation_adjoin_subalgebra j : Set F⸨X⸩) = j '' automorphic_product_span U

def finite_place_correspondence : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (C.has_smooth_proper_model O ↔ local_growth_realization C.field C.complexity_degree w.1)

def curve_existence : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K], purely_transcendental F K →
  ∃ C : smooth_proper_integral_curve F, Nonempty (C.field ≃ₐ[F] K)

def height_bound_main_field_extension_valuation (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : smooth_proper_integral_curve F) (x : C.valuation_data_diophantine_approximation_framework_2) (j : C.field →ₐ[F] F⸨X⸩)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))), finrank ℚ F ≤ r → C.complexity_degree = g → place_order_condition x j →
  C.good_outside_finset S → ∀ m : ℕ, 0 < m → height_bound_property_height_bound_conjectures_3_2 m (lift_ringHom (valuation_adjoin_subalgebra j) E) (m * finrank F E *
    ((1 + ε) * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + B))

end bounded_height_framework.smooth_proper_integral_curve
