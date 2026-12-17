import Proofs.cross_ratio_height_bound_2
import Proofs.discriminant_conductor_bound

noncomputable section

open NumberField Height Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.heights_valuations_kahler
open adelic_structure

def dixon_lower_bound_dixon_abc_height_bounds_3 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (α : Fin d → E), 3 ≤ d → Function.Injective α →
  (∀ v, 1 ≤ cross_ratio_quotient_height_bound_conjectures_3 α v) ∧ {v | cross_ratio_quotient_height_bound_conjectures_3 α v ≠ 1}.Finite ∧ (d - 2 : ℝ) * local_contribution α ≤ d * pairwise_difference_log_height α

def polynomial_reduction_property : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (f : F[X]), f.Monic → m ∣ f.natDegree →
  f.discr ≠ 0 → {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w}.Finite ∧ ∀ w, good_reduction_condition_height_bound_conjectures_3 m f w → ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
    g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

def local_height_formula : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (g : E[X]) (β : Fin d → E)
  (v : FinitePlace E), 3 ≤ d → g ≠ 0 → splits_as_linear_factors g β → (∀ i, v (g.coeff i) ≤ 1) → v g.discr = 1 →
    cross_ratio_quotient_height_bound_conjectures_3 β v = (v g.leadingCoeff)⁻¹

def sum_log_bound_dixon_abc_height_bounds : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (S : Set (FinitePlace F)) (u : FinitePlace E → ℝ), S.Finite → (∀ v, 0 ≤ u v) → (Function.support u).Finite →
  (∀ w ∈ S, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧ ∀ v ∈ gen_set_at_j E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) →
    finrank F E * sum_log_abs_norm_places S ≤ ∑ᶠ v, u v

def exceptional_set_bound_dixon_abc_height_bounds : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d m : ℕ)
  (f : F[X]) (α : Fin d → E), 3 ≤ d → m ∣ d → Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
    sum_log_abs_norm_places {w | ¬ has_integral_model f w} ≤ sum_log_abs_norm_places {w | ¬ good_reduction_condition_height_bound_conjectures_3 m f w} + local_contribution α / m / finrank F E

def abc_implies_reduction : Prop := discriminant_formula_conjecture → polynomial_reduction_property

def abc_implies_height_formula_dixon_abc_height_bounds_3 : Prop := discriminant_formula_conjecture → local_height_formula

def main_hypotheses_chain_dixon_abc_height_bounds : Prop := discriminant_formula_conjecture → conductor_properties_conjecture → discriminant_root_separation_bound → dixon_lower_bound_dixon_abc_height_bounds_3 → polynomial_reduction_property →
    local_height_formula → sum_log_bound_dixon_abc_height_bounds → exceptional_set_bound_dixon_abc_height_bounds

def dixon_conclusion : Prop := conductor_properties_conjecture → dixon_lower_bound_dixon_abc_height_bounds_3 → exceptional_set_bound_dixon_abc_height_bounds → root_separation_bound_extension → main_inequality_bound_height_bound_conjectures_3

def hypothesis_implication_binary_form_height : Prop := squarefree_homogeneous_bound → binary_form_height_bound_height_bound_conjectures_3

structure conjunction_bundle_main_implication_framework : Prop where
  dixon_abc_height_bound : dixon_lower_bound_dixon_abc_height_bounds_3
  sum_log_bound : sum_log_bound_dixon_abc_height_bounds
  abc_implies_reduction_2 : abc_implies_reduction
  abc_height_bounds : abc_implies_height_formula_dixon_abc_height_bounds_3
  main_hypotheses : main_hypotheses_chain_dixon_abc_height_bounds
  dixon_conclusion_2 : dixon_conclusion
  h_binary_form_height : hypothesis_implication_binary_form_height

theorem conjunction_bundle_main_implication_framework.top (s : conjunction_bundle_main_implication_framework) (h₁ : discriminant_formula_conjecture) (h₂ : conductor_properties_conjecture) (h₃ : discriminant_root_separation_bound) (h₄ : root_separation_bound_extension) (h₅ : squarefree_homogeneous_bound) :
    main_inequality_bound_height_bound_conjectures_3 ∧ binary_form_height_bound_height_bound_conjectures_3 := by
  have abc_implies_reduction_2 := s.abc_implies_reduction_2 h₁
  have abc_height_bounds := s.abc_height_bounds h₁
  have main_hypotheses := s.main_hypotheses h₁ h₂ h₃ s.dixon_abc_height_bound abc_implies_reduction_2 abc_height_bounds s.sum_log_bound
  have dixon_conclusion_2 := s.dixon_conclusion_2 h₂ s.dixon_abc_height_bound main_hypotheses h₄
  have h_binary_form_height := s.h_binary_form_height h₅
  exact ⟨dixon_conclusion_2, h_binary_form_height⟩

end bounded_height_framework.height_bound_conjectures_2.heights_valuations_kahler
