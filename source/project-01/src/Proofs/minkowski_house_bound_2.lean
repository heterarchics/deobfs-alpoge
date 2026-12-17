import Proofs.integral_trace_approximation

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open NumberField Module

def house_bound_from_integral_trace_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ house x

def approximation_by_ideal : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-normalized_log_discriminant_algebraic_number_theory_minkowski F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def house_bound_implies_ideal_approximation_algebraic_number_theory_minkowski_3 : Prop := house_bound_from_integral_trace_condition → approximation_by_ideal

def cardinality_lower_bound_algebraic_number_theory_minkowski : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * approximation_constant F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def finite_net_existence_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), bounded_dual_basis_condition b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, integral_trace_condition_algebraic_number_theory_minkowski_2 b t) ∧
    ∀ g, integral_trace_condition_algebraic_number_theory_minkowski_2 b g → ∃ t ∈ T, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (g - t)

def minkowski_lattice_point_count_bound_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def house_bound_via_finite_set_cover_algebraic_number_theory_minkowski_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, integral_trace_condition_algebraic_number_theory_minkowski_2 b l → ∃ t ∈ T, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ approximation_by_integral_element_algebraic_number_theory_minkowski_2 b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, integral_trace_condition_algebraic_number_theory_minkowski_2 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def minkowski_house_implication : Prop := cardinality_lower_bound_algebraic_number_theory_minkowski → finite_net_existence_algebraic_number_theory_minkowski_3 → minkowski_lattice_point_count_bound_algebraic_number_theory_minkowski_3 →
  house_bound_via_finite_set_cover_algebraic_number_theory_minkowski_3 → approximation_by_ideal → approximation_to_divisibility

theorem minkowski_house_theorem (hl : house_bound_from_integral_trace_condition) (hlo : house_bound_implies_ideal_approximation_algebraic_number_theory_minkowski_3)
    (hb : cardinality_lower_bound_algebraic_number_theory_minkowski) (hc : finite_net_existence_algebraic_number_theory_minkowski_3) (hi : minkowski_lattice_point_count_bound_algebraic_number_theory_minkowski_3) (hn : house_bound_via_finite_set_cover_algebraic_number_theory_minkowski_3)
    (h : minkowski_house_implication) : approximation_to_divisibility :=
  h hb hc hi hn (hlo hl)

end bounded_height_framework_2.algebraic_number_theory_minkowski
