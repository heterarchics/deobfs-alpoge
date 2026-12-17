import Proofs.well_founded_approximation
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open scoped Classical

namespace nonnegative_congruence_sup
variable {P : Type} [has_nat_size P] {V : P → Type}

theorem nonnegative_congruence_congruent {f g : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : grid_index_type V f) (e : ∀ π τ, g π τ = f π τ) : grid_index_type V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem sum_not_inl_is_inr {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem nonnegative_ratio_of_nonnegative {f a b : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h₁ : solution_data_main_conjecture_and_valuation_frame V a) (h₂ : solution_data_main_conjecture_and_valuation_frame V b) (hb : ∀ π τ, b π τ ≠ 0)
    (e : ∀ π τ, f π τ = a π τ / b π τ) : grid_index_type V f := by
  obtain ⟨I, S, hS, idempotent_commutes_with_a⟩ := h₁
  obtain ⟨J, T, hT, matrix_dim⟩ := h₂
  refine ⟨I, J, S, T, hS, hT, fun π τ => ⟨fun h0 => hb π τ ?_, by rw [e, idempotent_commutes_with_a, matrix_dim]⟩⟩
  rw [matrix_dim, h0]
  simp

theorem nonnegative_decomposition {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : grid_index_type V f) : ∃ a b : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ, solution_data_main_conjecture_and_valuation_frame V a ∧ solution_data_main_conjecture_and_valuation_frame V b ∧
    (∀ π τ, 0 < b π τ) ∧ ∀ π τ, f π τ = a π τ / b π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  refine ⟨fun π τ => ⨆ i, τ.v (S π τ i), fun π τ => ⨆ j, τ.v (T π τ j), ⟨I, S, hS, fun _ _ => rfl⟩,
    ⟨J, T, hT, fun _ _ => rfl⟩, fun π τ => ?_, fun π τ => (e π τ).2⟩
  have := hT.1.1 π
  exact sup_abs_val_nonzero_positive τ.v _ (e π τ).1

theorem nonnegative_congruence_implies_nonneg {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : grid_index_type V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨a, b, h₁, -, hb, e⟩ := nonnegative_decomposition h
  rw [e]
  exact div_nonneg (h₁.nonneg_order_subring π τ) (hb π τ).le

theorem nonnegative_congruence_pullback (ha : measurable_function_class) {P' : Type} [has_nat_size P'] {ρ : P' → P} {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (h : grid_index_type V f)
    (t : admissible_growth ρ) : grid_index_type (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := nonnegative_decomposition h
  exact nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.pull ha h₁ t) (solution_data_main_conjecture_and_valuation_frame.pull ha h₂ t) (fun π τ => (hb _ τ).ne') fun π τ => e _ τ

theorem ae_strongly_measurable_mul (ha : measurable_function_class) {f g : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (hf : grid_index_type V f) (hg : grid_index_type V g) :
    grid_index_type V fun π τ => f π τ * g π τ := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := nonnegative_decomposition hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := nonnegative_decomposition hg
  refine nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.mul ha h₁ h₃) (solution_data_main_conjecture_and_valuation_frame.mul ha h₂ h₄) (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', div_mul_div_comm]

theorem ae_strongly_measurable_inv (ha : measurable_function_class) {f : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (hf : grid_index_type V f) : grid_index_type V fun π τ => (f π τ)⁻¹ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := hf
  have hA : solution_data_main_conjecture_and_valuation_frame V fun π τ => ⨆ i, τ.v (S π τ i) := ⟨I, S, hS, fun _ _ => rfl⟩
  have hB : solution_data_main_conjecture_and_valuation_frame V fun π τ => ⨆ j, τ.v (T π τ j) := ⟨J, T, hT, fun _ _ => rfl⟩
  refine nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.mul ha hB (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha (ha.ite hS ha.zero ha.one)))
    (solution_data_main_conjecture_and_valuation_frame.max ha hA (solution_data_main_conjecture_and_valuation_frame.residue_field_morphism ha (ha.ite hS ha.one ha.zero))) (fun π τ => ?_) fun π τ => ?_
  · have := hS.1.1 π
    by_cases h0 : S π τ = 0
    · rw [if_pos h0, τ.v.map_one]
      exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    · rw [if_neg h0, τ.v.map_zero]
      exact (lt_of_lt_of_le (sup_abs_val_nonzero_positive τ.v _ h0) (le_max_left _ _)).ne'
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2]
    by_cases h0 : S π τ = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, τ.v.map_one, τ.v.map_zero, mul_one,
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _), inv_div]

theorem nonnegative_congruence_max (ha : measurable_function_class) {f g : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → ℝ} (hf : grid_index_type V f) (hg : grid_index_type V g) :
    grid_index_type V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := nonnegative_decomposition hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := nonnegative_decomposition hg
  refine nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.max ha (solution_data_main_conjecture_and_valuation_frame.mul ha h₁ h₄) (solution_data_main_conjecture_and_valuation_frame.mul ha h₃ h₂)) (solution_data_main_conjecture_and_valuation_frame.mul ha h₂ h₄)
    (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', ← max_div_div_right (mul_pos (hb π τ) (hd π τ)).le, mul_div_mul_right _ _ (hd π τ).ne',
    mul_comm (b π τ) (d π τ), mul_div_mul_right _ _ (hb π τ).ne']

theorem product_of_integrable_functions (ha : measurable_function_class) {I : P → Type} {F : ∀ π, valuation_data_valuation_norm_height_bounds (V π) → I π → ℝ} (hI : uniform_measure_bound I)
    (hF : grid_index_type (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    grid_index_type V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := nonnegative_decomposition hF
  refine nonnegative_ratio_of_nonnegative (solution_data_main_conjecture_and_valuation_frame.finprod_2 ha (F := fun π τ i => a ⟨π, i⟩ τ) hI h₁ s)
    (solution_data_main_conjecture_and_valuation_frame.finprod_2 ha (F := fun π τ i => b ⟨π, i⟩ τ) hI h₂ s)
    (fun π τ => (Finset.prod_pos fun i _ => hb ⟨π, i⟩ τ).ne') fun π τ => ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => e ⟨π, i⟩ τ

end nonnegative_congruence_sup
end bounded_height_framework.algebraic_independence_bounding
