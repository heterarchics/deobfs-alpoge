module
public import Proofs.sum_log_norm_places
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
open NumberField Module bounded_height_framework.distance_completeness

variable {F : Type} [Field F] [NumberField F]

private lemma sup_pow_eq_pow_sup_valuation_product_formula {ι : Type} [Finite ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (ciSup_le fun i ↦ pow_le_pow_left₀ (hf i) (Finite.le_ciSup_of_le i le_rfl) n) ?_
  rw [← hj]
  exact Finite.le_ciSup_of_le j le_rfl

private lemma sup_norm_has_finite_mul_support {ι : Type} [Finite ι] {x : ι → F} (hx : x ≠ 0) :
    (fun v : FinitePlace F ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty {j // x j ≠ 0} := ⟨⟨i₀, hi₀⟩⟩
  have H : (fun v : FinitePlace F ↦ ⨆ j : {j // x j ≠ 0}, v (x j)).HasFiniteMulSupport :=
    .iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  by_cases h : x j = 0
  · rw [h, map_zero]
    exact Real.iSup_nonneg_of_nonnegHomClass ..
  · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl

theorem log_height_as_sum_sup_places {ι : Type} [Fintype ι] {x : ι → F} (hx : x ≠ 0) :
    Height.logHeight x = ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, Real.log (⨆ i, w.norm (x i)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hfin (v : FinitePlace F) : 0 < ⨆ i, v (x i) :=
    (FinitePlace.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have H := Height.mulHeight_ne_zero x
  rw [NumberField.mulHeight_eq hx] at H
  rw [sum_splits_places]
  · simp only [valuation_subring_data_reduced_basis_valuation.norm]
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx,
      Real.log_mul (left_ne_zero_of_mul H) (right_ne_zero_of_mul H), Real.log_finprod hfin,
      Real.log_prod fun v _ ↦ (pow_pos ((v.pos_iff.mpr hi₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)) _).ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sup_pow_eq_pow_sup_valuation_product_formula (fun i ↦ apply_nonneg v (x i)) v.mult]
  · refine (sup_norm_has_finite_mul_support hx).subset fun v frame_derivative_formula ↦ ?_
    simp only [Function.mem_support, Function.mem_mulSupport] at frame_derivative_formula ⊢
    exact fun h ↦ frame_derivative_formula (by simp [valuation_subring_data_reduced_basis_valuation.norm, h])
end bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
