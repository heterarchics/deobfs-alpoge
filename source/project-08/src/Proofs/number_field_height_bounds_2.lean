module
public import Proofs.height_reduction_few_roots
public import Proofs.height_conjectures_implication
public import Proofs.number_field_adjoin_bound
public import Proofs.nonvanishing_combination_count
public import Proofs.primitive_element_criterion
public import Proofs.embedding_generating_set
public import Proofs.integral_discriminant_bound
public import Proofs.height_sum_bounds
public import Proofs.log_height_bounds
public import Proofs.infinite_place_embedding_sum
public import Proofs.finite_place_log_sup_sum
public import Proofs.log_height_scaling
public import Proofs.height_scaling_result

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.constructible_set_conclusion_bundle
open NumberField Module IntermediateField diophantine_approximation_height_bounds Height

namespace number_field_height_lemmas_height_bound_conjecture_chain_3

theorem log_height_eq_finrank_times_height {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold ht
  field_simp

theorem discriminant_bounded_by_height_number_field_height_discriminant_bounds : bounded_height_framework.height_conjectures_and_cross_ratio.homogeneous_polynomials :=
  bounded_height_framework.height_conjectures_and_cross_ratio.discriminant_bound_chain_theorem bounded_height_framework.height_conjectures_and_cross_ratio.finite_basis_extraction_alias
    (bounded_height_framework.height_conjectures_and_cross_ratio.main_theorem_28 bounded_height_framework.height_conjectures_and_cross_ratio.nonvanishing_linear_combination_count_statement
      bounded_height_framework.height_conjectures_and_cross_ratio.primitive_element_criterion_height_conjectures_and_cross_ratio_3)
    bounded_height_framework.height_conjectures_and_cross_ratio.discriminant_lower_bound_holds bounded_height_framework.height_conjectures_and_cross_ratio.bundle_height_module

theorem discriminant_bound_by_height_number_field_height_discriminant_bounds (d : ℕ) : ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (T : Set F) (H : ℝ),
    finrank ℚ F ≤ d → adjoin ℚ T = ⊤ → 0 ≤ H → (∀ x ∈ T, ht x ≤ H) →
      Real.log |(discr F : ℝ)| ≤ c * (1 + H) := by
  choose C hC using discriminant_bounded_by_height_number_field_height_discriminant_bounds
  refine ⟨∑ e ∈ Finset.range (d + 1), |C e| * e, fun F _ _ T H hd hT hH hx => ?_⟩
  have hpos : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hbound := hC (finrank ℚ F) F rfl T (finrank ℚ F * (1 + H)) (by nlinarith) (fun t htT => by
    rw [log_height_eq_finrank_times_height]
    have := hx t htT
    nlinarith) hT
  have hle : |C (finrank ℚ F)| * (finrank ℚ F : ℝ) ≤ ∑ e ∈ Finset.range (d + 1), |C e| * e :=
    Finset.single_le_sum (f := fun e : ℕ => |C e| * (e : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  calc Real.log |(discr F : ℝ)| ≤ C (finrank ℚ F) * (finrank ℚ F * (1 + H)) := hbound
    _ ≤ |C (finrank ℚ F)| * finrank ℚ F * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by linarith)

theorem northcott_finiteness (d : ℕ) (H : ℝ) : ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    {x : F | ht x ≤ H}.encard ≤ B := by
  choose B hB using fun e : ℕ => bounded_height_framework.height_conjectures_and_cross_ratio.implies_height_conjectures_and_cross_ratio e (e * H)
  refine ⟨∑ e ∈ Finset.range (d + 1), B e, fun F _ _ hd => ?_⟩
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_set_eq_singleton : {x : F | ht x ≤ H} = {t : F | logHeight₁ t ≤ (finrank ℚ F : ℝ) * H} := by
    ext x
    simp only [Set.mem_ofPred_eq, log_height_eq_finrank_times_height]
    constructor <;> intro h <;> nlinarith
  rw [h_set_eq_singleton]
  calc _ ≤ (B (finrank ℚ F) : ℕ∞) := hB _ F rfl
    _ ≤ _ := by
        exact_mod_cast Finset.single_le_sum (f := B) (fun i _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))

theorem height_preserved_under_ring_hom_height_bounds_transfer (F₀ F : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F) (x : F₀) :
    ht (f x) = ht x := by
  let := f.toAlgebra
  have : Module.Finite F₀ F := Module.Finite.of_restrictScalars_finite ℚ F₀ F
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.frame_height_fundamental.logHeight_scales_by_finite_rank
    (bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.log_height_scaling_main_implication_frame_height_scaling_2 bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.infinite_place_sum_scaling_holds
      bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.finite_place_log_sup_sum_equals_frank_multiple) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

end number_field_height_lemmas_height_bound_conjecture_chain_3

theorem number_field_height_lemmas_conjunction : number_field_height_lemmas_height_bound_conjecture_chain_3 :=
  ⟨number_field_height_lemmas_height_bound_conjecture_chain_3.discriminant_bound_by_height_number_field_height_discriminant_bounds, number_field_height_lemmas_height_bound_conjecture_chain_3.northcott_finiteness, number_field_height_lemmas_height_bound_conjecture_chain_3.height_preserved_under_ring_hom_height_bounds_transfer⟩

end bounded_height_framework.valuation_transcendence_main.constructible_set_conclusion_bundle
