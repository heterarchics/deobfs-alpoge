import Proofs.height_factorization_bounds

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
open entropy_decomposition_determinant NumberField height_bound_monomial_system

namespace discriminant_norm_lemmas

lemma discriminant_number_field_positive (F : Type) [Field F] [NumberField F] : 0 < number_field_height_bound_filtration_height_bounds F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold number_field_height_bound_filtration_height_bounds
  positivity

lemma abs_norm_bounded_by_product {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (local_height_weight u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, local_height_weight, mul_div_cancel₀ _ hd.ne', negation_vector,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end discriminant_norm_lemmas

theorem forall_implies_fractional_ideal_bound : ∀ (_ : fractional_ideal_element_bound), exists_nonzero_product_with_log_bound := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) (fun _ => Real.exp (local_height_weight u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _) (discriminant_norm_lemmas.abs_norm_bounded_by_product u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (discriminant_norm_lemmas.discriminant_number_field_positive F) (Real.exp_pos _)))

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
