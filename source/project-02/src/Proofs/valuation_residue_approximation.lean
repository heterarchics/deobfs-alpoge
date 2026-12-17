import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_pow_multiple (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation k F) {u : F} (h : x.upper_tail_sup 1 u) (n : ℕ) : x.upper_tail_sup n (u ^ n) := by
  induction n with
  | zero => simpa using x.zero_algebraMap hC.trivial_on_base 1
  | succ n ih => simpa [pow_succ] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ih h

theorem valuation_inverse_equiv_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation k F) {u : F} (hu : u ≠ 0) : ¬x.upper_tail_sup 0 u⁻¹ ↔ x.upper_tail_sup 1 u := by
  rw [x.iff_le_valuation (inv_ne_zero hu), x.iff_le_valuation hu, x.valuation_inv_negates hC.valuation_log_index_multiplicative_height_valuation_decompositio hu]
  omega

theorem valuation_divisibility_bound_valuation_residue_field_approximation (hC : conjecture_bundle_reduced_basis_valuation) {u a : F} (hu : u ≠ 0) (ha : ∀ x : valuation_subring_data_reduced_basis_valuation k F, x.upper_tail_sup 0 u⁻¹ → x.upper_tail_sup 0 a) :
    ∃ n : ℕ, ∀ x : valuation_subring_data_reduced_basis_valuation k F, x.upper_tail_sup 0 u → x.upper_tail_sup 0 (a * u ^ n) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun x _ => Or.inl (by simp [a0])⟩
  refine ⟨(hC.valuation_finite_support_3 k F a a0).toFinset.sup fun x => (-x.to_fin_conversion a).toNat, fun x hx => ?_⟩
  by_cases h : x.upper_tail_sup 0 a
  · simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h (x.place_vanishes_at_power hC hx _)
  · have h1 := Finset.le_sup (f := fun x : valuation_subring_data_reduced_basis_valuation k F => (-x.to_fin_conversion a).toNat)
      ((hC.valuation_finite_support_3 k F a a0).mem_toFinset.2 fun h0 => h (Or.inr h0.ge))
    refine x.val_mono_valuation_algebraic_properties_3 ?_ (x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (Or.inr le_rfl)
      (valuation_pow_multiple hC x ((valuation_inverse_equiv_valuation_residue_field_approximation hC x hu).1 fun hh => h (ha x hh)) _))
    omega

theorem valuation_shift_equiv (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation k F) (f : F) (l : k) :
    x.upper_tail_sup 1 (f - algebraMap k F l) ↔ x.upper_tail_sup 0 f ∧ x.val f = l := by
  refine ⟨fun h1 => ?_, fun h => h.2 ▸ x.val_reduction_step hC h.1⟩
  have h2 : x.upper_tail_sup 0 f := by
    simpa using hC.multiplicative_to_additive_valuation _ _ x 0 _ _ (x.val_mono_valuation_algebraic_properties_3 (by norm_num) h1) (x.zero_algebraMap hC.trivial_on_base l)
  have h3 := (x.val_eq_zero_iff_nonunit hC (x.val_mono_valuation_algebraic_properties_3 (by norm_num) h1)).2 h1
  rw [x.val_subtraction hC h2 (x.zero_algebraMap hC.trivial_on_base l), x.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx] at h3
  exact ⟨h2, sub_eq_zero.1 h3⟩

theorem valuation_shift_zero (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation k F) (f : F) (l : k) : x.upper_tail_sup 0 (f - algebraMap k F l) ↔ x.upper_tail_sup 0 f :=
  ⟨fun h => by simpa using hC.multiplicative_to_additive_valuation _ _ x 0 _ _ h (x.zero_algebraMap hC.trivial_on_base l),
    fun h => x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation h (x.zero_algebraMap hC.trivial_on_base l)⟩

theorem valuation_polynomial_criterion (hC : conjecture_bundle_reduced_basis_valuation) (x : valuation_subring_data_reduced_basis_valuation k F) {f g : F} (hf : f ≠ 0) (n : ℕ) (h1 : x.upper_tail_sup 0 f → x.upper_tail_sup 0 g)
    (h2 : x.upper_tail_sup 0 f⁻¹ → x.upper_tail_sup 0 (g * f⁻¹ ^ n)) : x.upper_tail_sup 0 (f ^ (n + 1) + g) ↔ x.upper_tail_sup 0 f := by
  refine ⟨fun h => by_contra fun hn => hn ?_, fun h => hC.multiplicative_to_additive_valuation _ _ x 0 _ _ (x.place_vanishes_at_power hC h _) (h1 h)⟩
  have h3 : x.upper_tail_sup 0 f⁻¹ := x.val_mono_valuation_algebraic_properties_3 (by norm_num) ((valuation_inverse_equiv_valuation_residue_field_approximation hC x (inv_ne_zero hf)).1 (by rwa [inv_inv]))
  have := x.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation (x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio h (x.place_vanishes_at_power hC h3 n)) (h2 h3)
  rw [add_zero] at this
  convert this using 1
  rw [inv_pow]
  field_simp
  ring

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
