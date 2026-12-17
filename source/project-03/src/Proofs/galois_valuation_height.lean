module
public import Proofs.galois_height_averaging
public import Proofs.witt_valuation_properties
public import Proofs.padic_val_log_identity

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem valuation_additive_over_product {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {ι : Type} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, f i ≠ 0) : normalized_valuation_ratio_core_diophantine_approximation w q (∏ i ∈ s, f i) = ∑ i ∈ s, normalized_valuation_ratio_core_diophantine_approximation w q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (subalgebra_extension_existence.valuation_axioms_hold_witt_coefficient_bounds L w q hw).1 1 one_ne_zero
    simpa using h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      (subalgebra_extension_existence.valuation_axioms_hold_witt_coefficient_bounds L w q hw).2.1 _ _ (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

variable [IsGalois ℚ L]

theorem sum_galois_automisms_valuation_equals_norm {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, normalized_valuation_ratio_core_diophantine_approximation w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  rw [← valuation_additive_over_product hw _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
    ← (subalgebra_extension_existence.valuation_axioms_hold_witt_coefficient_bounds L w q hw).1 _ hN]
  simp

theorem sum_galois_automisms_log_abs_equals_log_norm (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ g : L ≃ₐ[ℚ] L, Real.log ‖τ (g y)‖ = Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms]
  simp

theorem averaged_height_vanishes_algebraic_height_bounds_5_3 : averaged_height_vanishes_algebraic_height_bounds_5_2 := by
  intro L _ _ _ w τ y hw hy
  have hN : Algebra.norm ℚ y ≠ 0 := (Algebra.norm_ne_zero_iff).2 hy
  have hfin : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, id (normalized_valuation_ratio_core_diophantine_approximation (w q) q (g y)) * Real.log q) =
        (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
    simp only [id]
    rw [sum_galois_automisms_valuation_equals_norm (hw q) hy]
  have hinf : (∑ᶠ g : L ≃ₐ[ℚ] L, id (-Real.log ‖τ (g y)‖)) =
      -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
    rw [finsum_eq_sum_of_fintype]
    simp only [id]
    rw [Finset.sum_neg_distrib, sum_galois_automisms_log_abs_equals_log_norm τ hy]
  have hsum := (filtered_submodule_main_theorem.padic_valuation_log_sum.log_abs_r_equals_sum_padic_val_log hN).tsum_eq
  rw [tsum_eq_finsum (filtered_submodule_main_theorem.padic_valuation_log_sum.primes_with_nonzero_padic_val_finite_padic_valuation_log_sum hN |>.subset
    fun q hq h => hq (by simp [h]))] at hsum
  unfold averaged_log_height_function
  rw [finsum_congr hfin, hinf, hsum, add_neg_cancel, zero_div]

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
