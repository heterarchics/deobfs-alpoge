import Proofs.polynomial_system_height
import Proofs.valuation_height_bounds_2
import Proofs.product_formula_weil_height
import Proofs.ideal_archimedean_bound

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open NumberField Module _root_.diophantine_approximation_height_bounds

theorem floor_nonneg_2 (n : ℤ) : 0 ≤ bounded_height_framework.negation_vector n := Real.log_nonneg (le_max_left _ _)

theorem abs_le_exp_log (n : ℤ) : |(n : ℝ)| ≤ Real.exp (bounded_height_framework.negation_vector n) := by
  rw [bounded_height_framework.negation_vector, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem log_abs_monotone {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : bounded_height_framework.negation_vector m ≤ bounded_height_framework.negation_vector n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem log_two_le_log_bound {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : bounded_height_framework.negation_vector n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem abs_log_le_exp_bound {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    bounded_height_framework.negation_vector n ≤ E := by
  simpa using log_two_le_log_bound (Real.one_le_exp hE) h

theorem abs_log_mul_le_add (m n : ℤ) : bounded_height_framework.negation_vector (m * n) ≤ bounded_height_framework.negation_vector m + bounded_height_framework.negation_vector n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [bounded_height_framework.negation_vector, bounded_height_framework.negation_vector, bounded_height_framework.negation_vector, ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem log_abs_nat_eq_log {w : ℕ} (hw : 1 ≤ w) : bounded_height_framework.negation_vector (w : ℤ) = Real.log w := by
  rw [bounded_height_framework.negation_vector, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem unit_lower_bound : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem log_house_nonneg (x : 𝓞 F) : 0 ≤ bounded_height_framework.height_bound_monomial_system.log_house x := Real.log_nonneg (le_max_left _ _)

theorem log_house_zero : bounded_height_framework.height_bound_monomial_system.log_house (0 : 𝓞 F) = 0 := by
  simpa [bounded_height_framework.negation_vector] using multivariate_polynomial_homogeneous.weil_height_bounds_2.height_int_coe (F := F) 0

private theorem place_le_exp_max_abs_log (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (bounded_height_framework.height_bound_monomial_system.log_house x) := by
  rw [bounded_height_framework.height_bound_monomial_system.log_house, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem height_le_max_abs_log (x : 𝓞 F) : ht (x : F) ≤ bounded_height_framework.height_bound_monomial_system.log_house x := by
  have h := multivariate_polynomial_homogeneous.weil_height_bounds_2.product_formula_number_field_weil_height_bounds F x 1 one_ne_zero
  have h_deformation : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [h_deformation, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    multivariate_polynomial_homogeneous.weil_height_bounds_2.log_abs_norm_weil_height_bounds, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * bounded_height_framework.height_bound_monomial_system.log_house x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (log_house_nonneg x)) (place_le_exp_max_abs_log x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem abs_log_norm_eq_height {x : 𝓞 F} (hx : x ≠ 0) :
    bounded_height_framework.negation_vector (Algebra.norm ℤ x) = multivariate_polynomial_homogeneous.weil_height_bounds_2.log_abs_norm_weil_height_bounds x :=
  multivariate_polynomial_homogeneous.weil_height_bounds_2.abs_log_eq_log_abs _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem height_norm_bound (x : 𝓞 F) : bounded_height_framework.negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [bounded_height_framework.negation_vector, log_house_zero]
  · exact abs_log_norm_eq_height hx ▸ (multivariate_polynomial_homogeneous.weil_height_bounds_2.weil_height_bounds x hx).2

theorem abs_log_norm_eq_sum_places (x : 𝓞 F) (hx : x ≠ 0) :
    bounded_height_framework.negation_vector (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [abs_log_norm_eq_height hx, multivariate_polynomial_homogeneous.weil_height_bounds_2.sum_mult_log_eq_weil_height x hx]

theorem max_abs_log_le_iff (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    bounded_height_framework.height_bound_monomial_system.log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (place_le_exp_max_abs_log x w).trans (Real.exp_le_exp.2 h),
    multivariate_polynomial_homogeneous.weil_height_bounds_2.height_bound_from_places_weil_height_bounds x hL⟩

theorem max_abs_log_smul_le_add (n : ℤ) (x : 𝓞 F) : bounded_height_framework.height_bound_monomial_system.log_house (n • x) ≤ bounded_height_framework.negation_vector n + bounded_height_framework.height_bound_monomial_system.log_house x := by
  rw [zsmul_eq_mul, ← multivariate_polynomial_homogeneous.weil_height_bounds_2.height_int_coe (F := F)]
  exact multivariate_polynomial_homogeneous.weil_height_bounds_2.log_house_mul_le _ _

theorem max_abs_log_mul_nat_le {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    bounded_height_framework.height_bound_monomial_system.log_house x ≤ bounded_height_framework.height_bound_monomial_system.log_house ((w : 𝓞 F) * x) := by
  rw [bounded_height_framework.height_bound_monomial_system.log_house, bounded_height_framework.height_bound_monomial_system.log_house]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem max_abs_log_sum_le {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, bounded_height_framework.height_bound_monomial_system.log_house (g i) ≤ B) : bounded_height_framework.height_bound_monomial_system.log_house (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_house_zero, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (bounded_height_framework.height_bound_monomial_system.log_house (g a)) (bounded_height_framework.height_bound_monomial_system.log_house (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [multivariate_polynomial_homogeneous.weil_height_bounds_2.valuation_add_ultrametric (g a) (∑ i ∈ s, g i)]

theorem exists_element_in_ideal_bounded (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F) * t w :=
  multivariate_polynomial_homogeneous.weil_height_bounds_2.ideal_element_archimedean_bound I hI t ht hN

def height_function_properties : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧ ∀ x y : 𝓞 F,
  bounded_height_framework.height_bound_monomial_system.log_house (x * y) ≤ bounded_height_framework.height_bound_monomial_system.log_house x + bounded_height_framework.height_bound_monomial_system.log_house y ∧
  bounded_height_framework.height_bound_monomial_system.log_house (x + y) ≤ max (bounded_height_framework.height_bound_monomial_system.log_house x) (bounded_height_framework.height_bound_monomial_system.log_house y) + 1 ∧ bounded_height_framework.height_bound_monomial_system.log_house (-x) = bounded_height_framework.height_bound_monomial_system.log_house x ∧
  0 ≤ bounded_height_framework.height_bound_monomial_system.log_house x ∧
  (y ≠ 0 → bounded_height_framework.height_bound_monomial_system.log_house x ≤ bounded_height_framework.height_bound_monomial_system.log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * bounded_height_framework.height_bound_monomial_system.log_house y) ∧
  ht (x : F) ≤ bounded_height_framework.height_bound_monomial_system.log_house x ∧ bounded_height_framework.negation_vector (Algebra.norm ℤ x) ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house x ∧
  (x ≠ 0 → bounded_height_framework.negation_vector (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (bounded_height_framework.height_bound_monomial_system.log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, bounded_height_framework.height_bound_monomial_system.log_house (n : 𝓞 F) = bounded_height_framework.negation_vector n

theorem height_function_properties_holds_height_function_properties : height_function_properties := fun _ _ _ =>
  ⟨unit_lower_bound, fun x y => ⟨multivariate_polynomial_homogeneous.weil_height_bounds_2.log_house_mul_le x y, multivariate_polynomial_homogeneous.weil_height_bounds_2.valuation_add_ultrametric x y,
    multivariate_polynomial_homogeneous.weil_height_bounds_2.valuation_neg_symmetric_weil_height_bounds x, log_house_nonneg x, multivariate_polynomial_homogeneous.weil_height_bounds_2.valuation_quotient_bound_weil_height_bounds x y, height_le_max_abs_log x,
    height_norm_bound x, abs_log_norm_eq_sum_places x, fun _ hL => max_abs_log_le_iff x hL, multivariate_polynomial_homogeneous.weil_height_bounds_2.height_int_coe⟩⟩

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
