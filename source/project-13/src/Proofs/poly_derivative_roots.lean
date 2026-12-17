import Proofs.hensel_lift_transcendence

section

noncomputable section
namespace bounded_height_framework.One
open Polynomial

namespace monic_poly_splitting

variable {L : Type} [Field L] [CharZero L]

def has_distinct_nonzero_roots (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
      (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
    ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

omit [CharZero L] in
theorem zero_root_implies_zero_for_split_poly {n : ℕ} {g : (PowerSeries L)[X]} (hg : has_distinct_nonzero_roots n g)
    {r : PowerSeries L}
    (hr : g.eval r = 0) (h0 : PowerSeries.constantCoeff r = 0) : r = 0 := by
  obtain ⟨a, rfl, ha, -⟩ := hg
  rw [eval_prod, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, -, hi⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi] at h0 ⊢
  exact ha i (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])

theorem scaled_derivative_identity_over_rationals {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : R[X]) :
    C ((n : R) + 1) * normalized_derivative_hensel_lift_main_2 n g = derivative g := by
  have h : C ((n : R) + 1) = algebraMap ℚ R[X] ((n : ℚ) + 1) := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h, ← Algebra.smul_def, normalized_derivative_hensel_lift_main_2, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem scaled_derivative_coefficient {R : Type} [CommRing R] [Algebra ℚ R] (n m : ℕ) (g : R[X]) :
    (normalized_derivative_hensel_lift_main_2 n g).coeff m = ((n + 1 : ℚ)⁻¹ * (m + 1)) • g.coeff (m + 1) := by
  rw [normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative, mul_smul]
  congr 1
  rw [Algebra.smul_def, mul_comm]
  simp

theorem derivative_of_monic_is_monic_lower_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {n : ℕ}
    {g : R[X]}
    (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (normalized_derivative_hensel_lift_main_2 n g).Monic ∧ (normalized_derivative_hensel_lift_main_2 n g).natDegree = n := by
  have hle : (normalized_derivative_hensel_lift_main_2 n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [scaled_derivative_coefficient, coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
      smul_zero]
  have hn : (normalized_derivative_hensel_lift_main_2 n g).coeff n = 1 := by
    rw [scaled_derivative_coefficient, ← hd, hg.coeff_natDegree, inv_mul_cancel₀ (by positivity), one_smul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hn,
      natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hn])⟩

theorem iterated_derivative_monic_degree_n_splitting_into_linear_factors {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (n k : ℕ)
    (g : R[X]) :
    (hasse_charpoly n k g).Monic ∧ (hasse_charpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasse_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem hasse_deriv_vanishes_at_root_monic_poly_splitting {p : L[X]} {α : L} {m : ℕ} (hm : m < rootMultiplicity α p) :
    (hasseDeriv m p).eval α = 0 := by
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hm
  rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast m.factorial_ne_zero)

theorem derivative_root_is_factor_root {n : ℕ} {g : (PowerSeries L)[X]} {b : Fin n → PowerSeries L}
    (hb : normalized_derivative_hensel_lift_main_2 n g = ∏ j, (X - C (b j))) {α : L}
    (hα : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α) :
    ∃ j, PowerSeries.constantCoeff (b j) = α := by
  rw [derivative_map, ← scaled_derivative_identity_over_rationals, hb, IsRoot.def, eval_map, eval₂_mul,
      eval₂_finsetProd,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hα
  rcases hα with h | ⟨j, -, hj⟩
  · have h' : (n : L) + 1 = 0 := by simpa using h
    exact absurd h' (Nat.cast_add_one_ne_zero n)
  · rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩

theorem iterated_deriv_eval_at_hasse_deriv_eval (hC : charpoly_of_algebraic_eval) {n : ℕ} (k : ℕ) {g : (PowerSeries L)[X]}
    {b : Fin n → PowerSeries L} (hb : normalized_derivative_hensel_lift_main_2 n g = ∏ j, (X - C (b j))) (j : Fin n) :
    (hasse_charpoly n k g).eval ((hasseDeriv k g).eval (b j)) = 0 := by
  rw [hasse_charpoly, hb, hC (PowerSeries L) n b (hasseDeriv k g), eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem coefficients_and_derivatives_preserve_nonzero_constant (n : ℕ) (g : (PowerSeries L)[X])
    (hs : ∀ s ∈ hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) :
    (∀ i ≤ n, PowerSeries.coeff 0 (g.coeff i) = 0 → g.coeff i = 0) ∧
      (∀ s ∈ hasse_derivative_list n (normalized_derivative_hensel_lift_main_2 n g), PowerSeries.coeff 0 s = 0 → s = 0) ∧
      ∀ k ≤ n, ∀ s ∈ hasse_derivative_list n (hasse_charpoly n k g), PowerSeries.coeff 0 s = 0 → s = 0 := by
  rw [hasse_derivative_list] at hs
  refine ⟨fun i hi => hs _ ?_, fun s h => hs s ?_, fun k hk s h => hs s ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩)

theorem gen_sub_iterate (hS : hensel_lift_power_series_root_hensel_lift_main_2_3) (hC : charpoly_of_algebraic_eval) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ hasse_derivative_list n g, PowerSeries.coeff 0 s = 0 → s = 0) → has_distinct_nonzero_roots n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) {α : L}
    (hα : (g.map PowerSeries.constantCoeff).IsRoot α) :
    ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ rootMultiplicity α (g.map PowerSeries.constantCoeff) ∣ g := by
  obtain ⟨-, theorem_aux, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := coefficients_and_derivatives_preserve_nonzero_constant n g hs
  have kernel_nonzero : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  by_cases homogeneous_poly_deriv_at_zero : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α
  · obtain ⟨hm, h_half_dim⟩ := derivative_of_monic_is_monic_lower_degree hg hd
    obtain ⟨b, hb, -, -⟩ := ih _ hm h_half_dim theorem_aux
    obtain ⟨j, hj⟩ := derivative_root_is_factor_root hb homogeneous_poly_deriv_at_zero
    refine ⟨b j, hj, (le_rootMultiplicity_iff hg.ne_zero).mp ?_⟩
    have hμ : rootMultiplicity α (g.map PowerSeries.constantCoeff) ≤ n + 1 := by
      classical
      rw [← count_roots, ← hd, ← hg.natDegree_map PowerSeries.constantCoeff]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity α (g.map PowerSeries.constantCoeff) = m + 1 :=
      ⟨_ - 1, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos kernel_nonzero).mpr hα)).symm⟩
    rw [hm', Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg.ne_zero
        (fun i hi => ?_)
      (mem_nonZeroDivisors_of_ne_zero ?_)
    · have hc : (hasseDeriv i g).eval (b j) = 0 := by
        obtain ⟨preservation, hcd⟩ := iterated_derivative_monic_degree_n_splitting_into_linear_factors n i g
        refine zero_root_implies_zero_for_split_poly (ih _ preservation hcd (eval2_homogeneous_scaling_compatible_embedding_lifting i (by omega)))
            (iterated_deriv_eval_at_hasse_deriv_eval hC i hb j) ?_
        rw [← eval₂_hom, ← eval_map, ← hasseDeriv_map, hj]
        exact hasse_deriv_vanishes_at_root_monic_poly_splitting (by omega)
      rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, hc, smul_zero]
    · intro h
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at h'
      exact m.factorial_ne_zero (by exact_mod_cast h')
  · obtain ⟨η, hη, h_inf_le_at_alpha⟩ := hS L g α hα homogeneous_poly_deriv_at_zero
    refine ⟨η, h_inf_le_at_alpha, (pow_dvd_pow _ ?_).trans (by rw [pow_one]; exact dvd_iff_isRoot.mpr hη)⟩
    exact not_lt.mp fun h => homogeneous_poly_deriv_at_zero ((one_lt_rootMultiplicity_iff_isRoot kernel_nonzero).mp h).2

omit [CharZero L] in
theorem monic_factorization_over_alg_closed [IsAlgClosed L] [DecidableEq L] {g : (PowerSeries L)[X]} (hg : g.Monic)
    (β : L → PowerSeries L)
    (hβ : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, PowerSeries.constantCoeff (β α) = α ∧
      (X - C (β α)) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g) :
    g = (((g.map PowerSeries.constantCoeff).roots.map β).map fun r => X - C r).prod := by
  refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r) hg ?_ ?_
  · rw [Multiset.map_map, Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun α hα α' hα' kernel_nonzero => ?_)
      fun α hα => (hβ α (Multiset.mem_toFinset.mp hα)).2
    simp only [Function.onFun, Function.comp_apply]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, (hβ α (Multiset.mem_toFinset.mp hα)).1,
      (hβ α' (Multiset.mem_toFinset.mp hα')).1]
    exact (sub_ne_zero.mpr kernel_nonzero).isUnit
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
        IsAlgClosed.card_roots_eq_natDegree,
      hg.natDegree_map]

omit [CharZero L] in
theorem determinant_normal_form (M : Multiset (PowerSeries L)) {m : ℕ} (hm : M.card = m) :
    ∃ a : Fin m → PowerSeries L, (M.map fun r => X - C r).prod = ∏ i, (X - C (a i)) ∧ ∀ i,
        a i ∈ M := by
  obtain ⟨l, rfl⟩ : ∃ l : List (PowerSeries L), (l : Multiset (PowerSeries L)) = M :=
    ⟨M.toList, Multiset.coe_toList M⟩
  have hl : l.length = m := by simpa using hm
  subst hl
  refine ⟨fun i => l[i], ?_, fun i => Multiset.mem_coe.mpr (List.getElem_mem _)⟩
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun r => X - C r).symm

theorem distinct_roots_by_degree_induction [IsAlgClosed L] (hS : hensel_lift_power_series_root_hensel_lift_main_2_3) (hC : charpoly_of_algebraic_eval) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ hasse_derivative_list n g, PowerSeries.coeff 0 s = 0 → s = 0) → has_distinct_nonzero_roots n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) : has_distinct_nonzero_roots (n + 1) g := by
  classical
  have kernel_nonzero : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  have hlift : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g := fun α hα => by
    rw [count_roots]
    exact gen_sub_iterate hS hC ih hg hd hs ((mem_roots kernel_nonzero).mp hα)
  choose! β hβ using hlift
  have H_product_rule := monic_factorization_over_alg_closed hg β hβ
  have hcard : ((g.map PowerSeries.constantCoeff).roots.map β).card = n + 1 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map, hd]
  obtain ⟨a, ha, hmem⟩ := determinant_normal_form _ hcard
  have bounded_integral_power_and_root : ∀ i, ∃ α ∈ (g.map PowerSeries.constantCoeff).roots,
      β α = a i ∧ PowerSeries.constantCoeff (a i) = α := fun i => by
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.mp (hmem i)
    exact ⟨α, hα, h, h ▸ (hβ α hα).1⟩
  refine ⟨a, H_product_rule.trans ha, fun i h0 => ?_, fun i j hij => ?_⟩
  · obtain ⟨α, hα, hβα, hα0⟩ := bounded_integral_power_and_root i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h0
    subst h0
    have hc0 : g.coeff 0 = 0 := by
      refine (coefficients_and_derivatives_preserve_nonzero_constant n g hs).1 0 (Nat.zero_le n) ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_eval_zero]
      exact (mem_roots kernel_nonzero).mp hα
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
    rw [H_product_rule, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hg0
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub,
        neg_eq_zero,
      Multiset.mem_map] at hg0
    obtain ⟨α', hα', h'⟩ := hg0
    have k_nonneg_2 : α' = 0 := by rw [← (hβ α' hα').1, h', map_zero]
    rw [← hβα, ← k_nonneg_2, h']
  · obtain ⟨α, -, hβα, hα⟩ := bounded_integral_power_and_root i
    obtain ⟨α', -, h_bound_35, hα'⟩ := bounded_integral_power_and_root j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hα,
      hα'] at hij
    rw [← hβα, ← h_bound_35, hij]

theorem all_monic_polynomials_split [IsAlgClosed L] (hS : hensel_lift_power_series_root_hensel_lift_main_2_3) (hC : charpoly_of_algebraic_eval) (n : ℕ) :
    ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ hasse_derivative_list n g, PowerSeries.coeff 0 s = 0 → s = 0) → has_distinct_nonzero_roots n g := by
  induction n with
  | zero =>
    intro g hg hd _
    refine ⟨Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [eq_one_of_monic_natDegree_zero hg hd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih => exact fun g hg hd hs => distinct_roots_by_degree_induction hS hC ih hg hd hs

end monic_poly_splitting

theorem main_implication_chain_hensel_lift : monic_poly_splitting := fun hS hC _ _ _ _ n g hg hd hs =>
  monic_poly_splitting.all_monic_polynomials_split hS hC n g hg hd hs

end bounded_height_framework.One

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial bounded_height_framework.One

section Defs
variable {L : Type} [Field L] [CharZero L]

def good_polynomial_condition_nonarchimedean_height_main (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ hasse_derivative_list n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (power_series_log_derivative_at_zero s) ≤ 1

def hasse_deriv_valuation_condition (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ hasse_derivative_list n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (power_series_log_derivative_at_zero s - ρ * e) < 1

def root_bound_property (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → good_polynomial_condition_nonarchimedean_height_main w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (power_series_log_derivative_at_zero x) ≤ B

def root_valuation_rational_exponent (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → good_polynomial_condition_nonarchimedean_height_main w n g →
      hasse_deriv_valuation_condition w q ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) =
        (q : ℝ) ^ (-(e : ℝ)) ∧
      w (power_series_log_derivative_at_zero x - ρ * e) < 1

end Defs

def hasse_deriv_taylor_vanishing : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
      PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
    (∑ k ∈ Finset.range (g.natDegree + 1),
        (k : L) * (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) *
            power_series_log_derivative_at_zero y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * power_series_log_derivative_at_zero
            ((hasseDeriv k g).eval a) = 0

def power_series_order : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
    P.Monic →
  (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def comp_linear_taylor : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def hensel_lemma_power_series_factorization : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (normalized_derivative_hensel_lift_main_2 n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (hasse_charpoly n k g).eval ((hasseDeriv k g).eval a) = 0)

def factorial_valuation_bounds : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
    (m d : ℕ), m ≤ d →
  max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def nonarchimedean_root_valuation_rational_exponent : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
    (e : ℕ → ℚ) (y : L),
  q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 → ∑ k ∈ Finset.range (N + 1),
      c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def valuation_linear_combination_bound_schanuel_height_assembly : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z eval2_hom_from_subring : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (eval2_hom_from_subring k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * eval2_hom_from_subring i = 0 →
  w (j - ρ * (f : L)) < 1

def valuation_bound_inductive_step_general : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → root_bound_property w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    root_bound_property w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def valuation_bound_inductive_step_unit_factorial : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → root_bound_property w n 1 →
      root_bound_property w (n + 1) 1

def valuation_bound_inductive_step_prime : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ) (ρ : L),
  q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    root_valuation_rational_exponent w q ρ n → root_valuation_rational_exponent w q ρ (n + 1)

def group_one_implication : Prop := power_series_monic_factorization → charpoly_of_algebraic_eval → power_series_order → hensel_lemma_power_series_factorization
def hasse_deriv_coeff_bounds : Prop := unit_poly_coeff_bounds → power_series_order → hasse_deriv_taylor_vanishing → comp_linear_taylor → hensel_lemma_power_series_factorization →
    factorial_valuation_bounds → valuation_bound_inductive_step_general
def monic_derivative_roots_set : Prop := unit_poly_coeff_bounds → power_series_order → hasse_deriv_taylor_vanishing → comp_linear_taylor → hensel_lemma_power_series_factorization →
    valuation_bound_inductive_step_unit_factorial
def hasse_deriv_valuation_lemmas : Prop :=
  unit_poly_coeff_bounds → power_series_order → hasse_deriv_taylor_vanishing → comp_linear_taylor → hensel_lemma_power_series_factorization → nonarchimedean_root_valuation_rational_exponent → valuation_linear_combination_bound_schanuel_height_assembly →
      valuation_bound_inductive_step_prime

section field_structure_main_convergence
variable {L : Type} [Field L] [CharZero L]

private theorem valuation_bound_base_case (w : AbsoluteValue L ℝ) (B : ℝ) : root_bound_property w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem base_case_q_adic_approximation (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    root_valuation_rational_exponent w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end field_structure_main_convergence

theorem main_theorem_assembly_nonarchimedean_height_main (h₁ : hasse_deriv_taylor_vanishing) (h₂ : power_series_order) (h₃ : comp_linear_taylor)
    (h₄ : group_one_implication)
    (h₅ : factorial_valuation_bounds) (h₆ : nonarchimedean_root_valuation_rational_exponent) (h₇ : valuation_linear_combination_bound_schanuel_height_assembly) (h₈ : hasse_deriv_coeff_bounds) (h₉ : monic_derivative_roots_set)
    (h₁₀ : hasse_deriv_valuation_lemmas) :
    main_theorem_conjunction_hensel_lift_transcendence := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have s_component_2 := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg total_coeff_degree hx hx0 hsym
    have bound : ∀ m ≤ d, root_bound_property w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact valuation_bound_base_case w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have poly_congruent_mod_uniformizer_implies_divisibility : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 →
        ∀ m ≤ d, root_valuation_rational_exponent w q ρ m := by
      intro q ρ hq h_q_in_omega_set hna hwq hρ m
      induction m with
      | zero => intro _; exact base_case_q_adic_approximation w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg total_coeff_degree hsym x hx hx0, ?_⟩
    intro q ρ hq h_q_in_omega_set hna hwq hρ hcong
    exact poly_congruent_mod_uniformizer_implies_divisibility q ρ hq h_q_in_omega_set hna hwq hρ n hn g hg total_coeff_degree hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg total_coeff_degree hx hna hd hsym
    have chain_from_atTop_convergence : ∀ m ≤ d, root_bound_property w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact valuation_bound_base_case w _
      | succ m ih => intro hm; exact s_component_2 L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [power_series_log_derivative_at_zero]
    · exact chain_from_atTop_convergence n hn g hg total_coeff_degree hsym x hx hx0

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial NumberField IsDedekindDomain bounded_height_framework.One bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

def perm_sign_norm : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end
