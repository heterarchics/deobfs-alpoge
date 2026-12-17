module
public import Proofs.empty_module_33
public import Proofs.number_field_product_formula
public import Proofs.cyclotomic_resultant_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.matrix_filtration_data
open NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace height_correction_terms

theorem nonzero_determinant_implies_nonzero_entry_height_correction_terms {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : cauchy_determinant x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  apply h
  unfold cauchy_determinant
  exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_value_nonneg (w : FinitePlace F) : 0 ≤ height_bound_specialization.local_height_weight w := Real.log_natCast_nonneg _

theorem finite_places_nonunit_finite_height_correction_terms (y : F) : {w : FinitePlace F | y ≠ 0 ∧ w y ≠ 1}.Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w hw => hw.2

section theta_kernel_operator_norm
variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def correction_term_height_correction_terms (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) : ℝ :=
  if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (I s)) ≠ 1 then height_bound_specialization.local_height_weight w else 0

def weighted_log_sum_height_correction_terms (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (a : InfinitePlace F → σ → σ ⊕ ν)
    (b : FinitePlace F → σ → σ ⊕ ν) : ℝ :=
  ∑ w : InfinitePlace F, w.mult * Real.log (w (cauchy_determinant x v (a w))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (cauchy_determinant x v (b w))) - correction_term_height_correction_terms z x (b w) w)

theorem bounded_iff_all_choices_bounded (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) :
    height_bound_condition_implicit_height_bound_framework z x v E ↔ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) → weighted_log_sum_height_correction_terms z x v a b ≤ E := Iff.rfl

theorem correction_term_nonneg (z : Z → F) (x : σ ⊕ ν → F) (I : σ → σ ⊕ ν) (w : FinitePlace F) :
    0 ≤ correction_term_height_correction_terms z x I w := by
  unfold correction_term_height_correction_terms
  split_ifs
  · exact finite_place_value_nonneg w
  · exact le_rfl

theorem correction_term_active_case {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hz : ∀ j, z j ≠ 0 → w (z j) = 1) {s : σ} (hs : w (x (I s)) ≠ 1) : correction_term_height_correction_terms z x I w = height_bound_specialization.local_height_weight w := by
  unfold correction_term_height_correction_terms
  rw [if_pos ⟨hz, s, hs⟩]

theorem correction_term_zero_case {z : Z → F} {x : σ ⊕ ν → F} {I : σ → σ ⊕ ν} {w : FinitePlace F}
    (hx : ∀ s, w (x (I s)) = 1) : correction_term_height_correction_terms z x I w = 0 := by
  unfold correction_term_height_correction_terms
  rw [if_neg fun h => h.2.elim fun s hs => hs (hx s)]

open Classical in
def unit_correction_term (z : Z → F) (w : FinitePlace F) : ℝ := if ∀ j, z j ≠ 0 → w (z j) = 1 then 0 else height_bound_specialization.local_height_weight w

theorem unit_correction_zero {z : Z → F} {w : FinitePlace F} (h : ∀ j, z j ≠ 0 → w (z j) = 1) : unit_correction_term z w = 0 := by
  unfold unit_correction_term
  rw [if_pos h]

theorem unit_correction_nonzero {z : Z → F} {w : FinitePlace F} (h : ¬ ∀ j, z j ≠ 0 → w (z j) = 1) :
    unit_correction_term z w = height_bound_specialization.local_height_weight w := by
  unfold unit_correction_term
  rw [if_neg h]

theorem unit_correction_nonneg (z : Z → F) (w : FinitePlace F) : 0 ≤ unit_correction_term z w := by
  unfold unit_correction_term
  split_ifs
  · exact le_rfl
  · exact finite_place_value_nonneg w

end theta_kernel_operator_norm

open Classical in
def ideal_norm_correction {B ι : Type} (u : B → ι → F) (I : B) (w : FinitePlace F) : ℝ :=
  if ∃ i, w (u I i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

theorem height_decomposition_height_correction_terms {B ι : Type} (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    height_sum_diophantine_approximation_framework_2_2 j u a b = ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) - ideal_norm_correction u (b w) w) := rfl

theorem ideal_norm_correction_nonzero {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ∃ i, w (u I i) ≠ 1) :
    ideal_norm_correction u I w = height_bound_specialization.local_height_weight w := by
  unfold ideal_norm_correction
  rw [if_pos h]
  rfl

theorem ideal_norm_correction_zero {B ι : Type} {u : B → ι → F} {I : B} {w : FinitePlace F} (h : ¬ ∃ i, w (u I i) ≠ 1) :
    ideal_norm_correction u I w = 0 := by
  unfold ideal_norm_correction
  rw [if_neg h]

theorem finsum_partial_sum_le {f : FinitePlace F → ℝ} (hf : Function.HasFiniteSupport f) (h0 : ∀ w, 0 ≤ f w)
    (s : Finset (FinitePlace F)) : ∑ w ∈ s, f w ≤ ∑ᶠ w, f w := by
  classical
  rw [finsum_eq_sum_of_support_subset f (s := s ∪ Set.Finite.toFinset hf)
    fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hw))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => h0 w

theorem unit_correction_poslog_bound {Z : Type} [Fintype Z] (z : Z → F) (w : FinitePlace F) :
    unit_correction_term z w ≤ ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) := by
  have h0 : ∀ j, 0 ≤ Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹) := fun j =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
  · rw [unit_correction_zero hg]
    exact Finset.sum_nonneg fun j _ => h0 j
  · rw [unit_correction_nonzero hg]
    push Not at hg
    obtain ⟨j, hj, hw⟩ := hg
    exact (bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data.cyclotomic_resultant_bounds.absNorm_le_log_plus_both_sides w hj hw).trans
      (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j))

theorem unit_correction_height_bound {Z : Type} [Fintype Z] (z : Z → F) (s : Finset (FinitePlace F)) :
    ∑ w ∈ s, unit_correction_term z w ≤ 2 * ∑ j, logHeight₁ (z j) := by
  calc ∑ w ∈ s, unit_correction_term z w ≤ ∑ w ∈ s, ∑ j, (Real.posLog (w (z j)) + Real.posLog (w (z j)⁻¹)) :=
        Finset.sum_le_sum fun w _ => unit_correction_poslog_bound z w
    _ = ∑ j, (∑ w ∈ s, Real.posLog (w (z j)) + ∑ w ∈ s, Real.posLog (w (z j)⁻¹)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
    _ ≤ ∑ j, (logHeight₁ (z j) + logHeight₁ (z j)) := Finset.sum_le_sum fun j _ => add_le_add
        ((finsum_partial_sum_le (bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data.cyclotomic_resultant_bounds.log_plus_finite_support (z j))
          (fun _ => Real.posLog_nonneg) s).trans (bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data.cyclotomic_resultant_bounds.sum_log_plus_le_log_height_cyclotomic_resultant_bounds (z j)))
        ((finsum_partial_sum_le (bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data.cyclotomic_resultant_bounds.log_plus_finite_support (z j)⁻¹)
          (fun _ => Real.posLog_nonneg) s).trans
            (bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data.cyclotomic_resultant_bounds.sum_log_plus_inv_le_log_height (z j)))
    _ = 2 * ∑ j, logHeight₁ (z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem height_sum_inequality_height_correction_terms {r : ℕ} {c : F} (hc : c ≠ 0) (s : Finset (FinitePlace F))
    (inf : Fin r → InfinitePlace F → ℝ) (inf_place_fn : InfinitePlace F → ℝ) (fin : Fin r → FinitePlace F → ℝ)
    (computable_pred_finite_forall_computable_function_closure_5 option_condition : FinitePlace F → ℝ) (B : ℝ) (hinf : ∀ v, ∑ i, inf i v = inf_place_fn v + v.mult * Real.log (v c))
    (hfin : ∀ w, ∑ i, fin i w ≤ computable_pred_finite_forall_computable_function_closure_5 w + Real.log (w c) + option_condition w)
    (hout : ∀ w ∉ s, (∀ i, fin i w = 0) ∧ computable_pred_finite_forall_computable_function_closure_5 w = 0 ∧ w c = 1) (ht_result : ∑ w ∈ s, option_condition w ≤ B) :
    ∑ i, (∑ v, inf i v + ∑ᶠ w, fin i w) ≤ ∑ v, inf_place_fn v + ∑ᶠ w, computable_pred_finite_forall_computable_function_closure_5 w + B := by
  have hs : ∀ f : FinitePlace F → ℝ, (∀ w ∉ s, f w = 0) → ∑ᶠ w, f w = ∑ w ∈ s, f w := fun f hf =>
    finsum_eq_sum_of_support_subset f fun w hw => by_contra fun h => hw (hf w h)
  have hpf := bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.ideal_norm_height_bounds.product_formula_logarithms_zero_ideal_norm_height_bounds_2 F c hc
  rw [hs (fun w => Real.log (w c)) fun w hw => by rw [(hout w hw).2.2, Real.log_one]] at hpf
  have h1 : ∑ i, ∑ᶠ w, fin i w = ∑ w ∈ s, ∑ i, fin i w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hs (fin i) fun w hw => (hout w hw).1 i
  have h2 : ∑ i, ∑ v, inf i v = ∑ v, inf_place_fn v + ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hinf v
  have h3 : ∑ w ∈ s, ∑ i, fin i w ≤ ∑ w ∈ s, (computable_pred_finite_forall_computable_function_closure_5 w + Real.log (w c) + option_condition w) :=
    Finset.sum_le_sum fun w _ => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h3
  rw [Finset.sum_add_distrib, h1, h2, hs computable_pred_finite_forall_computable_function_closure_5 fun w hw => (hout w hw).2.1]
  linarith

section Product
variable {Z σ ν ι : Type} [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  {r : ℕ} {z : Z → F} {U : Finset Z} {x : Fin r → σ ⊕ ν → F} {v : Fin r → σ → σ ⊕ ν → F} {X : ι → F}
  {V : U ⊕ Fin r × σ → ι → F} {Φ : (Fin r → σ → σ ⊕ ν) → U ⊕ Fin r × σ → ι}

theorem nonvanishing_under_map (hz : ∀ j ∈ U, z j ≠ 0)
    (left_kernel_of_one_minus_eps : ∀ I, cauchy_determinant X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, cauchy_determinant (x i) (v i) (I i))
    {I : Fin r → σ → σ ⊕ ν} (hI : ∀ i, cauchy_determinant (x i) (v i) (I i) ≠ 0) : cauchy_determinant X V (Φ I) ≠ 0 := by
  rw [left_kernel_of_one_minus_eps]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hz j j.2))
    (Finset.prod_ne_zero_iff.2 fun i _ => hI i)

theorem ideal_norm_correction_bound (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2)) (I : Fin r → σ → σ ⊕ ν) (w : FinitePlace F) :
    ideal_norm_correction (fun K s => X (K s)) (Φ I) w ≤ ∑ i, correction_term_height_correction_terms z (x i) (I i) w + unit_correction_term z w := by
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => correction_term_nonneg z (x i) (I i) w
  by_cases hk : ∃ k, w (X (Φ I k)) ≠ 1
  · rw [ideal_norm_correction_nonzero hk]
    by_cases hg : ∀ j, z j ≠ 0 → w (z j) = 1
    · obtain ⟨k, hk⟩ := hk
      rcases k with j | q
      · rw [hX₁] at hk
        exact absurd (hg j (hz j j.2)) hk
      · rw [hX₂] at hk
        have h1 := correction_term_active_case (x := x q.1) hg hk
        have h2 : correction_term_height_correction_terms z (x q.1) (I q.1) w ≤ ∑ i, correction_term_height_correction_terms z (x i) (I i) w :=
          Finset.single_le_sum (fun i _ => correction_term_nonneg z (x i) (I i) w) (Finset.mem_univ q.1)
        linarith [unit_correction_nonneg z w]
    · rw [unit_correction_nonzero hg]
      linarith
  · rw [ideal_norm_correction_zero hk]
    linarith [unit_correction_nonneg z w]

theorem height_sum_bound_with_correction (hz : ∀ j ∈ U, z j ≠ 0) (hX₁ : ∀ I j, X (Φ I (.inl j)) = z j)
    (hX₂ : ∀ I q, X (Φ I (.inr q)) = x q.1 (I q.1 q.2))
    (left_kernel_of_one_minus_eps : ∀ I, cauchy_determinant X V (Φ I) = (∏ j : U, (z j)⁻¹) * ∏ i, cauchy_determinant (x i) (v i) (I i))
    (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν)
    (ha : ∀ i w, cauchy_determinant (x i) (v i) (a i w) ≠ 0) (hb : ∀ i w, cauchy_determinant (x i) (v i) (b i w) ≠ 0) :
    ∑ i, weighted_log_sum_height_correction_terms z (x i) (v i) (a i) (b i) ≤ height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant X V) (fun K s => X (K s))
      (fun w => Φ fun i => a i w) (fun w => Φ fun i => b i w) + 2 * ∑ j, logHeight₁ (z j) := by
  obtain ⟨c, h_c_def_2⟩ : ∃ c : F, c = ∏ j : U, z j := ⟨_, rfl⟩
  have hc : c ≠ 0 := h_c_def_2 ▸ Finset.prod_ne_zero_iff.2 fun j _ => hz j j.2
  have hJ' : ∀ I, cauchy_determinant X V (Φ I) = c⁻¹ * ∏ i, cauchy_determinant (x i) (v i) (I i) := fun I => by
    rw [left_kernel_of_one_minus_eps, Finset.prod_inv_distrib, h_c_def_2]
  obtain ⟨s, hs⟩ : ∃ s : Finset (FinitePlace F), ∀ w ∉ s, w c = 1 ∧ (∀ j, z j ≠ 0 → w (z j) = 1) ∧
      (∀ i l, x i l ≠ 0 → w (x i l) = 1) ∧
        ∀ i I, cauchy_determinant (x i) (v i) I ≠ 0 → w (cauchy_determinant (x i) (v i) I) = 1 := by
    have hfin := ((finite_places_nonunit_finite_height_correction_terms c).union (Set.finite_iUnion fun j => finite_places_nonunit_finite_height_correction_terms (z j))).union
      ((Set.finite_iUnion fun p : Fin r × (σ ⊕ ν) => finite_places_nonunit_finite_height_correction_terms (x p.1 p.2)).union
        (Set.finite_iUnion fun p : Fin r × (σ → σ ⊕ ν) => finite_places_nonunit_finite_height_correction_terms (cauchy_determinant (x p.1) (v p.1) p.2)))
    refine ⟨hfin.toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists,
      not_and, not_not, Prod.forall] at hw
    exact ⟨hw.1.1 hc, hw.1.2, hw.2.1, hw.2.2⟩
  rw [height_decomposition_height_correction_terms]
  unfold weighted_log_sum_height_correction_terms
  refine height_sum_inequality_height_correction_terms hc s _ _ _ _ (unit_correction_term z) _ ?_ ?_ ?_ (unit_correction_height_bound z s)
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (cauchy_determinant (x i) (v i) (a i w)) ≠ 0 := fun i => by simpa using ha i w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i), ← Finset.mul_sum]
    ring
  · intro w
    have hc' : w c ≠ 0 := by simpa using hc
    have hJi : ∀ i, w (cauchy_determinant (x i) (v i) (b i w)) ≠ 0 := fun i => by simpa using hb i w
    have height_bound_2 := ideal_norm_correction_bound hz hX₁ hX₂ (fun i => b i w) w
    rw [hJ', map_mul, map_inv₀, map_prod, Real.log_mul (inv_ne_zero hc')
      (Finset.prod_ne_zero_iff.2 fun i _ => hJi i), Real.log_inv, Real.log_prod (fun i _ => hJi i),
      Finset.sum_sub_distrib]
    linarith
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hs w hw
    have hx : ∀ i s, w (x i (b i w s)) = 1 := fun i s =>
      h3 i _ (nonzero_determinant_implies_nonzero_entry_height_correction_terms (hb i w) s)
    refine ⟨fun i => ?_, ?_, h1⟩
    · rw [h4 i _ (hb i w), Real.log_one, correction_term_zero_case (hx i), sub_zero]
    · rw [hJ', map_mul, map_inv₀, h1, map_prod, Finset.prod_eq_one fun i _ => h4 i _ (hb i w), inv_one, one_mul,
        Real.log_one, ideal_norm_correction_zero, sub_zero]
      rintro ⟨k, hk⟩
      rcases k with j | q
      · rw [hX₁] at hk
        exact hk (h2 j (hz j j.2))
      · rw [hX₂] at hk
        exact hk (hx q.1 q.2)

end Product

theorem existence_of_good_index_height_correction_terms {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {r : ℕ}
    (hr : 0 < r) (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F) (E : Fin r → ℝ)
    (h : ∀ (a : Fin r → InfinitePlace F → σ → σ ⊕ ν) (b : Fin r → FinitePlace F → σ → σ ⊕ ν),
      (∀ i w, cauchy_determinant (x i) (v i) (a i w) ≠ 0) → (∀ i w, cauchy_determinant (x i) (v i) (b i w) ≠ 0) →
        ∑ i, weighted_log_sum_height_correction_terms z (x i) (v i) (a i) (b i) ≤ ∑ i, E i) :
    ∃ i, height_bound_condition_implicit_height_bound_framework z (x i) (v i) (E i) := by
  by_contra kernel_nonzero
  have hi : ∀ i, ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
      (∀ w, cauchy_determinant (x i) (v i) (a w) ≠ 0) ∧ (∀ w, cauchy_determinant (x i) (v i) (b w) ≠ 0) ∧
        E i < weighted_log_sum_height_correction_terms z (x i) (v i) a b := by
    intro i
    have hs : ¬ height_bound_condition_implicit_height_bound_framework z (x i) (v i) (E i) := fun hs => kernel_nonzero ⟨i, hs⟩
    rw [bounded_iff_all_choices_bounded] at hs
    push Not at hs
    exact hs
  choose a b ha hb hlt using hi
  have hsum := h a b ha hb
  have hlt' : ∑ i, E i < ∑ i, weighted_log_sum_height_correction_terms z (x i) (v i) (a i) (b i) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => hlt i
  linarith

end height_correction_terms

end valuation_height_bounds_4.matrix_filtration_data
