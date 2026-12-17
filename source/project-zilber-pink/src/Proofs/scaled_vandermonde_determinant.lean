import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Proofs.finite_place_log_valuation
import Proofs.lattice_height_reduction

noncomputable section
namespace bounded_height_framework.number_field_height
open NumberField Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.field_jacobian_criterion_main.main_statement_part_one
open bounded_height_framework.field_jacobian_criterion_main (padic_valuation_condition order)

namespace transfer_consequence
variable {F σ ι ι' : Type} [Field F] [Fintype σ] [DecidableEq σ]

def scaled_vandermonde_matrix (x : ι → F) (v : σ → ι → F) (I : σ → ι) : Matrix σ σ F :=
  Matrix.of fun s t => v s (I t) / x (I t)

theorem scaled_matrix_determinant_formula (x : ι → F) (v : σ → ι → F) (I : σ → ι) :
    (scaled_vandermonde_matrix x v I).det = cauchy_determinant x v I := rfl

theorem nonzero_determinant_implies_nonzero_x {x : ι → F} {v : σ → ι → F} {I : σ → ι} (hj : cauchy_determinant x v I ≠ 0) (t : σ) :
    x (I t) ≠ 0 := by
  intro ht
  apply hj
  refine Matrix.det_eq_zero_of_column_eq_zero t fun s => ?_
  simp [ht]

omit [DecidableEq σ] in
theorem matrix_product_scaling_identity {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'}
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) {I : σ → ι}
    (hx : ∀ t, x (I t) ≠ 0) (C : Matrix σ σ F) (a t : σ) :
    (C * Matrix.of v') a (f (I t)) / x' (f (I t)) = (C * scaled_vandermonde_matrix x v I) a t := by
  obtain ⟨h1, h2⟩ := hf _ (hx t)
  simp only [Matrix.mul_apply, Matrix.of_apply, scaled_vandermonde_matrix, h1, h2, Finset.sum_div, mul_div_assoc]

variable {x : ι → F} {v : σ → ι → F} {x' : ι' → F} {v' : σ → ι' → F} {f : ι → ι'} {I : σ → ι}

theorem log_determinant_bound_absolute_value (w : AbsoluteValue F ℝ) (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l)
    (hj : cauchy_determinant x v I ≠ 0) (C : Matrix σ σ F) (hC : C.det ≠ 0) (hb : ∀ a l, w ((C * Matrix.of v') a l / x' l) ≤ 1) :
    Real.log (w (cauchy_determinant x v I)) - (Fintype.card σ : ℝ) ^ 2 ≤ -Real.log (w C.det) := by
  set n := Fintype.card σ
  have hM : ∀ a t, w ((C * scaled_vandermonde_matrix x v I) a t) ≤ 1 := fun a t => by
    rw [← matrix_product_scaling_identity hf (nonzero_determinant_implies_nonzero_x hj) C a t]
    exact hb _ _
  have differentiability_of_matrix_determinant := Matrix.det_le hM
  rw [Matrix.det_mul, scaled_matrix_determinant_formula, one_pow, nsmul_eq_mul, mul_one, map_mul] at differentiability_of_matrix_determinant
  have hfac : (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := by
    calc (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ Real.exp (n : ℝ) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp (n : ℝ)]
      _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, sq]
  have nonvanishing_log_representation := (Real.log_le_iff_le_exp (mul_pos (w.pos hC) (w.pos hj))).2 (differentiability_of_matrix_determinant.trans hfac)
  rw [Real.log_mul (w.pos hC).ne' (w.pos hj).ne'] at nonvanishing_log_representation
  linarith

open Classical in
theorem log_determinant_bound_finite_place [NumberField F] (hR : adelic_transcendence_setup.weighted_family.nonarchimedean_bounds) (w : FinitePlace F)
    (hf : ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) (hj : cauchy_determinant x v I ≠ 0) (C : Matrix σ σ F)
    (hC : C.det ≠ 0) (hL : ∀ a, padic_valuation_condition w x' ((C * Matrix.of v') a)) :
    Real.log (w (cauchy_determinant x v I)) - (if ∃ t, w (x (I t)) ≠ 1 then finite_place_log_norm_finite_place_product_formula w else 0) ≤ -Real.log (w C.det) := by
  have hx := nonzero_determinant_implies_nonzero_x hj
  choose c hc using hL
  set g : σ → F := fun t => (order w (x (I t)) : F)
  set R : ℝ := if ∃ t, w (x (I t)) ≠ 1 then (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) else 1
  have hA : ∀ a t, w ((C * scaled_vandermonde_matrix x v I - vecMulVec c g) a t) ≤ 1 := fun a t => by
    have h := (hc a).2 (f (I t))
    rwa [matrix_product_scaling_identity hf hx C a t, (hf _ (hx t)).1] at h
  have hR1 : 1 ≤ R := by
    simp only [R]
    split_ifs
    exacts [Nat.one_le_cast.2 (HeightOneSpectrum.one_lt_absNorm _).le, le_rfl]
  have hg : ∀ a t, w (c a * g t) ≤ R := fun a t => by
    by_cases h : ∃ t, w (x (I t)) ≠ 1
    · simp only [R, h, ↓reduceIte, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg _ _) (finite_place_rational_bounded w _)).trans (hc a).1
    · have e := log_valuation_equals_order_times_norm w (hx t)
      rw [not_not.1 fun h' => h ⟨t, h'⟩, Real.log_one, eq_comm, neg_eq_zero] at e
      have h0 : g t = 0 := Int.cast_eq_zero.2 (Int.cast_eq_zero.1 ((mul_eq_zero.1 e).resolve_right (finite_place_log_norm_positive_finite_place_product_formula w).ne'))
      rw [h0, mul_zero, map_zero]
      exact zero_le_one.trans hR1
  set e := Fintype.equivFin σ
  have key := hR F w.1 _ (reindex e e (C * scaled_vandermonde_matrix x v I - vecMulVec c g)) (c ∘ e.symm) (g ∘ e.symm) R
    (FinitePlace.add_le w) hR1 (fun a k => hA _ _) (fun a k => hg _ _)
  have heq : reindex e e (C * scaled_vandermonde_matrix x v I - vecMulVec c g) + vecMulVec (c ∘ e.symm) (g ∘ e.symm) =
      reindex e e (C * scaled_vandermonde_matrix x v I) := by
    ext a k
    simp [vecMulVec_apply]
  rw [heq, det_reindex_self, det_mul, scaled_matrix_determinant_formula, map_mul] at key
  have nonvanishing_log_representation := Real.log_le_log (mul_pos (w.1.pos hC) (w.1.pos hj)) key
  rw [Real.log_mul (w.1.pos hC).ne' (w.1.pos hj).ne'] at nonvanishing_log_representation
  have hR' : Real.log R = if ∃ t, w (x (I t)) ≠ 1 then finite_place_log_norm_finite_place_product_formula w else 0 := by
    simp only [R]
    split_ifs
    exacts [rfl, Real.log_one]
  rw [← hR']
  change Real.log (w C.det) + Real.log (w (cauchy_determinant x v I)) ≤ _ at nonvanishing_log_representation
  linarith

end transfer_consequence

open transfer_consequence Classical in
theorem main_theorem_25 : transfer_consequence := by
  intro hR F σ ι ι' _ _ _ _ _ x v x' v' f a b hf ha hb
  set T : FinitePlace F → ℝ := fun w => Real.log (w (cauchy_determinant x v (b w))) -
    if ∃ i, w (x (b w i)) ≠ 1 then finite_place_log_norm_finite_place_product_formula w else 0 with hT
  have hfin : (Function.support T).Finite :=
    ((Set.finite_iUnion fun I : σ → ι => finite_support_log_valuations_finite_place_product_formula (cauchy_determinant x v I)).union
      (Set.finite_iUnion fun l => finite_support_log_valuations_finite_place_product_formula (x l))).subset fun w hw => by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, Function.mem_support, not_or, not_exists, not_not] at hnot
      have h2 : ¬ ∃ i, w (x (b w i)) ≠ 1 := fun ⟨i, hi⟩ =>
        hi (Real.eq_one_of_pos_of_log_eq_zero (w.1.pos (nonzero_determinant_implies_nonzero_x (hb w) i)) (hnot.2 _))
      exact hw (by simp only [hT, hnot.1, h2, ↓reduceIte, sub_zero])
  refine ⟨hfin.toFinset, T, fun w => Real.log (w (cauchy_determinant x v (a w))) - (Fintype.card σ : ℝ) ^ 2,
    fun w hw => by simpa using hw, ?_, fun C hC =>
      ⟨fun w => log_determinant_bound_finite_place hR w hf (hb w) C hC, fun w => log_determinant_bound_absolute_value w.1 hf (ha w) C hC⟩⟩
  have hsum : height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b =
      ∑ w : InfinitePlace F, w.mult * Real.log (w (cauchy_determinant x v (a w))) + ∑ w ∈ hfin.toFinset, T w := by
    rw [← finsum_eq_sum T hfin, height_sum_diophantine_approximation_framework_2_2]
    exact congrArg _ (finsum_congr fun w => by simp only [hT, finite_place_log_norm_finite_place_product_formula]; congr)
  rw [mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne'), hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  linarith

end bounded_height_framework.number_field_height
