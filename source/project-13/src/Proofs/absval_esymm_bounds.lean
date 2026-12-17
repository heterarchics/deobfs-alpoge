import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.NumberTheory.Height.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds
open Polynomial

theorem minpoly_root_from_charpoly {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with ha_def_2
  have hA : aeval A (minpoly k x) = 0 := by
    rw [ha_def_2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set dominates_level := A.map (algebraMap k L) with h_dominates_def
  have a_jl_decomposition : aeval dominates_level ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have is_unit_preserved_under_ring_map : dominates_level = (Algebra.ofId k L).mapMatrix A := rfl
    rw [is_unit_preserved_under_ring_map, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [ha_def_2, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L dominates_level := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval dominates_level ((minpoly k x).map (algebraMap k L))
      ⟨r, hspec, rfl⟩
  rw [a_jl_decomposition, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem

end bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds

namespace bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds
open Height Height.AdmissibleAbsValues

private theorem nonarch_val_max_finite_support {K : Type} [Field K] [AdmissibleAbsValues K] (z : K) :
    Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  · fun_prop

theorem height_product_bound_height_absolute_value_bounds_2 {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    (s : Finset ι) (y : ι → K)
    (x : K) (C : ℝ) (e : ℕ) (hC : 0 ≤ C)
    (gauss_theta_result : ∀ v ∈ archAbsVal (K := K), max (v x) 1 ≤ C * ∏ i ∈ s, max (v (y i)) 1 ^ e)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), max (v x) 1 ≤ ∏ i ∈ s, max (v (y i)) 1 ^ e) :
    mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
  classical
  have hfin := nonarch_val_max_finite_support (K := K)
  have house_pow_le_pow_house : ∀ z : K, Function.HasFiniteMulSupport fun v :
      nonarchAbsVal (K := K) ↦ max (v.val z) 1 ^ e :=
    fun z ↦ by have := hfin z; fun_prop
  have H_product_rule : Function.HasFiniteMulSupport fun v : nonarchAbsVal (K := K) ↦ ∏ i ∈ s,
      max (v.val (y i)) 1 ^ e := by
    have := house_pow_le_pow_house; fun_prop
  have h_prod_eq : (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod =
      C ^ totalWeight K * ∏ i ∈ s, (archAbsVal.map fun v ↦ max (v (y i)) 1).prod ^ e := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_prod]
    simp [totalWeight, Multiset.prod_map_pow]
  have prod_val_eq : ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e =
      ∏ i ∈ s, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (y i)) 1) ^ e := by
    rw [finprod_prod_comm _ _ fun i _ ↦ house_pow_le_pow_house (y i)]
    exact Finset.prod_congr rfl fun i _ ↦ (finprod_pow (hfin (y i)) e).symm
  calc mulHeight₁ x
      = (archAbsVal.map fun v ↦ max (v x) 1).prod * ∏ᶠ v : nonarchAbsVal (K := K),
          max (v.val x) 1 :=
        mulHeight₁_eq x
    _ ≤ (archAbsVal.map fun v ↦ C * ∏ i ∈ s, max (v (y i)) 1 ^ e).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ∏ i ∈ s, max (v.val (y i)) 1 ^ e := by
        refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity) ?_
        · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) gauss_theta_result
        · exact finprod_le_finprod₀ (hfin x) (fun _ ↦ by positivity) H_product_rule fun v ↦ hnon v.val v.prop
        · exact Multiset.prod_map_nonneg fun _ _ ↦ by positivity
    _ = C ^ totalWeight K * ∏ i ∈ s, mulHeight₁ (y i) ^ e := by
        rw [h_prod_eq, prod_val_eq]
        simp only [mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib]
        ring

private theorem absval_product_le_prod_max {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type}
    [Fintype ι]
    (r : ι → K) (t : Finset ι) : v (∏ i ∈ t, r i) ≤ ∏ i, max (v (r i)) 1 := by
  rw [map_prod]
  calc ∏ i ∈ t, v (r i) ≤ ∏ i ∈ t, max (v (r i)) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun _ _ ↦ le_max_left _ _
    _ ≤ ∏ i, max (v (r i)) 1 :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ t) (fun _ _ ↦ by positivity)
          fun _ _ _ ↦ le_max_right _ _

theorem absval_esymm_bound {K : Type} [Field K] (v : AbsoluteValue K ℝ) {ι : Type} [Fintype ι]
    (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  have h2 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ (by norm_num)
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le h2 hA)
  rw [Finset.esymm_map_val]
  calc v (∑ t ∈ Finset.powersetCard j Finset.univ, t.prod r)
      ≤ ∑ t ∈ Finset.powersetCard j Finset.univ, v (t.prod r) := v.sum_le _ _
    _ ≤ ∑ t ∈ Finset.powersetCard j (Finset.univ : Finset ι), ∏ i, max (v (r i)) 1 :=
        Finset.sum_le_sum fun t _ ↦ absval_product_le_prod_max v r t
    _ = (Finset.powersetCard j (Finset.univ : Finset ι)).card * ∏ i, max (v (r i)) 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * ∏ i, max (v (r i)) 1 := by
        refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hA)
        rw [Finset.card_powersetCard, Finset.card_univ]
        exact_mod_cast Nat.choose_le_two_pow _ _

theorem absval_esymm_bound_nonarch {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v)
    {ι : Type} [Fintype ι] (r : ι → K) (j : ℕ) :
    max (v ((Finset.univ.val.map r).esymm j)) 1 ≤ ∏ i, max (v (r i)) 1 := by
  classical
  have hA : 1 ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun _ _ ↦ le_max_right _ _
  refine max_le ?_ hA
  rw [Finset.esymm_map_val]
  rcases (Finset.powersetCard j (Finset.univ : Finset ι)).eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.sum_empty, map_zero]
    exact zero_le_one.trans hA
  · exact (boolean_component_weight.apply_sum_le_sup hs).trans
      (Finset.sup'_le hs _ fun t _ ↦ absval_product_le_prod_max v r t)

end bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds

namespace bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds
open MvPolynomial

private lemma le_prod_of_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf : ∀ i, 1 ≤ f i) (j : ι) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  have h1 : 1 ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.one_le_prod₀ (fun i _ => hf i)
  nlinarith [hf j]

private lemma absval_monomial_bound {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ}
    (y : Fin d → K) (B : ℝ)
    (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) (m : Fin d →₀ ℕ) (hm : ∑ i, m i ≤ e) :
    v (∏ i, y i ^ m i) ≤ B ^ e := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i, v (y i) ^ m i ≤ ∏ i, B ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (v.nonneg _) ((le_max_left _ _).trans (hB i)) _)
    _ = B ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ e := pow_le_pow_right₀ hB1 hm

private lemma support_degree_bound_height_absolute_value_bounds_2 {d e : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ e)
    {m : Fin d →₀ ℕ} (hm : m ∈ P.support) : ∑ i, m i ≤ e := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hP

private lemma integer_absolute_value_bound_height_absolute_value_bounds_2 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ (z.natAbs : ℝ) := by
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _

theorem absval_polynomial_eval_bound_height_absolute_value_bounds_2 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ}
    (P : MvPolynomial (Fin d) ℤ)
    (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ) (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ max (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) 1 * B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  have h : v (aeval y P) ≤ (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) * B ^ e := by
    rw [aeval_def, eval₂_eq', Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [map_mul, eq_intCast]
    exact mul_le_mul (integer_absolute_value_bound_height_absolute_value_bounds_2 v _)
        (absval_monomial_bound v y B hB1 hB m (support_degree_bound_height_absolute_value_bounds_2 hP hm))
      (v.nonneg _) (Nat.cast_nonneg _)
  refine max_le (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) ?_
  exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hBe

theorem absval_polynomial_eval_bound_nonarch {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v)
    {d e : ℕ} (P : MvPolynomial (Fin d) ℤ) (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ)
    (hB1 : 1 ≤ B)
    (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  refine max_le ?_ hBe
  rw [aeval_def, eval₂_eq']
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  obtain ⟨m, hm, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := boolean_component_weight)
    (g := fun m => algebraMap ℤ K (P.coeff m) * ∏ i, y i ^ m i) h
  refine hle.trans ?_
  rw [map_mul, eq_intCast]
  have hc : v ((P.coeff m : ℤ) : K) ≤ 1 := boolean_component_weight.apply_intCast_le_one (map_zero_le v 1) (map_one v)
    (fun a => map_neg_eq_map v a)
  have h_nat_degree_bound := absval_monomial_bound v y B hB1 hB m (support_degree_bound_height_absolute_value_bounds_2 hP hm)
  calc v ((P.coeff m : ℤ) : K) * v (∏ i, y i ^ m i) ≤ 1 * B ^ e :=
        mul_le_mul hc h_nat_degree_bound (v.nonneg _) zero_le_one
    _ = B ^ e := one_mul _

theorem root_height_bound_archimedean {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d : ℕ} (hd : 0 < d)
    (a : Fin d → K) (x : K)
    (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ d * ∏ l, max (v (a l)) 1 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact one_le_mul_of_one_le_of_one_le hn hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  have hS : v x * v x ^ n ≤ (∑ l, v (a l)) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map, Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt))
        (v.nonneg _)
  have hxS : v x ≤ ∑ l, v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  calc v x ≤ ∑ l, v (a l) := hxS
    _ ≤ ∑ _l : Fin (n + 1), ∏ l, max (v (a l)) 1 := Finset.sum_le_sum fun l _ =>
        (le_max_left _ _).trans (le_prod_of_le_one (fun l => max (v (a l)) 1)
            (fun _ => le_max_right _ _) l)
    _ = ((n + 1 : ℕ) : ℝ) * ∏ l, max (v (a l)) 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem root_height_bound_nonarchimedean {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (boolean_component_weight : IsNonarchimedean v)
    {d : ℕ} (a : Fin d → K) (x : K) (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ ∏ l, max (v (a l)) 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hx
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  obtain ⟨l, -, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := boolean_component_weight)
    (g := fun l : Fin (n + 1) => a l * x ^ (l : ℕ)) Finset.univ_nonempty
  have hS : v x * v x ^ n ≤ v (a l) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt))
        (v.nonneg _)
  have hxa : v x ≤ v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  exact hxa.trans ((le_max_left _ _).trans
    (le_prod_of_le_one (fun l => max (v (a l)) 1) (fun _ => le_max_right _ _) l))

end bounded_height_framework.field_jacobian_criterion_main.coefficient_product_bounds
