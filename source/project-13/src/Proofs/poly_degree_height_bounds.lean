import Proofs.etale_point_height_bound
import Proofs.poly_coefficient_norm_bounds
import Proofs.height_ring_hom_invariance
import Proofs.absval_esymm_bounds

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)

namespace poly_degree_height_bounds
variable {k γ ι : Type} [Field k]

theorem height_le_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 hg hP

theorem height_variable_polynomial_height_bounds_3 {σ : Type} (i : σ) : main_estimates_and_descent 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 0 0 0 0).2.2.1 i

theorem height_rename_preserves {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (f : σ → τ) :
    main_estimates_and_descent g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ τ g 0 P 0
  exact h hP f

theorem height_option_equiv {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : main_estimates_and_descent g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g 0 0 0
  exact h R hR

theorem aeval_subst_composition (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem optionEquivLeft_eval_compat (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
             aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem ht_nonneg_height_degree_bounds_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_bound [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ conductor_sum c := by
  unfold conductor_sum
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_height_degree_bounds_3 (c j)
  linarith

theorem growseq_lower_and_linear_bound {b : ℕ} {G : ℕ → ℕ} (hG : dominates_tower b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have house_pow_le_pow_house : (b + n + 2) ^ 2 ≤ tower_growth_function_number_field_approximation_and_witt_vectors b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (house_pow_le_pow_house.trans (hG.2 n)), hlt.trans_le (house_pow_le_pow_house.trans (hG.2 n))⟩

theorem iterate_grow_increasing {b : ℕ} {G : ℕ → ℕ} (hG : dominates_tower b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (growseq_lower_and_linear_bound hG _).1

theorem ht_monotone_in_diameter [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : dominates_tower b G) (bounded_integral_power_and_root : parametrized_height_bounds.log_height_bounds_2 G)
    (embed_extended_into_augmented : hilbert_17_extension_property b G) {d g : ℕ} {𝓛 : system_data (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    (hd : d ≤ b)
    (hsize : 𝓛.size_parameter_class g) (hst : nonvanishing_jacobian_on_embedding 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * conductor_sum c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < tower_growth_function_number_field_approximation_and_witt_vectors b g := by unfold tower_growth_function_number_field_approximation_and_witt_vectors; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := embed_extended_into_augmented (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => height_le_mono (growseq_lower_and_linear_bound hG g).1 (hsize.2.1 i))
    (height_le_mono hg (height_variable_polynomial_height_bounds_3 _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [optionEquivLeft_eval_compat, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aeval_subst_composition]; conv_lhs => rw [hunique f]
  have hbound := bounded_integral_power_and_root (G (G g)) k 𝓛.γ c (a l) _
      (height_option_equiv (height_rename_preserves hPb e))
    (by
      by_contra cubic_diophantine_bound_for_helper_fn
      push Not at cubic_diophantine_bound_for_helper_fn
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [cubic_diophantine_bound_for_helper_fn])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [conductor_sum] using hbound

end poly_degree_height_bounds

open poly_degree_height_bounds in
theorem height_bound_from_framework_field_jacobian_criterion_main_3 : poly_degree_height_bounds := by
  intro b G G' reduce_polynomial_identity_to_S bounded_integral_power_and_root embed_extended_into_augmented k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := reduce_polynomial_identity_to_S.1
  set N := G (G (G g))
  have hH := one_le_height_bound c
  have hypothesis_name : ∑ l, ht (a l) ≤ d * (N * conductor_sum c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * conductor_sum c :=
          Finset.sum_le_sum fun l _ => ht_monotone_in_diameter hG bounded_integral_power_and_root embed_extended_into_augmented hd hsize hst hs l
      _ = d * (N * conductor_sum c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (growseq_lower_and_linear_bound hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply',
                                    Function.iterate_zero_apply]
    have h_sub_ne_zero : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact iterate_grow_increasing hG 5 _
    exact h1.trans_le ((h4 ▸ h_sub_ne_zero).trans (reduce_polynomial_identity_to_S.2 g))
  have h_const_bound : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < conductor_sum c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * conductor_sum c) + d * conductor_sum c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * conductor_sum c := by push_cast; ring
    _ < G' g * conductor_sum c := mul_lt_mul_of_pos_right h_const_bound hpos

end bounded_height_framework.field_jacobian_criterion_main

end

namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open diophantine_approximation_height_bounds (ht)

namespace coefficient_product_bounds

theorem height_log_bound_from_mulHeight {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι)
    (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s,
        mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have nonvanishing_log_representation : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s,
      Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have h_approx_bound_12 : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [h_approx_bound_12, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, h_approx_bound_12]
  exact div_le_div_of_nonneg_right nonvanishing_log_representation hw.le

end coefficient_product_bounds

open coefficient_product_bounds in
theorem height_bound_power_basis_field_jacobian_criterion_main_3 : height_bound_power_basis_field_jacobian_criterion_main_2 := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have total_coeff_degree : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have moller_character_formula : 0 < d := hd ▸ finrank_pos
  have h_deg : ∀ l : Fin d, charpoly_coeff_vector k d x₀ l = p.coeff l := fun l => rfl
  have h_log_two_nonneg : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (charpoly_coeff_vector k d x₀ l) with ha
    have bounded_integral_power_and_root : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, total_coeff_degree, Finset.sum_range_succ, ← total_coeff_degree, hmonic.coeff_natDegree,
          total_coeff_degree, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ,
        mulHeight₁ (a l) ^ 1 := by
      refine height_product_bound_height_absolute_value_bounds_2 Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_)
          (fun v boolean_component_weight => ?_)
      · simpa only [pow_one] using root_height_bound_archimedean v moller_character_formula a x₀ bounded_integral_power_and_root
      · simpa only [pow_one] using root_height_bound_nonarchimedean
            (isNonarchimedean v boolean_component_weight) a x₀ bounded_integral_power_and_root
    have h := height_log_bound_from_mulHeight Finset.univ a x₀ (Nat.cast_pos.mpr moller_character_formula) 1 hH
    have hinv : ∀ l, ht (a l) = ht (charpoly_coeff_vector k d x₀ l) := fun l => height_invariant_under_ring_hom_height_absolute_value_bounds_2_3 (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have h_log_nonneg_5 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr moller_character_formula)).trans
        (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have H_product_rule : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← total_coeff_degree, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have map_r_eq_s : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by
      rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have h_ht_const : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine height_invariant_under_minpoly_root (k := k) x₀ (r i)
          (minpoly_root_from_charpoly (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (charpoly_coeff_vector k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) :=
        fun l => by
      have h := congrArg (fun q => Polynomial.coeff q l) H_product_rule
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, map_r_eq_s]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) =
        v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2)
        (one_le_pow₀ (by norm_num))
    have complex_sign_to_zmod2 : MvPolynomial.aeval y P =
        algebraMap k L (MvPolynomial.aeval (charpoly_coeff_vector k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (charpoly_coeff_vector k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine height_product_bound_height_absolute_value_bounds_2 Finset.univ r _ _ e (by positivity) (fun v _ => ?_)
          (fun v boolean_component_weight => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := absval_esymm_bound v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 :=
              Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (absval_polynomial_eval_bound_height_absolute_value_bounds_2 v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v boolean_component_weight
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact absval_esymm_bound_nonarch hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (absval_polynomial_eval_bound_nonarch hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := height_log_bound_from_mulHeight Finset.univ r _ (by positivity) e hH
    rw [complex_sign_to_zmod2, height_invariant_under_ring_hom_height_absolute_value_bounds_2_3] at h
    simp only [h_ht_const, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have h_log_bound_18 : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast moller_character_formula
    have h_approx_bound_12 : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he h_approx_bound_12, mul_nonneg (mul_nonneg he h_approx_bound_12) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d),
          mul_nonneg (mul_nonneg he h_approx_bound_12) (by linarith : (0 : ℝ) ≤ d)]

end bounded_height_framework.field_jacobian_criterion_main

namespace bounded_height_framework.field_jacobian_criterion_main

theorem submatrix_approximation_monotone_top_level : submatrix_approximation_monotone := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum,
      fun C det_bound_divisibility => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C det_bound_divisibility).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C det_bound_divisibility).2 w fun a l => hw a (f l)

end bounded_height_framework.field_jacobian_criterion_main
