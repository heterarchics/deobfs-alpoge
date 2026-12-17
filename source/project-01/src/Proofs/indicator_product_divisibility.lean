module

public import Proofs.resultant_separation_bounds

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem

open Fintype (card)

private def finset_indicator_function {μ S : Type} [DecidableEq μ] [Zero S] [One S] (T : Finset μ) : μ → S :=
  fun m => if m ∈ T then 1 else 0

private theorem pow_sum_eq_prod_pow_height_bound_roth_theorem {G ι : Type} [CommGroup G] (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

private theorem det_power_trivial {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (A : Matrix μ μ ℤ) (height_bound_bilinear : ∀ j, ∏ k, r k ^ A j k = 1) (m : μ) :
    r m ^ A.det = 1 := by
  have house_one_le_one_house_function_and_theta_polynomials : r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := by
    rw [Matrix.adjugate_mul, Finset.prod_eq_single m]
    · simp
    · intro k _ hk
      simp [Matrix.one_apply_ne' hk]
    · simp
  calc r m ^ A.det = ∏ k, r k ^ ((A.adjugate * A) m k) := house_one_le_one_house_function_and_theta_polynomials
    _ = ∏ k, ∏ j, (r k ^ A j k) ^ A.adjugate m j := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply, pow_sum_eq_prod_pow_height_bound_roth_theorem]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_mul, mul_comm]
    _ = ∏ j, ∏ k, (r k ^ A j k) ^ A.adjugate m j := Finset.prod_comm
    _ = ∏ j, (∏ k, r k ^ A j k) ^ A.adjugate m j :=
        Finset.prod_congr rfl fun j _ => Finset.prod_zpow _ _ _
    _ = 1 := by simp [height_bound_bilinear]

private theorem indicator_product_trivial {G μ : Type} [CommGroup G] [Fintype μ] [DecidableEq μ]
    (r : μ → G) (T : Finset μ) (hT : ∏ m ∈ T, r m = 1) :
    ∏ k, r k ^ (finset_indicator_function T k : ℤ) = 1 := by
  calc ∏ k, r k ^ (finset_indicator_function T k : ℤ) = ∏ k, if k ∈ T then r k else 1 :=
        Finset.prod_congr rfl fun k _ => by
          simp only [finset_indicator_function]
          split_ifs <;> simp
    _ = 1 := by rw [Fintype.prod_ite_mem, hT]

private theorem spanning_set_has_independent_subset {μ : Type} [Finite μ] (s : Set (μ → ZMod 2))
    (hs : Submodule.span (ZMod 2) s = ⊤) :
    ∃ v : μ → μ → ZMod 2, (∀ i, v i ∈ s) ∧ LinearIndependent (ZMod 2) v := by
  classical
  have := Fintype.ofFinite μ
  obtain ⟨b, hbs, h_deformation, hli⟩ := exists_linearIndependent (ZMod 2) s
  have hcard : Fintype.card b = card μ := by
    have h := finrank_span_set_eq_card (R := ZMod 2) (s := b) hli
    rw [h_deformation, hs, finrank_top, Module.finrank_fintype_fun_eq_card, Set.toFinset_card] at h
    exact h.symm
  let e : μ ≃ b := Fintype.equivOfCardEq hcard.symm
  exact ⟨fun i => (e i : μ → ZMod 2), fun i => hbs (e i).2, hli.comp e e.injective⟩

private theorem dichotomy_odd_subset_or_bounded_order {G μ : Type} [CommGroup G] [Fintype μ]
    (r : μ → G) : (∃ c : μ → ZMod 2, c ≠ 0 ∧ ∀ T : Finset μ, ∏ m ∈ T, r m = 1 →
      ∑ m ∈ T, c m = 0) ∨ ∃ d : ℕ, 0 < d ∧ d ≤ (card μ).factorial ∧ ∀ m, r m ^ d = 1 := by
  classical
  set s : Set (μ → ZMod 2) := {w | ∃ T : Finset μ, ∏ m ∈ T, r m = 1 ∧ w = finset_indicator_function T}
  by_cases hs : Submodule.span (ZMod 2) s = ⊤
  · right
    obtain ⟨v, hvs, hli⟩ := spanning_set_has_independent_subset s hs
    choose T hT h_intro_107 using hvs
    let A : Matrix μ μ ℤ := Matrix.of fun i j => finset_indicator_function (T i) j
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (Int.castRingHom (ZMod 2)).mapMatrix A = Matrix.of v := by
      ext i j
      simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, h_intro_107 i,
        finset_indicator_function]
      split_ifs <;> simp
    have det_elim_matrix : ((A.det : ℤ) : ZMod 2) ≠ 0 := by
      have hu : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.1 hli
      rw [← eq_intCast (Int.castRingHom (ZMod 2)), RingHom.map_det, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
      exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
    have det_bound_divisibility : A.det ≠ 0 := fun h => det_elim_matrix (by rw [h, Int.cast_zero])
    refine ⟨A.det.natAbs, Int.natAbs_pos.2 det_bound_divisibility, ?_, fun m => ?_⟩
    · have hle := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (1 : ℤ))
        fun i j => by
          simp only [A, Matrix.of_apply, finset_indicator_function, AbsoluteValue.abs_apply]
          split_ifs <;> simp
      simp only [AbsoluteValue.abs_apply, one_pow, nsmul_eq_mul, mul_one] at hle
      rw [← Int.natCast_natAbs] at hle
      exact_mod_cast hle
    · have h := det_power_trivial r A (fun j => indicator_product_trivial r (T j) (hT j)) m
      rcases Int.natAbs_eq A.det with he | he
      · rwa [he, zpow_natCast] at h
      · rwa [he, zpow_neg, inv_eq_one, zpow_natCast] at h
  · left
    obtain ⟨f, rational_in_zmultiples_implies_zero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    refine ⟨fun i => f fun j => if i = j then 1 else 0, fun hc => rational_in_zmultiples_implies_zero ?_, fun T hT => ?_⟩
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [fun i => congrFun hc i]
    · have hmem : (finset_indicator_function T : μ → ZMod 2) ∈ LinearMap.ker f :=
        hle (Submodule.subset_span ⟨T, hT, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at hmem
      simpa [finset_indicator_function] using hmem

theorem product_divisibility_assertion : product_divisibility_condition := by
  intro R μ _ _ _ x y hx hy hxy
  classical
  have hinj := IsFractionRing.injective R (FractionRing R)
  have kernel_nonzero : ∀ {a : R}, a ≠ 0 → algebraMap R (FractionRing R) a ≠ 0 := fun ha =>
    (map_ne_zero_iff _ hinj).2 ha
  let r : μ → (FractionRing R)ˣ := fun m =>
    Units.mk0 (algebraMap R (FractionRing R) (x m) / algebraMap R (FractionRing R) (y m))
    (div_ne_zero (kernel_nonzero (hx m)) (kernel_nonzero (hy m)))
  have H_product_rule : ∀ T : Finset μ, ∏ m ∈ T, x m = ∏ m ∈ T, y m → ∏ m ∈ T, r m = 1 := by
    intro T hT
    ext
    simp only [r, Units.coe_prod, Units.val_mk0, Finset.prod_div_distrib, ← map_prod, hT,
      Units.val_one]
    exact div_self (kernel_nonzero (Finset.prod_ne_zero_iff.2 fun m _ => hy m))
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hxy
  have hr₀ : r m₀ ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    simp only [r, Units.val_mk0, Units.val_one] at h'
    exact hm₀ (hinj ((div_eq_one_iff_eq (kernel_nonzero (hy m₀))).1 h'))
  have h_log_factorial_bound : 1 ≤ (card μ).factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rcases dichotomy_odd_subset_or_bounded_order r with ⟨c, hc0, hc⟩ | ⟨d, moller_character_formula, h_moller_cond, hd⟩
  · refine ⟨2, fun m => (c m).val, by omega, fun m => ZMod.val_lt _, fun hu => hc0 ?_, ?_⟩
    · ext m
      exact (ZMod.val_eq_zero _).1 (congrFun hu m)
    · intro T hT
      rw [← CharP.cast_eq_zero_iff (ZMod 2) 2, Nat.cast_sum]
      simpa only [ZMod.natCast_zmod_val] using hc T (H_product_rule T hT)
  · have hmem : ∀ m, r m ∈ rootsOfUnity d (FractionRing R) := fun m =>
      (mem_rootsOfUnity d (r m)).2 (hd m)
    have : NeZero d := ⟨moller_character_formula.ne'⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity d (FractionRing R))
    have house_pow_le_pow_house : ∀ m, ∃ k, k < orderOf g ∧ g ^ k = ⟨r m, hmem m⟩ := by
      intro m
      obtain ⟨k, hk, hk'⟩ :=
        Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hg ⟨r m, hmem m⟩))
      exact ⟨k, Finset.mem_range.1 hk, hk'⟩
    choose u hul h_valuation_bounds using house_pow_le_pow_house
    have hcoe : ∀ m, (g : (FractionRing R)ˣ) ^ u m = r m := fun m => by
      rw [← Subgroup.coe_pow, h_valuation_bounds m]
    refine ⟨orderOf g, u, ?_, hul, fun hu => hr₀ ?_, fun T hT => ?_⟩
    · have h1 := orderOf_le_card (x := g)
      have h2 := card_rootsOfUnity (FractionRing R) d
      omega
    · rw [← hcoe m₀, congrFun hu m₀]
      simp
    · rw [← Subgroup.orderOf_coe]
      apply orderOf_dvd_of_pow_eq_one
      rw [← Finset.prod_pow_eq_pow_sum]
      simpa only [hcoe] using H_product_rule T hT

end bounded_height_framework_2.V.height_bound_roth_theorem
