import Proofs.prime_existence_height_approx
import Proofs.fractional_ideal_counts

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.periodic_points_height_bound bounded_height_framework.periodic_points_height_bound.minkowski_lattice_approximation
open scoped nonZeroDivisors

namespace implication_to_scaling_bound

variable {F : Type} {ζ : Type} [Fintype ζ]

def defect_at_b (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem finset_prod_max_f_one_ge_one (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem prod_max_f_one_ge_one (f : F → ℝ) (z : ζ → F) : 1 ≤ defect_at_b f z := finset_prod_max_f_one_ge_one _ f z

theorem prod_max_f_one_pos (f : F → ℝ) (z : ζ → F) : 0 < defect_at_b f z := one_pos.trans_le (prod_max_f_one_ge_one f z)

theorem le_prod_max_f_one (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ defect_at_b f z := by
  classical
  rw [defect_at_b, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (finset_prod_max_f_one_ge_one _ f z)

theorem prod_max_f_one_eq_one_if_all_le_one {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : defect_at_b f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem log_prod_max_f_one (f : F → ℝ) (z : ζ → F) : Real.log (defect_at_b f z) = ∑ i, Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem posLog_eq_log_max_one_2 {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def fin_to_finsupp_degree_vector (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem pow_toNat_eq_max_pow_one {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem finite_place_val_eq_abs (z : ζ → F) (v : FinitePlace F) :
    finite_place_norm v ^ fin_to_finsupp_degree_vector z v = defect_at_b v z := by
  rw [fin_to_finsupp_degree_vector, ← Finset.prod_pow_eq_pow_sum, defect_at_b]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [pow_toNat_eq_max_pow_one (fractional_ideal_units.norm_maximal_ideal_gt_one v), ← fractional_ideal_units.finite_place_from_count v hz]

theorem finite_place_val_zero_when_abs_one {z : ζ → F} {v : FinitePlace F} (h : defect_at_b v z = 1) : fin_to_finsupp_degree_vector z v = 0 := by
  by_contra kernel_nonzero
  have := one_lt_pow₀ (fractional_ideal_units.norm_maximal_ideal_gt_one v) kernel_nonzero
  rw [finite_place_val_eq_abs, h] at this
  exact lt_irrefl _ this

theorem eventually_unit_valuation_place_valuation_product_bounds (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v boolean_component_weight => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at boolean_component_weight
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v boolean_component_weight => ne_of_gt boolean_component_weight
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v boolean_component_weight i => ?_⟩
  by_contra h
  exact boolean_component_weight ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem exists_positive_integer_with_log_bound {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [fractional_ideal_units.mem_iff_count_le_principal one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have boolean_component_weight := h (FinitePlace.mk v)
    rw [fractional_ideal_units.finite_place_from_count _ hx, FinitePlace.maximalIdeal_mk] at boolean_component_weight
    by_contra hlt
    have := one_lt_zpow₀ (fractional_ideal_units.norm_maximal_ideal_gt_one (FinitePlace.mk v)) (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem house_bound_by_infinite_places_place_valuation_product_bounds {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_house_bound_by_infinite_places {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) : log_house x ≤ ν := by
  rw [log_house, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hν) (house_bound_by_infinite_places_place_valuation_product_bounds (Real.exp_pos ν).le h))

theorem exists_integral_multiple_with_house_bound {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * defect_at_b v z ≤ 1) {u : F} (hu : u ∈ I) (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * defect_at_b w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ log_house n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧ log_house (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (prod_max_f_one_ge_one v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := exists_positive_integer_with_log_bound hfin
  have h_frobenius : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (le_prod_max_f_one v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => exists_positive_integer_with_log_bound (h_frobenius i)
  refine ⟨n, m, ?_, hn, log_house_bound_by_infinite_places hν fun w => ?_, fun i => ⟨by rw [hm, hn], log_house_bound_by_infinite_places hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (prod_max_f_one_ge_one w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_prod_max_f_one w z i) (by positivity)).trans (hw w)

theorem place_approximation_exp_bound (hB : bounded_approximation_property_algebraic_number_theory_minkowski) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      approximation_constant F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * approximation_constant F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem nonzero_if_positive_at_infinite_places {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem sum_log_abs_split (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (defect_at_b w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (defect_at_b w z) := by
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← h_nonzero_conductor, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem abs_value_product_bound_place_valuation_product_bounds {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (defect_at_b w z))) (hc : c ≤ ν - Real.log M) : x * defect_at_b w z ≤ Real.exp ν := by
  have he := prod_max_f_one_pos w z
  calc x * defect_at_b w z ≤ M * Real.exp (c - Real.log (defect_at_b w z)) * defect_at_b w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem house_degree_nonneg : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  rw [normalized_log_discriminant_algebraic_number_theory_minkowski]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem log_six_le_two : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem height_one_pos : 0 < approximation_constant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [approximation_constant]
  positivity

theorem log_three_times_const_bound : Real.log (3 * approximation_constant F) ≤ 2 * height_bound_constant_def F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := house_degree_nonneg (F := F)
  have moller_character_formula : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * approximation_constant F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + normalized_log_discriminant_algebraic_number_theory_minkowski F := by
    rw [approximation_constant, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (pow_ne_zero 2 moller_character_formula),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, height_bound_constant_def]
  nlinarith [log_six_le_two, mul_nonneg hl hr]

end implication_to_scaling_bound

open implication_to_scaling_bound in
theorem main_theorem_5 : implication_to_scaling_bound := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := eventually_unit_valuation_place_valuation_product_bounds z
  have h_extra_26 : ∀ v ∉ T, defect_at_b (⇑v) z = 1 := fun v boolean_component_weight => prod_max_f_one_eq_one_if_all_le_one (hT v boolean_component_weight)
  have hsupp : (Function.support fun v : FinitePlace F => (fin_to_finsupp_degree_vector z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v boolean_component_weight => ?_
    by_contra h
    exact boolean_component_weight (by simp [finite_place_val_zero_when_abs_one (h_extra_26 v h)])
  obtain ⟨I, h_ideal_property, h_ideal_exists⟩ := exists_ideal_with_prescribed_valuations_minkowski_lattice_approximation_2 F (fun v => (fin_to_finsupp_degree_vector z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * defect_at_b v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ finite_place_norm v ^ (-(fin_to_finsupp_degree_vector z v : ℤ)) := (h_ideal_property a).1 ha v
    rw [zpow_neg, zpow_natCast, finite_place_val_eq_abs] at h
    calc v a * defect_at_b v z ≤ (defect_at_b v z)⁻¹ * defect_at_b v z := mul_le_mul_of_nonneg_right h (prod_max_f_one_pos _ _).le
      _ = 1 := inv_mul_cancel₀ (prod_max_f_one_pos _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := ⟨_, rfl⟩
  have h_poly_coeff_nonneg : 0 < A := by rw [hA, h_ideal_exists]; exact Real.exp_pos _
  have height_log_bound_2 : Real.log A = ∑ v ∈ T, Real.log (defect_at_b v z) := by
    rw [hA, h_ideal_exists, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, finite_place_val_eq_abs]
    · intro v boolean_component_weight
      by_contra h
      exact boolean_component_weight (by simp [finite_place_val_zero_when_abs_one (h_extra_26 v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (defect_at_b w z) := ⟨_, rfl⟩
  have h_log_height_sum : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [height_log_bound_2, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T, Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => posLog_eq_log_max_one_2 (by positivity)
      · intro v boolean_component_weight
        by_contra h
        exact boolean_component_weight (by
          show (v (z i)).posLog = 0
          rw [posLog_eq_log_max_one_2 (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [posLog_eq_log_max_one_2 (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, log_prod_max_f_one, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < approximation_constant F := height_one_pos
  have h3μ : 0 < 3 * approximation_constant F := by positivity
  have hcov := log_three_times_const_bound (F := F)
  have shift_span_pair_third : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * approximation_constant F)) := by
    rw [← h_log_height_sum]
    have hsum : ∑ i, diophantine_approximation_height_bounds.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [diophantine_approximation_height_bounds.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * approximation_constant F) := by linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have h_nonneg_4 : 0 ≤ ν := by
    have hfe : 0 ≤ height_bound_constant_def F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [height_bound_constant_def]
      linarith [house_degree_nonneg (F := F)]
    have h_approx_bound_12 : 0 ≤ ∑ i, diophantine_approximation_height_bounds.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have h_c0_le : c₀ ≤ ν - Real.log (3 * approximation_constant F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have h_sum_eq_n : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (defect_at_b w z)) = Real.log A := by
    rw [sum_log_abs_split, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, h_u0_2, h_u0_le_u⟩ := place_approximation_exp_bound hB I (fun w => c₀ - Real.log (defect_at_b w z))
    (by rw [← hA, h_sum_eq_n, Real.exp_log h_poly_coeff_nonneg])
  have u0_nonzero : u₀ ≠ 0 := nonzero_if_positive_at_infinite_places (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (h_u0_le_u w).1
  obtain ⟨n₀, m₀, h_integral_multiple_2, hn₀, hl₀, hm₀⟩ := exists_integral_multiple_with_house_bound hmem h_u0_2 u0_nonzero h_nonneg_4 fun w =>
    abs_value_product_bound_place_valuation_product_bounds h3μ (h_u0_le_u w).2 h_c0_le
  obtain ⟨u₁, height_norm_bound, hu₁⟩ := place_approximation_exp_bound hB I (fun w => ν - Real.log (3 * approximation_constant F) - Real.log (defect_at_b w z))
    (by
      rw [← hA, sum_log_abs_split, ← hP, ← Real.exp_log h_poly_coeff_nonneg]
      exact Real.exp_le_exp.2 (by linarith))
  have u1_ne_zero : u₁ ≠ 0 := nonzero_if_positive_at_infinite_places (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, h_integral_multiple, hn₁, hl₁, hm₁⟩ := exists_integral_multiple_with_house_bound hmem height_norm_bound u1_ne_zero h_nonneg_4 fun w =>
    abs_value_product_bound_place_valuation_product_bounds h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨h_integral_multiple_2, hl₀, hm₀⟩
    · exact ⟨h_integral_multiple, hl₁, hm₁⟩
  · intro v boolean_component_weight
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [prod_max_f_one_eq_one_if_all_le_one boolean_component_weight, Real.log_one, sub_zero] at h
    have hpos : 0 < approximation_constant F * Real.exp (ν - Real.log (3 * approximation_constant F)) := mul_pos hμ0 (Real.exp_pos _)
    have nonvanishing_log_representation := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (by norm_num) hμ0.ne'] at nonvanishing_log_representation
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans log_six_le_two
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr u0_nonzero
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U = T ∪ S ∪ (FinitePlace.hasFiniteMulSupport u0_nonzero).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v boolean_component_weight; simp [boolean_component_weight]
    have hTU : T ⊆ U := by rw [hU]; intro v boolean_component_weight; simp [boolean_component_weight]
    have H_product_rule : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one u0_nonzero
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v boolean_component_weight => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 boolean_component_weight)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr u0_nonzero).ne') (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr u0_nonzero).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have log_defect_sum_eq : ∑ v ∈ U, Real.log (defect_at_b v z) = Real.log A := by
      rw [height_log_bound_2]
      refine (Finset.sum_subset hTU fun v _ boolean_component_weight => ?_).symm
      rw [h_extra_26 v boolean_component_weight, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * approximation_constant F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * ((Real.log (3 * approximation_constant F) + c₀) - Real.log (defect_at_b w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (h_u0_le_u w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr u0_nonzero) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * approximation_constant F) + Real.log A := by
            rw [sum_log_abs_split, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * defect_at_b v z) := by
          refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
          rw [prod_max_f_one_eq_one_if_all_le_one (hS v boolean_component_weight), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * defect_at_b v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (prod_max_f_one_pos _ _)).le (hmem u₀ h_u0_2 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (defect_at_b v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (prod_max_f_one_pos _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * height_bound_constant_def F) := by
          rw [H_product_rule, log_defect_sum_eq, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
