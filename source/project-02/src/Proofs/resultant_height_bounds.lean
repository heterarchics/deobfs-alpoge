import Proofs.hensel_dvr_implications
import Proofs.finite_place_norm_bounds_2

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.height_resultant_bounds
open integral_covering_and_lifting finite_place_value_bounds_2

theorem finprod_pos_of_pos {α : Type} {f : α → ℝ} (h : ∀ a, 0 < f a) : 0 < ∏ᶠ a, f a := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun a _ => h a
  · exact one_pos

theorem logHeight_formula {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K) (hy : y ≠ 0) :
    Height.logHeight y = ∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v (y i)) +
      ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hI : ∀ v : InfinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  have hF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (finprod_pos_of_pos hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF]
  simp [Real.log_pow]

theorem product_formula_nonzero_elem {K : Type} [Field K] [NumberField K] (D : K) (hD : D ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v D) + ∑ᶠ v : FinitePlace K, Real.log (v D) = 0 := by
  have h := NumberField.prod_abs_eq_one hD
  have hI : ∀ v : InfinitePlace K, 0 < v D := fun v => v.pos_iff.mpr hD
  have hF : ∀ v : FinitePlace K, 0 < v D := fun v => FinitePlace.pos_iff.mpr hD
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (finprod_pos_of_pos hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF, Real.log_one] at this
  simpa [Real.log_pow] using this

theorem nonarchimedean_int_bound {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) (n : ℤ) :
    f n ≤ 1 := by
  have logHeight_nat_bound : ∀ k : ℕ, f k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (hf _ _).trans (max_le ih (by simp))
  rcases n with k | k
  · simpa using logHeight_nat_bound k
  · rw [Int.cast_negSucc, map_neg_eq_map]
    exact logHeight_nat_bound _

def valuation_ring_subalgebra {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) : Subring K where
  carrier := {t | f t ≤ 1}
  mul_mem' {a b} ha hb := by
    change f a ≤ 1 at ha
    change f b ≤ 1 at hb
    change f (a * b) ≤ 1
    rw [map_mul]
    calc f a * f b ≤ 1 * 1 := mul_le_mul ha hb (f.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (hf a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem resultant_coeff_bound_height_resultant_bounds {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : quotient_etale_pderiv_vanishing K) (hG : ∀ m, f (G.coeff m) ≤ 1) : f (gen_element_of_index_schanuel_main_existence Δ G) ≤ 1 := by
  change gen_element_of_index_schanuel_main_existence Δ G ∈ valuation_ring_subalgebra f hf
  unfold gen_element_of_index_schanuel_main_existence
  induction Δ using MvPolynomial.induction_on with
  | C n => simpa using nonarchimedean_int_bound f hf n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hG i)

theorem inverse_series_map_injective {K L : Type} [Field K] [Field L] (φ : K →+* L) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : quotient_etale_pderiv_vanishing K) : gen_element_of_index_schanuel_main_existence Δ (map φ G) = φ (gen_element_of_index_schanuel_main_existence Δ G) := by
  unfold gen_element_of_index_schanuel_main_existence
  induction Δ using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, hp, coeff_map, map_mul]

theorem resultant_preserves_property {K L : Type} [Field K] [Field L] (φ : K →+* L) (G : quotient_etale_pderiv_vanishing K)
    (hs : nonzero_solution_implies_nonvanishing_jacobian G) : nonzero_solution_implies_nonvanishing_jacobian (map φ G) := by
  intro M _ ρ x h0 h1
  refine hs M (ρ.comp φ) x ?_ fun i => ?_
  · rwa [eval₂_map] at h0
  · have := h1 i
    rwa [pderiv_map, eval₂_map] at this

theorem exists_max_coeff_abs_value {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : quotient_etale_pderiv_vanishing K) (hG : G ≠ 0) :
    ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) := by
  obtain ⟨m, hm, hmax⟩ := G.support.exists_max_image (fun m => f (G.coeff m))
    (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty]))
  refine ⟨m, hm, fun m' => ?_⟩
  by_cases h : m' ∈ G.support
  · exact hmax m' h
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    exact f.nonneg _

theorem sup_coeff_equals_max_coeff {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : quotient_etale_pderiv_vanishing K) (m : G.support)
    (hm : ∀ m', f (G.coeff m') ≤ f (G.coeff m)) : (⨆ m' : G.support, f (G.coeff m')) = f (G.coeff m) :=
  haveI : Nonempty G.support := ⟨m⟩
  le_antisymm (ciSup_le fun m' => hm m') (le_ciSup (f := fun m' : G.support => f (G.coeff m'))
    (Set.finite_range _).bddAbove m)

theorem fiber_singleton_uniqueness {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ adelic_structure.gen_set_at_j E {w₁}) (h₂ : v ∈ adelic_structure.gen_set_at_j E {w₂}) :
    w₁ = w₂ := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁
  obtain ⟨sum_problem_instance_parameters, hu₂, e₂⟩ := h₂
  rw [Set.mem_singleton_iff] at hu₁ hu₂
  subst hu₁ hu₂
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (e₁.symm.trans e₂))

theorem finite_support_sum_over_places_preserved {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun w : FinitePlace F => ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, f v).Finite := by
  refine (hf.biUnion fun v _ => Set.Subsingleton.finite (s := {w : FinitePlace F | v ∈ adelic_structure.gen_set_at_j E {w}})
    fun w₁ h₁ w₂ h₂ => fiber_singleton_uniqueness h₁ h₂).subset ?_
  intro w hw
  by_contra h
  exact hw (finsum_mem_eq_zero_of_forall_eq_zero fun v frame_derivative_formula => by_contra fun kernel_nonzero => h (Set.mem_biUnion kernel_nonzero frame_derivative_formula))

theorem place_counting_inequality {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (power_series_lift_along_injection : adelic_structure.conductor_properties_conjecture) (q b : FinitePlace E → ℝ) (hq : (Function.support q).Finite)
    (hbs : (Function.support b).Finite) (D : FinitePlace F → F) (hD : ∀ w, D w ≠ 0) (h_obtain_mid : ∀ w : FinitePlace F, w (D w) ≤ 1)
    (hS2 : {w : FinitePlace F | w (D w) < 1}.Finite)
    (hb : ∀ w v, v ∈ adelic_structure.gen_set_at_j E {w} → b v = -Real.log (v (algebraMap F E (D w))))
    (integral_valued_implies_bounded_denominator : ∀ w v, v ∈ adelic_structure.gen_set_at_j E {w} → q v ≤ -Real.log (v (algebraMap F E (D w))) / 2)
    (norm_inv_two_rat_le_one : ∀ w v, v ∈ adelic_structure.gen_set_at_j E {w} → (∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ᶠ v, q v + finrank F E * (1 + ε) * sum_log_abs_norm_places {w : FinitePlace F | w (D w) < 1} ≤ (1 + ε) * ∑ᶠ v, b v := by
  classical
  set kth_power_subalgebra_galois_action := {w : FinitePlace F | w (D w) < 1}
  set K : ℝ := (finrank F E : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have gen_set_finite : ∀ w : FinitePlace F, (adelic_structure.gen_set_at_j E {w}).Finite := fun w =>
    (power_series_lift_along_injection.2.2.1 F E).2.1 {w} (Set.finite_singleton w)
  have hA : ∀ w : FinitePlace F, ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, q v ≤
      (if ∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t then 0 else K * (-Real.log (w (D w))) / 2) := by
    intro w
    split_ifs with hs
    · rw [finsum_mem_eq_finite_toFinset_sum _ (gen_set_finite w)]
      exact Finset.sum_nonpos fun v frame_derivative_formula => norm_inv_two_rat_le_one w v ((gen_set_finite w).mem_toFinset.mp frame_derivative_formula) hs
    · calc ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, q v
            ≤ ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, -Real.log (v (algebraMap F E (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (gen_set_finite w), finsum_mem_eq_finite_toFinset_sum _ (gen_set_finite w)]
            exact Finset.sum_le_sum fun v frame_derivative_formula => integral_valued_implies_bounded_denominator w v ((gen_set_finite w).mem_toFinset.mp frame_derivative_formula)
        _ = K * (-Real.log (w (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (gen_set_finite w), ← Finset.sum_div, Finset.sum_neg_distrib,
              ← finsum_mem_eq_finite_toFinset_sum _ (gen_set_finite w), sum_log_places_equals_finrank_times_log]
            ring
  have hB : ∀ w : FinitePlace F, ∑ᶠ v ∈ adelic_structure.gen_set_at_j E {w}, b v = K * (-Real.log (w (D w))) := by
    intro w
    rw [finsum_mem_congr rfl fun v frame_derivative_formula => hb w v frame_derivative_formula, finsum_mem_eq_finite_toFinset_sum _ (gen_set_finite w),
      Finset.sum_neg_distrib, ← finsum_mem_eq_finite_toFinset_sum _ (gen_set_finite w), sum_log_places_equals_finrank_times_log]
    ring
  have hP : sum_log_abs_norm_places kth_power_subalgebra_galois_action = ∑ᶠ w, kth_power_subalgebra_galois_action.indicator (fun w => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w :=
    finsum_mem_def _ _
  have hIs : (Function.support fun w => kth_power_subalgebra_galois_action.indicator
      (fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w).Finite :=
    hS2.subset fun w hw => by_contra fun h => hw (Set.indicator_of_notMem h _)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ w, w ∉ kth_power_subalgebra_galois_action → w (D w) = 1 := fun w hw => le_antisymm (h_obtain_mid w) (not_lt.mp hw)
  rw [finite_place_sum_decomposition (F := F) power_series_lift_along_injection q hq, finite_place_sum_decomposition (F := F) power_series_lift_along_injection b hbs, finsum_congr hB, hP, mul_finsum,
    mul_finsum, ← finsum_add_distrib (finite_support_sum_over_places_preserved (F := F) q hq)]
  · refine finsum_le_finsum ?_ ?_ fun w => ?_
    · refine ((finite_support_sum_over_places_preserved (F := F) q hq).union hIs).subset ?_
      intro w hw
      by_contra h
      simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
      simp [h.1, h.2] at hw
    · refine hS2.subset fun w hw => ?_
      by_contra h
      simp [house_one_le_one_house_function_and_theta_polynomials w h] at hw
    · have hL : 0 ≤ -Real.log (w (D w)) := neg_nonneg.mpr (Real.log_nonpos (w.1.nonneg _) (h_obtain_mid w))
      by_cases hw : w ∈ kth_power_subalgebra_galois_action
      · rw [Set.indicator_of_mem hw]
        have hn := log_absnorm_le_height w (D w) (hD w) hw
        refine (add_le_add_left (hA w) _).trans ?_
        split_ifs with hs
        · nlinarith [mul_nonneg hK hε]
        · push Not at hs
          obtain ⟨s, t, hs1, height_eq_one_when_in_ring, hst⟩ := hs
          have hs0 : s ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have h2 := log_abs_norm_bound_product_below_one w s t hs0 height_of_finite_family_nonneg hs1 height_eq_one_when_in_ring
          rw [← hst] at h2
          nlinarith [mul_nonneg hK hε, mul_nonneg (mul_nonneg hK hε) hL, mul_nonneg hK hL]
      · rw [Set.indicator_of_notMem hw, house_one_le_one_house_function_and_theta_polynomials w hw, Real.log_one, neg_zero, mul_zero, mul_zero, mul_zero, add_zero]
        refine (hA w).trans ?_
        rw [ite_eq_left_iff.mpr (fun h => absurd ?_ h)]
        intro s t hs ht hst
        have := house_one_le_one_house_function_and_theta_polynomials w hw
        rw [hst, map_mul] at this
        have h0 : (0 : ℝ) ≤ w s := w.1.nonneg s
        nlinarith [mul_le_mul_of_nonneg_left ht.le h0]
  · exact hIs.subset (Function.support_mul_subset_right _ _)

theorem finite_support_log_sup_of_values {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K)
    (hy : y ≠ 0) : (Function.support fun v : FinitePlace K => Real.log (⨆ i, v (y i))).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have : Nonempty ι := ⟨j⟩
  have hfin : (⋃ i ∈ {i | y i ≠ 0}, Function.mulSupport fun v : FinitePlace K => v (y i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hfin.subset fun v frame_derivative_formula => ?_
  by_contra h
  have key : ∀ i, y i ≠ 0 → v (y i) = 1 := fun i hi => by
    by_contra kernel_nonzero
    exact h (Set.mem_biUnion hi kernel_nonzero)
  have h1 : (⨆ i, v (y i)) = 1 := by
    refine le_antisymm (ciSup_le fun i => ?_) ((key j hj).symm.le.trans
      (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j))
    by_cases hi : y i = 0
    · simp [hi]
    · exact (key i hi).le
  exact frame_derivative_formula (by simp [h1])

theorem log_bound_pow_mul {M P A V C : ℝ} (k N : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A) (hV : 0 < V)
    (h : (M ^ k * P / A) ^ 2 * (A ^ N * V) ≤ C) :
    k * Real.log M + Real.log P - Real.log A ≤ (-(N * Real.log A + Real.log V) + Real.log C) / 2 := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hV.ne',
    Real.log_pow, Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  push_cast at this
  linarith

theorem log_bound_one {M P A : ℝ} (k : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A)
    (h : M ^ k * P / A ≤ 1) : k * Real.log M + Real.log P - Real.log A ≤ 0 := by
  have := Real.log_nonpos (by positivity) h
  rw [Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  linarith

theorem cardinality_union_subadditivity {F : Type} [Field F] [NumberField F] (power_series_lift_along_injection : adelic_structure.conductor_properties_conjecture)
    {A B : Set (FinitePlace F)} (hA : A.Finite) (hB : B.Finite) : sum_log_abs_norm_places (A ∪ B) ≤ sum_log_abs_norm_places A + sum_log_abs_norm_places B := by
  have h := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    hA hB
  have h0 := (power_series_lift_along_injection.1 F (A ∩ B) A).1
  unfold sum_log_abs_norm_places at h0 ⊢
  linarith

theorem real_inequality_chain_height_resultant_bounds (h_snd_bound h_u_pow_7_le_one L s val_le_sup ε option_bool_fin_pair_type d : ℝ) (h_nonneg_3 : 0 ≤ h_u_pow_7_le_one) (a1 : ε * (h_snd_bound * L) ≤ h_snd_bound * L)
    (a2 : ε * val_le_sup ≤ val_le_sup) (a3 : h_snd_bound * L ≤ h_u_pow_7_le_one * (7 / 10)) (a_le_t_minus_invR_times_J_with_Q : h_u_pow_7_le_one * L ≤ h_u_pow_7_le_one * (7 / 10)) (log_4_le_3 : option_bool_fin_pair_type ≤ d)
    (h_det_norm_lower_bound : d ≤ h_u_pow_7_le_one / 4) (val_le_sup_2 : val_le_sup ≤ s) :
    h_snd_bound * L / 2 + ε * (h_snd_bound * L) + option_bool_fin_pair_type + h_u_pow_7_le_one * L / 2 + val_le_sup + ε * val_le_sup ≤ 2 * h_u_pow_7_le_one + 2 * s := by
  linarith

theorem factorial_growth_inequality (δ : ℕ) (hδ : 3 ≤ δ) (ε : ℝ) (epsilon_minus_one_mem : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
    (1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2 +
      (1 + ε) * Real.log s ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by
  have delta_cubed_bound : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hL : Real.log (2 ^ (3 * δ) ^ 5 : ℝ) = ((3 * (δ : ℝ)) ^ 5) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hC : Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) =
      2 * Real.log (10 ^ 4 * (δ : ℝ)) + (3 * (δ : ℝ)) ^ 7 * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have linear_le_tower : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_log_two_nonneg_2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have val_le_sup_2 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_nonneg_13 : 0 ≤ Real.log s := Real.log_nonneg hs
  have log_4_le_3 : Real.log (10 ^ 4 * (δ : ℝ)) ≤ 10 ^ 4 * δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hu : (9 : ℝ) ≤ 3 * δ := by linarith
  have find_greatest_le_six : (9 : ℝ) ^ 6 ≤ (3 * (δ : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
  have h_pow_le_pow_3 : (3 * (δ : ℝ)) ^ 5 ≤ (3 * (δ : ℝ)) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_det_norm_lower_bound : 10 ^ 4 * (δ : ℝ) ≤ (3 * (δ : ℝ)) ^ 7 / 4 := by
    have h7 : (3 * (δ : ℝ)) ^ 7 = (3 * (δ : ℝ)) ^ 6 * (3 * δ) := by ring
    rw [h7]
    nlinarith
  rw [hL, hC]
  have p_ge_five : 0 ≤ (3 * (δ : ℝ)) ^ 5 := by positivity
  have h_nonneg_3 : 0 ≤ (3 * (δ : ℝ)) ^ 7 := by positivity
  clear hL hC find_greatest_le_six
  generalize (3 * (δ : ℝ)) ^ 5 = h_snd_bound at *
  generalize (3 * (δ : ℝ)) ^ 7 = h_u_pow_7_le_one at *
  have a1 : ε * (h_snd_bound * Real.log 2) ≤ h_snd_bound * Real.log 2 := by
    nlinarith [mul_nonneg p_ge_five h_log_two_nonneg_2.le]
  have a2 : ε * Real.log s ≤ Real.log s := by nlinarith
  have a3 : h_snd_bound * Real.log 2 ≤ h_u_pow_7_le_one * (7 / 10) := by nlinarith [mul_le_mul_of_nonneg_right h_pow_le_pow_3 h_log_two_nonneg_2.le]
  have a_le_t_minus_invR_times_J_with_Q : h_u_pow_7_le_one * Real.log 2 ≤ h_u_pow_7_le_one * (7 / 10) := mul_le_mul_of_nonneg_left linear_le_tower.le (by positivity)
  have e : (1 / 2 + ε) * (h_snd_bound * Real.log 2) + (2 * Real.log (10 ^ 4 * (δ : ℝ)) + h_u_pow_7_le_one * Real.log 2) / 2 +
      (1 + ε) * Real.log s = h_snd_bound * Real.log 2 / 2 + ε * (h_snd_bound * Real.log 2) + Real.log (10 ^ 4 * (δ : ℝ)) +
      h_u_pow_7_le_one * Real.log 2 / 2 + Real.log s + ε * Real.log s := by ring
  rw [e]
  exact real_inequality_chain_height_resultant_bounds h_snd_bound h_u_pow_7_le_one (Real.log 2) s (Real.log s) ε _ _ h_nonneg_3 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q log_4_le_3 h_det_norm_lower_bound val_le_sup_2

theorem exp_sum_inequality (δ r : ℕ) (hδ : 3 ≤ δ) (ε B : ℝ) (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s)
    (hx hg ld vec_val_fin_to_nat_valued : ℝ) (h_log_nonneg_16 : 0 ≤ ld) (vec_val_nonneg : 0 ≤ vec_val_fin_to_nat_valued) (h_vec_val_le_r : vec_val_fin_to_nat_valued ≤ r)
    (h1 : ((δ : ℝ) - 3) * hx + hg ≤ (1 + ε) * (3 * ((δ : ℝ) - 1) ^ 2) * hg +
      vec_val_fin_to_nat_valued * ((1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2) +
      (1 + ε) * (vec_val_fin_to_nat_valued * Real.log s + ld) + B) :
    ((δ : ℝ) - 3) * hx ≤ (3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * hg +
      (1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * ld + (max B 0 + r * (2 * (3 * (δ : ℝ)) ^ 7 + 2 * s)) := by
  have hX := factorial_growth_inequality δ hδ ε epsilon_minus_one_mem s hs
  have log_height_nonneg_4 : 0 ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by positivity
  have q_bracket_bound := mul_le_mul_of_nonneg_left hX vec_val_nonneg
  have pm_identity := mul_le_mul_of_nonneg_right h_vec_val_le_r log_height_nonneg_4
  have delta_cubed_bound : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (1 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have ev_negation_identity : ε * ld ≤ 3 * ((δ : ℝ) - 1) ^ 2 * ε * ld := by
    have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hε0 h_log_nonneg_16)
    linarith
  have four_arg_typed_product : B ≤ max B 0 := le_max_left _ _
  ring_nf at h1 q_bracket_bound pm_identity ev_negation_identity ⊢
  linarith

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.height_resultant_bounds
