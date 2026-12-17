import Mathlib
import Proofs.normalized_log_height
import Proofs.height_field_extension
import Proofs.hilbert_irreducibility_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds

open IntermediateField Polynomial

noncomputable section

theorem log_height_embedding_formula (F : IntermediateField ℚ ℂ) [NumberField F] (z : F) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap F ℂ z) = Height.logHeight₁ z / (Module.finrank ℚ F : ℝ) :=
  elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (algebraMap F ℂ) z

theorem finrank_positive_valuation_height_bounds_5_2 (F : IntermediateField ℚ ℂ) [NumberField F] :
    (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
  exact_mod_cast Module.finrank_pos

theorem total_weight_equals_degree_algebraic_number_height_bounds (F : IntermediateField ℚ ℂ) [NumberField F] :
    (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
  exact_mod_cast NumberField.totalWeight_eq_finrank F

theorem finite_dim_intermediate_field_exists (T : Finset ℂ) (hT : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ ∀ z ∈ T, z ∈ F :=
  ⟨adjoin ℚ (T : Set ℂ), finiteDimensional_adjoin (fun z hz => (hT z hz).isIntegral),
    fun _ hz => subset_adjoin ℚ _ hz⟩

theorem abs_log_height_nonneg (u : ℂ) (hu : IsAlgebraic ℚ u) : 0 ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u := by
  obtain ⟨F, hF, hm⟩ := finite_dim_intermediate_field_exists {u} (by simpa using hu)
  have : NumberField F := {}
  have h : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u = Height.logHeight₁ (⟨u, hm u (by simp)⟩ : F) / (Module.finrank ℚ F : ℝ) :=
    log_height_embedding_formula F ⟨u, hm u (by simp)⟩
  rw [h]
  exact div_nonneg (Height.zero_le_logHeight₁ _) (finrank_positive_valuation_height_bounds_5_2 F).le

theorem log_height_sum_ineq {ι : Type*} (s : Finset ι) (x : ι → ℂ) (hx : ∀ i ∈ s, IsAlgebraic ℚ (x i)) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (∑ i ∈ s, x i) ≤ Real.log (s.card : ℝ) + ∑ i ∈ s, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x i) := by
  classical
  obtain ⟨F, hF, hm⟩ := finite_dim_intermediate_field_exists (s.image x) (by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact hx i hi)
  have : NumberField F := {}
  have hmem : ∀ i ∈ s, x i ∈ F := fun i hi => hm _ (Finset.mem_image_of_mem x hi)
  let y : ι → F := fun i => if h : i ∈ s then ⟨x i, hmem i h⟩ else 0
  have hy : ∀ i ∈ s, algebraMap F ℂ (y i) = x i := fun i hi => by simp [y, hi]
  have hsum : algebraMap F ℂ (∑ i ∈ s, y i) = ∑ i ∈ s, x i := by
    rw [map_sum]
    exact Finset.sum_congr rfl hy
  have h0 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (∑ i ∈ s, x i) =
      Height.logHeight₁ (∑ i ∈ s, y i) / (Module.finrank ℚ F : ℝ) := by
    rw [← hsum]
    exact log_height_embedding_formula F _
  have h1 : ∀ i ∈ s, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x i) = Height.logHeight₁ (y i) / (Module.finrank ℚ F : ℝ) := by
    intro i hi
    rw [← hy i hi]
    exact log_height_embedding_formula F _
  have hd := finrank_positive_valuation_height_bounds_5_2 F
  have key : Height.logHeight₁ (∑ i ∈ s, y i) ≤
      (Module.finrank ℚ F : ℝ) * Real.log (s.card : ℝ) + ∑ i ∈ s, Height.logHeight₁ (y i) := by
    have := Height.logHeight₁_sum_le s y
    rwa [total_weight_equals_degree_algebraic_number_height_bounds] at this
  rw [h0, Finset.sum_congr rfl h1, ← Finset.sum_div, div_le_iff₀ hd, add_mul,
    div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log (s.card : ℝ)) (Module.finrank ℚ F : ℝ)]

theorem log_height_mul_ineq (u v : ℂ) (hu : IsAlgebraic ℚ u) (boolean_component_weight : IsAlgebraic ℚ v) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u * v) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v := by
  classical
  obtain ⟨F, hF, hm⟩ := finite_dim_intermediate_field_exists {u, v} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hu
    · rw [Finset.mem_singleton.mp hz]; exact boolean_component_weight)
  have : NumberField F := {}
  let u' : F := ⟨u, hm u (by simp)⟩
  let v' : F := ⟨v, hm v (by simp)⟩
  have h1 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u = Height.logHeight₁ u' / (Module.finrank ℚ F : ℝ) := log_height_embedding_formula F u'
  have h2 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation v = Height.logHeight₁ v' / (Module.finrank ℚ F : ℝ) := log_height_embedding_formula F v'
  have h3 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u * v) = Height.logHeight₁ (u' * v') / (Module.finrank ℚ F : ℝ) :=
    log_height_embedding_formula F (u' * v')
  rw [h1, h2, h3, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le u' v') (finrank_positive_valuation_height_bounds_5_2 F).le

theorem log_height_inv_eq (u : ℂ) (hu : IsAlgebraic ℚ u) : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u⁻¹ = elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u := by
  obtain ⟨F, hF, hm⟩ := finite_dim_intermediate_field_exists {u} (by simpa using hu)
  have : NumberField F := {}
  let u' : F := ⟨u, hm u (by simp)⟩
  have h1 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u = Height.logHeight₁ u' / (Module.finrank ℚ F : ℝ) := log_height_embedding_formula F u'
  have h2 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u⁻¹ = Height.logHeight₁ u'⁻¹ / (Module.finrank ℚ F : ℝ) := by
    have e : algebraMap F ℂ u'⁻¹ = u⁻¹ := by rw [map_inv₀]; rfl
    rw [← e]
    exact log_height_embedding_formula F u'⁻¹
  rw [h1, h2, Height.logHeight₁_inv]

theorem log_height_pow (u : ℂ) (m : ℤ) (hu : IsAlgebraic ℚ u) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u ^ m) = |(m : ℝ)| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u := by
  obtain ⟨F, hF, hm⟩ := finite_dim_intermediate_field_exists {u} (by simpa using hu)
  have : NumberField F := {}
  let u' : F := ⟨u, hm u (by simp)⟩
  have h1 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u = Height.logHeight₁ u' / (Module.finrank ℚ F : ℝ) := log_height_embedding_formula F u'
  have h2 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u ^ m) = Height.logHeight₁ (u' ^ m) / (Module.finrank ℚ F : ℝ) := by
    have e : algebraMap F ℂ (u' ^ m) = u ^ m := by rw [map_zpow₀]; rfl
    rw [← e]
    exact log_height_embedding_formula F (u' ^ m)
  have habs : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by simp
  rw [h2, h1, Height.logHeight₁_zpow, habs]
  ring

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds

open IntermediateField Polynomial

theorem height_additive_bound_holds : ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_additive_bound := by
  intro u v hu boolean_component_weight
  have h := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_sum_ineq (Finset.univ : Finset (Fin 2)) ![u, v]
    (by intro i _; fin_cases i <;> simpa)
  simp [Fin.sum_univ_two] at h
  linarith

theorem weil_height_power_rule_holds : ideal_geometry_conjectures.height_diophantine_ideal_bounds.weil_height_power_rule :=
  fun u m hu => ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_pow u m hu

theorem height_conjugate_bound_holds : ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_conjugate_bound := by
  intro u hu u' hu'
  have hi : IsIntegral ℚ u := hu.isIntegral
  have : FiniteDimensional ℚ ℚ⟮u⟯ := adjoin.finiteDimensional hi
  have : NumberField ℚ⟮u⟯ := {}
  have hmem : u' ∈ (minpoly ℚ u).aroots ℂ := mem_aroots.mpr ⟨minpoly.ne_zero hi, hu'⟩
  let φ : ℚ⟮u⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hi).symm ⟨u', hmem⟩
  have hφ : φ (AdjoinSimple.gen ℚ u) = u' := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hi _
  have hd : (0 : ℝ) < (Module.finrank ℚ ℚ⟮u⟯ : ℝ) := by exact_mod_cast Module.finrank_pos
  have h1 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u = Height.logHeight₁ (AdjoinSimple.gen ℚ u) /
      (Module.finrank ℚ ℚ⟮u⟯ : ℝ) := by
    have := elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (algebraMap ℚ⟮u⟯ ℂ) (AdjoinSimple.gen ℚ u)
    rwa [AdjoinSimple.algebraMap_gen] at this
  have total_coeff_degree : ((minpoly ℚ u).natDegree : ℝ) = (Module.finrank ℚ ℚ⟮u⟯ : ℝ) := by
    rw [adjoin.finrank hi]
  have hloc : Real.log ‖u'‖ ≤ Height.logHeight₁ (AdjoinSimple.gen ℚ u) := by
    rw [NumberField.logHeight₁_eq]
    let w := NumberField.InfinitePlace.mk (φ : ℚ⟮u⟯ →+* ℂ)
    have hw : w (AdjoinSimple.gen ℚ u) = ‖u'‖ := by
      rw [NumberField.InfinitePlace.apply]
      exact congrArg (fun z => ‖z‖) hφ
    have t1 : Real.log ‖u'‖ ≤ Real.posLog (w (AdjoinSimple.gen ℚ u)) := by
      rw [hw, Real.posLog_apply]
      exact le_max_right _ _
    have t2 : Real.posLog (w (AdjoinSimple.gen ℚ u)) ≤
        (w.mult : ℝ) * Real.posLog (w (AdjoinSimple.gen ℚ u)) :=
      le_mul_of_one_le_left Real.posLog_nonneg NumberField.InfinitePlace.one_le_mult
    have sum_bounded_by_next_growth : (w.mult : ℝ) * Real.posLog (w (AdjoinSimple.gen ℚ u)) ≤
        ∑ v : NumberField.InfinitePlace ℚ⟮u⟯, (v.mult : ℝ) * Real.posLog (v (AdjoinSimple.gen ℚ u)) :=
      Finset.single_le_sum
        (f := fun v : NumberField.InfinitePlace ℚ⟮u⟯ =>
          (v.mult : ℝ) * Real.posLog (v (AdjoinSimple.gen ℚ u)))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
    have opaque_implication_3 : 0 ≤ ∑ᶠ v : NumberField.FinitePlace ℚ⟮u⟯, Real.posLog (v (AdjoinSimple.gen ℚ u)) :=
      finsum_nonneg fun v => Real.posLog_nonneg
    linarith
  rw [total_coeff_degree, h1, mul_div_cancel₀ _ hd.ne']
  exact hloc

end ideal_geometry_conjectures.height_diophantine_ideal_bounds

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds

open IntermediateField Polynomial Height Height.AdmissibleAbsValues Function

noncomputable section

theorem sup_abs_val_has_finite_mul_support_algebraic_number_height_bounds {K : Type*} [Field K] [AdmissibleAbsValues K]
    {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

theorem leading_coeff_bound_from_polynomial_root {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (c : ℝ) (hc : 1 ≤ c)
    (d : ℕ) (r : Fin (d + 1) → K) (α : K)
    (h : ∑ i : Fin (d + 1), r i * α ^ (i : ℕ) = 0)
    (hs : 1 < v α → v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) ≤
      c * (⨆ i, v (r i)) * v α ^ (d - 1)) (hd : 1 ≤ d) :
    v (r (Fin.last d) * α) ≤ c * ⨆ i, v (r i) ∧ v (r (Fin.last d)) ≤ c * ⨆ i, v (r i) := by
  have omega1_relation : 0 ≤ ⨆ i, v (r i) := Real.iSup_nonneg_of_nonnegHomClass v _
  have hlast : v (r (Fin.last d)) ≤ ⨆ i, v (r i) := Finite.le_ciSup_of_le (Fin.last d) le_rfl
  have hcM : (⨆ i, v (r i)) ≤ c * ⨆ i, v (r i) := le_mul_of_one_le_left omega1_relation hc
  rcases le_or_gt (v α) 1 with hα | hα
  · have h1 : v (r (Fin.last d) * α) ≤ v (r (Fin.last d)) := by
      rw [map_mul]
      exact mul_le_of_le_one_right (v.nonneg _) hα
    exact ⟨h1.trans (hlast.trans hcM), hlast.trans hcM⟩
  · have hsplit := h
    rw [Fin.sum_univ_castSucc] at hsplit
    simp only [Fin.coe_castSucc, Fin.val_last] at hsplit
    have heq : r (Fin.last d) * α ^ d = -(∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) := by
      linear_combination hsplit
    have hb := hs hα
    rw [← v.map_neg, ← heq, map_mul, map_pow] at hb
    have hpos : 0 < v α ^ (d - 1) := pow_pos (by linarith) _
    have house_pow_le_pow_house : v α ^ d = v α ^ (d - 1) * v α := by
      rw [← pow_succ]
      congr 1
      omega
    rw [house_pow_le_pow_house] at hb
    have hb' : (v (r (Fin.last d)) * v α) * v α ^ (d - 1) ≤ (c * ⨆ i, v (r i)) * v α ^ (d - 1) := by
      linarith
    have h2 : v (r (Fin.last d)) * v α ≤ c * ⨆ i, v (r i) := le_of_mul_le_mul_right hb' hpos
    refine ⟨by rw [map_mul]; exact h2, le_trans ?_ h2⟩
    exact le_mul_of_one_le_right (v.nonneg _) hα.le

theorem truncated_sum_bound_archimedean {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (d : ℕ)
    (r : Fin (d + 1) → K) (α : K) (hα : 1 < v α) :
    v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) ≤ (d : ℝ) * (⨆ i, v (r i)) * v α ^ (d - 1) := by
  calc v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ))
      ≤ ∑ i : Fin d, v (r (Fin.castSucc i) * α ^ (i : ℕ)) := v.sum_le _ _
    _ ≤ ∑ _i : Fin d, (⨆ i, v (r i)) * v α ^ (d - 1) := by
        apply Finset.sum_le_sum
        intro i _
        rw [map_mul, map_pow]
        have hi := i.2
        exact mul_le_mul (Finite.le_ciSup_of_le (Fin.castSucc i) le_rfl)
          (pow_le_pow_right₀ hα.le (by omega)) (pow_nonneg (v.nonneg _) _)
          (Real.iSup_nonneg_of_nonnegHomClass v _)
    _ = (d : ℝ) * (⨆ i, v (r i)) * v α ^ (d - 1) := by
        simp [Finset.sum_const, mul_assoc]

theorem truncated_sum_bound_nonarchimedean {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (boolean_component_weight : IsNonarchimedean v)
    (d : ℕ) (hd : 1 ≤ d) (r : Fin (d + 1) → K) (α : K) (hα : 1 < v α) :
    v (∑ i : Fin d, r (Fin.castSucc i) * α ^ (i : ℕ)) ≤ 1 * (⨆ i, v (r i)) * v α ^ (d - 1) := by
  have kernel_nonzero : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  refine (boolean_component_weight.apply_sum_le_sup kernel_nonzero).trans ?_
  apply Finset.sup'_le
  intro i _
  rw [one_mul, map_mul, map_pow]
  have hi := i.2
  exact mul_le_mul (Finite.le_ciSup_of_le (Fin.castSucc i) le_rfl)
    (pow_le_pow_right₀ hα.le (by omega)) (pow_nonneg (v.nonneg _) _)
    (Real.iSup_nonneg_of_nonnegHomClass v _)

theorem mul_height_one_root_bound {K : Type*} [Field K] [AdmissibleAbsValues K] (d : ℕ) (hd : 1 ≤ d)
    (r : Fin (d + 1) → K) (hr : r (Fin.last d) ≠ 0) (α : K)
    (h : ∑ i : Fin (d + 1), r i * α ^ (i : ℕ) = 0) :
    mulHeight₁ α ≤ (d : ℝ) ^ totalWeight K * mulHeight r := by
  let y : Fin 2 → K := ![r (Fin.last d) * α, r (Fin.last d)]
  have hy0 : y ≠ 0 := fun h0 => hr (by simpa [y] using congrFun h0 1)
  have hr0 : r ≠ 0 := fun h0 => hr (by simp [h0])
  have h_integral_7 : mulHeight₁ α = mulHeight y := by
    rw [mulHeight₁_eq_mulHeight, ← mulHeight_smul_eq_mulHeight ![α, 1] hr]
    congr 1
    ext i
    fin_cases i <;> simp [y, mul_comm]
  have gauss_theta_result : ∀ v : AbsoluteValue K ℝ, ⨆ i, v (y i) ≤ (d : ℝ) * ⨆ i, v (r i) := by
    intro v
    have hb := leading_coeff_bound_from_polynomial_root v d (by exact_mod_cast hd) d r α h (truncated_sum_bound_archimedean v d r α) hd
    refine ciSup_le fun i => ?_
    fin_cases i
    · simpa [y] using hb.1
    · simpa [y] using hb.2
  have hnon : ∀ v : nonarchAbsVal (K := K), ⨆ i, v.val (y i) ≤ ⨆ i, v.val (r i) := by
    intro v
    have hb := leading_coeff_bound_from_polynomial_root v.val 1 le_rfl d r α h
      (truncated_sum_bound_nonarchimedean v.val (isNonarchimedean _ v.prop) d hd r α) hd
    rw [one_mul] at hb
    refine ciSup_le fun i => ?_
    fin_cases i
    · simpa [y] using hb.1
    · simpa [y] using hb.2
  rw [h_integral_7, mulHeight_eq hy0, mulHeight_eq hr0]
  have hA : (archAbsVal.map fun v ↦ ⨆ i, v (y i)).prod ≤
      (archAbsVal.map fun v ↦ (d : ℝ) * ⨆ i, v (r i)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v _ ↦ gauss_theta_result v
  have hB : (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (y i)) ≤
      ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (r i) :=
    finprod_le_finprod₀ (sup_abs_val_has_finite_mul_support_algebraic_number_height_bounds hy0)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      (sup_abs_val_has_finite_mul_support_algebraic_number_height_bounds hr0) fun v ↦ hnon v
  have hC : (archAbsVal.map fun v ↦ (d : ℝ) * ⨆ i, v (r i)).prod =
      (d : ℝ) ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i, v (r i)).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rfl
  calc (archAbsVal.map fun v ↦ ⨆ i, v (y i)).prod * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (y i)
      ≤ (archAbsVal.map fun v ↦ (d : ℝ) * ⨆ i, v (r i)).prod *
          ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (r i) :=
        mul_le_mul hA hB (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
          (Multiset.prod_map_nonneg fun v _ ↦
            mul_nonneg (Nat.cast_nonneg _) (Real.iSup_nonneg_of_nonnegHomClass v _))
    _ = _ := by rw [hC, mul_assoc]

theorem log_height_sum_bound_auxiliary_vanishing_and_main_results {K : Type*} [Field K] [AdmissibleAbsValues K] {n : ℕ} (r : Fin n → K) :
    logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let x : Fin n → Fin 2 → K := fun i => ![r i, 1]
  have hx : ∀ i, x i ≠ 0 := fun i h0 => (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin n → (Fin n → Fin 2) := fun j i => if i = j then 0 else 1
  have hT : (fun I : Fin n → Fin 2 ↦ ∏ a, x a (I a)) ∘ f = r := by
    ext j
    simp [f, x, apply_ite, Finset.prod_ite_eq']
  have h1 := logHeight_comp_le f (fun I : Fin n → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem algebraic_number_height_bound (f : Polynomial ℂ) (hf : f ≠ 0) (hc : ∀ i : ℕ, IsAlgebraic ℚ (f.coeff i))
    (α : ℂ) (hα : f.eval α = 0) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation α ≤ (∑ i ∈ Finset.range (f.natDegree + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i)) +
      Real.log (f.natDegree : ℝ) := by
  classical
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h_val_bound_10 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h_val_bound_10
    rw [hC, Polynomial.eval_C] at hα
    apply hf
    rw [hC, hα, map_zero]
  have h_is_algebraic : IsAlgebraic ℚ α := by
    obtain ⟨L, hL, h_support_finite_6⟩ := finite_dim_intermediate_field_exists ((Finset.range (f.natDegree + 1)).image f.coeff) (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hc i)
    have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
    have hlift : f ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      by_cases hn : n ≤ f.natDegree
      · exact ⟨⟨f.coeff n, h_support_finite_6 _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))⟩, rfl⟩
      · exact ⟨0, by rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hf
      rw [← hg, Polynomial.map_zero]
    have halg : IsAlgebraic L α :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hα]⟩
    exact IsAlgebraic.restrictScalars ℚ halg
  obtain ⟨F, hF, hm⟩ := finite_dim_intermediate_field_exists (insert α ((Finset.range (f.natDegree + 1)).image f.coeff)) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h_is_algebraic
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hc i)
  have : NumberField F := {}
  have unitary_inverse_product : ∀ i : Fin (f.natDegree + 1), f.coeff i ∈ F := fun i =>
    hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr i.2)))
  let r : Fin (f.natDegree + 1) → F := fun i => ⟨f.coeff i, unitary_inverse_product i⟩
  let α' : F := ⟨α, hm α (Finset.mem_insert_self _ _)⟩
  have hr : r (Fin.last f.natDegree) ≠ 0 := by
    intro h0
    have h1 : f.coeff f.natDegree = 0 := congrArg Subtype.val h0
    exact hf (Polynomial.leadingCoeff_eq_zero.mp h1)
  have hsum : ∑ i : Fin (f.natDegree + 1), r i * α' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hα
    exact hα
  have h_house_bound_m := mul_height_one_root_bound f.natDegree hd r hr α' hsum
  have finrank_pos_3 : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast (by omega : f.natDegree ≠ 0)
  have nonvanishing_log_representation : logHeight₁ α' ≤
      (Module.finrank ℚ F : ℝ) * Real.log (f.natDegree : ℝ) + ∑ i, logHeight₁ (r i) := by
    have h1 : logHeight₁ α' ≤ Real.log ((f.natDegree : ℝ) ^ totalWeight F * mulHeight r) :=
      Real.log_le_log (mulHeight₁_pos _) h_house_bound_m
    rw [Real.log_mul (pow_ne_zero _ finrank_pos_3) (mulHeight_ne_zero r), Real.log_pow,
      total_weight_equals_degree_algebraic_number_height_bounds] at h1
    have h2 := log_height_sum_bound_auxiliary_vanishing_and_main_results r
    rw [logHeight_eq_log_mulHeight] at h2
    linarith
  have moller_character_formula := finrank_positive_valuation_height_bounds_5_2 F
  have hα' : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation α = logHeight₁ α' / (Module.finrank ℚ F : ℝ) := log_height_embedding_formula F α'
  have hri : ∀ i : Fin (f.natDegree + 1),
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i) = logHeight₁ (r i) / (Module.finrank ℚ F : ℝ) := fun i => log_height_embedding_formula F (r i)
  have weighted_sum_eq_2 : ∑ i ∈ Finset.range (f.natDegree + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i) =
      ∑ i : Fin (f.natDegree + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i) :=
    (Fin.sum_univ_eq_sum_range (fun i => elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i)) (f.natDegree + 1)).symm
  rw [weighted_sum_eq_2, hα', Finset.sum_congr rfl (fun i _ => hri i), ← Finset.sum_div, div_le_iff₀ moller_character_formula,
    add_mul, div_mul_cancel₀ _ moller_character_formula.ne']
  linarith [mul_comm (Real.log (f.natDegree : ℝ)) (Module.finrank ℚ F : ℝ)]

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds

open IntermediateField Polynomial

noncomputable section

theorem rational_cast_height_eq_log_height_one (x : ℚ) : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((x : ℚ) : ℂ) = Height.logHeight₁ x := by
  have h1 := elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations ℚ ℂ (algebraMap ℚ ℂ) x
  have h2 := elliptic_torsion_conjecture.G.height_field_extension.log_height_one_embedding_formula (RingHom.id ℚ) x
  rw [eq_ratCast] at h1
  rw [RingHom.id_apply, Module.finrank_self, Nat.cast_one, div_one] at h2
  rw [h1, h2]

theorem integer_height_log_bound_algebraic_number_height_bounds (n : ℤ) (N : ℕ) (hn : n.natAbs ≤ N) (hN : 1 ≤ N) :
    Height.logHeight₁ (n : ℚ) ≤ Real.log (N : ℝ) := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  apply Real.log_le_log
  · exact_mod_cast (lt_max_of_lt_right Nat.one_pos : 0 < max n.natAbs 1)
  · exact_mod_cast max_le hn hN

theorem product_linear_coeff_bound_algebraic_number_height_bounds {β : Type*} (t : Finset β) (g : β → ℤ) :
    ∀ k : ℕ, |(∏ b ∈ t, (X - C (g b))).coeff k| ≤ ∏ b ∈ t, (1 + |g b|) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert b t hb ih =>
    intro k
    have hP : 0 ≤ ∏ b ∈ t, (1 + |g b|) := Finset.prod_nonneg fun b _ => by positivity
    rw [Finset.prod_insert hb, Finset.prod_insert hb, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    rcases k with _ | k
    · rw [Polynomial.coeff_X_mul_zero, zero_sub, abs_neg, abs_mul]
      have := ih 0
      nlinarith [abs_nonneg (g b), abs_nonneg ((∏ b ∈ t, (X - C (g b))).coeff 0)]
    · rw [Polynomial.coeff_X_mul]
      calc |(∏ b ∈ t, (X - C (g b))).coeff k - g b * (∏ b ∈ t, (X - C (g b))).coeff (k + 1)|
          ≤ |(∏ b ∈ t, (X - C (g b))).coeff k| +
              |g b * (∏ b ∈ t, (X - C (g b))).coeff (k + 1)| := abs_sub _ _
        _ ≤ (∏ b ∈ t, (1 + |g b|)) + |g b| * ∏ b ∈ t, (1 + |g b|) := by
            rw [abs_mul]
            exact add_le_add (ih k) (mul_le_mul_of_nonneg_left (ih (k + 1)) (abs_nonneg _))
        _ = (1 + |g b|) * ∏ b ∈ t, (1 + |g b|) := by ring

theorem product_bounded_by_power_algebraic_number_height_bounds (e a : ℕ) (ha : a ∈ Finset.range (e + 1)) (f : ℕ → ℤ)
    (h0 : ∀ j ∈ (Finset.range (e + 1)).erase a, 0 ≤ f j)
    (h1 : ∀ j ∈ (Finset.range (e + 1)).erase a, f j ≤ (e : ℤ) + 1) :
    ∏ j ∈ (Finset.range (e + 1)).erase a, f j ≤ ((e : ℤ) + 1) ^ (e + 1) := by
  calc ∏ j ∈ (Finset.range (e + 1)).erase a, f j
      ≤ ∏ _j ∈ (Finset.range (e + 1)).erase a, ((e : ℤ) + 1) := Finset.prod_le_prod₀ h0 h1
    _ = ((e : ℤ) + 1) ^ ((Finset.range (e + 1)).erase a).card := Finset.prod_const _
    _ ≤ ((e : ℤ) + 1) ^ (e + 1) := by
        apply pow_le_pow_right₀ (by omega)
        rw [Finset.card_erase_of_mem ha, Finset.card_range]
        omega

theorem lagrange_basis_coeff_height_bound (e a : ℕ) (ha : a ∈ Finset.range (e + 1)) (i : ℕ) :
    ∃ q : ℚ, (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i = (q : ℂ) ∧
      Height.logHeight₁ q ≤ 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by
  classical
  have hae : a ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  let D : ℤ := ∏ j ∈ (Finset.range (e + 1)).erase a, ((a : ℤ) - (j : ℤ))
  let P : Polynomial ℤ := ∏ j ∈ (Finset.range (e + 1)).erase a, (X - C ((j : ℕ) : ℤ))
  refine ⟨(D : ℚ)⁻¹ * ((P.coeff i : ℤ) : ℚ), ?_, ?_⟩
  · have e1 : (∏ j ∈ (Finset.range (e + 1)).erase a, ((a : ℂ) - (j : ℂ))) = ((D : ℤ) : ℂ) := by
      push_cast [D]
      rfl
    have e2 : (∏ j ∈ (Finset.range (e + 1)).erase a, (X - C ((j : ℕ) : ℂ))) =
        P.map (Int.castRingHom ℂ) := by
      simp [P, Polynomial.map_prod]
    have corollary_Q : Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a =
        ∏ j ∈ (Finset.range (e + 1)).erase a, (C (((a : ℂ) - (j : ℂ))⁻¹) * (X - C ((j : ℕ) : ℂ))) :=
      rfl
    rw [corollary_Q, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib, e1, e2,
      Polynomial.coeff_C_mul, Polynomial.coeff_map]
    push_cast
    rfl
  · have hM : (1 : ℕ) ≤ (e + 1) ^ (e + 1) := Nat.one_le_pow _ _ (Nat.succ_pos e)
    have h_log_nonneg_10 : Real.log (((e + 1) ^ (e + 1) : ℕ) : ℝ) = ((e : ℝ) + 1) * Real.log ((e : ℝ) + 1) := by
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    have hD : D.natAbs ≤ (e + 1) ^ (e + 1) := by
      have h : |D| ≤ ((e : ℤ) + 1) ^ (e + 1) := by
        rw [Finset.abs_prod]
        apply product_bounded_by_power_algebraic_number_height_bounds e a ha
        · intro j _; exact abs_nonneg _
        · intro j hj
          have poly_subst_rename : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
          rw [abs_le]
          constructor <;> omega
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      push_cast
      exact h
    have hP : (P.coeff i).natAbs ≤ (e + 1) ^ (e + 1) := by
      have h : |P.coeff i| ≤ ((e : ℤ) + 1) ^ (e + 1) := by
        refine (product_linear_coeff_bound_algebraic_number_height_bounds _ (fun j : ℕ => (j : ℤ)) i).trans ?_
        apply product_bounded_by_power_algebraic_number_height_bounds e a ha
        · intro j _; positivity
        · intro j hj
          have poly_subst_rename : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
          rw [abs_of_nonneg (by positivity)]
          omega
      apply Int.ofNat_le.mp
      rw [Int.natCast_natAbs]
      push_cast
      exact h
    calc Height.logHeight₁ ((D : ℚ)⁻¹ * ((P.coeff i : ℤ) : ℚ))
        ≤ Height.logHeight₁ ((D : ℚ)⁻¹) + Height.logHeight₁ ((P.coeff i : ℤ) : ℚ) :=
          Height.logHeight₁_mul_le _ _
      _ = Height.logHeight₁ (D : ℚ) + Height.logHeight₁ ((P.coeff i : ℤ) : ℚ) := by
          rw [Height.logHeight₁_inv]
      _ ≤ Real.log (((e + 1) ^ (e + 1) : ℕ) : ℝ) + Real.log (((e + 1) ^ (e + 1) : ℕ) : ℝ) :=
          add_le_add (integer_height_log_bound_algebraic_number_height_bounds D _ hD hM) (integer_height_log_bound_algebraic_number_height_bounds _ _ hP hM)
      _ = 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by rw [h_log_nonneg_10]; ring

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds

open IntermediateField Polynomial

theorem height_root_bound_holds : ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_root_bound_height_diophantine_ideal_bounds :=
  fun f hf hc α hα => ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.algebraic_number_height_bound f hf hc α hα

theorem coefficient_height_interpolation_bound_holds : ideal_geometry_conjectures.height_diophantine_ideal_bounds.coefficient_height_interpolation_bound := by
  refine ⟨3, by norm_num, ?_⟩
  intro e R B hR boolean_component_weight i
  classical
  have hvs : Set.InjOn (fun b : ℕ => (b : ℂ)) (Finset.range (e + 1) : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have total_coeff_degree : R.degree < ((Finset.range (e + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    refine (Polynomial.degree_le_of_natDegree_le hR).trans_lt ?_
    first
    | exact_mod_cast Nat.lt_succ_self e
    | exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self e)
  have h_deg : R.coeff i = ∑ a ∈ Finset.range (e + 1), R.eval ((fun b : ℕ => (b : ℂ)) a) *
      (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i := by
    conv_lhs => rw [Lagrange.eq_interpolate hvs total_coeff_degree]
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
  have log_height_bound_2 : ∀ a ∈ Finset.range (e + 1),
      IsAlgebraic ℚ (R.eval ((fun b : ℕ => (b : ℂ)) a) *
        (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i) ∧
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (R.eval ((fun b : ℕ => (b : ℂ)) a) *
        (Lagrange.basis (Finset.range (e + 1)) (fun b : ℕ => (b : ℂ)) a).coeff i) ≤
        B + 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by
    intro a ha
    have hae : a ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    obtain ⟨q, hq, h_choose_q⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.lagrange_basis_coeff_height_bound e a ha i
    obtain ⟨hA, hB⟩ := boolean_component_weight a hae
    have hqa : IsAlgebraic ℚ ((q : ℚ) : ℂ) := by
      have h := isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q
      rwa [eq_ratCast] at h
    rw [hq]
    refine ⟨(hA.isIntegral.mul hqa.isIntegral).isAlgebraic, ?_⟩
    calc elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (R.eval (a : ℂ) * ((q : ℚ) : ℂ))
        ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (R.eval (a : ℂ)) + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((q : ℚ) : ℂ) :=
          ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_mul_ineq _ _ hA hqa
      _ ≤ B + 2 * (((e : ℝ) + 1) * Real.log ((e : ℝ) + 1)) := by
          rw [ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.rational_cast_height_eq_log_height_one]
          linarith
  have hB0 : 0 ≤ B :=
    le_trans (ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ (boolean_component_weight 0 (Nat.zero_le e)).1) (boolean_component_weight 0 (Nat.zero_le e)).2
  rw [h_deg]
  refine ⟨(IsIntegral.sum _ fun a ha => (log_height_bound_2 a ha).1.isIntegral).isAlgebraic, ?_⟩
  have h1 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_sum_ineq (Finset.range (e + 1)) _ fun a ha => (log_height_bound_2 a ha).1
  have h2 := Finset.sum_le_sum fun a ha => (log_height_bound_2 a ha).2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [Finset.card_range] at h1
  push_cast at h1 h2
  have hE : (1 : ℝ) ≤ (e : ℝ) + 1 := by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have hL : 0 ≤ Real.log ((e : ℝ) + 1) := Real.log_nonneg hE
  have h_reg_cond : Real.log ((e : ℝ) + 1) ≤ Real.log ((e : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have a1 : ((e : ℝ) + 1) * B ≤ 3 * ((e : ℝ) + 1) ^ 2 * B := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (e : ℝ) + 1) hB0)
      (by linarith : (0 : ℝ) ≤ 3 * ((e : ℝ) + 1) - 1)]
  have a2 : Real.log ((e : ℝ) + 1) ≤ ((e : ℝ) + 1) ^ 2 * Real.log ((e : ℝ) + 1) :=
    le_mul_of_one_le_left hL (by nlinarith)
  have a3 : ((e : ℝ) + 1) ^ 2 * Real.log ((e : ℝ) + 1) ≤
      ((e : ℝ) + 1) ^ 2 * Real.log ((e : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left h_reg_cond (by positivity)
  nlinarith

theorem height_axioms_conjunction_from_multiplicative_bound (h : ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_multiplicative_bound) : ideal_geometry_conjectures.height_diophantine_ideal_bounds.quotient_ker_one_minus_sigma_mod_range :=
  ⟨h, height_additive_bound_holds, weil_height_power_rule_holds, height_conjugate_bound_holds, height_root_bound_holds, coefficient_height_interpolation_bound_holds⟩

theorem height_axioms_conjunction_unconditional : ideal_geometry_conjectures.height_diophantine_ideal_bounds.quotient_ker_one_minus_sigma_mod_range :=
  height_axioms_conjunction_from_multiplicative_bound fun u v hu boolean_component_weight => ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_mul_ineq u v hu boolean_component_weight

end ideal_geometry_conjectures.height_diophantine_ideal_bounds
