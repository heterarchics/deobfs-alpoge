module
public import Proofs.weierstrass_torsion_height_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open MvPolynomial Height Real Module NumberField

variable {K : Type} [Field K] {ι : Type}

private noncomputable def pad_degree_to_D (D : ℕ) (m : ι →₀ ℕ) : Option ι →₀ ℕ :=
  m.mapDomain some + Finsupp.single none (D - m.degree)

private lemma pad_degree_preserves_values (D : ℕ) (m : ι →₀ ℕ) (i : ι) : pad_degree_to_D D m (some i) = m i := by
  simp [pad_degree_to_D, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι) m i]

private lemma pad_degree_map_injective (D : ℕ) : Function.Injective (pad_degree_to_D (ι := ι) D) := by
  intro m m' h
  ext i
  rw [← pad_degree_preserves_values D m i, ← pad_degree_preserves_values D m' i, h]

private lemma pad_degree_result_has_degree_D {D : ℕ} {m : ι →₀ ℕ} (hm : m.degree ≤ D) :
    (pad_degree_to_D D m).degree = D := by
  simp only [pad_degree_to_D, map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
  omega

private noncomputable def homogenize_int_poly (P : MvPolynomial ι ℤ) : MvPolynomial (Option ι) K :=
  ∑ m ∈ P.support, monomial (pad_degree_to_D P.totalDegree m) (P.coeff m : K)

private lemma homogenize_int_poly_is_homogeneous (P : MvPolynomial ι ℤ) :
    (homogenize_int_poly (K := K) P).IsHomogeneous P.totalDegree :=
  IsHomogeneous.sum _ _ _ fun _ hm =>
    isHomogeneous_monomial _ (pad_degree_result_has_degree_D (le_totalDegree hm))

private lemma option_finsupp_prod_elim (D : ℕ) (m : ι →₀ ℕ) (α : ι → K) :
    (pad_degree_to_D D m).prod (fun n e => (fun i : Option ι => i.elim 1 α) n ^ e) =
      m.prod fun i e => α i ^ e := by
  rw [pad_degree_to_D, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Finsupp.prod_single_index, Option.elim_none, Option.elim_some, one_pow, pow_zero, mul_one]

private lemma eval_homogenize_eq_aeval (P : MvPolynomial ι ℤ) (α : ι → K) :
    eval (fun i : Option ι => i.elim 1 α) (homogenize_int_poly P) = aeval α P := by
  rw [homogenize_int_poly, map_sum, aeval_def, eval₂_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, option_finsupp_prod_elim, Finsupp.prod]
  simp

private lemma coeff_homogenize_at_shifted_monomial (P : MvPolynomial ι ℤ) (m : ι →₀ ℕ) :
    (homogenize_int_poly (K := K) P).coeff (pad_degree_to_D P.totalDegree m) = (P.coeff m : K) := by
  classical
  rw [homogenize_int_poly, coeff_sum]
  simp_rw [coeff_monomial, (pad_degree_map_injective _).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Int.cast_zero]

open scoped Classical in
private lemma support_homogenize_subset (P : MvPolynomial ι ℤ) :
    (homogenize_int_poly (K := K) P).support ⊆ P.support.image (pad_degree_to_D P.totalDegree) := by
  classical
  refine support_sum.trans (Finset.biUnion_subset.mpr fun m hm => ?_)
  exact (support_monomial_subset).trans (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))

private lemma absval_int_le_natAbs_absolute_value_height_bounds (v : AbsoluteValue K ℝ) (n : ℤ) : v (n : K) ≤ |(n : ℝ)| := by
  have logHeight_nat_bound : ∀ k : ℕ, v (k : K) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      calc v ((k : K) + 1) ≤ v k + v 1 := v.add_le _ _
        _ ≤ k + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using logHeight_nat_bound k
  · simpa [map_neg_eq_map] using logHeight_nat_bound k

open scoped Classical in
private lemma coeff_sum_abs_val_bound (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) :
    (AddMonoidAlgebra.coeff (homogenize_int_poly (K := K) P)).sum (fun _ c => v c) ≤
      ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
  classical
  calc (AddMonoidAlgebra.coeff (homogenize_int_poly (K := K) P)).sum (fun _ c => v c)
      = ∑ d ∈ (homogenize_int_poly (K := K) P).support, v ((homogenize_int_poly (K := K) P).coeff d) := rfl
    _ ≤ ∑ d ∈ P.support.image (pad_degree_to_D P.totalDegree), v ((homogenize_int_poly (K := K) P).coeff d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_homogenize_subset P) fun _ _ _ => by positivity
    _ = ∑ m ∈ P.support, v ((P.coeff m : ℤ) : K) := by
        rw [Finset.sum_image fun a _ b _ h => pad_degree_map_injective _ h]
        simp_rw [coeff_homogenize_at_shifted_monomial]
    _ ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := Finset.sum_le_sum fun m _ => absval_int_le_natAbs_absolute_value_height_bounds v _

private noncomputable def pair_homogenized_and_X_pow (P : MvPolynomial ι ℤ) : Fin 2 → MvPolynomial (Option ι) K :=
  ![homogenize_int_poly P, X none ^ P.totalDegree]

private lemma pair_elements_homogeneous (P : MvPolynomial ι ℤ) (j : Fin 2) :
    (pair_homogenized_and_X_pow (K := K) P j).IsHomogeneous P.totalDegree := by
  fin_cases j
  · exact homogenize_int_poly_is_homogeneous P
  · simpa [pair_homogenized_and_X_pow] using (isHomogeneous_X K (none : Option ι)).pow P.totalDegree

private lemma eval_pair_eq_aeval_one (P : MvPolynomial ι ℤ) (α : ι → K) :
    (fun j => eval (fun i : Option ι => i.elim 1 α) (pair_homogenized_and_X_pow P j)) = ![aeval α P, 1] := by
  ext j
  fin_cases j
  · simp [pair_homogenized_and_X_pow, eval_homogenize_eq_aeval]
  · simp [pair_homogenized_and_X_pow]

private lemma coeff_homogenize_is_integer (P : MvPolynomial ι ℤ) {d : Option ι →₀ ℕ}
    (hd : d ∈ (homogenize_int_poly (K := K) P).support) : ∃ n : ℤ, (homogenize_int_poly (K := K) P).coeff d = n := by
  classical
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (support_homogenize_subset P hd)
  exact ⟨_, coeff_homogenize_at_shifted_monomial P m⟩

private lemma coeff_sum_X_pow_abs_val (v : AbsoluteValue K ℝ) (i : Option ι) (D : ℕ) :
    (AddMonoidAlgebra.coeff (X i ^ D : MvPolynomial (Option ι) K)).sum (fun _ c => v c) = 1 := by
  classical
  change ∑ d ∈ (X i ^ D : MvPolynomial (Option ι) K).support, v ((X i ^ D : MvPolynomial (Option ι) K).coeff d) = 1
  rw [X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl, map_one]

private lemma coeff_pair_element_is_integer (P : MvPolynomial ι ℤ) (j : Fin 2) {d : Option ι →₀ ℕ}
    (hd : d ∈ (pair_homogenized_and_X_pow (K := K) P j).support) : ∃ n : ℤ, (pair_homogenized_and_X_pow (K := K) P j).coeff d = n := by
  classical
  fin_cases j
  · exact coeff_homogenize_is_integer P hd
  · simp only [pair_homogenized_and_X_pow, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd ⊢
    rw [coeff_X_pow]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

variable [NumberField K]

private lemma mul_height_bound_le_coeff_sum_pow (P : MvPolynomial ι ℤ) (hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)|) :
    max (mulHeightBound (pair_homogenized_and_X_pow (K := K) P)) 1 ≤ (∑ m ∈ P.support, |(P.coeff m : ℝ)|) ^ finrank ℚ K := by
  set S := ∑ m ∈ P.support, |(P.coeff m : ℝ)|
  have house_pow_le_pow_house : 1 ≤ S ^ finrank ℚ K := one_le_pow₀ hS
  refine max_le ?_ house_pow_le_pow_house
  rw [mulHeightBound_eq]
  have hnon : (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
      ⨆ j, max (⨆ s : (pair_homogenized_and_X_pow (K := K) P j).support, v.val ((pair_homogenized_and_X_pow (K := K) P j).coeff s)) 1) = 1 := by
    calc _ = ∏ᶠ _ : AdmissibleAbsValues.nonarchAbsVal (K := K), (1 : ℝ) := finprod_congr fun v => ?_
      _ = 1 := finprod_one
    have boolean_component_weight := AdmissibleAbsValues.isNonarchimedean v.val v.prop
    refine le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl) ?_
    · obtain ⟨n, hn⟩ := coeff_pair_element_is_integer P j s.prop
      rw [hn]
      exact boolean_component_weight.apply_intCast_le_one (by simp) (map_one _) (map_neg_eq_map _) 
    · exact Finite.le_ciSup_of_le 0 (le_max_right _ _)
  have gauss_theta_result : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ j, (AddMonoidAlgebra.coeff (pair_homogenized_and_X_pow (K := K) P j)).sum (fun _ c => v c)).prod ≤ S ^ finrank ℚ K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => S).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg fun j => Finsupp.sum_nonneg' fun _ => by positivity)
            (fun v _ => ciSup_le fun j => ?_)
      _ = S ^ finrank ℚ K := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← totalWeight_eq_finrank]
          rfl
    fin_cases j
    · exact coeff_sum_abs_val_bound v P
    · simpa [pair_homogenized_and_X_pow, coeff_sum_X_pow_abs_val] using hS
  rw [hnon, mul_one]
  exact gauss_theta_result

theorem multivariate_height_bound_weierstrass_torsion_height_bounds_2 : multivariate_height_bound_weierstrass_torsion_height_bounds_3 := by
  intro K _ _ ι _ α P
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr hP
    calc (1 : ℝ) ≤ |(P.coeff m : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (MvPolynomial.mem_support_iff.mp hm)
      _ ≤ _ := Finset.single_le_sum (f := fun m => |(P.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm
  have h := logHeight_eval_le (pair_elements_homogeneous (K := K) P) (fun i : Option ι => i.elim 1 α)
  rw [eval_pair_eq_aeval_one, ← logHeight₁_eq_logHeight] at h
  refine h.trans ?_
  gcongr
  calc Real.log (max (mulHeightBound (pair_homogenized_and_X_pow (K := K) P)) 1)
      ≤ Real.log (_ ^ finrank ℚ K) :=
        Real.log_le_log (by positivity) (mul_height_bound_le_coeff_sum_pow P hS)
    _ = _ := Real.log_pow _ _

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
