import Proofs.witt_vector_approximation

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V _root_.diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding

private theorem mul_height_of_bounded_integers {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    (n : ι → ℤ) {M : ℝ} (hM : 1 ≤ M) (hn : ∀ i, ((n i).natAbs : ℝ) ≤ M) :
    mulHeight (fun i => (n i : K)) ≤ M ^ totalWeight K := by
  rcases eq_or_ne (fun i => (n i : K)) 0 with h | h
  · rw [h, mulHeight_zero]
    exact one_le_pow₀ hM
  have : Nonempty ι := ⟨(Function.ne_iff.mp h).choose⟩
  rw [mulHeight_eq h]
  have gauss_theta_result (v : AbsoluteValue K ℝ) : ⨆ i, v (n i : K) ≤ M := by
    refine ciSup_le fun i => ?_
    refine le_trans ?_ (hn i)
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (n i)
    · rw [hk, Int.cast_natCast, Int.natAbs_natCast]
      exact v.apply_nat_le_self k
    · rw [hk, Int.cast_neg, Int.cast_natCast, map_neg_eq_map, Int.natAbs_neg,
        Int.natAbs_natCast]
      exact v.apply_nat_le_self k
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) : ⨆ i, v.val (n i : K) ≤ 1 := by
    refine ciSup_le fun i => ?_
    exact (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) (by simp) (fun x => map_neg_eq_map v.val x)
  have h_sum_le_sum : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ i, v (n i : K)).prod ≤ M ^ totalWeight K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => M).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => gauss_theta_result v
      _ = M ^ totalWeight K := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  have h_prod_bounded : ∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K), ⨆ i, v.val (n i : K) ≤ 1 := by
    by_cases hfin : (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) =>
        ⨆ i, v.val (n i : K)).Finite
    · rw [finprod_eq_prod _ hfin]
      exact Finset.prod_le_one₀ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v.val _)
        fun v _ => hnon v
    · rw [finprod_of_infinite_mulSupport hfin]
  have omega1_relation : 0 ≤ M ^ totalWeight K := by positivity
  calc _ ≤ M ^ totalWeight K * 1 := by
        gcongr
        · exact finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _
    _ = M ^ totalWeight K := mul_one _

private theorem support_card_le_pow_height {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : main_estimates_and_descent g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun m => (P.coeff m).natAbs) 1
    fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem coeff_natAbs_le_pow_height {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : main_estimates_and_descent g P)
    (m : ι →₀ ℕ) : (P.coeff m).natAbs ≤ 2 ^ g := by
  by_cases hm : m ∈ P.support
  · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hP.2
  · rw [notMem_support_iff.mp hm]
    simp

private theorem prod_ite_eq_pow_number_field_approximation_and_witt_vectors {K : Type} [CommMonoid K] (u : K) {n g : ℕ} (h : n ≤ g) :
    ∏ k : Fin g, (if (k : ℕ) < n then u else 1) = u ^ n := by
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < n then u else 1) g, ← Finset.prod_filter]
  have hs : (Finset.range g).filter (· < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs, Finset.prod_const, Finset.card_range]

private theorem log_height_of_bounded_degree_monomial {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} (S : Finset (ι →₀ ℕ)) (hS : ∀ m ∈ S, ∀ l, m l ≤ g) :
    logHeight (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) ≤ g * ∑ l, logHeight₁ (w l) := by
  classical
  let x : ι → Fin 2 → K := fun l => ![w l, 1]
  let y : (ι → Fin 2) → K := fun i => ∏ l, x l (i l)
  let f : S → Fin g → ι → Fin 2 := fun m k l => if (k : ℕ) < (m : ι →₀ ℕ) l then 0 else 1
  have hx : ∀ l, x l ≠ 0 := fun l => Function.ne_iff.mpr ⟨1, by simp [x]⟩
  have hy : y ≠ 0 := Function.ne_iff.mpr ⟨fun _ => 1, by simp [y, x]⟩
  have hz : (fun m : S => ∏ l, w l ^ (m : ι →₀ ℕ) l) =
      (fun I : Fin g → ι → Fin 2 => ∏ k, y (I k)) ∘ f := by
    funext m
    simp only [Function.comp_apply, y, f]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← prod_ite_eq_pow_number_field_approximation_and_witt_vectors (w l) (hS m m.2 l)]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [x]
  have hY : logHeight y = ∑ l, logHeight₁ (w l) := by
    rw [logHeight_fun_prod_eq (x := x) hx]
    exact Finset.sum_congr rfl fun l _ => (logHeight₁_eq_logHeight (w l)).symm
  rw [hz]
  refine (logHeight_comp_le f _).trans (le_of_eq ?_)
  rw [logHeight_fun_prod_eq (x := fun _ : Fin g => y) fun _ => hy, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hY]

private theorem log_height_one_of_ratio {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type}
    [Fintype ι] (w : ι → K) {g : ℕ} {a b : MvPolynomial ι ℤ} (ha : main_estimates_and_descent g a)
    (hb : main_estimates_and_descent g b) :
    logHeight₁ (aeval w a / aeval w b) ≤
      totalWeight K * (2 * g + 1) + g * ∑ l, logHeight₁ (w l) := by
  classical
  let S := a.support ∪ b.support
  let P : Fin 2 → MvPolynomial ι ℤ := ![a, b]
  have hP : ∀ j, main_estimates_and_descent g (P j) := by
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have h_weighted_homog_sum : ∀ j, (P j).support ⊆ S := by
    intro j
    fin_cases j
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  let A : Fin 2 × S → K := fun q => (((P q.1).coeff (q.2 : ι →₀ ℕ) : ℤ) : K)
  let z : S → K := fun m => ∏ l, w l ^ (m : ι →₀ ℕ) l
  have hsum : ∀ j, aeval w (P j) = ∑ m : S, A (j, m) * z m := by
    intro j
    rw [show aeval w (P j) = ∑ m ∈ (P j).support, ((P j).coeff m : K) * ∏ l, w l ^ m l by
      simp [aeval_def, eval₂_eq']]
    rw [Finset.sum_subset (h_weighted_homog_sum j) fun m _ hm => by simp [notMem_support_iff.mp hm]]
    exact (Finset.sum_coe_sort S fun m => ((P j).coeff m : K) * ∏ l, w l ^ m l).symm
  have discrete_gaussian_lattice : ![aeval w a, aeval w b] = fun j => ∑ m : S, A (j, m) * z m := by
    funext j
    rw [← hsum j]
    fin_cases j <;> rfl
  have total_coeff_degree : ∀ m ∈ S, ∀ l, m l ≤ g := by
    intro m hm l
    rcases Finset.mem_union.mp hm with hm | hm
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans ha.1
    · exact ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hb.1
  have h_log_two_nonneg : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hcard : (Nat.card S : ℝ) ≤ 2 ^ (g + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have := (Finset.card_union_le a.support b.support).trans
      (add_le_add (support_card_le_pow_height ha) (support_card_le_pow_height hb))
    rw [pow_succ]
    exact_mod_cast this.trans (by omega)
  have h_log_le : Real.log (Nat.card S) ≤ g + 1 := by
    rcases (Nat.card S).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · calc Real.log (Nat.card S) ≤ Real.log (2 ^ (g + 1)) :=
            Real.log_le_log (by exact_mod_cast h0) hcard
        _ = (g + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (g + 1) * 1 := by gcongr
        _ = g + 1 := mul_one _
  have hA : logHeight A ≤ totalWeight K * g := by
    have hM := mul_height_of_bounded_integers (K := K) (fun q : Fin 2 × S => (P q.1).coeff (q.2 : ι →₀ ℕ))
      (M := 2 ^ g) (one_le_pow₀ (by norm_num)) fun q => by
        exact_mod_cast coeff_natAbs_le_pow_height (hP q.1) q.2
    rw [logHeight_eq_log_mulHeight]
    calc Real.log (mulHeight A) ≤ Real.log ((2 ^ g) ^ totalWeight K) :=
          Real.log_le_log (mulHeight_pos A) hM
      _ = totalWeight K * (g * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
      _ ≤ totalWeight K * (g * 1) := by gcongr
      _ = totalWeight K * g := by rw [mul_one]
  have hz := log_height_of_bounded_degree_monomial w S total_coeff_degree
  have hw : (0 : ℝ) ≤ totalWeight K := Nat.cast_nonneg _
  rw [logHeight₁_div_eq_logHeight, discrete_gaussian_lattice]
  refine (logHeight_linearMap_apply_le A z).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h_log_le hw]

private theorem G_prime_lower_bound_number_field_approximation_and_witt_vectors_2 {a : ℕ} {G G' : ℕ → ℕ} (h : field_lifting_and_implicit_function a G G') (b : ℕ) :
    2 * b + 1 ≤ G' b := by
  have h_growth_axioms (c : ℕ) : (c + 2) ^ 2 ≤ tower_growth_function_number_field_approximation_and_witt_vectors a c := by
    unfold tower_growth_function_number_field_approximation_and_witt_vectors
    calc (c + 2) ^ 2 ≤ (a + c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by
        calc 2 ≤ 10 ^ 2 := by norm_num
          _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2)
  have fiber_product_construction : id ≤ G := fun c => by
    have : c ≤ (c + 2) ^ 2 := by nlinarith
    exact this.trans ((h_growth_axioms c).trans (h.1.2 c))
  calc 2 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ G b := (h_growth_axioms b).trans (h.1.2 b)
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le fiber_product_construction 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := h.2 b

theorem algorithm_requirements_bundle.main_result_instance_number_field_approximation_and_witt_vectors_2 : induction_scheme_wrapper_number_field_approximation_and_witt_vectors single_element_height_bound_height_bound_main_2 := by
  intro a G G' reduce_polynomial_identity_to_S g F ι _ _ _ w x ⟨p, q, hp, hq, zero_character_bounded_denominator, hx⟩
  have theta_diff_eq : x = aeval w p / aeval w q :=
    eq_div_of_mul_eq zero_character_bounded_denominator (by rw [mul_comm, hx])
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have log_bound := log_height_one_of_ratio w hp hq
  rw [totalWeight_eq_finrank, ← theta_diff_eq] at log_bound
  have hK : (2 * g + 1 : ℝ) ≤ G' g := by exact_mod_cast G_prime_lower_bound_number_field_approximation_and_witt_vectors_2 reduce_polynomial_identity_to_S g
  set H := ∑ l, logHeight₁ (w l) with h_height_def
  have hH : 0 ≤ H := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ (w l)
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd]
  have he : (G' g : ℝ) * (1 + H / finrank ℚ F) * finrank ℚ F =
      G' g * finrank ℚ F + G' g * H := by
    field_simp
  rw [he]
  have hg : (g : ℝ) ≤ G' g := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hK hd.le, mul_le_mul_of_nonneg_right hg hH]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
