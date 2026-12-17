module
public import Proofs.squarefree_bezout_resultant

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset Real NumberField IsDedekindDomain Module diophantine_approximation_height_bounds UniqueFactorizationMonoid

private lemma card_le_prod_nat_degree (s : Multiset ℚ[X]) (h : ∀ q ∈ s, Irreducible q) :
    Multiset.card s ≤ s.prod.natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have H_product_rule : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs 0 h0).ne_zero rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha.ne_zero H_product_rule]
    have h1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have h2 := ih hs
    omega

private lemma normalized_factors_finset_card_le_degree (f : ℚ[X]) (hf : f ≠ 0) :
    #(normalizedFactors f).toFinset ≤ f.natDegree := by
  have h1 := Multiset.toFinset_card_le (normalizedFactors f)
  have h2 := card_le_prod_nat_degree (normalizedFactors f)
    (fun q hq => irreducible_of_normalized_factor q hq)
  have h3 : (normalizedFactors f).prod.natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))
  omega

private lemma irreducible_divisor_in_normalized_factors {f g : ℚ[X]} (hf : f ≠ 0) (hg : g.Monic)
    (hirr : Irreducible g) (hdvd : g ∣ f) : g ∈ (normalizedFactors f).toFinset := by
  classical
  obtain ⟨q, hq, h_final_property⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  have hqm : q.Monic := by
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  rw [eq_of_monic_of_associated hg hqm h_final_property]
  exact Multiset.mem_toFinset.mpr hq

private lemma ht_sub_le {K : Type} [Field K] [NumberField K] (x y : K) :
    ht (x - y) ≤ log 2 + ht x + ht y := by
  unfold ht
  have h := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank K] at h
  have hs : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  linarith


private lemma height_bound_for_integers (hR : height_of_algebraic_integer_bound_local_density_root_counting) (K : Type) [Field K] [NumberField K]
    (m : ℤ) (Y : ℝ) (hY : 2 ≤ Y) (hm : |(m : ℝ)| ≤ 2 * Y) :
    ht (m : K) ≤ (r_plus_A_plus_one 1 2 : ℝ) * log Y := by
  refine hR 1 2 K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m) (natDegree_X_sub_C m).le
    (fun i => ?_) (by simp)
  have h_bound_plus_kappa : 2 * Y ≤ Y ^ 2 := by nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans h_bound_plus_kappa
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    nlinarith
  · rw [coeff_sub, coeff_C_of_ne_zero (by omega), coeff_X_of_ne_one (by omega)]
    simp only [sub_zero, Int.cast_zero, abs_zero]
    positivity

private lemma exists_root_generating_number_field (g : ℚ[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      aeval α g = 0 ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible g) := ⟨hg⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_,
    IntermediateField.adjoin_root_eq_top g⟩
  exact (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self


private lemma consequences_of_Y_lower_bound_lemma (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) (Y : ℝ)
    (hY : (exponential_C_bound C r a J : ℝ) ≤ Y) :
    2 ≤ Y ∧
      3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ) + 1 ≤ log Y ∧
      (J : ℝ) < Y ^ (1 / ((a : ℝ) + 1) / 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 + 2 * J * J + ∑ s ∈ range (r + 1), C_eval_at_tower C s J :=
    ⟨_, rfl⟩
  have hT : (exponential_C_bound C r a J : ℝ) = (3 : ℝ) ^ N + ((J : ℝ) + 1) ^ (2 * (a + 1)) := by
    rw [hN, exponential_C_bound]; push_cast; ring
  rw [hT] at hY
  have h_approx_const_eq : (3 : ℝ) ≤ 3 ^ N := le_self_pow₀ (by norm_num) (by omega)
  have h_pow_le_j : 0 ≤ ((J : ℝ) + 1) ^ (2 * (a + 1)) := by positivity
  have h_pow_le_pow_three : (3 : ℝ) ^ N ≤ Y := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h_dot_product_pos : 0 < Y := by linarith
    rw [Real.le_log_iff_exp_le  h_dot_product_pos]
    have hy : 3 * log 2 + J *   log (2 * J) + ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ) + 1 ≤
        (N : ℝ) := by
      have linear_le_tower : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have param_ineq_result : (J : ℝ) * log (2 * J) ≤ 2 * J * J := by
        rcases Nat.eq_zero_or_pos J with h | h
        · simp [h]
        · have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast h
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * J)
          nlinarith
      rw [hN]; push_cast; linarith
    calc exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ) + 1)
        ≤ exp N := exp_le_exp.mpr hy
      _ = exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ N := pow_le_pow_left₀ (exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) N
      _ ≤ Y := h_pow_le_pow_three
  · have hJY : ((J : ℝ) + 1) ^ (2 * (a + 1)) ≤ Y := by
      have : (0 : ℝ) ≤ 3 ^ N := by positivity
      linarith
    have h1 : (((J : ℝ) + 1) ^ (2 * (a + 1))) ^ (1 / ((a : ℝ) + 1) / 2) ≤
        Y ^ (1 / ((a : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (by positivity) hJY (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have he : ((2 * (a + 1) : ℕ) : ℝ) * (1 / ((a : ℝ) + 1) / 2) = 1 := by
      push_cast; field_simp
    rw [he, Real.rpow_one] at h1
    linarith

theorem main_result_19 : main_univariate_consequence := by
  intro C h_intro_47 h_growth_lower_bound_3 h_root_intro hRoot h_extra_63 r A a J Y hY f u v D m rational_in_zmultiples_implies_zero hfr h_deg h_bezout hm complex_sign_to_zmod2
  obtain ⟨h_bound_plus_kappa, hL, hPJ⟩ := consequences_of_Y_lower_bound_lemma C r a J Y hY
  obtain ⟨η, eta_def_2⟩ : ∃ η : ℝ, η = 1 / ((a : ℝ) + 1) := ⟨_, rfl⟩
  rw [← eta_def_2] at hPJ ⊢
  have hη : 0 < η := by rw [eta_def_2]; positivity
  obtain ⟨c, h_c_def_3⟩ : ∃ c : ℝ, c = r_plus_A_plus_one r A := ⟨_, rfl⟩
  obtain ⟨c₁, hc_def⟩ : ∃ c : ℝ, c = r_plus_A_plus_one 1 2 := ⟨_, rfl⟩
  obtain ⟨c', h_def_c⟩ : ∃ c : ℝ, c = quadratic_r_A_bound r A := ⟨_, rfl⟩
  have hc := hRoot r A
  have hc₁ := height_bound_for_integers hRoot
  have hc' := h_extra_63 r A
  rw [← h_c_def_3] at hc
  rw [← hc_def] at hc₁
  rw [← h_def_c] at hc'
  have hc0 : 0 ≤ c := by rw [h_c_def_3]; positivity
  have c_one_ne_zero : 0 ≤ c₁ := by rw [hc_def]; positivity
  have h_ratio_bound_5 : 0 ≤ c' := by rw [h_def_c]; positivity
  obtain ⟨j₁, h_j_exists⟩ : ∃ j : ℕ, j = 2 * r * (a + 1) *
      (3 * (r_plus_A_plus_one r A + r_plus_A_plus_one 1 2) + quadratic_r_A_bound r A + 1) := ⟨_, rfl⟩
  have h_extra_43 : cubic_r_A_a_bound r A a = r * j₁ := by rw [h_j_exists]; rfl
  have hj : (r : ℝ) * (3 * (c + c₁) + c' + 1) ≤ j₁ * (η / 2) := by
    apply le_of_eq
    rw [h_j_exists, eta_def_2, h_c_def_3, hc_def, h_def_c]
    push_cast
    field_simp
  rw [h_extra_43]
  suffices key : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ range J ∧ ∃ p : ℕ, p.Prime ∧ Y ^ (η / 2) < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ))) → #S ≤ r * j₁ by
    have aux : ∀ S : Finset ℤ, (∀ i ∈ S, (∃ n < J, (n : ℤ) = i) ∧ ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)) →
        #S ≤ r * j₁ := by
      intro S hS
      classical
      have hinj : Set.InjOn Int.toNat S := by
        intro a ha b hb hab
        obtain ⟨⟨k, -, rfl⟩, -⟩ := hS a ha
        obtain ⟨⟨l, -, rfl⟩, -⟩ := hS b hb
        simp only [Int.toNat_natCast] at hab
        rw [hab]
      rw [← card_image_of_injOn hinj]
      apply key
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      obtain ⟨⟨k, hk, rfl⟩, hq⟩ := hS i hi
      simp only [Int.toNat_natCast]
      exact ⟨mem_range.mpr hk, hq⟩
    exact aux _ (fun i hi => by
      simp only [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hi
      exact ⟨by simpa using h1, h2⟩)
  intro S hS
  by_contra! hlt
  have h_dot_product_pos : 0 < Y := by linarith
  have l_pos : 0 < log Y := log_pos (by linarith)
  have log_witness_bound : log (Y ^ (η / 2)) = η / 2 * log Y := Real.log_rpow h_dot_product_pos _
  have h_map_eval_commute : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr rational_in_zmultiples_implies_zero
  have total_coeff_degree : (f.map (Int.castRingHom ℚ)).natDegree ≤ r := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact hfr
  have hG := (normalized_factors_finset_card_le_degree _ h_map_eval_commute).trans total_coeff_degree
  have h_forall_j_2 : ∀ i ∈ S,
      ∃ g ∈ (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset, ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ)) ∧
        g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
          ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧
            w.valuation K (α - ((m + (i : ℤ) : ℤ) : K)) < 1 := by
    intro i hi
    obtain ⟨h_not_mem, p, hp, hpP, h_dvd_discr, hp2⟩ := hS i hi
    have intertwining_structured_decomposition_partition_3 : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => h_dvd_discr (dvd_mul_of_dvd_right h D)
    have hp1 : (p : ℤ) ∣ f.eval (m + i) := dvd_trans (dvd_pow_self _ two_ne_zero) hp2
    obtain ⟨g, hgm, hgi, hgd, h_approx_bound_10⟩ :=
      h_growth_lower_bound_3 f (m + i) p hp intertwining_structured_decomposition_partition_3 hp1 (complex_sign_to_zmod2 i (mem_range.mp h_not_mem))
    exact ⟨g, irreducible_divisor_in_normalized_factors h_map_eval_commute hgm hgi hgd, p, hp, hpP, h_dvd_discr, hp2, hgm,
      hgi, hgd, h_approx_bound_10⟩
  choose! product_at_index_definition h_g_dominates h_prod_bound_2 using h_forall_j_2
  obtain ⟨g, I, hIS, h_i_max, h_sum_bound_5⟩ : ∃ g : ℚ[X], ∃ I ⊆ S, (∀ i ∈ I, product_at_index_definition i = g) ∧ j₁ < #I := by
    classical
    obtain ⟨g, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to h_g_dominates
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hG) hlt)
    exact ⟨g, _, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, h⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h_sum_bound_5)
  obtain ⟨-, -, -, -, -, -, w_seventh, h_consequence, -⟩ := h_prod_bound_2 i₀ (hIS hi₀)
  rw [h_i_max i₀ hi₀] at w_seventh h_consequence
  obtain ⟨K, _, _, α, h_root_field, htop⟩ := exists_root_generating_number_field g w_seventh
  have h_smul_eq : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := h_consequence
    have h : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hq, map_mul, h_root_field, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h
  have hsr : finrank ℚ K ≤ r := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have h1 : finrank ℚ K = (minpoly ℚ α).natDegree := by
      rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
    rw [h1]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ α h_root_field) w_seventh.ne_zero).trans
      ((natDegree_le_of_dvd h_consequence h_map_eval_commute).trans total_coeff_degree)
  have hs1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hxi : ∀ i < J, α - (m : K) ≠ (i : K) := by
    intro i hi hx
    apply complex_sign_to_zmod2 i hi
    have alpha_eq_zero : α = ((m + i : ℤ) : K) := by push_cast; rw [← hx]; ring
    have h0 := h_smul_eq
    rw [alpha_eq_zero, aeval_def, eval₂_eq_eval_map, eval_intCast_map] at h0
    exact (algebraMap ℤ K).injective_int (h0.trans (map_zero _).symm)
  have h_effective_field : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧
        w.valuation K (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, h_dvd_discr, hp2, -, -, -, hw⟩ := h_prod_bound_2 i (hIS hi)
    rw [h_i_max i hi] at hw
    obtain ⟨w, h_submodule_pow_le, hwv⟩ := hw K α h_root_field
    refine ⟨p, w, hp, hpP.le, h_submodule_pow_le, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact h_intro_47 K α f u v D (m + i) p hp h_smul_eq h_bezout h_dvd_discr hp2 w h_submodule_pow_le hwv
  have height_bound_const := h_root_intro (finrank ℚ K) J K rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi h_effective_field
  have h_zmultiples_zero := hc K α f Y h_bound_plus_kappa rational_in_zmultiples_implies_zero hfr h_deg h_smul_eq
  have h_ht_le_l := hc₁ K m Y h_bound_plus_kappa hm
  have hdisc := hc' K α f Y h_bound_plus_kappa rational_in_zmultiples_implies_zero hfr h_deg h_smul_eq htop
  have ht_bound := ht_sub_le α (m : K)
  have hCs : (C_eval_at_tower C (finrank ℚ K) J : ℝ) ≤
      ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ) :=
    single_le_sum (f := fun s => (C_eval_at_tower C s J : ℝ)) (fun s _ => Nat.cast_nonneg _)
      (mem_range.mpr (by omega))
  rw [log_witness_bound] at height_bound_const
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have h_witness_28 : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast h_sum_bound_5
  set s : ℝ := ((finrank ℚ K : ℕ) : ℝ) with h_sigma_over_sqrt_m
  have hs0 : 1 ≤ s := by rw [h_sigma_over_sqrt_m]; exact_mod_cast hs1
  have h_rs_bound : s ≤ r := by rw [h_sigma_over_sqrt_m]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans h_rs_bound
  set L := log Y with hessian_def
  have h_nonneg_product_4 : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have index_membership : 0 ≤ ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ) :=
    sum_nonneg (fun s _ => Nat.cast_nonneg _)
  have h_log_two_nonneg : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr K : ℝ)|
  set CK : ℝ := (C_eval_at_tower C (finrank ℚ K) J : ℝ) with hCK
  set M : ℝ := 3 * log 2 + 3 * (c + c₁) * L + J * log (2 * J) +
    ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ) with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + CK) + D' := by
    have h := height_bound_const
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + CK) * s =
        s * (3 * ht' + J * log (2 * J) + CK) + D' := by
      field_simp
      ring
    linarith
  have h2 : 3 * ht' + J * log (2 * J) + CK ≤ M := by
    rw [hM]; nlinarith
  have omega1_relation : 0 ≤ M := by
    rw [hM]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (c + c₁)) l_pos.le
    linarith
  have h3 : s * (3 * ht' + J * log (2 * J) + CK) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right h_rs_bound omega1_relation)
  have h4 : D' ≤ r * (c' * L) := by
    have : c' * L ≤ r * (c' * L) :=
      le_mul_of_one_le_left (mul_nonneg h_ratio_bound_5 l_pos.le) hR1
    linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right h_witness_28 (by positivity)
  have reduction_coordinate_height_dichotomy : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj l_pos.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ) + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have t_inv_sq_le : 0 ≤ η / 2 * L := by positivity
  have hrM : (r : ℝ) * M = r * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (C_eval_at_tower C s J : ℝ)) + r * (3 * (c + c₁)) * L := by
    rw [hM]; ring
  have z_sub_x_ne_zero : N * (η / 2 * L) ≤ r * (3 * (c + c₁) + c' + 1) * L - r := by
    have h_sub_ne_zero : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L =
        r * (3 * (c + c₁)) * L + r * (c' * L) + r * L := by ring
    linarith
  have eval_sum_result : (j₁ + 1) * (η / 2 * L) = j₁ * (η / 2) * L + η / 2 * L := by ring
  linarith

end valuation_height_bounds_4.residue_field_derivations
