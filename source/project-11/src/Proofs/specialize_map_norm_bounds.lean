import Proofs.integral_scaling_height

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open NumberField Module _root_.diophantine_approximation_height_bounds

section Substitution

variable {γ α R : Type} [CommRing R]

private lemma specialize_map_on_constant (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  simp [specialize]

private lemma specialize_map_additive (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  simp [specialize]

private lemma specialize_map_on_left_variable (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  simp [specialize]

private lemma specialize_map_on_right_variable (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  simp [specialize]

private lemma total_degree_of_X_le_one (l : α) :
    (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans (by simp)

end Substitution

section section_name_17

variable {F : Type} [Field F] [NumberField F]

private lemma norm_bound_of_integer (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    bounded_height_framework.height_bound_monomial_system.log_house (k : 𝓞 F) ≤ (⌈bounded_height_framework.negation_vector k⌉₊ : ℝ) * L := by
  rw [weil_height_bounds_2.height_int_coe]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma norm_bound_of_sum {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : bounded_height_framework.height_bound_monomial_system.log_house A ≤ N₁ * L)
    (h₂ : bounded_height_framework.height_bound_monomial_system.log_house B ≤ N₂ * L) (hL : 1 ≤ L) :
    bounded_height_framework.height_bound_monomial_system.log_house (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  have h₁' : 0 ≤ (N₁ : ℝ) * L := by positivity
  have h₂' : 0 ≤ (N₂ : ℝ) * L := by positivity
  refine (weil_height_bounds_2.valuation_add_ultrametric A B).trans ?_
  push_cast
  linarith [max_le_add_of_nonneg h₁' h₂', max_le_max h₁ h₂]

private lemma norm_bound_of_product {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : bounded_height_framework.height_bound_monomial_system.log_house A ≤ N * L)
    (h₂ : bounded_height_framework.height_bound_monomial_system.log_house B ≤ L) :
    bounded_height_framework.height_bound_monomial_system.log_house (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (weil_height_bounds_2.log_house_mul_le A B).trans ?_
  push_cast
  linarith

end section_name_17

theorem minkowski_lattice_point_existence_height_function_properties_3 : minkowski_lattice_point_existence_height_function_properties_2 := by
  intro F _ _ I hI t ht
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have moller_column_decomposition : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hN1 : 1 ≤ Ideal.absNorm I :=
    Nat.one_le_iff_ne_zero.mpr fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have h_pos_n : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hN1
  set D := ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) with hD
  set s := D / d with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
  have hds : d * s = D := by rw [hs]; field_simp
  have H_product_rule : (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (t w - s) ^ w.mult := by
    have e : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - s) = Real.log (Ideal.absNorm I) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor, hds, hD]
      ring
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, e, Real.exp_log h_pos_n, le_refl]
  obtain ⟨u, h_u, hu0, select_local_pick_structure⟩ := exists_element_in_ideal_bounded I hI _ (fun w => Real.exp_pos _) H_product_rule
  have u_pos : ∀ w : InfinitePlace F, 0 < w (u : F) :=
    fun w => InfinitePlace.pos_iff.mpr (by exact_mod_cast hu0)
  have bound_monotone_exponent : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + (t w - s) :=
      fun w => by
    simpa [Real.log_mul, Real.log_exp] using Real.log_le_log (u_pos w) (select_local_pick_structure w)
  have hnorm :
      Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * Real.log (w (u : F)) := by
    rw [← abs_log_norm_eq_sum_places u hu0, ← log_abs_nat_eq_log hN1]
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 h_u)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hu0)) hdvd
    refine log_abs_monotone ?_
    rw [Int.cast_natCast, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hle
  set X : ℕ := ⌈Real.exp s⌉₊ with hX
  have hy1 : 1 ≤ Real.exp s := Real.one_le_exp hs0
  have h_exp_le_x : Real.exp s ≤ X := Nat.le_ceil _
  have h_pos_x : (0 : ℝ) < X := by linarith
  have h_degree_log_bound : s ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h_exp_le_x
  have log_x_bound : Real.log X ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos s).le
    have := Real.log_le_log h_pos_x (show (X : ℝ) ≤ 2 * Real.exp s by linarith)
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have h_infinite_place_3 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := fun w => by
    rw [show (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * u by push_cast; ring, map_mul,
      InfinitePlace.map_natCast, Real.log_mul h_pos_x.ne' (u_pos w).ne']
  set e : InfinitePlace F → ℝ := fun w => Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w with he
  set A := bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F + Real.log 2
  have hA : A ≤ 2 * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by linarith [Real.log_two_lt_d9, unit_lower_bound (F := F)]
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith [Real.log_nonneg one_le_two, unit_lower_bound (F := F)]
  have h_result_5 : ∀ w, e w ≤ A := fun w => by
    simp only [he, h_infinite_place_3]
    linarith [bound_monotone_exponent w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    simp only [he, h_infinite_place_3, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, h_nonzero_conductor]
    nlinarith [mul_le_mul_of_nonneg_left h_degree_log_bound (by linarith : (0 : ℝ) ≤ d)]
  have ideal_restriction_norm_bound : ∀ w, -(d * A) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v)
      (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤ ∑ v : InfinitePlace F, v.mult * A :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_result_5 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) h_poly_coeff_nonneg)
    rw [← Finset.sum_mul, h_nonzero_conductor] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    rcases le_or_gt 0 (e w) with e_x_times_x_minus_one | e_x_times_x_minus_one
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) h_poly_coeff_nonneg]
    · nlinarith
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ h_u, mul_ne_zero ?_ hu0, fun w => ?_⟩
  · exact_mod_cast h_pos_x.ne'
  rw [abs_le]
  constructor <;> nlinarith [ideal_restriction_norm_bound w, h_result_5 w]

theorem specialized_poly_coeff_bound (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) :
    ∃ N : ℕ, (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
        (∀ g, bounded_height_framework.height_bound_monomial_system.log_house (c g) ≤ L) →
        (∀ a, bounded_height_framework.height_bound_monomial_system.log_house ((specialize c f).coeff a) ≤ N * L) ∧
          ∀ x : α → 𝓞 F, (∀ l, bounded_height_framework.height_bound_monomial_system.log_house (x l) ≤ L) →
            bounded_height_framework.height_bound_monomial_system.log_house (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f) ≤ N * L := by
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈bounded_height_framework.negation_vector k⌉₊, fun R _ c => ?_, fun F _ _ c L hL _ => ⟨fun a => ?_, ?_⟩⟩
    · rw [specialize_map_on_constant, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · rw [specialize_map_on_constant, MvPolynomial.coeff_C]
      split_ifs
      · exact norm_bound_of_integer k hL
      · rw [log_house_zero]
        positivity
    · simpa [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous] using fun _ _ => norm_bound_of_integer (F := F) k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rw [specialize_map_additive]
      have := hd₁ R c
      have := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · rw [specialize_map_additive, AddMonoidAlgebra.coeff_add]
      exact norm_bound_of_sum ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
    · rw [map_add]
      exact norm_bound_of_sum ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    refine ⟨N + 1, fun R _ c => ?_, fun F _ _ c L hL hc => ⟨fun a => ?_, fun x hx => ?_⟩⟩
    · rcases i with g | l
      · rw [specialize_map_on_left_variable]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        exact Nat.le_succ_of_le (hd R c)
      · rw [specialize_map_on_right_variable]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (hd R c) (total_degree_of_X_le_one l))
    · rcases i with g | l
      · rw [specialize_map_on_left_variable, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
        exact norm_bound_of_product ((hs F c L hL hc).1 a) (hc g)
      · rw [specialize_map_on_right_variable, MvPolynomial.coeff_mul_X']
        split_ifs
        · refine ((hs F c L hL hc).1 _).trans ?_
          push_cast
          linarith
        · rw [log_house_zero]
          positivity
    · rw [map_mul]
      rcases i with g | l
      · simpa [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous] using norm_bound_of_product ((hs F c L hL hc).2 x hx) (hc g)
      · simpa [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous] using norm_bound_of_product ((hs F c L hL hc).2 x hx) (hx l)

theorem denominator_clearing_existence_height_function_properties_3 : denominator_clearing_existence_height_function_properties_2 := by
  intro F ι _ _ _ x
  classical
  choose n hn hy nonvanishing_log_representation hw using fun i => integral_scaling_with_height_bound (x i)
  choose y₀ hy₀ using hy
  set H := ∑ i, ht (x i)
  have h_approx_bound_7 : ∀ i, 0 ≤ ht (x i) :=
    fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ H :=
    fun i => Finset.single_le_sum (fun j _ => h_approx_bound_7 j) (Finset.mem_univ i)
  have h_pos_n : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have log_bound_2 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * H := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => nonvanishing_log_representation i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := fun i => by
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, h_pos_n, log_bound_2,
    fun i => ⟨hyx i, ?_⟩⟩
  have d_le_h : 0 ≤ 2 * finrank ℚ F * H := by
    have : 0 ≤ H := Finset.sum_nonneg fun j _ => h_approx_bound_7 j
    positivity
  rw [max_abs_log_le_iff _ d_le_h]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have prod_le_exp_sum : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * H) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast h_pos_n)).1 log_bound_2
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * H) := by
    have h := (hw i w).trans (mul_le_mul_of_nonneg_left (hH i) (Nat.cast_nonneg _))
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h
    exact (le_max_right _ _).trans h
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * H) * Real.exp (finrank ℚ F * H) :=
        mul_le_mul prod_le_exp_sum hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * finrank ℚ F * H) := by rw [← Real.exp_add]; ring_nf

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
