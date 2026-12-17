module
public import Proofs.number_field_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

section Laws
variable {F : Type} [Field F] [NumberField F]

private lemma height_mul_le_add_height_bounds_and_polynomial_evaluation (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := ((f_is_additive F).2 x y).1

private lemma height_add_le_max_add_one_height_bounds_and_polynomial_evaluation (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x y : 𝓞 F) : log_house (x + y) ≤ max (log_house x) (log_house y) + 1 :=
  ((f_is_additive F).2 x y).2.1

private lemma norm_val_sum_places (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) (hx : x ≠ 0) :
    negation_vector (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.1 hx

private lemma height_le_iff_all_places_exp (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    log_house x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((f_is_additive F).2 x x).2.2.2.2.2.2.2.2.1 L hL

private lemma height_int_eq_abs (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (n : ℤ) : log_house (n : 𝓞 F) = negation_vector n := ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 n

private lemma height_zero_eq_zero_number_field_p_adic_transfer (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) : log_house (0 : 𝓞 F) = 0 := by
  have h := height_int_eq_abs f_is_additive (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  norm_num [negation_vector]

private lemma height_int_le_ceil_mul (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (k : ℤ) {L : ℝ} (hL : 1 ≤ L) :
    log_house (k : 𝓞 F) ≤ (⌈negation_vector k⌉₊ : ℝ) * L := by
  rw [height_int_eq_abs f_is_additive]
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL)

private lemma height_add_le_mul (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {A B : 𝓞 F} {N₁ N₂ : ℕ} {L : ℝ} (h₁ : log_house A ≤ N₁ * L)
    (h₂ : log_house B ≤ N₂ * L) (hL : 1 ≤ L) : log_house (A + B) ≤ ((N₁ + N₂ + 1 : ℕ) : ℝ) * L := by
  refine (height_add_le_max_add_one_height_bounds_and_polynomial_evaluation f_is_additive A B).trans ?_
  have h_n1_l_nonneg : 0 ≤ (N₁ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_nonneg_product_3 : 0 ≤ (N₂ : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hm : max (log_house A) (log_house B) ≤ (N₁ : ℝ) * L + N₂ * L := max_le (by linarith) (by linarith)
  push_cast
  linarith

private lemma height_mul_le_mul (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) {A B : 𝓞 F} {N : ℕ} {L : ℝ} (h₁ : log_house A ≤ N * L) (h₂ : log_house B ≤ L) :
    log_house (A * B) ≤ ((N + 1 : ℕ) : ℝ) * L := by
  refine (height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive A B).trans ?_
  push_cast
  linarith

end Laws

section Substitution
variable {γ α R : Type} [CommRing R]

private lemma specialize_c_const (c : γ → R) (k : ℤ) :
    specialize c (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = MvPolynomial.C (k : R) := by
  unfold bounded_height_framework.V.number_field_p_adic_transfer.specialize
  simp

private lemma specialize_add (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p + q) = specialize c p + specialize c q := by
  unfold bounded_height_framework.V.number_field_p_adic_transfer.specialize
  simp

private lemma specialize_mul_X_inl (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (g : γ) :
    specialize c (p * MvPolynomial.X (.inl g)) = specialize c p * MvPolynomial.C (c g) := by
  unfold bounded_height_framework.V.number_field_p_adic_transfer.specialize
  simp

private lemma specialize_mul_X_inr (c : γ → R) (p : MvPolynomial (γ ⊕ α) ℤ) (l : α) :
    specialize c (p * MvPolynomial.X (.inr l)) = specialize c p * MvPolynomial.X l := by
  unfold bounded_height_framework.V.number_field_p_adic_transfer.specialize
  simp

private lemma total_degree_X_le_one (l : α) : (MvPolynomial.X l : MvPolynomial α R).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single l 1) (1 : R)).trans ?_
  simp

private lemma aeval_c_eq (c : γ → R) (x : α → R) (k : ℤ) :
    ring_hom_from_pq c x (MvPolynomial.C k : MvPolynomial (γ ⊕ α) ℤ) = k := by
  simp [bounded_height_framework.V.ring_hom_from_pq]

private lemma aeval_X_inl_eq (c : γ → R) (x : α → R) (g : γ) :
    ring_hom_from_pq c x (MvPolynomial.X (.inl g) : MvPolynomial (γ ⊕ α) ℤ) = c g := by
  simp [bounded_height_framework.V.ring_hom_from_pq]

private lemma aeval_X_inr_eq (c : γ → R) (x : α → R) (l : α) :
    ring_hom_from_pq c x (MvPolynomial.X (.inr l) : MvPolynomial (γ ⊕ α) ℤ) = x l := by
  simp [bounded_height_framework.V.ring_hom_from_pq]

end Substitution

theorem theorem_a_specialized_polynomial_coefficient_bound (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) : specialized_polynomial_coefficient_bound := by
  intro γ α f
  classical
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨⌈negation_vector k⌉₊, ?_, ?_⟩
    · intro R _ c
      rw [specialize_c_const, MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro F _ _ c L hL _
      refine ⟨fun a => ?_, fun x _ => ?_⟩
      · rw [specialize_c_const, MvPolynomial.coeff_C]
        split_ifs
        · exact height_int_le_ceil_mul f_is_additive k hL
        · rw [height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      · rw [aeval_c_eq]
        exact height_int_le_ceil_mul f_is_additive k hL
  | add p q hp hq =>
    obtain ⟨N₁, hd₁, hs₁⟩ := hp
    obtain ⟨N₂, hd₂, hs₂⟩ := hq
    refine ⟨N₁ + N₂ + 1, ?_, ?_⟩
    · intro R _ c
      rw [specialize_add]
      have h₁ := hd₁ R c
      have h₂ := hd₂ R c
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) (by omega))
    · intro F _ _ c L hL hc
      refine ⟨fun a => ?_, fun x hx => ?_⟩
      · rw [specialize_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact height_add_le_mul f_is_additive ((hs₁ F c L hL hc).1 a) ((hs₂ F c L hL hc).1 a) hL
      · rw [map_add]
        exact height_add_le_mul f_is_additive ((hs₁ F c L hL hc).2 x hx) ((hs₂ F c L hL hc).2 x hx) hL
  | mul_X p i hp =>
    obtain ⟨N, hd, hs⟩ := hp
    rcases i with g | l
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [specialize_mul_X_inl]
        have h := hd R c
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C]
        omega
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [specialize_mul_X_inl, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
          exact height_mul_le_mul f_is_additive ((hs F c L hL hc).1 a) (hc g)
        · rw [map_mul, aeval_X_inl_eq]
          exact height_mul_le_mul f_is_additive ((hs F c L hL hc).2 x hx) (hc g)
    · refine ⟨N + 1, ?_, ?_⟩
      · intro R _ c
        rw [specialize_mul_X_inr]
        exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hd R c) (total_degree_X_le_one l))
      · intro F _ _ c L hL hc
        refine ⟨fun a => ?_, fun x hx => ?_⟩
        · rw [specialize_mul_X_inr, MvPolynomial.coeff_mul_X']
          split_ifs
          · refine ((hs F c L hL hc).1 _).trans ?_
            push_cast
            linarith
          · rw [height_zero_eq_zero_number_field_p_adic_transfer f_is_additive]
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        · rw [map_mul, aeval_X_inr_eq]
          exact height_mul_le_mul f_is_additive ((hs F c L hL hc).2 x hx) (hx l)

theorem theorem_b_approximate_element_in_ideal (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) (h_minkowski_transfer : minkowski_lattice_existence_number_field_p_adic_transfer) : approximate_element_in_ideal := by
  intro F _ _ I hI t ht
  classical
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have h_nonzero_conductor : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have valuation_bound_submodule_2 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have h_pos_n : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_ne_zero valuation_bound_submodule_2
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ w : InfinitePlace F, (w.mult : ℝ) * t w - Real.log (Ideal.absNorm I) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; linarith
  have h_finrank_pos : (finrank ℚ F : ℝ) * (D / finrank ℚ F) = D := by field_simp
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ⌈Real.exp (D / finrank ℚ F)⌉₊ := ⟨_, rfl⟩
  have hy1 : 1 ≤ Real.exp (D / finrank ℚ F) := Real.one_le_exp (div_nonneg hD0 moller_character_formula.le)
  have h_exp_le_x : Real.exp (D / finrank ℚ F) ≤ X := hX ▸ Nat.le_ceil _
  have h_pos_x : (0 : ℝ) < X := by linarith
  have h_max_bound_4 : (X : ℝ) ≤ 2 * Real.exp (D / finrank ℚ F) := by
    have := hX ▸ Nat.ceil_lt_add_one (Real.exp_pos (D / finrank ℚ F)).le
    linarith
  have h_degree_log_bound : D / finrank ℚ F ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) h_exp_le_x
    rwa [Real.log_exp] at this
  have log_x_bound : Real.log X ≤ D / finrank ℚ F + Real.log 2 := by
    have := Real.log_le_log h_pos_x h_max_bound_4
    rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp, add_comm] at this
  have H_product_rule : ∏ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult = (Ideal.absNorm I : ℝ) := by
    have e1 : ∀ w : InfinitePlace F, Real.exp (t w - D / finrank ℚ F) ^ w.mult =
        Real.exp (w.mult * (t w - D / finrank ℚ F)) := fun w => (Real.exp_nat_mul _ _).symm
    have e2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) = Real.log (Ideal.absNorm I) := by
      have ratio_bilinear_derivation_difference : ∀ w : InfinitePlace F, (w.mult : ℝ) * (t w - D / finrank ℚ F) =
          (w.mult : ℝ) * t w - (w.mult : ℝ) * (D / finrank ℚ F) := fun w => mul_sub _ _ _
      rw [Finset.sum_congr rfl (fun w _ => ratio_bilinear_derivation_difference w), Finset.sum_sub_distrib, ← Finset.sum_mul, h_nonzero_conductor, h_finrank_pos, hD]
      ring
    rw [Finset.prod_congr rfl (fun w _ => e1 w), ← Real.exp_sum, e2, Real.exp_log h_pos_n]
  obtain ⟨u, h_u, hu0, select_local_pick_structure⟩ :=
    h_minkowski_transfer F I hI (fun w => Real.exp (t w - D / finrank ℚ F)) (fun w => Real.exp_pos _) H_product_rule.ge
  have apply_hg_mem : (u : F) ≠ 0 := by exact_mod_cast hu0
  have u_pos : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => InfinitePlace.pos_iff.mpr apply_hg_mem
  have bound_monotone_exponent : ∀ w : InfinitePlace F, Real.log (w (u : F)) ≤ discr_log_bound_height_bound_monomial_system F + (t w - D / finrank ℚ F) := by
    intro w
    have := Real.log_le_log (u_pos w) (select_local_pick_structure w)
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  have hnorm : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (u : F)) := by
    rw [← norm_val_sum_places f_is_additive u hu0]
    have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span {u}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).2 h_u)
    rw [Ideal.absNorm_span_singleton] at hdvd
    have kernel_nonzero_3 : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hu0)
    have hle : (Ideal.absNorm I : ℝ) ≤ |((Algebra.norm ℤ u : ℤ) : ℝ)| := by
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero kernel_nonzero_3) hdvd
      have h' : ((Ideal.absNorm I : ℕ) : ℝ) ≤ (((Algebra.norm ℤ u).natAbs : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    unfold negation_vector
    exact Real.log_le_log h_pos_n (hle.trans (le_max_right _ _))
  have nonzero_on_ball : X ≠ 0 := by exact_mod_cast h_pos_x.ne'
  have h_log_height_nonneg_3 : (X : 𝓞 F) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : 𝓞 F => (z : F)) h
    simp only [map_natCast, map_zero] at h'
    exact nonzero_on_ball (by exact_mod_cast h')
  have hw : ∀ w : InfinitePlace F, w (((X : 𝓞 F) * u : 𝓞 F) : F) = X * w (u : F) := by
    intro w
    have e : (((X : 𝓞 F) * u : 𝓞 F) : F) = (X : F) * (u : F) := by push_cast; ring
    rw [e, map_mul, InfinitePlace.map_natCast]
  have h_infinite_place_2 : ∀ w : InfinitePlace F,
      Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) = Real.log X + Real.log (w (u : F)) := by
    intro w
    rw [hw w, Real.log_mul h_pos_x.ne' (u_pos w).ne']
  obtain ⟨e, he⟩ : ∃ e : InfinitePlace F → ℝ,
      ∀ w, e w = Real.log (w (((X : 𝓞 F) * u : 𝓞 F) : F)) - t w := ⟨_, fun _ => rfl⟩
  have h_poly_coeff_nonneg : 0 ≤ discr_log_bound_height_bound_monomial_system F + Real.log 2 := by linarith [Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)]
  have h_result_8 : ∀ w, e w ≤ discr_log_bound_height_bound_monomial_system F + Real.log 2 := by
    intro w
    rw [he, h_infinite_place_2]
    linarith [bound_monotone_exponent w]
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * e w := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * e w =
        (w.mult : ℝ) * Real.log X + ((w.mult : ℝ) * Real.log (w (u : F)) - (w.mult : ℝ) * t w) := by
      intro w
      rw [he, h_infinite_place_2]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      h_nonzero_conductor]
    have h1 : D ≤ (finrank ℚ F : ℝ) * Real.log X := by
      have := mul_le_mul_of_nonneg_left h_degree_log_bound moller_character_formula.le
      rwa [h_finrank_pos] at this
    rw [hD] at h1
    linarith
  have ideal_restriction_norm_bound : ∀ w, -((finrank ℚ F : ℝ) * (discr_log_bound_height_bound_monomial_system F + Real.log 2)) ≤ e w := by
    intro w
    have h1 := Finset.add_sum_erase Finset.univ (fun v : InfinitePlace F => (v.mult : ℝ) * e v) (Finset.mem_univ w)
    have h2 : ∑ v ∈ Finset.univ.erase w, (v.mult : ℝ) * e v ≤
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (discr_log_bound_height_bound_monomial_system F + Real.log 2) :=
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h_result_8 v) (Nat.cast_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun v _ _ => mul_nonneg (Nat.cast_nonneg _) h_poly_coeff_nonneg)
    rw [← Finset.sum_mul, h_nonzero_conductor] at h2
    have hm1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h3 : -((finrank ℚ F : ℝ) * (discr_log_bound_height_bound_monomial_system F + Real.log 2)) ≤ (w.mult : ℝ) * e w := by
      linarith
    by_cases e_x_times_x_minus_one : 0 ≤ e w
    · linarith [mul_nonneg moller_character_formula.le h_poly_coeff_nonneg]
    · have h_not_le := not_le.mp e_x_times_x_minus_one
      nlinarith
  have h_log_two_nonneg : Real.log 2 ≤ discr_log_bound_height_bound_monomial_system F := by linarith [Real.log_two_lt_d9]
  refine ⟨(X : 𝓞 F) * u, Ideal.mul_mem_left I _ h_u, mul_ne_zero h_log_height_nonneg_3 hu0, fun w => ?_⟩
  rw [← he, abs_le]
  constructor
  · have := ideal_restriction_norm_bound w
    nlinarith
  · have := h_result_8 w
    nlinarith

theorem denominator_clearing_from_height_axioms (f_is_additive : height_function_axioms_number_field_p_adic_transfer_2) : common_denominator_bound_number_field_p_adic_transfer := by
  intro F ι _ _ _ x
  classical
  choose n hn hy nonvanishing_log_representation hw using fun i => height_bound_existence_number_field_p_adic_transfer (x i)
  choose y₀ hy₀ using hy
  have h_approx_bound_10 : ∀ i, 0 ≤ ht (x i) := fun i => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hH : ∀ i, ht (x i) ≤ ∑ j, ht (x j) := fun i => Finset.single_le_sum (fun j _ => h_approx_bound_10 j) (Finset.mem_univ i)
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_pos_n : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  have log_bound_2 : Real.log ((∏ i, n i : ℕ) : ℝ) ≤ finrank ℚ F * ∑ i, ht (x i) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hn i).ne'), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => nonvanishing_log_representation i
  have hyx : ∀ i, ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
      ((∏ j, n j : ℕ) : F) * x i := by
    intro i
    have e : ((((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i : 𝓞 F) : F) =
        ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : F) * (y₀ i : F) := by
      change algebraMap (𝓞 F) F _ = _
      rw [map_mul, map_natCast]
    rw [e, hy₀ i, ← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  refine ⟨∏ i, n i, fun i => ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) * y₀ i, h_pos_n, log_bound_2,
    fun i => ⟨hyx i, ?_⟩⟩
  have hL : 0 ≤ 2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j) :=
    mul_nonneg (mul_nonneg zero_le_two moller_character_formula) (Finset.sum_nonneg fun j _ => h_approx_bound_10 j)
  rw [height_le_iff_all_places_exp f_is_additive _ _ hL]
  intro w
  rw [hyx i, map_mul, InfinitePlace.map_natCast]
  have prod_le_exp_sum : ((∏ j, n j : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have hpos : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by exact_mod_cast h_pos_n
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr log_bound_2
  have hwx : w (x i) ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) := by
    have h1 := hw i w
    have h2 : Real.log (max 1 (w (x i))) ≤ finrank ℚ F * ∑ j, ht (x j) :=
      h1.trans (mul_le_mul_of_nonneg_left (hH i) moller_character_formula)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at h2
    exact (le_max_right _ _).trans h2
  calc ((∏ j, n j : ℕ) : ℝ) * w (x i)
      ≤ Real.exp (finrank ℚ F * ∑ j, ht (x j)) * Real.exp (finrank ℚ F * ∑ j, ht (x j)) :=
        mul_le_mul prod_le_exp_sum hwx (apply_nonneg w _) (Real.exp_pos _).le
    _ = Real.exp (2 * (finrank ℚ F : ℝ) * ∑ j, ht (x j)) := by rw [← Real.exp_add]; ring_nf

theorem integers_condition_holds_unconditionally : prop_integers_condition_number_field_p_adic_transfer := fun f_is_additive => ⟨theorem_b_approximate_element_in_ideal f_is_additive, theorem_a_specialized_polynomial_coefficient_bound f_is_additive, denominator_clearing_from_height_axioms f_is_additive⟩

end bounded_height_framework.V.number_field_p_adic_transfer
