module

public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
open MvPolynomial

private def sum_abs_coeffs_bounded_complexity_framework {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem deriv_coeff_formula_bounded_complexity_framework {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R)
    (t : σ →₀ ℕ) :
    (pderiv i P).coeff t = P.coeff (t + Finsupp.single i 1) * ((t i : R) + 1) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h1 : u = t + Finsupp.single i 1
    · subst h1
      simp [Finsupp.add_apply]
    · simp only [h1, ↓reduceIte, zero_mul]
      split_ifs with h2
      · have hu : u i = 0 := by
          by_contra hu
          apply h1
          rw [← h2]
          exact (tsub_add_cancel_of_le
            (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hu))).symm
        rw [hu, Nat.cast_zero, mul_zero]
      · rfl
  | add p q hp hq =>
    simp [hp, hq, add_mul]

private theorem total_degree_increment {σ : Type} (t : σ →₀ ℕ) (i : σ) :
    ((t + Finsupp.single i 1).sum fun _ e => e) = (t.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem deriv_support_degree_bound {σ R : Type} [CommRing R] {i : σ}
    {P : MvPolynomial σ R} {t : σ →₀ ℕ} (ht : t ∈ (pderiv i P).support) :
    (t.sum fun _ e => e) + 1 ≤ P.totalDegree := by
  rw [mem_support_iff, deriv_coeff_formula_bounded_complexity_framework] at ht
  have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul ht))
  rwa [total_degree_increment] at h

private theorem partial_deriv_degree_drops {σ R : Type} [CommRing R] {i : σ} {P : MvPolynomial σ R}
    (h : pderiv i P ≠ 0) : (pderiv i P).totalDegree < P.totalDegree := by
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h)
  have h0 := deriv_support_degree_bound ht
  have hle : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun s hs => by have := deriv_support_degree_bound hs; omega
  omega

private theorem height_pderiv_le_totalDegree_mul {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (pderiv i P) ≤ P.totalDegree * sum_abs_coeffs_bounded_complexity_framework P := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  calc ∑ t ∈ (pderiv i P).support, ((pderiv i P).coeff t).natAbs
      ≤ ∑ t ∈ (pderiv i P).support, P.totalDegree * (P.coeff (t + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hm : t + Finsupp.single i 1 ∈ P.support := by
          rw [mem_support_iff, deriv_coeff_formula_bounded_complexity_framework] at ht
          exact mem_support_iff.mpr (left_ne_zero_of_mul ht)
        have hle : t i + 1 ≤ P.totalDegree := by
          have := (monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)
          simpa using this
        rw [deriv_coeff_formula_bounded_complexity_framework, Int.natAbs_mul, mul_comm,
          show ((t i : ℤ) + 1) = ((t i + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        exact Nat.mul_le_mul_right _ hle
    _ = P.totalDegree *
        ∑ a ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff a).natAbs := by
        rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => add_right_cancel h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        refine Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset fun a ha => ?_)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
        rw [mem_support_iff, deriv_coeff_formula_bounded_complexity_framework] at ht
        exact mem_support_iff.mpr (left_ne_zero_of_mul ht)

private theorem weight_rename_injective {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : sum_abs_coeffs_bounded_complexity_framework (rename f P) = sum_abs_coeffs_bounded_complexity_framework P := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]

private def eval_partial_specialization {γ ι K : Type} [Field K] (c : γ → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    MvPolynomial ι K :=
  aeval (Sum.elim (fun j => C (c j)) X) P

private theorem eval_partial_specialization_compatible {γ ι K : Type} [Field K] (c : γ → K) (z : ι → K)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval z (eval_partial_specialization c P) = aeval (Sum.elim c z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_partial_specialization]
  | add p q hp hq => simp only [eval_partial_specialization, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [eval_partial_specialization, map_mul] at hp ⊢
    rw [hp]
    rcases n with j | l <;> simp

private theorem partial_derivative_commutes_with_specialization {γ ι K : Type} [Field K] (c : γ → K) (i : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_partial_specialization c (pderiv (.inr i) P) = pderiv i (eval_partial_specialization c P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_partial_specialization]
  | add p q hp hq => simp only [eval_partial_specialization, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [eval_partial_specialization, map_mul, pderiv_mul, map_add] at hp ⊢
    rw [hp]
    rcases n with j | l
    · simp [pderiv_X_of_ne (Sum.inl_ne_inr (a := j) (b := i))]
    · by_cases h : l = i
      · subst h
        simp
      · simp [pderiv_X_of_ne h, pderiv_X_of_ne (Sum.inr_injective.ne h)]

private theorem nonzero_poly_has_nonzero_pderiv {ι K : Type} [Field K] [CharZero K] {Q : MvPolynomial ι K}
    (z : ι → K) (hQ : Q ≠ 0) (hz : aeval z Q = 0) : ∃ i, pderiv i Q ≠ 0 := by
  classical
  obtain ⟨s, hs, i, hi⟩ : ∃ s ∈ Q.support, ∃ i, s i ≠ 0 := by
    by_contra h
    push Not at h
    have hC : Q = C (Q.coeff 0) := by
      ext m
      rw [coeff_C]
      by_cases hm : (0 : ι →₀ ℕ) = m
      · subst hm
        simp
      · simp only [hm, ↓reduceIte]
        by_contra kernel_nonzero
        exact hm (Finsupp.ext fun j => by rw [Finsupp.zero_apply, h m (mem_support_iff.mpr kernel_nonzero) j])
    rw [hC, aeval_C] at hz
    exact hQ (by rw [hC, show Q.coeff 0 = 0 from hz, map_zero])
  refine ⟨i, fun h0 => ?_⟩
  have hs' : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have : (pderiv i Q).coeff (s - Finsupp.single i 1) = 0 := by simp [h0]
  rw [deriv_coeff_formula_bounded_complexity_framework, hs'] at this
  exact mul_ne_zero (mem_support_iff.mp hs) (Nat.cast_add_one_ne_zero _) this

private theorem derivative_witness_existence {γ ι K : Type} [Field K] [CharZero K] (c : γ → K)
    (z : ι → K) (D m : ℕ) : ∀ (k : ℕ) (P : MvPolynomial (γ ⊕ ι) ℤ), P.totalDegree ≤ m → m + k ≤ D →
      sum_abs_coeffs_bounded_complexity_framework P ≤ D ^ k * 2 ^ D → eval_partial_specialization c P ≠ 0 → aeval (Sum.elim c z) P = 0 →
      ∃ Q : MvPolynomial (γ ⊕ ι) ℤ, Q.totalDegree ≤ D ∧ sum_abs_coeffs_bounded_complexity_framework Q ≤ D ^ D * 2 ^ D ∧
        aeval (Sum.elim c z) Q = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) Q) ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro k P total_coeff_degree main_conjunction_third_group_holds hnorm hP0 hPz
  obtain ⟨i, hi⟩ := nonzero_poly_has_nonzero_pderiv z hP0 (by rwa [eval_partial_specialization_compatible])
  rw [← partial_derivative_commutes_with_specialization] at hi
  by_cases hPi : aeval (Sum.elim c z) (pderiv (.inr i) P) = 0
  · have hlt := partial_deriv_degree_drops fun h => hi (by rw [h, eval_partial_specialization, map_zero])
    refine ih _ (hlt.trans_le total_coeff_degree) (k + 1) _ le_rfl (by omega) ?_ hi hPi
    calc sum_abs_coeffs_bounded_complexity_framework (pderiv (.inr i) P) ≤ P.totalDegree * sum_abs_coeffs_bounded_complexity_framework P := height_pderiv_le_totalDegree_mul _ _
      _ ≤ D * (D ^ k * 2 ^ D) := Nat.mul_le_mul (by omega) hnorm
      _ = D ^ (k + 1) * 2 ^ D := by ring
  · have hk : D ^ k ≤ D ^ D := by
      rcases Nat.eq_zero_or_pos D with hD | hD
      · obtain rfl : k = 0 := by omega
        simp [hD]
      · exact Nat.pow_le_pow_right hD (by omega)
    exact ⟨P, by omega, hnorm.trans (Nat.mul_le_mul_right _ hk), hPz, i, hPi⟩

private theorem algebraic_dependence_restriction {γ ι K : Type} [Finite γ] [Field K] [CharZero K]
    (c : γ → K) (z : ι → K) (hz : ¬ AlgebraicIndependent (gen c) z) : ∃ s : Finset γ,
      AlgebraicIndependent ℚ (fun j : s => c j) ∧
        ¬ AlgebraicIndependent ℚ (Sum.elim (fun j : s => c j) z) := by
  classical
  have := Fintype.ofFinite γ
  obtain ⟨s, hs, hmax⟩ :=
    (Finset.univ.filter fun s : Finset γ => AlgebraicIndepOn ℚ c ↑s).exists_max_image Finset.card
      ⟨∅, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_empty]
        exact algebraicIndependent_empty_type⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmax
  refine ⟨s, hs, fun hind => hz ?_⟩
  set F := IntermediateField.adjoin ℚ (c '' s)
  have halg : ∀ j, IsAlgebraic F (c j) := by
    intro j
    by_cases hj : j ∈ s
    · exact isAlgebraic_algebraMap (⟨c j, IntermediateField.subset_adjoin _ _ ⟨j, hj, rfl⟩⟩ : F)
    · rw [IntermediateField.isAlgebraic_adjoin_iff]
      by_contra pred_trace
      have h_algebraic_indep := (AlgebraicIndepOn.insert_iff (by simpa using hj)).mpr ⟨hs, pred_trace⟩
      have := hmax (insert j s) (by simpa using h_algebraic_indep)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  have hF : AlgebraicIndependent F z := by
    have h := (AlgebraicIndependent.sumElim_iff.mp
      (by simpa using hind.comp Sum.swap Sum.swap_leftInverse.injective)).2
    rw [IntermediateField.algebraicIndependent_adjoin_iff, Set.image_eq_range]
    exact h
  have hle : F ≤ gen c := IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _)
  let _ : Algebra F (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F (gen c) K := .of_algebraMap_eq fun _ => rfl
  have hgen : gen c ≤ (IntermediateField.adjoin F (Set.range c)).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr fun _ h => IntermediateField.subset_adjoin F _ h
  have : Algebra.IsAlgebraic F (IntermediateField.adjoin F (Set.range c)) :=
    IntermediateField.isAlgebraic_adjoin fun _ ⟨j, hj⟩ => hj ▸ (halg j).isIntegral
  have : Algebra.IsAlgebraic F (gen c) := ⟨fun x => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F (gen c) K) Subtype.val_injective]
    exact (Algebra.IsAlgebraic.isAlgebraic
      (⟨x, hgen x.2⟩ : IntermediateField.adjoin F (Set.range c))).algHom
        (IntermediateField.adjoin F (Set.range c)).val⟩
  exact hF.extendScalars (gen c)

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, h_remaining_9⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right two_pos h)⟩, h_remaining_9⟩

private theorem lift_growth_bound_bounded_complexity_framework {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + g) * G (g + g) + G (g + g) ≤ G' g := by
  obtain ⟨⟨hmono, house_pow_le_pow_house⟩, tower_growth_result⟩ := hG
  have hsq : ∀ b, b * b + b ≤ G b := fun b => le_trans (by
    nlinarith [Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ b + 2 by omega)]) (house_pow_le_pow_house b)
  have fiber_product_construction : id ≤ G := fun b => (Nat.le_add_left b (b * b)).trans (hsq b)
  have h1 : g + g ≤ G g := le_trans (by nlinarith) (hsq g)
  calc G (g + g) * G (g + g) + G (g + g) ≤ G (G (g + g)) := hsq _
    _ ≤ G^[3] g := hmono (hmono h1)
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num) g
    _ ≤ G' g := tower_growth_result g

theorem lift_preserves_prop_c_proved : lift_preserves_prop_c_bounded_complexity_framework := by
  intro G G' hG not_indep_x E g γ ι _ _ c z hc hz hind
  classical
  obtain ⟨s, hs, log_height_upper_bound_height_bounds_and_monotonicity⟩ := algebraic_dependence_restriction c z hind
  have weighted_monomial_function : E.good_tuple_structure_truncated_gauge_approximation (g + g) (Sum.elim (fun j : s => c j) z) := by
    refine ⟨by have := hc.1; omega, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe]
      have := s.card_le_univ
      have := hc.2.1
      have := hz.2.1
      omega
    · rintro (j | l)
      · exact evaluation_divisibility_monotone (by omega) (hc.2.2 j)
      · exact evaluation_divisibility_monotone (by omega) (hz.2.2 l)
  obtain ⟨H, h_alg_indep_apply, ⟨h_property, h_witness_10⟩, split_factor⟩ := not_indep_x E (g + g) (s ⊕ ι) _ weighted_monomial_function log_height_upper_bound_height_bounds_and_monotonicity
  have hinj : Function.Injective (Sum.map (Subtype.val : s → γ) (id : ι → ι)) :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
  have term_gpwwfu :
      AlgebraicIndependent ℤ (Sum.elim (fun j : s => (C (c j) : MvPolynomial ι E.K)) X) := by
    have h := (AlgebraicIndependent.sumElim_comp (hs.restrictScalars (algebraMap ℤ ℚ).injective_int)
      (MvPolynomial.algebraicIndependent_X ι E.K)).comp Sum.swap Sum.swap_leftInverse.injective
    convert h using 1
    ext (j | l) <;> simp [MvPolynomial.algebraMap_eq]
  have hsub : eval_partial_specialization c (rename (Sum.map Subtype.val id) H) ≠ 0 := by
    rw [eval_partial_specialization, aeval_rename, Sum.elim_comp_map]
    exact fun h0 => h_alg_indep_apply (algebraicIndependent_iff.mp term_gpwwfu H h0)
  obtain ⟨Q, h_aeval_bound, h_derivative_witness, hQ, i, hi⟩ := derivative_witness_existence c z (G (g + g)) (G (g + g)) 0
    (rename (Sum.map Subtype.val id) H) ((totalDegree_rename_le _ _).trans h_property)
    (Nat.add_zero _).le
    (by rw [weight_rename_injective hinj, pow_zero, one_mul]; exact h_witness_10) hsub
    (by rw [aeval_rename, Sum.elim_comp_map]; exact split_factor)
  have hb := lift_growth_bound_bounded_complexity_framework hG g
  refine ⟨Q, ⟨by omega, h_derivative_witness.trans ?_⟩, hQ, i, hi⟩
  calc G (g + g) ^ G (g + g) * 2 ^ G (g + g) ≤ (2 ^ G (g + g)) ^ G (g + g) * 2 ^ G (g + g) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (G (g + g) * G (g + g) + G (g + g)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right two_pos hb

end bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework
