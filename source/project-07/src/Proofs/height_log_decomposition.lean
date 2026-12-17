module
public import Proofs.height_valuation_conjectures
public import Proofs.finite_place_valuation_2
public import Proofs.valuation_inverse_negation
public import Proofs.valuation_log_multiplicativity
public import Proofs.height_one_spectrum_finiteness

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField Height IsDedekindDomain Real Module bounded_height_framework.height_valuation_decomposition

private def strict_upper_triangle_pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

private lemma strict_upper_triangle_pairs_card (n : ℕ) : (strict_upper_triangle_pairs n).card = n.choose 2 := by
  classical
  set P := strict_upper_triangle_pairs n
  have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = P.card := by
    refine Finset.card_bij (fun p _ => p.swap) (by simp [P, strict_upper_triangle_pairs]) (by simp) ?_
    intro p hp
    exact ⟨p.swap, by simpa [P, strict_upper_triangle_pairs] using hp, by simp⟩
  have hunion : P ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [P, strict_upper_triangle_pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    omega
  have hdisj : Disjoint P (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, strict_upper_triangle_pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  have h2 : P.card * 2 = n * (n - 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, hswap, Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub, mul_one]
    omega
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel _ two_pos]

section valuation_subring_condition_valuation_module_main_theorems

variable {L : Type} [Field L] {n : ℕ}

private lemma absolute_value_product_vandermonde_bound (v : AbsoluteValue L ℝ) {c : ℝ} (hc : 0 ≤ c)
    (boolean_component_weight : ∀ s t : L, v (s - t) ≤ c * max (v s) (v t)) (β : Fin n → L) {M : ℝ} (omega1_relation : 0 ≤ M)
    (hM : ∀ a, v (β a) ≤ M) :
    v ((∏ a, β a) * ∏ p ∈ strict_upper_triangle_pairs n, (β p.1 - β p.2)) ≤
      c ^ (strict_upper_triangle_pairs n).card * M ^ (n + (strict_upper_triangle_pairs n).card) := by
  rw [map_mul, map_prod, map_prod]
  calc (∏ a, v (β a)) * ∏ p ∈ strict_upper_triangle_pairs n, v (β p.1 - β p.2)
      ≤ (∏ _a : Fin n, M) * ∏ _p ∈ strict_upper_triangle_pairs n, c * M := by
        gcongr with a _ p _
        · exact hM a
        · exact (boolean_component_weight _ _).trans (by gcongr; exact max_le (hM _) (hM _))
    _ = c ^ (strict_upper_triangle_pairs n).card * M ^ (n + (strict_upper_triangle_pairs n).card) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add]
        ring

private lemma sup_absolute_value_scaled_power (v : AbsoluteValue L ℝ) (β : Fin n → L) (Q : L) (E : ℕ) (a₀ : Fin n)
    (h₀ : ∀ a, v (β a) ≤ v (β a₀)) :
    ⨆ a, v ((Q⁻¹ • β ^ E) a) = v (Q⁻¹ * β a₀ ^ E) := by
  have : Nonempty (Fin n) := ⟨a₀⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
    gcongr
    exact h₀ a
  · exact le_ciSup_of_le (Finite.bddAbove_range _) a₀ (by simp)

end valuation_subring_condition_valuation_module_main_theorems

section ramification_filtration

variable {L : Type} [Field L] [NumberField L]

private lemma logHeight_formula {n : ℕ} (y : Fin n → L) (a₀ : Fin n) (hy : ∀ a, y a ≠ 0) :
    logHeight y = ∑ w : InfinitePlace L, (w.mult : ℝ) * log (⨆ a, w (y a)) +
      ∑ᶠ v : FinitePlace L, log (⨆ a, v (y a)) := by
  have hy0 : y ≠ 0 := fun h => hy a₀ (by simp [h])
  have hinf : ∀ w : InfinitePlace L, 0 < ⨆ a, w (y a) := fun w =>
    lt_of_lt_of_le (InfinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => w (y a)) (Finite.bddAbove_range _) a₀)
  have hfin : ∀ v : FinitePlace L, 0 < ⨆ a, v (y a) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => v (y a)) (Finite.bddAbove_range _) a₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => (pow_pos (hinf w) _).ne')
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun w _ => (pow_pos (hinf w) _).ne', log_finprod hfin]
  simp only [Real.log_pow]

private lemma finite_place_log_value_height_bound_conjectures_2 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) :
    log (FinitePlace.mk v z) = -(valuation_log_at v z : ℝ) * local_height_weight v := by
  have hinv : FinitePlace.mk v z⁻¹ = (FinitePlace.mk v z)⁻¹ := by
    rw [FinitePlace.coe_apply, map_inv₀]; rfl
  rw [← Real.posLog_sub_posLog_inv, ← hinv, finite_place_log_formula_holds L v z hz,
    finite_place_log_formula_holds L v z⁻¹ (inv_ne_zero hz), valuation_of_inverse_is_negation L v z]
  push_cast
  rw [neg_neg]
  rcases le_total 0 (valuation_log_at v z : ℝ) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

private lemma uniformizer_weight_positive (v : HeightOneSpectrum (𝓞 L)) : 0 < local_height_weight v :=
  Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)

private lemma height_one_spectrum_power_mul (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) (e : ℕ) :
    valuation_log_at v (z ^ e) = e * valuation_log_at v z := by
  induction e with
  | zero => simp [valuation_log_at]
  | succ e ih => rw [pow_succ, valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ (pow_ne_zero _ hz) hz, ih]; push_cast; ring

end ramification_filtration

section Local

variable {L : Type} [Field L] [NumberField L] {n : ℕ}

private lemma finite_place_sup_bound_height_bound_conjectures_2 [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (h_comap_eq_2 : Q = (∏ a, β a) * ∏ p ∈ strict_upper_triangle_pairs n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (strict_upper_triangle_pairs n).card) (v : HeightOneSpectrum (𝓞 L)) :
    ∃ a₀, (∀ a, valuation_log_at v (β a₀) ≤ valuation_log_at v (β a)) ∧
      log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) =
        ((valuation_log_at v Q - E * valuation_log_at v (β a₀) : ℤ) : ℝ) * local_height_weight v ∧
      0 ≤ log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) := by
  set V := (FinitePlace.mk v).val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) :=
    sup_absolute_value_scaled_power V β Q E a₀ ha₀
  have hy : Q⁻¹ * β a₀ ^ E ≠ 0 := mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀))
  refine ⟨a₀, fun a => ?_, ?_, ?_⟩
  · have h := Real.log_le_log (FinitePlace.pos_iff.2 (hβ a)) (ha₀ a)
    change log (FinitePlace.mk v (β a)) ≤ log (FinitePlace.mk v (β a₀)) at h
    rw [finite_place_log_value_height_bound_conjectures_2 v (hβ a), finite_place_log_value_height_bound_conjectures_2 v (hβ a₀)] at h
    have h' : (valuation_log_at v (β a₀) : ℝ) ≤ valuation_log_at v (β a) := by nlinarith [uniformizer_weight_positive v]
    exact_mod_cast h'
  · rw [hsup]
    change log (FinitePlace.mk v (Q⁻¹ * β a₀ ^ E)) = _
    rw [finite_place_log_value_height_bound_conjectures_2 v hy, valuation_log_index_multiplicative_height_valuation_decomposition L v _ _ (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀)), valuation_of_inverse_is_negation L v Q,
      height_one_spectrum_power_mul v (hβ a₀)]
    push_cast
    ring
  · rw [hsup]
    have boolean_component_weight : ∀ s t : L, V (s - t) ≤ 1 * max (V s) (V t) := fun s t => by
      rw [one_mul, sub_eq_add_neg]
      have h := FinitePlace.add_le (FinitePlace.mk v) s (-t)
      simpa only [FinitePlace.coe_apply, map_neg_eq_map] using h
    have prime_le_pb := absolute_value_product_vandermonde_bound V zero_le_one boolean_component_weight β (V.nonneg _) ha₀
    rw [← h_comap_eq_2, one_pow, one_mul, ← hE] at prime_le_pb
    have q_pos_2 : 0 < V Q := V.pos hQ
    apply Real.log_nonneg
    rw [map_mul, map_inv₀, map_pow, inv_mul_eq_div, le_div_iff₀ q_pos_2, one_mul]
    exact prime_le_pb

omit [NumberField L] in
private lemma infinite_place_sup_lower_bound [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (h_comap_eq_2 : Q = (∏ a, β a) * ∏ p ∈ strict_upper_triangle_pairs n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (strict_upper_triangle_pairs n).card) (w : InfinitePlace L) :
    -((strict_upper_triangle_pairs n).card * log 2) ≤ log (⨆ a, w ((Q⁻¹ • β ^ E) a)) := by
  set V := w.val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, w ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) := sup_absolute_value_scaled_power V β Q E a₀ ha₀
  have boolean_component_weight : ∀ s t : L, V (s - t) ≤ 2 * max (V s) (V t) := fun s t => by
    rw [sub_eq_add_neg]
    have h := V.add_le s (-t)
    rw [V.map_neg] at h
    linarith [le_max_left (V s) (V t), le_max_right (V s) (V t)]
  have prime_le_pb := absolute_value_product_vandermonde_bound V zero_le_two boolean_component_weight β (V.nonneg _) ha₀
  rw [← h_comap_eq_2, ← hE] at prime_le_pb
  have q_pos_2 : 0 < V Q := V.pos hQ
  have hM : 0 < V (β a₀) := V.pos (hβ a₀)
  have nonvanishing_log_representation := Real.log_le_log q_pos_2 prime_le_pb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at nonvanishing_log_representation
  rw [hsup, map_mul, map_inv₀, map_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_pow]
  linarith

end Local

private lemma resultant_factorization_height_bound_conjectures_2 {L : Type} [Field L] {k : ℕ} (ρ : Fin (k + 1) → L) (x : L) :
    vandermonde_like_product ρ x = (∏ a, (x - cons_zero_extend ρ a)⁻¹) *
      ∏ p ∈ strict_upper_triangle_pairs (k + 2), ((x - cons_zero_extend ρ p.1)⁻¹ - (x - cons_zero_extend ρ p.2)⁻¹) := rfl

private lemma pair_count_identity (k : ℕ) : k + 2 + (strict_upper_triangle_pairs (k + 2)).card = (k + 3).choose 2 := by
  rw [strict_upper_triangle_pairs_card, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]

theorem sum_valuation_bound_conjecture_instance : sum_valuation_bound_conjecture := by
  intro L _ _ k ρ x T w hρ hx hw
  set β : Fin (k + 2) → L := fun a => (x - cons_zero_extend ρ a)⁻¹
  set Q := vandermonde_like_product ρ x
  set P := (strict_upper_triangle_pairs (k + 2)).card with h_p_def_2
  set E := k + 2 + P
  have hβ : ∀ a, β a ≠ 0 := fun a =>
    inv_ne_zero fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) h)
  have h_comap_eq_2 : Q = (∏ a, β a) * ∏ p ∈ strict_upper_triangle_pairs (k + 2), (β p.1 - β p.2) := resultant_factorization_height_bound_conjectures_2 ρ x
  have hQ : Q ≠ 0 := by
    rw [h_comap_eq_2]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hβ a)
      (Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_)
    exact (Finset.mem_filter.1 hp).2.ne (hρ.2 (sub_right_injective (inv_injective h)))
  set y : Fin (k + 2) → L := Q⁻¹ • β ^ E with h_y_def_2
  have hy : ∀ a, y a ≠ 0 := fun a => by
    simp only [y, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a))
  set D : HeightOneSpectrum (𝓞 L) → ℝ := fun v => log (⨆ a, FinitePlace.mk v (y a))
  have hH : logHeight y = E * log_height_of_inverses ρ x := by
    rw [h_y_def_2, logHeight_smul_eq_logHeight _ (inv_ne_zero hQ), logHeight_pow]
    rfl
  have hsum : logHeight y = ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) + ∑ᶠ v, D v := by
    rw [logHeight_formula y 0 hy]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => log (⨆ a, v (y a)))).symm
  have gauss_theta_result : -(P * log 2) * finrank ℚ L ≤
      ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (infinite_place_sup_lower_bound β hβ hQ h_comap_eq_2 rfl v) (Nat.cast_nonneg _)
  have hloc := fun v => finite_place_sup_bound_height_bound_conjectures_2 β hβ hQ h_comap_eq_2 (E := E) rfl v
  have hD0 : ∀ v, 0 ≤ D v := fun v => (hloc v).choose_spec.2.2
  have h_denominator_bound : ∀ v ∈ T, (w v : ℝ) * local_height_weight v ≤ D v := by
    intro v boolean_component_weight
    obtain ⟨a₀, exists_orthogonal_nilpotent_element, complex_sign_to_zmod2, -⟩ := hloc v
    have hwv := hw v boolean_component_weight (valuation_log_at v (β a₀)) exists_orthogonal_nilpotent_element
    rw [← pair_count_identity k] at hwv
    change log (⨆ a, FinitePlace.mk v (y a)) ≥ _
    rw [complex_sign_to_zmod2]
    refine mul_le_mul_of_nonneg_right ?_ (uniformizer_weight_positive v).le
    exact_mod_cast hwv
  have h_constructible : (Function.support D).Finite := by
    refine ((height_one_spectrum_main_finiteness L Q hQ).union
      (Set.finite_iUnion fun a => height_one_spectrum_main_finiteness L (β a) (hβ a))).subset fun v boolean_component_weight => ?_
    obtain ⟨a₀, -, complex_sign_to_zmod2, -⟩ := hloc v
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at hnot
    apply boolean_component_weight
    change log (⨆ a, FinitePlace.mk v (y a)) = 0
    rw [complex_sign_to_zmod2, hnot.1, hnot.2 a₀]
    simp
  have hT : ∑ᶠ v ∈ T, (w v : ℝ) * local_height_weight v ≤ ∑ᶠ v, D v := by
    rw [finsum_mem_def]
    refine finsum_le_finsum (h_constructible.subset fun v boolean_component_weight => ?_) h_constructible fun v => ?_
    · by_cases h_intro_47 : v ∈ T
      · rw [Function.mem_support, Set.indicator_of_mem h_intro_47] at boolean_component_weight
        have h0 : 0 ≤ (w v : ℝ) * local_height_weight v := mul_nonneg (Nat.cast_nonneg _) (uniformizer_weight_positive v).le
        exact ((lt_of_le_of_ne h0 (Ne.symm boolean_component_weight)).trans_le (h_denominator_bound v h_intro_47)).ne'
      · exact absurd (Set.indicator_of_notMem h_intro_47 _) boolean_component_weight
    · by_cases h_intro_47 : v ∈ T
      · rw [Set.indicator_of_mem h_intro_47]
        exact h_denominator_bound v h_intro_47
      · rw [Set.indicator_of_notMem h_intro_47]
        exact hD0 v
  have total_coeff_degree : ((k + 3).choose 2 : ℝ) = E := by rw [← pair_count_identity k]
  have hP : ((k + 2).choose 2 : ℝ) = P := by rw [h_p_def_2, strict_upper_triangle_pairs_card]
  rw [total_coeff_degree, hP]
  linarith

end bounded_height_framework.height_bound_conjectures
