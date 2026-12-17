import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace laurent_series_valuation

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def finite_laurent_sum_in_field {ι : Type} (z : F) (s : Finset ι) (e : ι → ℤ) (d : ι → k) : F :=
  ∑ j ∈ s, algebraMap k F (d j) * z ^ e j

private noncomputable def finite_laurent_series {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    LaurentSeries k :=
  ∑ j ∈ s, HahnSeries.single (e j) (d j)

private def vanishing_below_degree (n : ℤ) (x : LaurentSeries k) : Prop := ∀ i < n, x.coeff i = 0

section Laurent

private lemma finsum_laurent_coeff {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) (i : ℤ) :
    (finite_laurent_series s e d).coeff i = ∑ j ∈ s with e j = i, d j := by
  rw [finite_laurent_series, HahnSeries.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma finsum_leading_term_bound {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ}
    (h : ∀ j ∈ s, m ≤ e j) : vanishing_below_degree m (finite_laurent_series s e d) := by
  intro i hi
  rw [finsum_laurent_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have := h j hj.1
  omega

private lemma valuation_le_of_le {m n : ℤ} {x : LaurentSeries k} (hmn : m ≤ n) (h : vanishing_below_degree n x) :
    vanishing_below_degree m x := fun i hi => h i (lt_of_lt_of_le hi hmn)

private lemma valuation_add_laurent_series_valuation {n : ℤ} {x y : LaurentSeries k} (hx : vanishing_below_degree n x)
    (hy : vanishing_below_degree n y) : vanishing_below_degree n (x + y) := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

private lemma valuation_sub_laurent_series_valuation {n : ℤ} {x y : LaurentSeries k} (hx : vanishing_below_degree n x)
    (hy : vanishing_below_degree n y) : vanishing_below_degree n (x - y) := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

private lemma valuation_mul_laurent_series_valuation {m n : ℤ} {x y : LaurentSeries k} (hx : vanishing_below_degree m x)
    (hy : vanishing_below_degree n y) : vanishing_below_degree (m + n) (x * y) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  rw [HahnSeries.mem_support] at hp1 hp2
  have h1 : m ≤ p.1 := not_lt.1 fun h => hp1 (hx _ h)
  have h2 : n ≤ p.2 := not_lt.1 fun h => hp2 (hy _ h)
  omega

private lemma laurent_eq_of_valuation_diff {x y : LaurentSeries k} (h : ∀ N, vanishing_below_degree N (x - y)) : x = y := by
  ext i
  have := h (i + 1) i (lt_add_one i)
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at this

private lemma finsum_mul_finsum {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    finite_laurent_series s e d * finite_laurent_series t e' d' =
      finite_laurent_series (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [finite_laurent_series, Finset.sum_mul_sum, Finset.sum_product, HahnSeries.single_mul_single]

private lemma finsum_add_finsum {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    finite_laurent_series s e d + finite_laurent_series t e' d' =
      finite_laurent_series (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [finite_laurent_series, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

end Laurent

variable (P : valuation_subring_data_reduced_basis_valuation k F)

section l_function_analytic

private lemma valuation_alt_zero_maps_to_zero : P.to_fin_conversion 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
    rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  simp [valuation_subring_data_reduced_basis_valuation.to_fin_conversion, h0]

private lemma unit_is_nonzero {z : F} (hz : P.to_fin_conversion z = 1) : z ≠ 0 := by
  rintro rfl
  rw [valuation_alt_zero_maps_to_zero] at hz
  exact zero_ne_one hz

private lemma val_mono_valuation_algebraic_properties_3 {m n : ℤ} {a : F} (hmn : m ≤ n) (h : P.upper_tail_sup n a) : P.upper_tail_sup m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hmn h)

variable [alg_closed_char_zero_with_transcendental_ext k F]

private lemma height_one_valuation_one (hC : valuation_trivial_on_base_reduced_basis_valuation) : P.to_fin_conversion 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuation_int_pow_scales (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z : F} (hz : P.to_fin_conversion z = 1) (n : ℤ) :
    P.to_fin_conversion (z ^ n) = n := by
  have norm_nonneg_z := unit_is_nonzero P hz
  have logHeight_nat_bound : ∀ m : ℕ, P.to_fin_conversion (z ^ m) = m := by
    intro m
    induction m with
    | zero => simpa using height_one_valuation_one P hC
    | succ m ih =>
      rw [pow_succ, hM k F P _ _ (pow_ne_zero _ norm_nonneg_z) norm_nonneg_z, ih, hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using logHeight_nat_bound m
  · have h1 : z ^ (-(m : ℤ)) * z ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ norm_nonneg_z)]
    have h2 := hM k F P (z ^ (-(m : ℤ))) (z ^ m) (zpow_ne_zero _ norm_nonneg_z) (pow_ne_zero _ norm_nonneg_z)
    rw [h1, height_one_valuation_one P hC, logHeight_nat_bound] at h2
    omega

private lemma field_valuation_mul (hM : valuation_multiplicative_reduced_basis_valuation) {m n : ℤ} {a b : F} (ha : P.upper_tail_sup m a) (hb : P.upper_tail_sup n b) :
    P.upper_tail_sup (m + n) (a * b) := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases index_three : b = 0
  · exact Or.inl (by simp [index_three])
  right
  rw [hM k F P a b a0 index_three]
  have h1 := ha.resolve_left a0
  have h2 := hb.resolve_left index_three
  omega

private lemma valuation_algebra_map_laurent_series_valuation (hC : valuation_trivial_on_base_reduced_basis_valuation) (c : k) : P.upper_tail_sup 0 (algebraMap k F c) := by
  by_cases c0 : c = 0
  · exact Or.inl (by simp [c0])
  · exact Or.inr (hC k F P c c0).ge

private lemma valuation_pow_of_unit_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z : F} (hz : P.to_fin_conversion z = 1) (n : ℤ) :
    P.upper_tail_sup n (z ^ n) := by
  exact Or.inr (valuation_int_pow_scales P hM hC hz n).ge

private lemma valuation_sum_of_each_ge (hA : valuation_additive_reduced_basis_valuation) {ι : Type} {n : ℤ} (s : Finset ι) (x : ι → F)
    (h : ∀ j ∈ s, P.upper_tail_sup n (x j)) : P.upper_tail_sup n (∑ j ∈ s, x j) := by
  exact Finset.sum_induction x (P.upper_tail_sup n) (fun a b ha hb => hA k F P n a b ha hb) (Or.inl rfl) h

private lemma valuation_of_laur_series_partial_sum (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z : F} (hz : P.to_fin_conversion z = 1)
    {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ} (h : ∀ j ∈ s, m ≤ e j) :
    P.upper_tail_sup m (finite_laurent_sum_in_field z s e d) := by
  refine valuation_sum_of_each_ge P hA s _ fun j hj => ?_
  have := field_valuation_mul P hM (valuation_algebra_map_laurent_series_valuation P hC (d j)) (valuation_pow_of_unit_valuation P hM hC hz (e j))
  rw [zero_add] at this
  exact val_mono_valuation_algebraic_properties_3 P (h j hj) this

private lemma factor_out_power_of_valuation (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z : F} (hz : P.to_fin_conversion z = 1) {N : ℤ}
    {a : F} (ha : P.upper_tail_sup N a) : ∃ g, P.upper_tail_sup 0 g ∧ a = z ^ N * g := by
  have norm_nonneg_z := unit_is_nonzero P hz
  refine ⟨z ^ (-N) * a, ?_, ?_⟩
  · have := field_valuation_mul P hM (valuation_pow_of_unit_valuation P hM hC hz (-N)) ha
    rwa [neg_add_cancel] at this
  · rw [← mul_assoc, ← zpow_add₀ norm_nonneg_z, add_neg_cancel, zpow_zero, one_mul]

end l_function_analytic

private lemma product_of_partial_sums {z : F} (hz : z ≠ 0) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (e : ι → ℤ) (e' : κ → ℤ) (d : ι → k) (d' : κ → k) :
    finite_laurent_sum_in_field z s e d * finite_laurent_sum_in_field z t e' d' =
      finite_laurent_sum_in_field z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [finite_laurent_sum_in_field, Finset.sum_mul_sum, Finset.sum_product, map_mul, zpow_add₀ hz]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma sum_of_partial_sums (z : F) {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    finite_laurent_sum_in_field z s e d + finite_laurent_sum_in_field z t e' d' =
      finite_laurent_sum_in_field z (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [finite_laurent_sum_in_field, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

private lemma coeff_of_trunc_eq_coeff_map (z f : F) (i : ℤ) : (P.transition_sum_vanishes z f).coeff i = P.basis_enum z i f := by
  have h : (Function.support fun i => P.basis_enum z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.to_fin_conversion f, fun i hi => ?_⟩).isPWO
    by_contra hlt
    exact hi (by simp [valuation_subring_data_reduced_basis_valuation.basis_enum, not_le.1 hlt])
  unfold valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes
  simp only [h, ↓reduceDIte]

private lemma truncation_preserves_valuation_bound (z f : F) : vanishing_below_degree (P.to_fin_conversion f) (P.transition_sum_vanishes z f) := by
  intro i hi
  rw [coeff_of_trunc_eq_coeff_map]
  simp [valuation_subring_data_reduced_basis_valuation.basis_enum, hi]

variable [alg_closed_char_zero_with_transcendental_ext k F]

private lemma coeff_of_approximated_series (hU : partial_sum_coefficient_recovery) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z : F}
    (hz : P.to_fin_conversion z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F} {N : ℤ}
    (h : P.upper_tail_sup N (f - finite_laurent_sum_in_field z s e d)) (i : ℤ) (hi : i < N) :
    P.basis_enum z i f = ∑ j ∈ s with e j = i, d j := by
  obtain ⟨m0, hm0⟩ := (s.image e).bddBelow
  have h_q_ne_zero_6 : ∀ j ∈ s, m0 ≤ e j := fun j hj =>
    hm0 (Finset.mem_coe.2 (Finset.mem_image_of_mem e hj))
  obtain ⟨c, hc⟩ : ∃ c : ℤ → k, ∀ i, c i = ∑ j ∈ s with e j = i, d j := ⟨_, fun _ => rfl⟩
  have hsplit : finite_laurent_sum_in_field z s e d = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) +
      ∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j := by
    rw [finite_laurent_sum_in_field, ← Finset.sum_filter_add_sum_filter_not s (fun j => e j < N)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun j => e j < N))
      (t := Finset.Ico (min N m0) N) (g := e) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hc, map_sum, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
      · exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [(Finset.mem_filter.1 hj).2]
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]
      exact ⟨le_trans (min_le_right _ _) (h_q_ne_zero_6 j hj.1), hj.2⟩
  have h_prod_bound : P.upper_tail_sup N (∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j) := by
    refine valuation_sum_of_each_ge P hA _ _ fun j hj => ?_
    have := field_valuation_mul P hM (valuation_algebra_map_laurent_series_valuation P hC (d j)) (valuation_pow_of_unit_valuation P hM hC hz (e j))
    rw [zero_add] at this
    exact val_mono_valuation_algebraic_properties_3 P (not_lt.1 (Finset.mem_filter.1 hj).2) this
  obtain ⟨g, hg, h_estimate_2⟩ := factor_out_power_of_valuation P hM hC hz (hA k F P N _ _ h h_prod_bound)
  have hfeq : f = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) + z ^ N * g := by
    rw [← h_estimate_2, hsplit]
    ring
  obtain ⟨ideal_restriction_norm_bound, hmid⟩ := hU k F P z f g (min N m0) N c hz hg (min_le_left _ _) hfeq
  rw [← hc]
  by_cases hasFDeriv_im_of_hasDerivAt : i < min N m0
  · rw [ideal_restriction_norm_bound i hasFDeriv_im_of_hasDerivAt, hc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := h_q_ne_zero_6 j (Finset.mem_filter.1 hj).1
    have h2 := (Finset.mem_filter.1 hj).2
    have h3 : min N m0 ≤ m0 := min_le_right _ _
    omega
  · exact hmid i (Finset.mem_Ico.2 ⟨not_lt.1 hasFDeriv_im_of_hasDerivAt, hi⟩)

private lemma truncation_of_approximation_error (hU : partial_sum_coefficient_recovery) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    {z : F} (hz : P.to_fin_conversion z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F}
    {N : ℤ} (h : P.upper_tail_sup N (f - finite_laurent_sum_in_field z s e d)) :
    vanishing_below_degree N (P.transition_sum_vanishes z f - finite_laurent_series s e d) := by
  intro i hi
  rw [HahnSeries.coeff_sub, coeff_of_trunc_eq_coeff_map, finsum_laurent_coeff, coeff_of_approximated_series P hU hM hA hC hz h i hi,
    sub_self]

private lemma truncation_of_partial_sum (hU : partial_sum_coefficient_recovery) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z : F}
    (hz : P.to_fin_conversion z = 1) {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    P.transition_sum_vanishes z (finite_laurent_sum_in_field z s e d) = finite_laurent_series s e d := by
  refine laurent_eq_of_valuation_diff fun N => truncation_of_approximation_error P hU hM hA hC hz ?_
  rw [sub_self]
  exact Or.inl rfl

private lemma existence_of_partial_sum_approximation (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation) {z : F} (hz : P.to_fin_conversion z = 1)
    (f : F) (N : ℤ) : ∃ (s : Finset ℕ) (e : ℕ → ℤ) (d : ℕ → k),
      (∀ j ∈ s, P.to_fin_conversion f ≤ e j) ∧ P.upper_tail_sup N (f - finite_laurent_sum_in_field z s e d) := by
  have norm_nonneg_z := unit_is_nonzero P hz
  have key : ∀ n : ℕ, P.upper_tail_sup 0 (P.reduced_power z f n) ∧
      f - finite_laurent_sum_in_field z (Finset.range n) (fun j => P.to_fin_conversion f + j) (fun j => P.val (P.reduced_power z f j)) =
        z ^ (P.to_fin_conversion f + n) * P.reduced_power z f n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P.upper_tail_sup 0 (f * z ^ (-P.to_fin_conversion f))
        by_cases pair_zero_eq_encode_decode_state : f = 0
        · exact Or.inl (by simp [pair_zero_eq_encode_decode_state])
        · have := field_valuation_mul P hM (Or.inr le_rfl : P.upper_tail_sup (P.to_fin_conversion f) f) (valuation_pow_of_unit_valuation P hM hC hz (-P.to_fin_conversion f))
          rwa [add_neg_cancel] at this
      · simp only [finite_laurent_sum_in_field, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero]
        show f = z ^ P.to_fin_conversion f * (f * z ^ (-P.to_fin_conversion f))
        rw [mul_comm, mul_assoc, ← zpow_add₀ norm_nonneg_z, neg_add_cancel, zpow_zero, mul_one]
    | succ n ih =>
      obtain ⟨hr, heq⟩ := ih
      refine ⟨?_, ?_⟩
      · show P.upper_tail_sup 0 ((P.reduced_power z f n - algebraMap k F (P.val (P.reduced_power z f n))) / z)
        rw [div_eq_mul_inv, ← zpow_neg_one]
        have := field_valuation_mul P hM (hV k F P _ hr) (valuation_pow_of_unit_valuation P hM hC hz (-1))
        rwa [add_neg_cancel] at this
      · have hs : finite_laurent_sum_in_field z (Finset.range (n + 1)) (fun j => P.to_fin_conversion f + j)
            (fun j => P.val (P.reduced_power z f j)) =
            finite_laurent_sum_in_field z (Finset.range n) (fun j => P.to_fin_conversion f + j) (fun j => P.val (P.reduced_power z f j)) +
              algebraMap k F (P.val (P.reduced_power z f n)) * z ^ (P.to_fin_conversion f + n) := by
          simp only [finite_laurent_sum_in_field, Finset.sum_range_succ]
        rw [hs, ← sub_sub, heq]
        show _ = z ^ (P.to_fin_conversion f + ((n + 1 : ℕ) : ℤ)) *
          ((P.reduced_power z f n - algebraMap k F (P.val (P.reduced_power z f n))) / z)
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ norm_nonneg_z]
        field_simp
  refine ⟨Finset.range (N - P.to_fin_conversion f).toNat, fun j => P.to_fin_conversion f + j, fun j => P.val (P.reduced_power z f j),
    fun j _ => by dsimp only; omega, ?_⟩
  obtain ⟨hr, heq⟩ := key (N - P.to_fin_conversion f).toNat
  rw [heq]
  have := field_valuation_mul P hM (valuation_pow_of_unit_valuation P hM hC hz (P.to_fin_conversion f + (N - P.to_fin_conversion f).toNat)) hr
  rw [add_zero] at this
  exact val_mono_valuation_algebraic_properties_3 P (by omega) this

private lemma truncation_is_additive (hU : partial_sum_coefficient_recovery) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hV : valuation_residue_approximation) {z : F} (hz : P.to_fin_conversion z = 1) (f g : F) :
    P.transition_sum_vanishes z (f + g) = P.transition_sum_vanishes z f + P.transition_sum_vanishes z g := by
  refine laurent_eq_of_valuation_diff fun N => ?_
  obtain ⟨s, e, d, -, hf⟩ := existence_of_partial_sum_approximation P hM hC hV hz f N
  obtain ⟨t, e', d', -, hg⟩ := existence_of_partial_sum_approximation P hM hC hV hz g N
  have hfg : P.upper_tail_sup N (f + g - finite_laurent_sum_in_field z (s.disjSum t) (Sum.elim e e') (Sum.elim d d')) := by
    rw [← sum_of_partial_sums]
    have := hA k F P N _ _ hf hg
    rwa [show f - finite_laurent_sum_in_field z s e d + (g - finite_laurent_sum_in_field z t e' d') =
      f + g - (finite_laurent_sum_in_field z s e d + finite_laurent_sum_in_field z t e' d') by ring] at this
  have h3 := truncation_of_approximation_error P hU hM hA hC hz hfg
  rw [← finsum_add_finsum] at h3
  have key : ∀ A B C S T : LaurentSeries k,
      A - (B + C) = (A - (S + T)) - ((B - S) + (C - T)) := by
    intros
    ring
  rw [key _ _ _ (finite_laurent_series s e d) (finite_laurent_series t e' d')]
  exact valuation_sub_laurent_series_valuation h3 (valuation_add_laurent_series_valuation (truncation_of_approximation_error P hU hM hA hC hz hf)
    (truncation_of_approximation_error P hU hM hA hC hz hg))

private lemma truncation_is_multiplicative (hU : partial_sum_coefficient_recovery) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hV : valuation_residue_approximation) {z : F} (hz : P.to_fin_conversion z = 1) (f g : F) :
    P.transition_sum_vanishes z (f * g) = P.transition_sum_vanishes z f * P.transition_sum_vanishes z g := by
  refine laurent_eq_of_valuation_diff fun N => ?_
  have norm_nonneg_z := unit_is_nonzero P hz
  obtain ⟨s, e, d, orthogonal_bracket_yields_scalar, hf⟩ := existence_of_partial_sum_approximation P hM hC hV hz f (N - min (P.to_fin_conversion f) (P.to_fin_conversion g))
  obtain ⟨t, e', d', -, hg⟩ := existence_of_partial_sum_approximation P hM hC hV hz g (N - min (P.to_fin_conversion f) (P.to_fin_conversion g))
  have hfg : P.upper_tail_sup N (f * g -
      finite_laurent_sum_in_field z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2)) := by
    rw [← product_of_partial_sums norm_nonneg_z]
    have e1 := val_mono_valuation_algebraic_properties_3 P (show N ≤ N - min (P.to_fin_conversion f) (P.to_fin_conversion g) + P.to_fin_conversion g by omega) (field_valuation_mul P hM hf (Or.inr le_rfl : P.upper_tail_sup (P.to_fin_conversion g) g))
    have e2 := val_mono_valuation_algebraic_properties_3 P (show N ≤ P.to_fin_conversion f + (N - min (P.to_fin_conversion f) (P.to_fin_conversion g)) by omega) (field_valuation_mul P hM (valuation_of_laur_series_partial_sum P hM hA hC hz d orthogonal_bracket_yields_scalar) hg)
    have := hA k F P N _ _ e1 e2
    rwa [show (f - finite_laurent_sum_in_field z s e d) * g + finite_laurent_sum_in_field z s e d * (g - finite_laurent_sum_in_field z t e' d') =
      f * g - finite_laurent_sum_in_field z s e d * finite_laurent_sum_in_field z t e' d' by ring] at this
  have h3 := truncation_of_approximation_error P hU hM hA hC hz hfg
  rw [← finsum_mul_finsum] at h3
  have h1 := valuation_le_of_le (show N ≤ N - min (P.to_fin_conversion f) (P.to_fin_conversion g) + P.to_fin_conversion g by omega)
    (valuation_mul_laurent_series_valuation (truncation_of_approximation_error P hU hM hA hC hz hf) (truncation_preserves_valuation_bound P z g))
  have h2 := valuation_le_of_le (show N ≤ P.to_fin_conversion f + (N - min (P.to_fin_conversion f) (P.to_fin_conversion g)) by omega)
    (valuation_mul_laurent_series_valuation (finsum_leading_term_bound d orthogonal_bracket_yields_scalar) (truncation_of_approximation_error P hU hM hA hC hz hg))
  have key : ∀ A B C S T : LaurentSeries k,
      A - B * C = (A - S * T) - ((B - S) * C + S * (C - T)) := by
    intros
    ring
  rw [key _ _ _ (finite_laurent_series s e d) (finite_laurent_series t e' d')]
  exact valuation_sub_laurent_series_valuation h3 (valuation_add_laurent_series_valuation h1 h2)

private lemma truncation_of_algebra_map (hU : partial_sum_coefficient_recovery) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    {z : F} (hz : P.to_fin_conversion z = 1) (c : k) :
    P.transition_sum_vanishes z (algebraMap k F c) = algebraMap k (LaurentSeries k) c := by
  have h := truncation_of_partial_sum P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 0) (fun _ => c)
  simp only [finite_laurent_sum_in_field, finite_laurent_series, Finset.sum_singleton, zpow_zero, mul_one] at h
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

private lemma truncation_of_z_is_single (hU : partial_sum_coefficient_recovery) (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    {z : F} (hz : P.to_fin_conversion z = 1) : P.transition_sum_vanishes z z = HahnSeries.single (1 : ℤ) (1 : k) := by
  have h := truncation_of_partial_sum P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 1) (fun _ => (1 : k))
  simpa [finite_laurent_sum_in_field, finite_laurent_series] using h

end laurent_series_valuation

open laurent_series_valuation in
theorem opaque_implication_chain_6 : implication_chain_eight_props := by
  intro _ hU hM hA hC _ hV k F _ _ _ _ P z hz
  refine ⟨{ toFun := P.transition_sum_vanishes z
            map_one' := ?_
            map_mul' := truncation_is_multiplicative P hU hM hA hC hV hz
            map_zero' := ?_
            map_add' := truncation_is_additive P hU hM hA hC hV hz
            commutes' := truncation_of_algebra_map P hU hM hA hC hz }, fun _ => rfl,
    truncation_of_z_is_single P hU hM hA hC hz⟩
  · simpa using truncation_of_algebra_map P hU hM hA hC hz 1
  · simpa using truncation_of_algebra_map P hU hM hA hC hz 0

end bounded_height_framework.reduced_basis_valuation
