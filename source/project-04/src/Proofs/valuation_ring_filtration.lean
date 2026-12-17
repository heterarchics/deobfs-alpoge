import Proofs.kaehler_rank_formula

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField Module

namespace valuation_ring_filtration

def fractional_ideal_submodule (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (P : ValuationSubring L) (π : L)
    (n : ℕ) : Submodule k L where
  carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
    f * (if O = P then π ^ n else 1) ∈ O}
  add_mem' := by
    intro a b ha hb O hO
    simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
  zero_mem' := by
    intro O _
    simp
  smul_mem' := by
    intro c f hf O hO
    simp only [Algebra.smul_def, mul_assoc]
    exact O.mul_mem _ _ (hO c) (hf O hO)

def uniform_random_variable {L : Type} [Field L] (P : ValuationSubring L) (π : L) : Prop :=
  π ≠ 0 ∧ P.valuation π < 1 ∧ ∀ f : L, f ≠ 0 → ∃ n : ℤ, P.valuation (f * π ^ n) = 1

theorem integral_closure_trivial {k L : Type} [Field k] [Field L] [Algebra k L] (hC : transcendental_extension_class_derivation_conductor_valuation k L) (f : L)
    (hf : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → f ∈ O) :
    ∃ c : k, algebraMap k L c = f := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  have hnot : f ∉ (integralClosure k L).toSubring := by
    intro hmem
    have hint : IsIntegral k f := hmem
    obtain ⟨c, hc⟩ := hC.2 f hint.isAlgebraic
    exact kernel_nonzero c hc
  obtain ⟨V, h_vars_subset, h_f_property⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  refine h_f_property (hf V fun c => h_vars_subset ?_)
  show algebraMap k L c ∈ (integralClosure k L).toSubring
  exact isIntegral_algebraMap

theorem aeval_in_valuation_ring {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht : t ∈ P)
    (p : k[X]) : aeval t p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)

theorem valuation_of_base_field_element {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {c : k} (hc : c ≠ 0) :
    P.valuation (algebraMap k L c) = 1 := by
  have h1 := (P.valuation_le_one_iff _).2 (hk c)
  have h2 := (P.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : 0 < P.valuation (algebraMap k L c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem valuation_of_aeval_unit {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : p.coeff 0 ≠ 0) :
    P.valuation (aeval t p) = 1 := by
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := p)
  have hsplit : aeval t p = algebraMap k L (p.coeff 0) + t * aeval t r := by
    have e : p = C (p.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [e]
    simp
  have htP : t ∈ P := (P.valuation_le_one_iff _).1 ht.le
  have hr1 : P.valuation (aeval t r) ≤ 1 :=
    (P.valuation_le_one_iff _).2 (aeval_in_valuation_ring P hk htP r)
  have hlt : P.valuation (t * aeval t r) < P.valuation (algebraMap k L (p.coeff 0)) := by
    rw [valuation_of_base_field_element P hk hp, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans_lt ht
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, valuation_of_base_field_element P hk hp]

theorem valuation_of_aeval_power {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : aeval t p ≠ 0) :
    ∃ n : ℕ, P.valuation (aeval t p) = P.valuation t ^ n := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  generalize rootMultiplicity 0 p = n at hq
  refine ⟨n, ?_⟩
  have zero_character_bounded_denominator : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [X_dvd_iff] using h
  rw [hq]
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero]
  rw [valuation_of_aeval_unit P hk ht q zero_character_bounded_denominator, mul_one]

theorem valuation_rational_function_relation {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (a : L) (ha : a ∈ k⟮t⟯) (ha0 : a ≠ 0) :
    ∃ m n : ℕ, P.valuation a * P.valuation t ^ m = P.valuation t ^ n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  have hs : aeval t s ≠ 0 := by intro h; apply ha0; rw [h, div_zero]
  have hr : aeval t r ≠ 0 := by intro h; apply ha0; rw [h, zero_div]
  obtain ⟨m, hm⟩ := valuation_of_aeval_power P hk ht s hs
  obtain ⟨n, hn⟩ := valuation_of_aeval_power P hk ht r hr
  refine ⟨m, n, ?_⟩
  rw [← hm, ← hn, ← map_mul, div_mul_cancel₀ _ hs]

theorem distinct_valuation_sum_nonzero_valuation_ring_filtration {L : Type} [Field L] (P : ValuationSubring L) {ι : Type}
    [Fintype ι] (y : ι → L) (hy : ∃ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i ≠ 0 → y j ≠ 0 → P.valuation (y i) ≠ P.valuation (y j)) :
    ∑ i, y i ≠ 0 := by
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hyi : y i ≠ 0 := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hpos : 0 < P.valuation (y i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyi)
  have hlt : P.valuation (∑ j ∈ Finset.univ.erase i, y j) < P.valuation (y i) := by
    apply Valuation.map_sum_lt _ hpos.ne'
    intro j hj
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i (Finset.ne_of_mem_erase hj) h hyi)
  intro h
  have e := Valuation.map_add_eq_of_lt_left P.valuation hlt
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), h, map_zero] at e
  exact hyi ((Valuation.zero_iff _).1 e.symm)

theorem valuation_pigeonhole_for_finite_extension {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (x : Fin (finrank k⟮t⟯ L + 1) → L)
    (hx : ∀ i, x i ≠ 0) : ∃ i j, i ≠ j ∧ ∃ m n : ℕ,
      P.valuation (x i) * P.valuation t ^ m = P.valuation (x j) * P.valuation t ^ n := by
  by_contra hcon
  push Not at hcon
  set v := P.valuation with fatou_component
  have hli : LinearIndependent k⟮t⟯ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    apply distinct_valuation_sum_nonzero_valuation_ring_filtration P (fun i => (g i : L) * x i)
    · obtain ⟨i, hi⟩ := kernel_nonzero
      exact ⟨i, mul_ne_zero (by simpa using hi) (hx i)⟩
    · intro i j hij hyi h_rxj_in_o heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hyi
      have h_gj_eq_zero : (g j : L) ≠ 0 := left_ne_zero_of_mul h_rxj_in_o
      obtain ⟨det_of_composed_matrix, upper_triangular_forces_zero_column, hi⟩ := valuation_rational_function_relation P hk ht _ (g i).2 hgi
      obtain ⟨three_p_pow_j_pos, excluded_index, hj⟩ := valuation_rational_function_relation P hk ht _ (g j).2 h_gj_eq_zero
      rw [map_mul, map_mul] at heq
      apply hcon i j hij (upper_triangular_forces_zero_column + three_p_pow_j_pos) (excluded_index + det_of_composed_matrix)
      calc v (x i) * v t ^ (upper_triangular_forces_zero_column + three_p_pow_j_pos)
          = v (x i) * (v (g i : L) * v t ^ det_of_composed_matrix) * v t ^ three_p_pow_j_pos := by rw [hi, pow_add, mul_assoc]
        _ = (v (g i : L) * v (x i)) * (v t ^ det_of_composed_matrix * v t ^ three_p_pow_j_pos) := by ac_rfl
        _ = (v (g j : L) * v (x j)) * (v t ^ det_of_composed_matrix * v t ^ three_p_pow_j_pos) := by rw [heq]
        _ = v (x j) * (v (g j : L) * v t ^ three_p_pow_j_pos) * v t ^ det_of_composed_matrix := by ac_rfl
        _ = v (x j) * v t ^ (excluded_index + det_of_composed_matrix) := by rw [hj, pow_add, mul_assoc]
    · exact hg
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem ordered_group_power_inequality {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (h_gamma_bound_4 : γ ≤ 1) (ha : γ ≤ a) (hb1 : b < 1) {m n : ℕ} (hmn : m < n) :
    b * γ ^ n < a * γ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hd : γ ^ (d + 1) ≤ γ := by
    calc γ ^ (d + 1) = γ ^ d * γ := pow_succ _ _
      _ ≤ 1 * γ := mul_le_mul_left (pow_le_one' h_gamma_bound_4 d) γ
      _ = γ := one_mul γ
  have h1 : b * γ ^ (d + 1) < a := by
    calc b * γ ^ (d + 1) < 1 * γ ^ (d + 1) := mul_lt_mul_of_pos_right hb1 (pow_pos hγ _)
      _ = γ ^ (d + 1) := one_mul _
      _ ≤ a := hd.trans ha
  rw [show m + d + 1 = (d + 1) + m by omega, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (pow_pos hγ m)

theorem ordered_group_power_cancellation {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) (imaginary_part_inequality : a < 1) (hb1 : b < 1) {m n : ℕ}
    (h : a * γ ^ m = b * γ ^ n) : a = b := by
  have h_gamma_bound_4 : γ ≤ 1 := ha.trans imaginary_part_inequality.le
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (ne_of_gt (ordered_group_power_inequality hγ h_gamma_bound_4 ha hb1 hmn))
  · exact mul_right_cancel₀ (pow_ne_zero _ hγ.ne') h
  · exact absurd h (ne_of_lt (ordered_group_power_inequality hγ h_gamma_bound_4 hb imaginary_part_inequality hmn))

theorem ordered_group_power_bound {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ c : Γ}
    (hγ : 0 < γ) (h_gamma_bound_4 : γ ≤ 1) (hc : 0 < c) (hc1 : c < 1) {i j m n : ℕ} (hij : i < j)
    (h : c ^ i * γ ^ m = c ^ j * γ ^ n) : ∃ N : ℕ, γ ^ N ≤ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h' : γ ^ m = c ^ (d + 1) * γ ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero i hc.ne')
    rw [h, show i + d + 1 = i + (d + 1) by omega, pow_add, mul_assoc]
  have hle : γ ^ m ≤ c * γ ^ n := by
    rw [h']
    have hcd : c ^ (d + 1) ≤ c := by
      calc c ^ (d + 1) = c ^ d * c := pow_succ _ _
        _ ≤ 1 * c := mul_le_mul_left (pow_le_one' hc1.le d) c
        _ = c := one_mul c
    exact mul_le_mul_left hcd _
  rcases le_or_gt n m with hnm | hnm
  · refine ⟨m - n, ?_⟩
    have e : γ ^ m = γ ^ (m - n) * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [e] at hle
    exact le_of_mul_le_mul_right hle (pow_pos hγ n)
  · exfalso
    have h1 : c * γ ^ n < γ ^ n := by
      calc c * γ ^ n < 1 * γ ^ n := mul_lt_mul_of_pos_right hc1 (pow_pos hγ n)
        _ = γ ^ n := one_mul _
    have h2 : γ ^ n ≤ γ ^ m := pow_le_pow_right_of_le_one' h_gamma_bound_4 hnm.le
    exact absurd (hle.trans_lt h1) (not_lt.2 h2)

theorem valuation_power_bound_for_finite_extension {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (height_of_finite_family_nonneg : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (f : L) (rational_in_zmultiples_implies_zero : f ≠ 0)
    (hf : P.valuation f < 1) : ∃ N : ℕ, P.valuation t ^ N ≤ P.valuation f := by
  obtain ⟨i, j, hij, m, n, h⟩ :=
    valuation_pigeonhole_for_finite_extension P hk ht (fun i => f ^ (i : ℕ)) (fun i => pow_ne_zero _ rational_in_zmultiples_implies_zero)
  simp only [map_pow] at h
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg)
  have hc : 0 < P.valuation f := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 rational_in_zmultiples_implies_zero)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · exact ordered_group_power_bound hγ ht.le hc hf hlt h
  · exact ordered_group_power_bound hγ ht.le hc hf hlt h.symm

theorem valuation_group_finite_below_one {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (height_of_finite_family_nonneg : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] :
    {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have homogeneous_submodule_as_span : ∀ i : ℕ, ∃ f : L, P.valuation f = (e i : P.ValueGroup) := fun i => by
    obtain ⟨f, hf, -⟩ := (e i).2
    exact ⟨f, hf⟩
  choose f hf using homogeneous_submodule_as_span
  have hmem : ∀ i, P.valuation t ≤ P.valuation (f i) ∧ P.valuation (f i) < 1 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := (e i).2
    rw [hf]
    exact ⟨h1, h2⟩
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg)
  have kernel_nonzero : ∀ i, f i ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).1 (hγ.trans_le (hmem i).1).ne'
  obtain ⟨i, j, hij, m, n, h⟩ :=
    valuation_pigeonhole_for_finite_extension P hk ht (fun i => f (i : ℕ)) (fun i => kernel_nonzero i)
  apply hij
  apply Fin.val_injective
  apply e.injective
  apply Subtype.ext
  rw [← hf, ← hf]
  exact ordered_group_power_cancellation hγ (hmem i).1 (hmem j).1 (hmem i).2 (hmem j).2 h

theorem valuation_pi_power_bound_valuation_ring_filtration {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hfin : {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite)
    (pi_ne_zero_2 : 0 < P.valuation π) (h_level_bound_2 : P.valuation π < 1) :
    ∃ M : ℕ, P.valuation π ^ M ≤ P.valuation t := by
  by_contra hcon
  push Not at hcon
  have hanti := pow_right_strictAnti₀ pi_ne_zero_2 h_level_bound_2
  apply Set.infinite_range_of_injective (f := fun M : ℕ => P.valuation π ^ (M + 1))
    (hanti.injective.comp (add_left_injective 1))
  apply hfin.subset
  rintro _ ⟨M, rfl⟩
  refine ⟨π ^ (M + 1), map_pow _ _ _, (hcon _).le, ?_⟩
  have := hanti (Nat.succ_pos M)
  simpa using this

theorem valuation_pi_maximal_power_characterization {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (pi_t_ne_zero : P.valuation t ≤ P.valuation π) (pi_ne_zero_2 : 0 < P.valuation π)
    (hmax : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π) (K : ℕ) :
    ∀ f : L, P.valuation π ^ K ≤ P.valuation f → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
  induction K with
  | zero =>
    intro f h1 h2
    rw [pow_zero] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ K ih =>
    intro f hK hf1
    by_cases hfπ : P.valuation π ≤ P.valuation f
    · exact ⟨1, by rw [pow_one]; exact le_antisymm (hmax f (pi_t_ne_zero.trans hfπ) hf1) hfπ⟩
    · push Not at hfπ
      have aeval_ne_zero_3 : π ≠ 0 := (Valuation.ne_zero_iff _).1 pi_ne_zero_2.ne'
      obtain ⟨n, hn⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ pi_ne_zero_2, ← pow_succ]; exact hK)
        (by rw [map_div₀, div_lt_one₀ pi_ne_zero_2]; exact hfπ)
      refine ⟨n + 1, ?_⟩
      have e : f = f / π * π := (div_mul_cancel₀ f aeval_ne_zero_3).symm
      rw [e, map_mul, hn, pow_succ]

theorem exists_transcendental_element_finite_extension {k L : Type} [Field k] [Field L] [Algebra k L]
    (hC : transcendental_extension_class_derivation_conductor_valuation k L) (P : ValuationSubring L) (hP : P ∈ morphism_group k L) :
    ∃ t : L, t ≠ 0 ∧ P.valuation t < 1 ∧ FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨s, hs, hfin⟩, -⟩ := hC
  obtain ⟨hk, hres⟩ := hP
  by_cases hsP : s ∈ P
  · obtain ⟨c, hc⟩ := hres s hsP
    refine ⟨s - algebraMap k L c, ?_, hc, ?_⟩
    · intro h
      apply hs
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap c
    · have e : k⟮s - algebraMap k L c⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2
            (sub_mem (mem_adjoin_simple_self k s) (IntermediateField.algebraMap_mem _ c))
        · apply adjoin_simple_le_iff.2
          have := add_mem (mem_adjoin_simple_self k (s - algebraMap k L c))
            (IntermediateField.algebraMap_mem k⟮s - algebraMap k L c⟯ c)
          simpa using this
      rw [e]
      exact hfin
  · have hs0 : s ≠ 0 := fun h => hsP (h ▸ P.zero_mem)
    refine ⟨s⁻¹, inv_ne_zero hs0, ?_, ?_⟩
    · have : 1 < P.valuation s := by
        rw [← not_le, P.valuation_le_one_iff]
        exact hsP
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ this
    · have e : k⟮s⁻¹⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k s))
        · apply adjoin_simple_le_iff.2
          simpa using inv_mem (mem_adjoin_simple_self k s⁻¹)
      rw [e]
      exact hfin

theorem exists_special_valuation_element {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : transcendental_extension_class_derivation_conductor_valuation k L) (P : ValuationSubring L) (hP : P ∈ morphism_group k L) : ∃ π : L, uniform_random_variable P π := by
  obtain ⟨t, height_of_finite_family_nonneg, ht, hfin⟩ := exists_transcendental_element_finite_extension hC P hP
  have hk : ∀ c : k, algebraMap k L c ∈ P := hP.1
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg)
  obtain ⟨a, ⟨π, h_poly_forall, pi_t_ne_zero, h_level_bound_2⟩, hmax⟩ := Set.exists_max_image _ id
    (valuation_group_finite_below_one P hk height_of_finite_family_nonneg ht) ⟨P.valuation t, t, rfl, le_rfl, ht⟩
  subst h_poly_forall
  have pi_ne_zero_2 : 0 < P.valuation π := hγ.trans_le pi_t_ne_zero
  have h_log_product_bound : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π := fun f h1 h2 => hmax _ ⟨f, rfl, h1, h2⟩
  obtain ⟨M, hM⟩ := valuation_pi_power_bound_valuation_ring_filtration P (valuation_group_finite_below_one P hk height_of_finite_family_nonneg ht) pi_ne_zero_2 h_level_bound_2
  have ideal_restriction_norm_bound : ∀ f : L, f ≠ 0 → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
    intro f rational_in_zmultiples_implies_zero hf1
    obtain ⟨N, hN⟩ := valuation_power_bound_for_finite_extension P hk height_of_finite_family_nonneg ht f rational_in_zmultiples_implies_zero hf1
    apply valuation_pi_maximal_power_characterization P pi_t_ne_zero pi_ne_zero_2 h_log_product_bound (M * N) f _ hf1
    calc P.valuation π ^ (M * N) = (P.valuation π ^ M) ^ N := pow_mul _ _ _
      _ ≤ P.valuation t ^ N := pow_le_pow_left' hM N
      _ ≤ P.valuation f := hN
  refine ⟨π, (Valuation.ne_zero_iff _).1 pi_ne_zero_2.ne', h_level_bound_2, ?_⟩
  intro f rational_in_zmultiples_implies_zero
  rcases lt_trichotomy (P.valuation f) 1 with h | h | h
  · obtain ⟨n, hn⟩ := ideal_restriction_norm_bound f rational_in_zmultiples_implies_zero h
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ pi_ne_zero_2.ne')]
  · exact ⟨0, by rw [zpow_zero, mul_one, h]⟩
  · have hf' : P.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, hn⟩ := ideal_restriction_norm_bound f⁻¹ (inv_ne_zero rational_in_zmultiples_implies_zero) hf'
    refine ⟨n, ?_⟩
    rw [map_inv₀] at hn
    rw [map_mul, map_zpow₀, zpow_natCast, ← hn, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 rational_in_zmultiples_implies_zero)]

theorem transcendental_implies_finite_dimensional_valuation_ring_filtration {k L : Type} [Field k] [Field L] [Algebra k L] (hC : transcendental_extension_class_derivation_conductor_valuation k L) (t : L)
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨t0, height_of_finite_family_nonneg, hfin⟩, -⟩ := hC
  have : Algebra.IsAlgebraic k⟮t0⟯ L := Algebra.IsAlgebraic.of_finite k⟮t0⟯ L
  have halg : IsAlgebraic k⟮t⟯ t0 :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton height_of_finite_family_nonneg ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let field_extension := IntermediateField.restrictScalars k k⟮t⟯⟮t0⟯
  let restrict_scalars_2 := IntermediateField.restrictScalars k k⟮t0⟯⟮t⟯
  let : Algebra k⟮t⟯ field_extension := k⟮t⟯⟮t0⟯.algebra
  let : Module k⟮t⟯ field_extension := Algebra.toModule
  let : SMul k⟮t⟯ field_extension := Algebra.toSMul
  let : Algebra k⟮t0⟯ restrict_scalars_2 := k⟮t0⟯⟮t⟯.algebra
  let : Module k⟮t0⟯ restrict_scalars_2 := Algebra.toModule
  let : SMul k⟮t0⟯ restrict_scalars_2 := Algebra.toSMul
  have : FiniteDimensional k⟮t⟯ field_extension :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional field_extension L := by
    unfold field_extension
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮t0⟯ restrict_scalars_2 L := isScalarTower_mid' k⟮t0⟯⟮t⟯
    exact .right k⟮t0⟯ restrict_scalars_2 L
  have : IsScalarTower k⟮t⟯ field_extension L := isScalarTower_mid' k⟮t⟯⟮t0⟯
  exact .trans k⟮t⟯ field_extension L

theorem valuation_integral_closure_characterization {k L : Type} [Field k] [Field L] [Algebra k L] (t f : L) :
    (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → t ∈ O → f ∈ O) ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := by
  have h := iInf_valuationSubring_superset (K := L) (s := Set.range (algebraMap k L) ∪ {t})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have key : f ∈ (integralClosure (Algebra.adjoin k {t}).toSubring L).toSubring ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := Iff.rfl
  rw [← key, ← h, Subring.mem_iInf]
  constructor
  · rintro hf ⟨V, hV⟩
    exact hf V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  · intro hf O hk ht
    refine hf ⟨O, ?_⟩
    rintro x (⟨c, rfl⟩ | hx)
    · exact hk c
    · rw [Set.mem_singleton_iff.mp hx]
      exact ht

theorem common_denominator_for_finite_family_valuation_ring_filtration {k L : Type} [Field k] [Field L] [Algebra k L] (t : L) {ι : Type}
    [Fintype ι] (g : ι → k⟮t⟯) :
    ∃ D : k[X], aeval t D ≠ 0 ∧ ∀ l, ∃ P : k[X], aeval t P = (g l : L) * aeval t D := by
  classical
  have h1 : ∀ l, ∃ P Q : k[X], aeval t Q ≠ 0 ∧ (g l : L) = aeval t P / aeval t Q := by
    intro l
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g l : L)).1 (g l).2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs]
      simp
    · exact ⟨r, s, hs, hrs⟩
  choose P Q hQ hPQ using h1
  refine ⟨∏ l, Q l, ?_, fun l => ⟨P l * ∏ l' ∈ Finset.univ.erase l, Q l', ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hQ l
  · rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ l), hPQ l]
    simp only [map_mul, map_prod]
    field_simp [hQ l]

theorem independent_set_rank_bound {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : transcendental_extension_class_derivation_conductor_valuation k L) (t : L) (ht : Transcendental k t) (n m : ℕ) (s : Fin m → L)
    (hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {t}) L)
    (hind : ∀ c : Fin m → k,
      (∑ i, c i • s i) * (t ^ n)⁻¹ ∈ integralClosure (Algebra.adjoin k {t}) L → c = 0) :
    m ≤ n * finrank k⟮t⟯ L := by
  classical
  set S := integralClosure (Algebra.adjoin k {t}) L with hS
  have height_of_finite_family_nonneg : t ≠ 0 := ht.ne_zero
  have hinj : Function.Injective (aeval (R := k) t) := transcendental_iff_injective.mp ht
  letI : Algebra k[X] L := (aeval (R := k) t).toRingHom.toAlgebra
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (p : k[X]) (x : L), p • x = aeval t p * x := fun p x => Algebra.smul_def p x
  have : Module.IsTorsionFree k[X] L := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rw [aeval_homogeneous_scaling_span_integrality_transcendence] at h
    rcases mul_eq_zero.mp h with h | h
    · left
      exact hinj (by simpa using h)
    · right
      exact h
  have hA : ∀ p : k[X], aeval t p ∈ S := fun p =>
    (mem_integralClosure_iff _ _).2
      (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := L)
        (x := ⟨aeval t p, Polynomial.aeval_mem_adjoin_singleton k t⟩))
  set M : Submodule k[X] L := Submodule.span k[X] (Set.range s) with hM
  have bounded_lie_approx : ∀ x ∈ M, x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hs i
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [aeval_homogeneous_scaling_span_integrality_transcendence]
      exact S.mul_mem (hA a) hx
  have : Module.Finite k[X] M := Module.Finite.span_of_finite _ (Set.finite_range s)
  have : Module.Free k[X] M := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis k[X] M with hb
  have : FiniteDimensional k⟮t⟯ L := transcendental_implies_finite_dimensional_valuation_ring_filtration hC t ht
  have hr : Fintype.card (Module.Free.ChooseBasisIndex k[X] M) ≤ finrank k⟮t⟯ L := by
    apply LinearIndependent.fintype_card_le_finrank (b := fun l => ((b l : M) : L))
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    obtain ⟨D, hD, hP⟩ := common_denominator_for_finite_family_valuation_ring_filtration t g
    choose P hP using hP
    have h0 : ∑ l, P l • b l = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, aeval_homogeneous_scaling_span_integrality_transcendence, hP, ZeroMemClass.coe_zero]
      have := congrArg (fun z => aeval t D * z) hg
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Algebra.smul_def]
      change (g l' : L) * aeval t D * (b l' : L) = aeval t D * ((g l' : L) * (b l' : L))
      ring
    have hPl := Fintype.linearIndependent_iff.mp b.linearIndependent P h0 l
    have := hP l
    rw [hPl, map_zero] at this
    exact Subtype.ext ((mul_eq_zero.mp this.symm).resolve_right hD)
  have hmem : ∀ i, s i ∈ M := fun i => Submodule.subset_span ⟨i, rfl⟩
  let v : Fin m → (Module.Free.ChooseBasisIndex k[X] M × Fin n → k) := fun i det_valuation =>
    (b.repr ⟨s i, hmem i⟩ det_valuation.1).coeff det_valuation.2
  have fatou_component : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c = 0 := by
      apply hind c
      set x : M := ∑ i, (C (c i)) • (⟨s i, hmem i⟩ : M) with hx
      have hxL : (x : L) = ∑ i, c i • s i := by
        simp only [hx, Submodule.coe_sum, Submodule.coe_smul, aeval_homogeneous_scaling_span_integrality_transcendence, aeval_C, Algebra.smul_def]
      have co_intertwining : ∀ l, ∀ j < n, (b.repr x l).coeff j = 0 := by
        intro l j hj
        have := congrFun hc (l, ⟨j, hj⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
        rw [← this, hx, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          smul_eq_mul, finsetSum_coeff, coeff_C_mul]
      have h_forall_k_j : ∀ l, X ^ n ∣ b.repr x l := fun l => X_pow_dvd_iff.2 (co_intertwining l)
      choose q hq using h_forall_k_j
      have hxy : x = (X ^ n : k[X]) • ∑ l, q l • b l := by
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hq l, mul_smul]
      rw [← hxL, hxy, Submodule.coe_smul, aeval_homogeneous_scaling_span_integrality_transcendence, map_pow, aeval_X, mul_comm,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n height_of_finite_family_nonneg), one_mul]
      exact bounded_lie_approx _ (Submodule.coe_mem _)
    intro i
    rw [hc0]
    rfl
  have hm := fatou_component.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hm
  calc m ≤ Fintype.card (Module.Free.ChooseBasisIndex k[X] M) * n := hm
    _ ≤ finrank k⟮t⟯ L * n := Nat.mul_le_mul_right n hr
    _ = n * finrank k⟮t⟯ L := Nat.mul_comm _ _

theorem valuation_subring_prime_ideal {L S : Type} [Field L] [CommRing S] [Algebra S L]
    (O : ValuationSubring L) (hO : ∀ s : S, algebraMap S L s ∈ O) :
    ∃ Q : Ideal S, Q.IsPrime ∧ ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1 := by
  let φ : S →+* O := (algebraMap S L).codRestrict O hO
  refine ⟨Ideal.comap φ (IsLocalRing.maximalIdeal O), inferInstance, fun s => ?_⟩
  rw [Ideal.mem_comap]
  exact ValuationSubring.valuation_lt_one_iff O (φ s)

theorem dedekind_domain_localization_element {S : Type} [CommRing S] [IsDedekindDomain S] (Q : Ideal S)
    [hQ : Q.IsMaximal] (c d : S) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ z, z ∉ Q ∧ ∃ s, z * c = d * s ∨ (z * d = c * s ∧ s ∈ Q) := by
  have hc' : Ideal.span {c} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hc
  have hd' : Ideal.span {d} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hd
  obtain ⟨is_special_element_def, height_sum_bound_3, norm_inv_two_complex_le_one⟩ := Ideal.eq_prime_pow_mul_coprime hc' Q
  obtain ⟨nonvanishing_evaluation_set, matrix_j_def, modular_difference_expression_derivative⟩ := Ideal.eq_prime_pow_mul_coprime hd' Q
  generalize Multiset.count Q _ = γ at norm_inv_two_complex_le_one
  generalize Multiset.count Q _ = δ at modular_difference_expression_derivative
  have house_bound_by_sup_embeddings : ∀ J : Ideal S, Q ⊔ J = ⊤ → ¬ J ≤ Q := fun J left_kernel_of_one_minus_eps hle =>
    hQ.ne_top (by rw [← left_kernel_of_one_minus_eps, sup_eq_left.mpr hle])
  rcases le_or_gt δ γ with h | h
  · obtain ⟨z, hzJ, h_eventually_eq_2⟩ := SetLike.not_le_iff_exists.mp (house_bound_by_sup_embeddings nonvanishing_evaluation_set matrix_j_def)
    have h_not_mem_2 : c ∈ Q ^ δ := by
      have : c ∈ Ideal.span {c} := Ideal.mem_span_singleton_self c
      rw [norm_inv_two_complex_le_one] at this
      have h1 : c ∈ Q ^ γ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have coeff_complex_height_bound : z * c ∈ Ideal.span {d} := by
      rw [modular_difference_expression_derivative, mul_comm (Q ^ δ)]
      exact Ideal.mul_mem_mul hzJ h_not_mem_2
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp coeff_complex_height_bound
    exact ⟨z, h_eventually_eq_2, s, Or.inl (by rw [← hs]; ring)⟩
  · obtain ⟨z, hzJ, h_eventually_eq_2⟩ := SetLike.not_le_iff_exists.mp (house_bound_by_sup_embeddings is_special_element_def height_sum_bound_3)
    have hdmem : d ∈ Q ^ (γ + 1) := by
      have : d ∈ Ideal.span {d} := Ideal.mem_span_singleton_self d
      rw [modular_difference_expression_derivative] at this
      have h1 : d ∈ Q ^ δ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have h_extra_56 : z * d ∈ Ideal.span {c} * Q := by
      have e : Ideal.span {c} * Q = is_special_element_def * Q ^ (γ + 1) := by rw [norm_inv_two_complex_le_one]; ring
      rw [e]
      exact Ideal.mul_mem_mul hzJ hdmem
    obtain ⟨s, h_s_q_le_eta, hs⟩ := Ideal.mem_span_singleton_mul.mp h_extra_56
    exact ⟨z, h_eventually_eq_2, s, Or.inr ⟨hs.symm, h_s_q_le_eta⟩⟩

theorem valuation_subring_order_from_maximal_ideal {L S : Type} [Field L] [CommRing S] [IsDedekindDomain S]
    [Algebra S L] [IsFractionRing S L] (O P : ValuationSubring L) (Q : Ideal S) [Q.IsMaximal]
    (hO : ∀ s : S, algebraMap S L s ∈ O) (hP : ∀ s : S, algebraMap S L s ∈ P)
    (poly_unit_derivative : ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1)
    (hQP : ∀ s, s ∈ Q ↔ P.valuation (algebraMap S L s) < 1) : O ≤ P := by
  intro x hx
  by_contra hxP
  have hx0 : x ≠ 0 := fun h => hxP (h ▸ P.zero_mem)
  have h_y_exists_6 : P.valuation x⁻¹ < 1 := by
    have hle : P.valuation x⁻¹ ≤ 1 :=
      (P.valuation_le_one_iff _).mpr ((P.mem_or_inv_mem x).resolve_left hxP)
    refine lt_of_le_of_ne hle fun h => hxP ((P.valuation_le_one_iff x).mp ?_)
    rw [map_inv₀, inv_eq_one] at h
    exact h.le
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective S x⁻¹
  have moller_character_formula : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have h_one_le_d0 : algebraMap S L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have h_c0_ne_zero : algebraMap S L c ≠ 0 := by
    intro h
    rw [h, zero_div] at hcd
    exact hx0 (inv_eq_zero.mp hcd.symm)
  have hc0 : c ≠ 0 := fun h => h_c0_ne_zero (by rw [h, map_zero])
  obtain ⟨z, h_eventually_eq_2, s, hs⟩ := dedekind_domain_localization_element Q c d hc0 moller_character_formula
  have h_xj_in_o : O.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (hO z)) (not_lt.mp fun h => h_eventually_eq_2 ((poly_unit_derivative z).mpr h))
  have element_in_b : P.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((P.valuation_le_one_iff _).mpr (hP z)) (not_lt.mp fun h => h_eventually_eq_2 ((hQP z).mpr h))
  have h_z_ne_zero_2 : algebraMap S L z ≠ 0 := fun h => by rw [h, map_zero] at h_xj_in_o; exact zero_ne_one h_xj_in_o
  rcases hs with hs | ⟨hs, h_s_q_le_eta⟩
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hs' : algebraMap S L s = algebraMap S L z * x⁻¹ := by
      rw [← hcd, mul_div_assoc', eq_div_iff h_one_le_d0]
      linear_combination -hm
    have hsP : P.valuation (algebraMap S L s) < 1 := by
      rw [hs', map_mul, element_in_b, one_mul]
      exact h_y_exists_6
    have h_remainder_7 := (poly_unit_derivative s).mp ((hQP s).mpr hsP)
    have h_key_input : O.valuation x⁻¹ < 1 := by
      have e : x⁻¹ = algebraMap S L s * (algebraMap S L z)⁻¹ := by
        rw [hs']
        field_simp
      rw [e, map_mul, map_inv₀, h_xj_in_o, inv_one, mul_one]
      exact h_remainder_7
    have h_x_ne_zero : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
    have hlt : O.valuation x * O.valuation x⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h_x_ne_zero) h_key_input
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one] at hlt
    exact lt_irrefl _ hlt
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hx' : x = algebraMap S L s * (algebraMap S L z)⁻¹ := by
      have e : x = algebraMap S L d / algebraMap S L c := by rw [← inv_div, hcd, inv_inv]
      rw [e, ← div_eq_mul_inv, div_eq_div_iff h_c0_ne_zero h_z_ne_zero_2]
      linear_combination hm
    have h_valuation_lt_one_2 : P.valuation x < 1 := by
      rw [hx', map_mul, map_inv₀, element_in_b, inv_one, mul_one]
      exact (hQP s).mp h_s_q_le_eta
    exact hxP ((P.valuation_le_one_iff x).mp h_valuation_lt_one_2.le)

theorem exists_unit_valuation_one_with_divisibility {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : transcendental_extension_class_derivation_conductor_valuation k L) (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L) (hπ : uniform_random_variable P π)
    (n : ℕ) : ∃ u ∈ integralClosure (Algebra.adjoin k {π}) L, P.valuation u = 1 ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → π ∈ O →
        u * (π ^ n)⁻¹ ∈ O := by
  have h_degree_bound_14 := hP.1
  have h_log_norm_eq : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hD : ∀ f, f ∈ integralClosure (Algebra.adjoin k {π}) L → ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf O hk pi_in_ring => (valuation_integral_closure_characterization π f).mpr hf O hk pi_in_ring
  have pi_t_ne_zero : Transcendental k π := by
    intro halg
    have hmem : π⁻¹ ∈ integralClosure (Algebra.adjoin k {π}) L :=
      halg.inv.isIntegral.tower_top
    have h1 := (P.valuation_le_one_iff _).mpr (hD _ hmem P h_degree_bound_14 h_log_norm_eq)
    have h2 : P.valuation π * P.valuation π⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one] at h2
    exact lt_irrefl _ h2
  have : FiniteDimensional k⟮π⟯ L := transcendental_implies_finite_dimensional_valuation_ring_filtration hC π pi_t_ne_zero
  have : IsPrincipalIdealRing (Algebra.adjoin k {π}) := by
    have hinj : Function.Injective (Polynomial.aeval (R := k) π) :=
      transcendental_iff_injective.mp pi_t_ne_zero
    let e := (AlgEquiv.ofInjective (Polynomial.aeval (R := k) π) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k π).symm)
    exact IsPrincipalIdealRing.of_surjective (e : k[X] →+* Algebra.adjoin k {π}) e.surjective
  have : IsDedekindDomain (Algebra.adjoin k {π}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable k⟮π⟯ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k
    ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin
    k ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1
    k ({π} : Set L) L
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {π}) L) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {π}) k⟮π⟯ L
  have : IsFractionRing (integralClosure (Algebra.adjoin k {π}) L) L :=
    integralClosure.isFractionRing_of_finite_extension k⟮π⟯ L
  have comap_witness : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      ∀ s : integralClosure (Algebra.adjoin k {π}) L,
        algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s ∈ O :=
    fun O hk h s => hD s s.2 O hk h
  have h_normalized_blowup : π ∈ integralClosure (Algebra.adjoin k {π}) L :=
    (valuation_integral_closure_characterization π π).mp (fun O _ h => h)
  let π' : integralClosure (Algebra.adjoin k {π}) L := ⟨π, h_normalized_blowup⟩
  obtain ⟨polynomial_decomposition_bounded_height_finiteness, w_valuation_result, hQP⟩ := valuation_subring_prime_ideal P (comap_witness P h_degree_bound_14 h_log_norm_eq)
  have h_pi_decomp : π' ∈ polynomial_decomposition_bounded_height_finiteness := (hQP π').mpr hπ.2.1
  have pi_ne_zero_4 : π' ≠ 0 := fun h => hπ.1 (congrArg Subtype.val h)
  have h_is_maximal_2 : polynomial_decomposition_bounded_height_finiteness.IsMaximal := w_valuation_result.isMaximal (fun h => pi_ne_zero_4 (by
    rw [h] at h_pi_decomp
    exact (Submodule.mem_bot _).mp h_pi_decomp))
  have hI : Ideal.span {π' ^ n} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ pi_ne_zero_4
  obtain ⟨J, left_kernel_of_one_minus_eps, hIJ⟩ := Ideal.eq_prime_pow_mul_coprime hI polynomial_decomposition_bounded_height_finiteness
  generalize Multiset.count polynomial_decomposition_bounded_height_finiteness _ = a at hIJ
  have hbound_2 : ¬ J ≤ polynomial_decomposition_bounded_height_finiteness := fun hle => h_is_maximal_2.ne_top (by rw [← left_kernel_of_one_minus_eps, sup_eq_left.mpr hle])
  obtain ⟨u, u_in_recurrence, u_q_eq_n_plus_one⟩ := SetLike.not_le_iff_exists.mp hbound_2
  refine ⟨(u : L), u.2, ?_, ?_⟩
  · exact le_antisymm ((P.valuation_le_one_iff _).mpr (comap_witness P h_degree_bound_14 h_log_norm_eq u))
      (not_lt.mp fun h => u_q_eq_n_plus_one ((hQP u).mpr h))
  · intro O intro_hypothesis h_intro_var_25 pi_in_ring
    obtain ⟨h_mem_erase_2, h_prime_ideal, poly_unit_derivative⟩ := valuation_subring_prime_ideal O (comap_witness O intro_hypothesis pi_in_ring)
    have kernel_nonzero : ¬ polynomial_decomposition_bounded_height_finiteness ^ a ≤ h_mem_erase_2 := by
      intro hle
      have h1 : polynomial_decomposition_bounded_height_finiteness ≤ h_mem_erase_2 := h_prime_ideal.le_of_pow_le hle
      have h2 : h_mem_erase_2 ≠ ⊤ := fun h => by
        have h_coeff_eq_10 := (poly_unit_derivative 1).mp (h ▸ Submodule.mem_top)
        rw [map_one, map_one] at h_coeff_eq_10
        exact lt_irrefl _ h_coeff_eq_10
      have h3 : polynomial_decomposition_bounded_height_finiteness = h_mem_erase_2 := h_is_maximal_2.eq_of_le h2 h1
      have h_decomp_iff : ∀ s, s ∈ polynomial_decomposition_bounded_height_finiteness ↔
          O.valuation (algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s) < 1 := by
        rw [h3]
        exact poly_unit_derivative
      exact h_intro_var_25 (le_antisymm
        (valuation_subring_order_from_maximal_ideal O P polynomial_decomposition_bounded_height_finiteness (comap_witness O intro_hypothesis pi_in_ring) (comap_witness P h_degree_bound_14 h_log_norm_eq) h_decomp_iff hQP)
        (valuation_subring_order_from_maximal_ideal P O polynomial_decomposition_bounded_height_finiteness (comap_witness P h_degree_bound_14 h_log_norm_eq) (comap_witness O intro_hypothesis pi_in_ring) hQP h_decomp_iff))
    obtain ⟨q, hqa, h_mem_2⟩ := SetLike.not_le_iff_exists.mp kernel_nonzero
    have h_exists_u : u * q ∈ Ideal.span {π' ^ n} := by
      rw [hIJ, mul_comm]
      exact Ideal.mul_mem_mul u_in_recurrence hqa
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h_exists_u
    have integral_valued_implies_bounded_denominator : O.valuation (q : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (comap_witness O intro_hypothesis pi_in_ring q))
        (not_lt.mp fun h => h_mem_2 ((poly_unit_derivative q).mpr h))
    have zero_character_bounded_denominator : (q : L) ≠ 0 := fun h => by rw [h, map_zero] at integral_valued_implies_bounded_denominator; exact zero_ne_one integral_valued_implies_bounded_denominator
    have hs' : (s : L) * π ^ n = (u : L) * (q : L) := by
      have h := congrArg Subtype.val hs
      simpa using h
    have heq : (u : L) * (π ^ n)⁻¹ = (s : L) * (q : L)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hπ.1) zero_character_bounded_denominator]
      linear_combination -hs'
    rw [heq]
    apply (O.valuation_le_one_iff _).mp
    rw [map_mul, map_inv₀, integral_valued_implies_bounded_denominator, inv_one, mul_one]
    exact (O.valuation_le_one_iff _).mpr (comap_witness O intro_hypothesis pi_in_ring s)

theorem valuation_lt_one_div_uniformizer_in_ring {L : Type} [Field L] {P : ValuationSubring L} {π : L}
    (hπ : uniform_random_variable P π) {x : L} (hx : P.valuation x < 1) : x * π⁻¹ ∈ P := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨m, hm⟩ := hπ.2.2 x hx0
  rcases m with j | j
  · exfalso
    have h1 : P.valuation (π ^ j) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' hπ.2.1.le j
    have h2 : P.valuation (x * π ^ (Int.ofNat j)) < 1 := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hx
    rw [hm] at h2
    exact lt_irrefl _ h2
  · have pi_ne_zero_2 : π ≠ 0 := hπ.1
    have e : x * π⁻¹ = (x * π ^ Int.negSucc j) * π ^ j := by
      rw [zpow_negSucc]
      field_simp
      ring
    rw [e]
    refine P.mul_mem _ _ ?_ (P.pow_mem ?_ j)
    · exact (P.valuation_le_one_iff _).mp hm.le
    · exact (P.valuation_le_one_iff _).mp hπ.2.1.le

theorem mem_iff_characterization {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} (hP : ∀ c : k, algebraMap k L c ∈ P) (π : L) (n : ℕ) (f : L) :
    f ∈ fractional_ideal_submodule k P π n ↔ (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P →
      f ∈ O) ∧ f * π ^ n ∈ P := by
  constructor
  · intro hf
    refine ⟨fun O hO h_intro_var_25 => ?_, ?_⟩
    · have := hf O hO
      rwa [ite_eq_right h_intro_var_25, mul_one] at this
    · have := hf P hP
      rwa [ite_eq_left rfl] at this
  · rintro ⟨h1, h2⟩ O hO
    by_cases h_intro_var_25 : O = P
    · subst h_intro_var_25
      rwa [ite_eq_left rfl]
    · rw [ite_eq_right h_intro_var_25, mul_one]
      exact h1 O hO h_intro_var_25

theorem zero_le_span_one {k L : Type} [Field k] [Field L] [Algebra k L] (hC : transcendental_extension_class_derivation_conductor_valuation k L)
    (P : ValuationSubring L) (π : L) : fractional_ideal_submodule k P π 0 ≤ k ∙ (1 : L) := by
  intro f hf
  obtain ⟨c, hc⟩ := integral_closure_trivial hC f (fun O hO => by
    have := hf O hO
    simpa using this)
  rw [Submodule.mem_span_singleton]
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

theorem succ_le_join {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L) (hπ : uniform_random_variable P π) (n : ℕ) :
    ∃ f₀ : L, fractional_ideal_submodule k P π (n + 1) ≤ fractional_ideal_submodule k P π n ⊔ k ∙ f₀ := by
  by_cases h : ∃ f₀ ∈ fractional_ideal_submodule k P π (n + 1), f₀ ∉ fractional_ideal_submodule k P π n
  swap
  · push Not at h
    exact ⟨0, fun g hg => Submodule.mem_sup_left (h g hg)⟩
  obtain ⟨f₀, hf₀, hf₀'⟩ := h
  refine ⟨f₀, fun g hg => ?_⟩
  have pi_ne_zero_2 : π ≠ 0 := hπ.1
  rw [mem_iff_characterization hP.1] at hf₀ hf₀' hg
  have hn : f₀ * π ^ n ∉ P := fun h => hf₀' ⟨hf₀.1, h⟩
  set u := f₀ * π ^ (n + 1) with hu
  have hvu : P.valuation u = 1 := by
    rcases lt_or_eq_of_le ((P.valuation_le_one_iff _).mpr hf₀.2) with hlt | heq
    · exfalso
      apply hn
      have := valuation_lt_one_div_uniformizer_in_ring hπ hlt
      convert this using 1
      rw [hu]
      field_simp
      ring
    · exact heq
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvu
    exact zero_ne_one hvu
  have rational_in_zmultiples_implies_zero : f₀ ≠ 0 := by
    intro h0
    apply hu0
    rw [hu, h0, zero_mul]
  have hy : g * π ^ (n + 1) * u⁻¹ ∈ P := by
    rw [← P.valuation_le_one_iff, map_mul, map_inv₀, hvu, inv_one, mul_one,
      P.valuation_le_one_iff]
    exact hg.2
  obtain ⟨c, hc⟩ := hP.2 _ hy
  have hmem : g - c • f₀ ∈ fractional_ideal_submodule k P π n := by
    rw [mem_iff_characterization hP.1]
    refine ⟨fun O hO h_intro_var_25 => ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact O.sub_mem (hg.1 O hO h_intro_var_25) (O.mul_mem _ _ (hO c) (hf₀.1 O hO h_intro_var_25))
    · have e1 : (g - c • f₀) * π ^ (n + 1) =
          (g * π ^ (n + 1) * u⁻¹ - algebraMap k L c) * u := by
        rw [Algebra.smul_def]
        field_simp
        ring
      have hlt : P.valuation ((g - c • f₀) * π ^ (n + 1)) < 1 := by
        rw [e1, map_mul, hvu, mul_one]
        exact hc
      have := valuation_lt_one_div_uniformizer_in_ring hπ hlt
      convert this using 1
      field_simp
      ring
  have : g = (g - c • f₀) + c • f₀ := by abel
  rw [this]
  exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f₀))

theorem finite_dimensional_bounded_growth {k L : Type} [Field k] [Field L] [Algebra k L] (hC : transcendental_extension_class_derivation_conductor_valuation k L)
    (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L) (hπ : uniform_random_variable P π) :
    finrank k (fractional_ideal_submodule k P π 0) ≤ 1 ∧ ∀ n : ℕ, FiniteDimensional k (fractional_ideal_submodule k P π n) ∧
      finrank k (fractional_ideal_submodule k P π (n + 1)) ≤ finrank k (fractional_ideal_submodule k P π n) + 1 := by
  have hfin : ∀ n : ℕ, FiniteDimensional k (fractional_ideal_submodule k P π n) := by
    intro n
    induction n with
    | zero => exact Submodule.finiteDimensional_of_le (zero_le_span_one hC P π)
    | succ n ih =>
      obtain ⟨f₀, hf₀⟩ := succ_le_join P hP π hπ n
      have := Submodule.finiteDimensional_sup (fractional_ideal_submodule k P π n) (k ∙ f₀)
      exact Submodule.finiteDimensional_of_le hf₀
  refine ⟨?_, fun n => ⟨hfin n, ?_⟩⟩
  · calc finrank k (fractional_ideal_submodule k P π 0) ≤ finrank k (k ∙ (1 : L)) :=
          Submodule.finrank_mono (zero_le_span_one hC P π)
      _ ≤ 1 := by
          have := finrank_span_le_card (R := k) ({(1 : L)} : Set L)
          simpa using this
  · obtain ⟨f₀, hf₀⟩ := succ_le_join P hP π hπ n
    have := hfin n
    have := Submodule.finiteDimensional_sup (fractional_ideal_submodule k P π n) (k ∙ f₀)
    calc finrank k (fractional_ideal_submodule k P π (n + 1)) ≤ finrank k ↥(fractional_ideal_submodule k P π n ⊔ k ∙ f₀) :=
          Submodule.finrank_mono hf₀
      _ ≤ finrank k (fractional_ideal_submodule k P π n) + finrank k (k ∙ f₀) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank k (fractional_ideal_submodule k P π n) + 1 := by
          have := finrank_span_le_card (R := k) ({f₀} : Set L)
          simp at this
          omega

theorem uniformizer_inverse_not_in_ring {L : Type} [Field L] (P : ValuationSubring L) (π : L)
    (hπ : uniform_random_variable P π) : π⁻¹ ∉ P := by
  intro h
  have h1 : P.valuation π⁻¹ ≤ 1 := (P.valuation_le_one_iff _).mpr h
  have h2 : P.valuation π * P.valuation π⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one]
  have h3 : P.valuation π * P.valuation π⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
  exact (ne_of_lt h3) h2

theorem polynomial_coefficients_vanishing {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) (π : L) (h_log_norm_eq : π ∈ P)
    (hπi : π⁻¹ ∉ P) : ∀ (m : ℕ) (b : ℕ → k),
      (∑ i ∈ Finset.range m, algebraMap k L (b i) * π ^ i) * (π ^ m)⁻¹ ∈ P →
        ∀ i < m, b i = 0 := by
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    exact hπi (by simp)
  intro m
  induction m with
  | zero => intro b _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro b hb
    rw [Finset.sum_range_succ'] at hb
    have hY : ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ (i + 1) =
        π * ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hY] at hb
    set Y := ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i with h_y_def_4
    set X := (π * Y + algebraMap k L (b 0) * π ^ 0) * (π ^ (m + 1))⁻¹ with h_ratio_quantity_eq
    have evals_vanish : Y ∈ P :=
      P.sum_mem fun i _ => P.mul_mem _ _ (hk _) (P.pow_mem h_log_norm_eq i)
    have hXe : algebraMap k L (b 0) = π * (X * π ^ m - Y) := by
      rw [h_ratio_quantity_eq]
      field_simp
      ring
    have corollary_Q : b 0 = 0 := by
      by_contra h0
      apply hπi
      have hc : algebraMap k L (b 0) ≠ 0 := (map_ne_zero (algebraMap k L)).mpr h0
      have morphism_evaluation_at_points : X * π ^ m - Y ≠ 0 := by
        intro morphism_evaluation_at_points
        rw [morphism_evaluation_at_points, mul_zero] at hXe
        exact hc hXe
      have e : π⁻¹ = algebraMap k L (b 0)⁻¹ * (X * π ^ m - Y) := by
        rw [map_inv₀, hXe, mul_inv, mul_assoc, inv_mul_cancel₀ morphism_evaluation_at_points, mul_one]
      rw [e]
      exact P.mul_mem _ _ (hk _) (P.sub_mem (P.mul_mem _ _ hb (P.pow_mem h_log_norm_eq m)) evals_vanish)
    have hb' : Y * (π ^ m)⁻¹ ∈ P := by
      have e : Y * (π ^ m)⁻¹ = X := by
        rw [h_ratio_quantity_eq, corollary_Q, map_zero, zero_mul, add_zero, pow_succ]
        field_simp
      rw [e]
      exact hb
    intro i hi
    cases i with
    | zero => exact corollary_Q
    | succ i => exact ih (fun j => b (j + 1)) hb' i (by omega)

theorem exists_submodule_valuation_characterization {k L : Type} [Field k] [Field L] [Algebra k L] (π : L) (m : ℕ) :
    ∃ V : Submodule k L, ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O :=
  ⟨{ carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O}
     add_mem' := by
       intro a b ha hb O hO
       simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
     zero_mem' := by
       intro O _
       simp
     smul_mem' := by
       intro c f hf O hO
       simp only [Algebra.smul_def, mul_assoc]
       exact O.mul_mem _ _ (hO c) (hf O hO) }, fun _ => Iff.rfl⟩

theorem transcendental_filtration_dimension_bound {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : transcendental_extension_class_derivation_conductor_valuation k L) (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L)
    (hπ : uniform_random_variable P π) (pred_trace : Transcendental k π) (n : ℕ) (V : Submodule k L)
    (hV : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ n) ∈ O)
    (hfin : FiniteDimensional k V) :
    finrank k V + n ≤ finrank k (fractional_ideal_submodule k P π n) + n * finrank k⟮π⟯ L := by
  have := hfin
  have h_log_norm_eq : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := uniformizer_inverse_not_in_ring P π hπ
  have kernel_in_ideal : ∀ f : L, (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      f ∈ O) → f ∈ integralClosure (Algebra.adjoin k {π}) L :=
    fun f h => (valuation_integral_closure_characterization π f).mp h
  have h_integral_closure_valuation : ∀ f ∈ integralClosure (Algebra.adjoin k {π}) L, ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf => (valuation_integral_closure_characterization π f).mpr hf
  have h_lv_zero : fractional_ideal_submodule k P π n ≤ V := by
    intro f hf
    rw [hV]
    intro O hO
    have h1 : f * (if O = P then π ^ n else 1) ∈ O := hf O hO
    by_cases h_intro_var_25 : O = P
    · rw [if_pos h_intro_var_25] at h1
      rwa [if_neg (h_intro_var_25 ▸ hπi)]
    · rw [if_neg h_intro_var_25, mul_one] at h1
      split_ifs with h
      · rwa [mul_one]
      · exact O.mul_mem _ _ h1 (O.pow_mem ((O.mem_or_inv_mem π).resolve_right h) n)
  have : FiniteDimensional k (fractional_ideal_submodule k P π n) := Submodule.finiteDimensional_of_le h_lv_zero
  set W : Submodule k V := (fractional_ideal_submodule k P π n).comap V.subtype with h_span_2
  have h1 : finrank k (V ⧸ W) + finrank k W = finrank k V :=
    Submodule.finrank_quotient_add_finrank W
  have h2 : finrank k W = finrank k (fractional_ideal_submodule k P π n) :=
    (Submodule.comapSubtypeEquivOfLe h_lv_zero).finrank_eq
  set r := finrank k (V ⧸ W) with hr
  let geometric_sum_def := Module.finBasis k (V ⧸ W)
  choose v fatou_component using fun j => Submodule.Quotient.mk_surjective W (geometric_sum_def j)
  have linear_indep_lifts : ∀ a : Fin r → k, (∑ j, a j • (v j : L)) ∈ fractional_ideal_submodule k P π n → a = 0 := by
    intro a ha
    have hmem : (∑ j, a j • v j) ∈ W := by
      rw [h_span_2, Submodule.mem_comap]
      simpa using ha
    have h0 : W.mkQ (∑ j, a j • v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [map_sum] at h0
    simp only [map_smul, Submodule.mkQ_apply, fatou_component] at h0
    funext j
    exact Fintype.linearIndependent_iff.mp geometric_sum_def.linearIndependent a h0 j
  obtain ⟨u, h_subset_6, hu1, h_u_good⟩ := exists_unit_valuation_one_with_divisibility hC P hP π hπ n
  let s : Fin (r + n) → L := Fin.append (fun j : Fin r => π ^ n * (v j : L))
    (fun i : Fin n => π ^ (i : ℕ) * u)
  have hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {π}) L := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [s, Fin.append_left]
      apply kernel_in_ideal
      intro O hO pi_in_ring
      have := (hV _).mp (v j).2 O hO
      split_ifs at this with h
      · exact O.mul_mem _ _ (O.pow_mem pi_in_ring n) (by simpa using this)
      · rwa [mul_comm]
    | right i =>
      simp only [s, Fin.append_right]
      apply kernel_in_ideal
      intro O hO pi_in_ring
      exact O.mul_mem _ _ (O.pow_mem pi_in_ring _) (h_integral_closure_valuation u h_subset_6 O hO pi_in_ring)
  have hind : ∀ c : Fin (r + n) → k, (∑ i, c i • s i) * (π ^ n)⁻¹ ∈
      integralClosure (Algebra.adjoin k {π}) L → c = 0 := by
    intro c hc
    set w : L := ∑ j, c (Fin.castAdd n j) • (v j : L) with hw
    let tower_bound_intermediate : ℕ → k := fun i => if h : i < n then c (Fin.natAdd r ⟨i, h⟩) else 0
    set B : L := ∑ i ∈ Finset.range n, algebraMap k L (tower_bound_intermediate i) * π ^ i with hB
    have hsum : ∑ i, c i • s i = π ^ n * w + B * u := by
      rw [Fin.sum_univ_add]
      simp only [s, Fin.append_left, Fin.append_right]
      congr 1
      · rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      · rw [hB, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [tower_bound_intermediate, i.isLt, dif_pos, Fin.eta, Algebra.smul_def]
        ring
    rw [hsum] at hc
    set T := (π ^ n * w + B * u) * (π ^ n)⁻¹ with hT
    have image_subset_2 := h_integral_closure_valuation T hc
    have h_subset_8 : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → B ∈ O :=
      fun O hO pi_in_ring => O.sum_mem fun i _ => O.mul_mem _ _ (hO _) (O.pow_mem pi_in_ring i)
    have hwV : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (v j).2
    have h_witness_21 : w ∈ fractional_ideal_submodule k P π n := by
      intro O hO
      by_cases h_intro_var_25 : O = P
      · rw [if_pos h_intro_var_25]
        have pi_in_ring : π ∈ O := h_intro_var_25 ▸ h_log_norm_eq
        have e : w * π ^ n = T * π ^ n - B * u := by
          rw [hT]
          field_simp [hπ.1]
          ring
        rw [e]
        exact O.sub_mem (O.mul_mem _ _ (image_subset_2 O hO pi_in_ring) (O.pow_mem pi_in_ring n))
          (O.mul_mem _ _ (h_subset_8 O hO pi_in_ring) (h_integral_closure_valuation u h_subset_6 O hO pi_in_ring))
      · rw [if_neg h_intro_var_25, mul_one]
        by_cases h : π⁻¹ ∈ O
        · have := (hV w).mp hwV O hO
          rwa [if_pos h, mul_one] at this
        · have pi_in_ring : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
          have e : w = T - B * (u * (π ^ n)⁻¹) := by
            rw [hT]
            field_simp [hπ.1]
            ring
          rw [e]
          exact O.sub_mem (image_subset_2 O hO pi_in_ring) (O.mul_mem _ _ (h_subset_8 O hO pi_in_ring) (h_u_good O hO h_intro_var_25 pi_in_ring))
    have ha : (fun j => c (Fin.castAdd n j)) = 0 := linear_indep_lifts _ h_witness_21
    have hca : ∀ j, c (Fin.castAdd n j) = 0 := fun j => congrFun ha j
    have hw0 : w = 0 := by
      rw [hw]
      simp [hca]
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have hui : u⁻¹ ∈ P := by
      rw [← P.valuation_le_one_iff, map_inv₀, hu1, inv_one]
    have h_matrix_action : B * (π ^ n)⁻¹ ∈ P := by
      have e : B * (π ^ n)⁻¹ = T * u⁻¹ := by
        rw [hT, hw0, mul_zero, zero_add, mul_right_comm, mul_inv_cancel_right₀ hu0]
      rw [e]
      exact P.mul_mem _ _ (image_subset_2 P hP.1 h_log_norm_eq) hui
    have h_place_height_2 := polynomial_coefficients_vanishing P hP.1 π h_log_norm_eq hπi n tower_bound_intermediate h_matrix_action
    funext i
    induction i using Fin.addCases with
    | left j => exact hca j
    | right i =>
      have := h_place_height_2 i i.isLt
      simp only [tower_bound_intermediate, dif_pos i.isLt, Fin.eta] at this
      exact this
  have hE := independent_set_rank_bound hC π pred_trace n (r + n) s hs hind
  generalize n * finrank k⟮π⟯ L = D at hE ⊢
  omega

theorem filtration_dimension_lower_bound {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : valuation_filter_rank_formula) (hC : transcendental_extension_class_derivation_conductor_valuation k L) (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L)
    (hπ : uniform_random_variable P π) (n : ℕ) : n + 1 ≤ finrank k (fractional_ideal_submodule k P π n) + defect_of_curve k L := by
  have h_log_norm_eq : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := uniformizer_inverse_not_in_ring P π hπ
  have pred_trace : Transcendental k π := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 π halg
    apply hπi
    rw [← hc, ← map_inv₀]
    exact hP.1 _
  have h_trace_eq_rank : Transcendental k π⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 _ halg
    exact hπi (hc ▸ hP.1 c)
  have hadj : k⟮π⁻¹⟯ = k⟮π⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k π)
    · rw [IntermediateField.adjoin_simple_le_iff]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k π⁻¹)
  have : FiniteDimensional k⟮π⟯ L := transcendental_implies_finite_dimensional_valuation_ring_filtration hC π pred_trace
  have hd : 0 < finrank k⟮π⟯ L := Module.finrank_pos
  obtain ⟨n₀, hn₀⟩ := hR k L hC π⁻¹ h_trace_eq_rank
  have key : ∀ m, n₀ ≤ m → m + 1 ≤ finrank k (fractional_ideal_submodule k P π m) + defect_of_curve k L := by
    intro m hm
    obtain ⟨V, hV⟩ := exists_submodule_valuation_characterization (k := k) π m
    have hiff : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ m ∈ O) := by
      intro f
      rw [hV]
      refine forall_congr' fun O => forall_congr' fun _ => ?_
      by_cases h : π⁻¹ ∈ O
      · simp [h]
      · have pi_in_ring : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
        have e : f / π⁻¹ ^ m = f * π ^ m := by rw [inv_pow, div_inv_eq_mul]
        rw [if_neg h, e]
        constructor
        · exact fun hf => Or.inr ⟨h, hf⟩
        · rintro (hf | ⟨_, hf⟩)
          · exact O.mul_mem _ _ hf (O.pow_mem pi_in_ring m)
          · exact hf
    have quadratic_fourier_bound := hn₀ m hm V hiff
    rw [hadj] at quadratic_fourier_bound
    have h_half_dim : m ≤ m * finrank k⟮π⟯ L := Nat.le_mul_of_pos_right m hd
    by_cases hfin : FiniteDimensional k V
    · have hc := transcendental_filtration_dimension_bound hC P hP π hπ pred_trace m V hV hfin
      generalize m * finrank k⟮π⟯ L = D at quadratic_fourier_bound hc h_half_dim
      omega
    · rw [Module.finrank_of_not_finite hfin] at quadratic_fourier_bound
      generalize m * finrank k⟮π⟯ L = D at quadratic_fourier_bound h_half_dim
      omega
  obtain ⟨_, hG⟩ := finite_dimensional_bounded_growth hC P hP π hπ
  have h_equiv : ∀ j, finrank k (fractional_ideal_submodule k P π (n + j)) ≤ finrank k (fractional_ideal_submodule k P π n) + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hG (n + j)).2
      show finrank k (fractional_ideal_submodule k P π (n + j + 1)) ≤ finrank k (fractional_ideal_submodule k P π n) + (j + 1)
      omega
  have h1 := key (n + n₀) (by omega)
  have h2 := h_equiv n₀
  omega

theorem strict_filtration_step_properties {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L) (hπ : uniform_random_variable P π) (n : ℕ) (f : L)
    (hf : f ∈ fractional_ideal_submodule k P π (n + 1)) (hf' : f ∉ fractional_ideal_submodule k P π n) :
    P.valuation (f * π ^ (n + 1)) = 1 ∧ f ∉ P ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
    intro O valuation_char kernel_nonzero
    have h := hf O valuation_char
    rwa [if_neg kernel_nonzero, mul_one] at h
  have h_find_spec_3 : f * π ^ n ∉ P := by
    intro h
    apply hf'
    intro O valuation_char
    by_cases h_intro_var_25 : O = P
    · subst O
      rwa [if_pos rfl]
    · rw [if_neg h_intro_var_25, mul_one]
      exact hO O valuation_char h_intro_var_25
  have h_succ_smul : f * π ^ (n + 1) ∈ P := by
    have h := hf P hP.1
    rwa [if_pos rfl] at h
  have h_log_norm_eq : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have hfP : f ∉ P := fun h => h_find_spec_3 (P.mul_mem _ _ h (P.pow_mem h_log_norm_eq n))
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  refine ⟨?_, hfP, hO⟩
  obtain ⟨N, hN⟩ := hπ.2.2 f rational_in_zmultiples_implies_zero
  have h_diag_bound : 0 < P.valuation π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hπ.1
  have h_gamma_bound_4 : P.valuation π < 1 := hπ.2.1
  have fatou_component : P.valuation f * P.valuation π ^ N = 1 := by
    rw [← map_zpow₀, ← map_mul]
    exact hN
  have hvf : P.valuation f = P.valuation π ^ (-N) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left fatou_component
  have h1 : ¬ (P.valuation π ^ (-N + (n : ℤ)) ≤ 1) := by
    rw [zpow_add₀ h_diag_bound.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact h_find_spec_3
  have h2 : P.valuation π ^ (-N + ((n + 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_add₀ h_diag_bound.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact h_succ_smul
  rw [zpow_le_one_iff_right_of_lt_one₀ h_diag_bound h_gamma_bound_4] at h1 h2
  have hN1 : N = ((n + 1 : ℕ) : ℤ) := by push_cast at h2 ⊢; omega
  rw [map_mul, map_pow, hvf, ← zpow_natCast, ← zpow_add₀ h_diag_bound.ne', hN1, neg_add_cancel, zpow_zero]

theorem mem_multiple_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L) (hπ : uniform_random_variable P π) (n : ℕ) (f : L)
    (hf : f ∈ fractional_ideal_submodule k P π (n + 1)) (hf' : f ∉ fractional_ideal_submodule k P π n) (m : ℕ) (g : L) :
    g ∈ fractional_ideal_submodule k P π (m * (n + 1)) ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      g ∈ O ∨ (f ∉ O ∧ g / f ^ m ∈ O) := by
  obtain ⟨hu, hfP, hO⟩ := strict_filtration_step_properties P hP π hπ n f hf hf'
  have h_log_norm_eq : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  have key : g / f ^ m ∈ P ↔ g * π ^ (m * (n + 1)) ∈ P := by
    rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff]
    have e : g * π ^ (m * (n + 1)) = g / f ^ m * (f * π ^ (n + 1)) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) m, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero _ rational_in_zmultiples_implies_zero)]
    rw [e, map_mul, map_pow, hu, one_pow, mul_one]
  constructor
  · intro hg O valuation_char
    by_cases h_intro_var_25 : O = P
    · subst O
      have h := hg P valuation_char
      rw [if_pos rfl] at h
      exact Or.inr ⟨hfP, key.2 h⟩
    · have h := hg O valuation_char
      rw [if_neg h_intro_var_25, mul_one] at h
      exact Or.inl h
  · intro hg O valuation_char
    by_cases h_intro_var_25 : O = P
    · subst O
      rw [if_pos rfl]
      rcases hg P valuation_char with h | ⟨_, h⟩
      · exact P.mul_mem _ _ h (P.pow_mem h_log_norm_eq _)
      · exact key.1 h
    · rw [if_neg h_intro_var_25, mul_one]
      rcases hg O valuation_char with h | ⟨h1, _⟩
      · exact h
      · exact absurd (hO O valuation_char h_intro_var_25) h1

theorem transcendental_element_degree_equals_filtration_step {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : valuation_filter_rank_formula) (hC : transcendental_extension_class_derivation_conductor_valuation k L) (P : ValuationSubring L) (hP : P ∈ morphism_group k L) (π : L)
    (hπ : uniform_random_variable P π) (n : ℕ) (f : L) (hf : f ∈ fractional_ideal_submodule k P π (n + 1)) (hf' : f ∉ fractional_ideal_submodule k P π n) :
    finrank k⟮f⟯ L = n + 1 := by
  obtain ⟨hu, hfP, hO⟩ := strict_filtration_step_properties P hP π hπ n f hf hf'
  have hT : Transcendental k f := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 f halg
    exact hfP (hc ▸ hP.1 c)
  obtain ⟨m₀, hm₀⟩ := hR k L hC f hT
  obtain ⟨h0, reduce_polynomial_identity_to_S⟩ := finite_dimensional_bounded_growth hC P hP π hπ
  have bound_monotone_exponent : ∀ N : ℕ, finrank k (fractional_ideal_submodule k P π N) ≤ N + 1 := by
    intro N
    induction N with
    | zero => simpa using h0
    | succ N ih => have := (reduce_polynomial_identity_to_S N).2; omega
  have quadratic_fourier_bound := hm₀ (max m₀ (defect_of_curve k L + 1)) (le_max_left _ _)
    (fractional_ideal_submodule k P π (max m₀ (defect_of_curve k L + 1) * (n + 1)))
    (fun g => mem_multiple_iff P hP π hπ n f hf hf' _ g)
  have ideal_restriction_norm_bound := filtration_dimension_lower_bound hR hC P hP π hπ (max m₀ (defect_of_curve k L + 1) * (n + 1))
  have h_upper_bound_9 := bound_monotone_exponent (max m₀ (defect_of_curve k L + 1) * (n + 1))
  have filter_eval_clear_denominator : defect_of_curve k L + 1 ≤ max m₀ (defect_of_curve k L + 1) := le_max_right _ _
  generalize max m₀ (defect_of_curve k L + 1) = m at quadratic_fourier_bound ideal_restriction_norm_bound h_upper_bound_9 filter_eval_clear_denominator
  generalize finrank k⟮f⟯ L = d at quadratic_fourier_bound ⊢
  generalize defect_of_curve k L = g at quadratic_fourier_bound ideal_restriction_norm_bound h_upper_bound_9 filter_eval_clear_denominator
  generalize finrank k (fractional_ideal_submodule k P π (m * (n + 1))) = r at quadratic_fourier_bound ideal_restriction_norm_bound h_upper_bound_9
  have hm : 0 < m := by omega
  have ha : m * (n + 1) ≤ m * d := by linarith
  have hb : m * d < m * (n + 1 + 1) := by nlinarith
  have moller_column_decomposition : n + 1 ≤ d := Nat.le_of_mul_le_mul_left ha hm
  have modular_difference_expression_derivative : d < n + 1 + 1 := Nat.lt_of_mul_lt_mul_left hb
  omega

theorem mem_iff_valuation_condition {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {n : ℕ} {f : L} :
    f ∈ fractional_ideal_submodule k P π n ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      f * (if O = P then π ^ n else 1) ∈ O := Iff.rfl

theorem one_mem_valuation_module_zero {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} : (1 : L) ∈ fractional_ideal_submodule k P π 0 := by
  rw [mem_iff_valuation_condition]
  intro O _
  split_ifs <;> simp [O.one_mem]

theorem mul_mem_valuation_module_add {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {m n : ℕ} {f g : L} (hf : f ∈ fractional_ideal_submodule k P π m)
    (hg : g ∈ fractional_ideal_submodule k P π n) : f * g ∈ fractional_ideal_submodule k P π (m + n) := by
  rw [mem_iff_valuation_condition] at hf hg ⊢
  intro O hO
  have h1 := O.mul_mem _ _ (hf O hO) (hg O hO)
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    convert h1 using 1
    ring
  · simp only [h, ite_false, mul_one] at h1 ⊢
    exact h1

theorem mem_valuation_module_mono {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : π ∈ P) {m n : ℕ} (hmn : m ≤ n) {f : L}
    (hf : f ∈ fractional_ideal_submodule k P π m) : f ∈ fractional_ideal_submodule k P π n := by
  rw [mem_iff_valuation_condition] at hf ⊢
  intro O hO
  have h1 := hf O hO
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    have h2 := mul_mem h1 (pow_mem hπ (n - m))
    convert h2 using 1
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  · simpa only [h, ite_false] using h1

theorem valuation_module_step_one_property {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : uniform_random_variable P π) {m : ℕ} {f : L}
    (hf : f ∈ fractional_ideal_submodule k P π (m + 1)) (hf' : f ∉ fractional_ideal_submodule k P π m) :
    (∀ c : k, algebraMap k L c ∈ P) ∧ P.valuation (f * π ^ (m + 1)) = 1 := by
  obtain ⟨pi_ne_zero_2, h_level_bound_2, hU⟩ := hπ
  rw [mem_iff_valuation_condition] at hf hf'
  push Not at hf'
  obtain ⟨O, hO, valuation_lt_one_5⟩ := hf'
  have h_intro_var_25 : O = P := by
    by_contra h
    have h1 := hf O hO
    simp only [h, ite_false] at h1 valuation_lt_one_5
    exact valuation_lt_one_5 h1
  subst h_intro_var_25
  refine ⟨hO, ?_⟩
  have hf_applied := hf O hO
  simp only [ite_true] at hf_applied valuation_lt_one_5
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at valuation_lt_one_5
  obtain ⟨e, he⟩ := hU f rational_in_zmultiples_implies_zero
  rcases lt_or_ge e ((m : ℤ) + 1) with hlt | independent_on_Z
  · exfalso
    apply valuation_lt_one_5
    rw [← O.valuation_le_one_iff]
    have h1 : f * π ^ m = f * π ^ e * π ^ ((m : ℤ) - e).toNat := by
      rw [mul_assoc, ← zpow_natCast π ((m : ℤ) - e).toNat, ← zpow_add₀ pi_ne_zero_2,
        ← zpow_natCast π m]
      congr 2
      omega
    rw [h1, Valuation.map_mul, he, one_mul, map_pow]
    exact pow_le_one' h_level_bound_2.le _
  · rcases eq_or_lt_of_le independent_on_Z with heq | hgt
    · have h1 : π ^ e = π ^ (m + 1) := by
        rw [← heq, ← zpow_natCast]
        push_cast
        rfl
      rw [h1] at he
      exact he
    · exfalso
      have h1 : f * π ^ e = f * π ^ (m + 1) * π ^ (e - ((m : ℤ) + 1)).toNat := by
        rw [mul_assoc, ← zpow_natCast π (e - ((m : ℤ) + 1)).toNat, ← zpow_natCast π (m + 1),
          ← zpow_add₀ pi_ne_zero_2]
        congr 2
        omega
      rw [h1, Valuation.map_mul] at he
      have h2 : O.valuation (f * π ^ (m + 1)) ≤ 1 := (O.valuation_le_one_iff _).2 hf_applied
      have h3 : O.valuation (π ^ (e - ((m : ℤ) + 1)).toNat) < 1 := by
        rw [map_pow]
        exact pow_lt_one' h_level_bound_2 (by omega)
      have h4 := mul_lt_one_of_lt_of_le h3 h2
      rw [mul_comm, he] at h4
      exact lt_irrefl _ h4

theorem valuation_linear_independence_3 {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hk : ∀ c : k, algebraMap k L c ∈ P)
    (h_level_bound_2 : P.valuation π < 1) {a : k} {t r : L} (ht : P.valuation t = 1) (hr : r ∈ P)
    (h : algebraMap k L a * t + π * r = 0) : a = 0 := by
  by_contra ha
  have hA : P.valuation (algebraMap k L a) = 1 := by
    have hu : IsUnit (⟨algebraMap k L a, hk a⟩ : P) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k L a⁻¹, hk a⁻¹⟩, ?_⟩
      ext
      simp [ha]
    exact (P.valuation_eq_one_iff _).1 hu
  have h1 : P.valuation (algebraMap k L a * t) = 1 := by
    rw [Valuation.map_mul, hA, ht, one_mul]
  have h2 : P.valuation (π * r) < 1 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 hr)) h_level_bound_2
  have h3 := Valuation.map_add_eq_of_lt_left _ (h2.trans_eq h1.symm)
  rw [h, map_zero, h1] at h3
  exact zero_ne_one h3

theorem existence_polynomial_relation_degree_2_3 {k L : Type} [Field k] [Field L] [Algebra k L] {P : ValuationSubring L}
    (hP : P ∈ morphism_group k L) {π : L} (hπ : uniform_random_variable P π) (h_finite_dim_9 : FiniteDimensional k (fractional_ideal_submodule k P π 6))
    (reduction_coordinate_height_dichotomy : finrank k (fractional_ideal_submodule k P π 6) ≤ 6) (x y : L) (hx : x ∈ fractional_ideal_submodule k P π 2) (hx' : x ∉ fractional_ideal_submodule k P π 1)
    (hy : y ∈ fractional_ideal_submodule k P π 3) (hy' : y ∉ fractional_ideal_submodule k P π 2) :
    ∃ a0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterate_ack_four_le_ack_six : k, a0 ≠ 0 ∧
      y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
        algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L a_le_t_minus_invR_times_J_with_Q * x +
          algebraMap k L iterate_ack_four_le_ack_six := by
  obtain ⟨hk, hu⟩ := valuation_module_step_one_property hπ (m := 1) hx hx'
  obtain ⟨-, hw⟩ := valuation_module_step_one_property hπ (m := 2) hy hy'
  replace hu : P.valuation (x * π ^ 2) = 1 := hu
  replace hw : P.valuation (y * π ^ 3) = 1 := hw
  obtain ⟨pi_ne_zero_2, h_level_bound_2, -⟩ := hπ
  have h_log_norm_eq : π ∈ P := (P.valuation_le_one_iff _).1 h_level_bound_2.le
  have galois_analytic_div : ∀ {n : ℕ} {f : L}, n ≤ 6 → f ∈ fractional_ideal_submodule k P π n → f ∈ fractional_ideal_submodule k P π 6 :=
    fun h hf => mem_valuation_module_mono h_log_norm_eq h hf
  let e : Fin 7 → fractional_ideal_submodule k P π 6 := ![⟨1, galois_analytic_div (by norm_num) one_mem_valuation_module_zero⟩,
    ⟨x, galois_analytic_div (by norm_num) hx⟩, ⟨y, galois_analytic_div (by norm_num) hy⟩,
    ⟨x * x, galois_analytic_div (by norm_num) (mul_mem_valuation_module_add hx hx)⟩,
    ⟨x * y, galois_analytic_div (by norm_num) (mul_mem_valuation_module_add hx hy)⟩,
    ⟨x * x * x, galois_analytic_div (by norm_num) (mul_mem_valuation_module_add (mul_mem_valuation_module_add hx hx) hx)⟩,
    ⟨y * y, galois_analytic_div (by norm_num) (mul_mem_valuation_module_add hy hy)⟩]
  have hnot : ¬ LinearIndependent k e := fun hli => by
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have g_in_closure := congrArg Subtype.val hg
  simp only [Fin.sum_univ_seven, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, e,
    Matrix.cons_val, Algebra.smul_def] at g_in_closure
  set A := algebraMap k L with ha_def_2
  have R : A (g 0) + A (g 1) * x + A (g 2) * y + A (g 3) * (x * x) + A (g 4) * (x * y) +
      A (g 5) * (x * x * x) + A (g 6) * (y * y) = 0 := by
    linear_combination g_in_closure
  have key_witness_u : x * π ^ 2 ∈ P := (P.valuation_le_one_iff _).1 hu.le
  have hwP : y * π ^ 3 ∈ P := (P.valuation_le_one_iff _).1 hw.le
  set zmod4_eval_ring_hom := A (g 1) * (x * π ^ 2) + π * (π * A (g 0)) with h_r_le_r_pow4
  set real_inequality_convexity := A (g 2) * (y * π ^ 3) + π * zmod4_eval_ring_hom with h_cubic_identity
  set r2 := A (g 3) * (x * π ^ 2) ^ 2 + π * real_inequality_convexity with norm_inv_two_real_le_one
  set r1 := A (g 4) * ((x * π ^ 2) * (y * π ^ 3)) + π * r2 with hr1
  have galois_division_valuation : zmod4_eval_ring_hom ∈ P := add_mem (mul_mem (hk _) key_witness_u) (mul_mem h_log_norm_eq (mul_mem h_log_norm_eq (hk _)))
  have implication_chain : real_inequality_convexity ∈ P := add_mem (mul_mem (hk _) hwP) (mul_mem h_log_norm_eq galois_division_valuation)
  have double_poly_map : r2 ∈ P := add_mem (mul_mem (hk _) (pow_mem key_witness_u 2)) (mul_mem h_log_norm_eq implication_chain)
  have m1 : r1 ∈ P := add_mem (mul_mem (hk _) (mul_mem key_witness_u hwP)) (mul_mem h_log_norm_eq double_poly_map)
  have E : A (g 5) * (x * π ^ 2) ^ 3 + A (g 6) * (y * π ^ 3) ^ 2 + π * r1 = 0 := by
    rw [hr1, norm_inv_two_real_le_one, h_cubic_identity, h_r_le_r_pow4]
    linear_combination π ^ 6 * R
  have hu3 : P.valuation ((x * π ^ 2) ^ 3) = 1 := by rw [map_pow, hu, one_pow]
  have exists_lift_with_decomposition : P.valuation ((y * π ^ 3) ^ 2) = 1 := by rw [map_pow, hw, one_pow]
  have hu2 : P.valuation ((x * π ^ 2) ^ 2) = 1 := by rw [map_pow, hu, one_pow]
  have huw : P.valuation ((x * π ^ 2) * (y * π ^ 3)) = 1 := by
    rw [Valuation.map_mul, hu, hw, one_mul]
  have left_cancellation_x : ∀ s : L, π * s = 0 → s = 0 := fun s hs =>
    (mul_eq_zero.1 hs).resolve_left pi_ne_zero_2
  have h_pow_le_pow_2 : g 5 ≠ 0 ∧ g 6 ≠ 0 := by
    by_contra hcon
    have both : g 5 = 0 ∧ g 6 = 0 := by
      rcases not_and_or.1 hcon with h5 | a6_ne_zero
      · have h_rank_bound : g 5 = 0 := not_not.1 h5
        refine ⟨h_rank_bound, valuation_linear_independence_3 hk h_level_bound_2 exists_lift_with_decomposition m1 ?_⟩
        rw [h_rank_bound, map_zero] at E
        linear_combination E
      · have h_g6_zero : g 6 = 0 := not_not.1 a6_ne_zero
        refine ⟨valuation_linear_independence_3 hk h_level_bound_2 hu3 m1 ?_, h_g6_zero⟩
        rw [h_g6_zero, map_zero] at E
        linear_combination E
    rw [both.1, both.2, map_zero] at E
    have e1 : r1 = 0 := left_cancellation_x _ (by linear_combination E)
    have four_element_fin_vector : g 4 = 0 := valuation_linear_independence_3 hk h_level_bound_2 huw double_poly_map (by rw [← hr1]; exact e1)
    have e2 : r2 = 0 := left_cancellation_x _ (by rw [hr1, four_element_fin_vector, map_zero] at e1; linear_combination e1)
    have matrix_divisibility_implies_subspace_preservation : g 3 = 0 := valuation_linear_independence_3 hk h_level_bound_2 hu2 implication_chain (by rw [← norm_inv_two_real_le_one]; exact e2)
    have eval_rename_sum_inr_eq_aeval_map : real_inequality_convexity = 0 := left_cancellation_x _ (by rw [norm_inv_two_real_le_one, matrix_divisibility_implies_subspace_preservation, map_zero] at e2; linear_combination e2)
    have c2 : g 2 = 0 := valuation_linear_independence_3 hk h_level_bound_2 hw galois_division_valuation (by rw [← h_cubic_identity]; exact eval_rename_sum_inr_eq_aeval_map)
    have bounded_rational_projection_with_lifting_main_implication_chains : zmod4_eval_ring_hom = 0 := left_cancellation_x _ (by rw [h_cubic_identity, c2, map_zero] at eval_rename_sum_inr_eq_aeval_map; linear_combination eval_rename_sum_inr_eq_aeval_map)
    have c1 : g 1 = 0 := valuation_linear_independence_3 hk h_level_bound_2 hu (mul_mem h_log_norm_eq (hk _))
      (by rw [← h_r_le_r_pow4]; exact bounded_rational_projection_with_lifting_main_implication_chains)
    have main_implication_chain_main_implication_chains_2 : A (g 0) = 0 := by
      rw [h_r_le_r_pow4, c1, map_zero] at bounded_rational_projection_with_lifting_main_implication_chains
      exact left_cancellation_x _ (left_cancellation_x _ (by linear_combination bounded_rational_projection_with_lifting_main_implication_chains))
    have c0 : g 0 = 0 := (map_eq_zero_iff A (algebraMap k L).injective).1 main_implication_chain_main_implication_chains_2
    have cubic_diophantine_bound_for_helper_fn : ∀ j : Fin 7, g j = 0 := by
      intro j
      fin_cases j
      · exact c0
      · exact c1
      · exact c2
      · exact matrix_divisibility_implies_subspace_preservation
      · exact four_element_fin_vector
      · exact both.1
      · exact both.2
    exact hi (cubic_diophantine_bound_for_helper_fn i)
  obtain ⟨h5, h_sixth_inverse_le⟩ := h_pow_le_pow_2
  have hd : A (g 6) * (A (g 6))⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero A).2 h_sixth_inverse_le)
  refine ⟨-(g 5) / g 6, g 4 / g 6, -(g 3) / g 6, g 2 / g 6, -(g 1) / g 6, -(g 0) / g 6,
    div_ne_zero (neg_ne_zero.2 h5) h_sixth_inverse_le, ?_⟩
  simp only [div_eq_mul_inv, map_mul, map_neg, map_inv₀]
  linear_combination (A (g 6))⁻¹ * R - y ^ 2 * hd

theorem transcendental_from_nonzero_finite_rank {k L : Type} [Field k] [Field L] [Algebra k L] (hC : transcendental_extension_class_derivation_conductor_valuation k L)
    (z : L) (hz : finrank k⟮z⟯ L ≠ 0) : Transcendental k z := by
  intro halg
  obtain ⟨⟨t, ht, _⟩, hconst⟩ := hC
  obtain ⟨c, hc⟩ := hconst z halg
  have hbot : k⟮z⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, ← hc]
    exact IntermediateField.algebraMap_mem _ c
  rw [hbot, IntermediateField.finrank_bot'] at hz
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)

theorem adjoin_degree_2_3_is_full {k L : Type} [Field k] [Field L] [Algebra k L] (x y : L)
    (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3) : k⟮x, y⟯ = ⊤ := by
  have h2 : finrank k⟮x, y⟯ L ∣ 2 := hx ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_left k x y))
  have h3 : finrank k⟮x, y⟯ L ∣ 3 := hy ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_right k x y))
  have h1 : finrank k⟮x, y⟯ L = 1 := by
    have := Nat.dvd_gcd h2 h3
    simpa using this
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1

theorem relation_implies_valuation_ring_filtration {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : transcendental_extension_class_derivation_conductor_valuation k L) (x y : L) (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3)
    (a0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterate_ack_four_le_ack_six : k) (ha0 : a0 ≠ 0)
    (hrel : y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
      algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L a_le_t_minus_invR_times_J_with_Q * x +
        algebraMap k L iterate_ack_four_le_ack_six) :
    order_ge_submodule k L := by
  have htop := adjoin_degree_2_3_is_full x y hx hy
  have h_prod_ne_zero := transcendental_from_nonzero_finite_rank hC x (by omega)
  obtain ⟨c1, rfl⟩ : ∃ c : k, a1 = 2 * c := ⟨a1 / 2, by field_simp⟩
  obtain ⟨matrix_divisibility_implies_subspace_preservation, rfl⟩ : ∃ c : k, a3 = 2 * c := ⟨a3 / 2, by field_simp⟩
  set η : L := y + algebraMap k L c1 * x + algebraMap k L matrix_divisibility_implies_subspace_preservation with hη
  set f : k[X] := C a0 * X ^ 3 + C (a2 + c1 ^ 2) * X ^ 2 + C (a_le_t_minus_invR_times_J_with_Q + 2 * c1 * matrix_divisibility_implies_subspace_preservation) * X +
    C (iterate_ack_four_le_ack_six + matrix_divisibility_implies_subspace_preservation ^ 2) with hf
  have hfx : η ^ 2 = aeval x f := by
    simp only [hη, hf, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at hrel ⊢
    linear_combination hrel
  have h_eq_aeval : f.natDegree = 3 := Polynomial.natDegree_cubic ha0
  have rational_in_zmultiples_implies_zero : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  by_cases hsq : Squarefree f
  · refine Or.inr ⟨f, x, η, hsq, h_eq_aeval, h_prod_ne_zero, ?_, hfx, hx⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    have hxm : x ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_left k x η
    have h_mem_adjoin_2 : η ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_right k x η
    intro w hw
    rcases hw with rfl | hw
    · exact hxm
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L matrix_divisibility_implies_subspace_preservation := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem h_mem_adjoin_2 (mul_mem (IntermediateField.algebraMap_mem _ _) hxm))
        (IntermediateField.algebraMap_mem _ _)
  · left
    simp only [Squarefree, not_forall] at hsq
    obtain ⟨q, ⟨r, hr⟩, q_le_u⟩ := hsq
    have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hr; exact rational_in_zmultiples_implies_zero hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact rational_in_zmultiples_implies_zero hr
    have total_coeff_degree : f.natDegree = q.natDegree + q.natDegree + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (mul_ne_zero zero_character_bounded_denominator zero_character_bounded_denominator) hr0,
        Polynomial.natDegree_mul zero_character_bounded_denominator zero_character_bounded_denominator]
    have integral_valued_implies_bounded_denominator : q.natDegree ≠ 0 := by
      intro h0
      apply q_le_u
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
      intro hc
      apply zero_character_bounded_denominator
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have hr1 : r.natDegree = 1 := by omega
    have eq_x_add_c := Polynomial.eq_X_add_C_of_natDegree_le_one hr1.le
    have he : r.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hr0
      rwa [Polynomial.leadingCoeff, hr1] at this
    have q_pair : aeval x q ≠ 0 := fun h => h_prod_ne_zero ⟨q, zero_character_bounded_denominator, h⟩
    set u : L := η / aeval x q with hu
    have hu2 : u ^ 2 = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
      have h1 : η ^ 2 = aeval x q ^ 2 * aeval x r := by
        rw [hfx, hr, map_mul, map_mul]; ring
      have h2 : aeval x r = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
        conv_lhs => rw [eq_x_add_c]
        simp
      rw [hu, div_pow, h1, ← h2]
      field_simp
    have hxu : x ∈ k⟮u⟯ := by
      have : x = algebraMap k L (r.coeff 1)⁻¹ * (u ^ 2 - algebraMap k L (r.coeff 0)) := by
        have coroot_commutes_with_other_e : algebraMap k L (r.coeff 1) ≠ 0 := (_root_.map_ne_zero _).mpr he
        rw [hu2, add_sub_cancel_right, map_inv₀, ← mul_assoc, inv_mul_cancel₀ coroot_commutes_with_other_e, one_mul]
      rw [this]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self k u) 2)
          (IntermediateField.algebraMap_mem _ _))
    have aeval_in_field : aeval x q ∈ k⟮u⟯ := by
      exact Algebra.adjoin_le (S := (k⟮u⟯).toSubalgebra) (Set.singleton_subset_iff.mpr hxu)
        (Polynomial.aeval_mem_adjoin_singleton k x)
    have h_ball_subset : η ∈ k⟮u⟯ := by
      have : η = u * aeval x q := by rw [hu]; field_simp
      rw [this]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self k u) aeval_in_field
    refine ⟨u, ?_⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | hw
    · exact hxu
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L matrix_divisibility_implies_subspace_preservation := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem h_ball_subset (mul_mem (IntermediateField.algebraMap_mem _ _) hxu))
        (IntermediateField.algebraMap_mem _ _)

end valuation_ring_filtration

theorem valuation_ring_filtration : ring_hom_extension_valuation := by
  intro hR _ k L _ _ _ _ hC hg h_cone_admissibility
  obtain ⟨P, hP⟩ := h_cone_admissibility
  obtain ⟨π, hπ⟩ := bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.exists_special_valuation_element hC P hP
  obtain ⟨h0, reduce_polynomial_identity_to_S⟩ := bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.finite_dimensional_bounded_growth hC P hP π hπ
  have ideal_restriction_norm_bound := bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.filtration_dimension_lower_bound hR hC P hP π hπ
  have total_coeff_degree := bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.transcendental_element_degree_equals_filtration_step hR hC P hP π hπ
  by_cases h1 : ∃ f ∈ bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 1, f ∉ bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 0
  · obtain ⟨f, hf, hf'⟩ := h1
    exact Or.inl ⟨f, IntermediateField.finrank_eq_one_iff_eq_top.mp (total_coeff_degree 0 f hf hf')⟩
  · push Not at h1
    have fin := fun n => (reduce_polynomial_identity_to_S n).1
    have f1 : finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 1) ≤ 1 :=
      (Submodule.finrank_mono (fun f hf => h1 f hf)).trans h0
    have f2 : finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 2) ≤ finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 1) + 1 := (reduce_polynomial_identity_to_S 1).2
    have parametric_hypotheses_imply_cardinality_bound : finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 3) ≤ finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 2) + 1 := (reduce_polynomial_identity_to_S 2).2
    have pair_four_eq_and : finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 4) ≤ finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 3) + 1 := (reduce_polynomial_identity_to_S 3).2
    have pair_five_eq_ex : finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 5) ≤ finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 4) + 1 := (reduce_polynomial_identity_to_S 4).2
    have G_property_6 : finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 6) ≤ finrank k (bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 5) + 1 := (reduce_polynomial_identity_to_S 5).2
    have q_times_H1_times_exp_le_H1_pi := ideal_restriction_norm_bound 2
    have H1_pi_plus_terms_le_exp_T := ideal_restriction_norm_bound 3
    obtain ⟨x, hx2, hx1⟩ : ∃ x ∈ bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 2, x ∉ bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 1 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 1) (fun f hf => h f hf)
      omega
    obtain ⟨y, h_recursion_snd, hy2⟩ : ∃ y ∈ bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 3, y ∉ bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 2 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.fractional_ideal_submodule k P π 2) (fun f hf => h f hf)
      omega
    obtain ⟨a0, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterate_ack_four_le_ack_six, ha0, hrel⟩ :=
      bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.existence_polynomial_relation_degree_2_3 hP hπ (fin 6) (by omega) x y hx2 hx1 h_recursion_snd hy2
    exact bounded_height_framework.valuation_derivation_framework.valuation_ring_filtration.relation_implies_valuation_ring_filtration hC x y (total_coeff_degree 1 x hx2 hx1) (total_coeff_degree 2 y h_recursion_snd hy2)
      a0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterate_ack_four_le_ack_six ha0 hrel

end bounded_height_framework.valuation_derivation_framework
