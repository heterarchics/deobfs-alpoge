import Proofs.discriminant_conductor_bound

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open NumberField Height Module Polynomial

namespace main_theorem_16

lemma nonarchimedean_absval_int_le_one {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℤ) : w (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (by simp)
    (fun a => map_neg_eq_map w a) hw

lemma nonarchimedean_absval_nat_le_one {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    (n : ℕ) : w (n : K) ≤ 1 := by
  simpa using nonarchimedean_absval_int_le_one w hw (n : ℤ)

lemma divisibility_support_exponent_bound {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : m ∣ n) : w (n : K) ≤ w (m : K) := by
  obtain ⟨k, rfl⟩ := h
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (nonarchimedean_absval_int_le_one w hw k)

lemma nonarchimedean_absval_coprime_one {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {m n : ℤ} (h : IsCoprime m n) : w (m : K) = 1 ∨ w (n : K) = 1 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 : (a : K) * m + (b : K) * n = 1 := by
    have := congrArg (Int.cast : ℤ → K) hab
    push_cast at this
    exact this
  have key := hw ((a : K) * m) ((b : K) * n)
  rw [h1, map_one, map_mul, map_mul] at key
  have ha := nonarchimedean_absval_int_le_one w hw a
  have hb := nonarchimedean_absval_int_le_one w hw b
  have hm1 := nonarchimedean_absval_int_le_one w hw m
  have hn1 := nonarchimedean_absval_int_le_one w hw n
  have e1 : w (a : K) * w (m : K) ≤ w (m : K) :=
    mul_le_of_le_one_left (w.nonneg _) ha
  have e2 : w (b : K) * w (n : K) ≤ w (n : K) :=
    mul_le_of_le_one_left (w.nonneg _) hb
  by_contra hc
  push Not at hc
  have : max (w (a : K) * w (m : K)) (w (b : K) * w (n : K)) < 1 :=
    max_lt (lt_of_le_of_lt e1 (lt_of_le_of_ne hm1 hc.1))
      (lt_of_le_of_lt e2 (lt_of_le_of_ne hn1 hc.2))
  linarith

lemma minimal_prime_containment {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {n : ℤ} (hn : n ≠ 0) (h : w (n : K) < 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ n ∧ w (p : K) < 1 := by
  by_contra hc
  push Not at hc
  have habs : w ((n.natAbs : ℕ) : K) = w (n : K) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rcases abs_choice n with h' | h' <;> rw [h']
    push_cast
    exact map_neg_eq_map w (n : K)
  have H_product_rule : ((n.natAbs : ℕ) : K) =
      ∏ p ∈ n.natAbs.primeFactors, (p : K) ^ n.natAbs.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hn)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  have house_one_le_one_house_function_and_theta_polynomials : w ((n.natAbs : ℕ) : K) = 1 := by
    rw [H_product_rule, AbsoluteValue.map_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd : (p : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
    rw [map_pow, le_antisymm (nonarchimedean_absval_nat_le_one w hw p) (hc p hpp hdvd), one_pow]
  linarith

end main_theorem_16

namespace main_theorem_16

def color_indicator (a b : ℤ) : ℕ := ∏ p ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors, p

lemma factor_positive (a b : ℤ) : 0 < color_indicator a b :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos

lemma factor_divides_m (a b : ℤ) : (color_indicator a b : ℤ) ∣ b := by
  refine Int.natCast_dvd.mpr (dvd_trans ?_ (Nat.prod_primeFactors_dvd _))
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

lemma factors_pairwise_coprime {a : ℤ} (ha : a ≠ 0) (b : ℤ) : IsCoprime (color_indicator a b : ℤ) a := by
  have hcop : Nat.Coprime (color_indicator a b) a.natAbs := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    exact (Nat.Prime.coprime_iff_not_dvd hpp).mpr fun hd =>
      hp'.2 (Nat.mem_primeFactors.mpr ⟨hpp, hd, Int.natAbs_ne_zero.mpr ha⟩)
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  exact hcop

lemma mul_norm_eq_max {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : max_distance (a * b) = max_distance a * color_indicator a b := by
  unfold max_distance color_indicator
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  push_cast
  rfl

lemma fiber_count_function_evaluation {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w)
    {a b : ℤ} (hb : b ≠ 0) {l : ℕ} (hl : l.Prime) (hlb : (l : ℤ) ∣ b) (hla : ¬ (l : ℤ) ∣ a)
    (hwl : w (l : K) < 1) : w (color_indicator a b : K) = w (l : K) := by
  have hl' : l ∈ b.natAbs.primeFactors \ a.natAbs.primeFactors := by
    rw [Finset.mem_sdiff, Nat.mem_primeFactors, Nat.mem_primeFactors]
    exact ⟨⟨hl, Int.natCast_dvd.mp hlb, Int.natAbs_ne_zero.mpr hb⟩,
      fun h => hla (Int.natCast_dvd.mpr h.2.1)⟩
  unfold color_indicator
  rw [← Finset.mul_prod_erase _ _ hl', Nat.cast_mul, map_mul]
  set S := (b.natAbs.primeFactors \ a.natAbs.primeFactors).erase l
  have hc : IsCoprime (l : ℤ) ((∏ x ∈ S, x : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp' := Finset.mem_erase.mp hp
    exact (Nat.coprime_primes hl
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp'.2).1)).mpr (Ne.symm hp'.1)
  rcases nonarchimedean_absval_coprime_one w hw hc with h | h
  · simp only [Int.cast_natCast] at h
    linarith
  · simp only [Int.cast_natCast] at h
    rw [h, mul_one]

end main_theorem_16

namespace main_theorem_16

lemma grow_bound_upper {x y : ℝ} (hx1 : x ≤ 1) (hy : 0 ≤ y) (h : x ≤ y ^ 2) :
    x ≤ y := by
  nlinarith

lemma real_leq_product_of_squares {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : x ≤ a ^ 2)
    (h2 : x ≤ b ^ 2) : x ≤ a * b := by
  have h3 : x ^ 2 ≤ (a * b) ^ 2 := by
    rw [mul_pow, sq]
    exact mul_le_mul h1 h2 hx (sq_nonneg a)
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg ha hb) two_ne_zero).mp h3

lemma nonarchimedean_discr_bound_general {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : discriminant_valuation_upper_bound) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : splits_as_linear_factors f α) :
    w ((((f.discr : ℚ) / (color_indicator f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)) : ℚ)) : K) ≤
      max_pairwise_difference w α ^ (d * (d - 1)) := by
  obtain ⟨h1, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ max_pairwise_difference w α := Real.iSup_nonneg fun _ => w.nonneg _
  have hP0 : (0 : ℝ) < w (color_indicator f.discr f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast (factor_positive _ _).ne')
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos hP0 _)]
  by_cases h : w (color_indicator f.discr f.leadingCoeff : K) = 1
  · rw [h, one_pow, mul_one]
    exact h1
  · have hD1 : w (f.discr : K) = 1 := by
      rcases nonarchimedean_absval_coprime_one w hw (factors_pairwise_coprime hD f.leadingCoeff) with h' | h'
      · simp only [Int.cast_natCast] at h'
        exact absurd h' h
      · exact h'
    have hle : w (f.leadingCoeff : K) ≤ w (color_indicator f.discr f.leadingCoeff : K) := by
      have := divisibility_support_exponent_bound w hw (factor_divides_m f.discr f.leadingCoeff)
      simpa only [Int.cast_natCast] using this
    rw [hD1] at h2 ⊢
    have h_w_bound_2 : 1 ≤ w (f.leadingCoeff : K) * max_pairwise_difference w α :=
      (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg (w.nonneg _) hW) two_ne_zero).mp
        (by simpa using h2)
    have h_meromorphic_entries : 1 ≤ max_pairwise_difference w α * w (color_indicator f.discr f.leadingCoeff : K) := by
      nlinarith
    rw [← mul_pow]
    exact one_le_pow₀ h_meromorphic_entries

lemma nonarchimedean_discr_bound_quadratic {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : discriminant_valuation_upper_bound) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (α : Fin d → K) (hα : splits_as_linear_factors f α) :
    w ((((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2 : ℚ)) : K) ≤ max_pairwise_difference w α ^ 2 := by
  obtain ⟨-, h2, -⟩ := hL K w f d α hw (by omega) hf hα
  have h_poly_coeff_nonneg : (0 : ℝ) < w (f.leadingCoeff : K) :=
    w.pos (by exact_mod_cast leadingCoeff_ne_zero.mpr hf)
  push_cast
  rw [map_div₀, map_pow, div_le_iff₀ (pow_pos h_poly_coeff_nonneg _)]
  nlinarith

end main_theorem_16

namespace main_theorem_16

lemma nonarchimedean_discr_root_bound {K : Type} [Field K] [CharZero K] (w : AbsoluteValue K ℝ)
    (hw : IsNonarchimedean w) (hL : discriminant_valuation_upper_bound) (f : ℤ[X]) {d : ℕ} (hd : 3 ≤ d) (hf : f ≠ 0)
    (hD : f.discr ≠ 0) (α : Fin d → K) (hα : splits_as_linear_factors f α) :
    w ((((d : ℚ) * f.discr / ((f.leadingCoeff : ℚ) * (color_indicator f.leadingCoeff f.discr : ℚ)) : ℚ)) :
      K) ≤ max_pairwise_difference w α ^ 1 := by
  obtain ⟨-, h2, h3⟩ := hL K w f d α hw (by omega) hf hα
  have hW : 0 ≤ max_pairwise_difference w α := Real.iSup_nonneg fun _ => w.nonneg _
  have h_poly_coeff_nonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h_w_ne_zero : (0 : ℝ) < w (f.leadingCoeff : K) := w.pos (by exact_mod_cast h_poly_coeff_nonneg)
  have h_witness_60 : (0 : ℝ) < w (f.discr : K) := w.pos (by exact_mod_cast hD)
  have hP0 : (0 : ℝ) < w (color_indicator f.leadingCoeff f.discr : K) :=
    w.pos (by exact_mod_cast (factor_positive _ _).ne')
  have moller_column_decomposition := nonarchimedean_absval_nat_le_one w hw d
  have hD1 := nonarchimedean_absval_int_le_one w hw f.discr
  have hA1 := nonarchimedean_absval_int_le_one w hw f.leadingCoeff
  have h_nonneg_val_3 := w.nonneg (d : K)
  push_cast
  rw [map_div₀, map_mul, map_mul, pow_one, div_le_iff₀ (mul_pos h_w_ne_zero hP0)]
  by_cases hA : w (f.leadingCoeff : K) < 1
  · have hP : w (color_indicator f.leadingCoeff f.discr : K) = 1 := by
      rcases nonarchimedean_absval_coprime_one w hw (factors_pairwise_coprime h_poly_coeff_nonneg f.discr) with h | h
      · simpa only [Int.cast_natCast] using h
      · exact absurd h hA.ne
    rw [hP, mul_one]
    have := grow_bound_upper hD1 (mul_nonneg h_w_ne_zero.le hW) h2
    nlinarith
  · have hA' : w (f.leadingCoeff : K) = 1 := le_antisymm hA1 (not_lt.mp hA)
    rw [hA', one_mul] at h2 ⊢
    have h_subset_span : w (f.discr : K) ≤ w (color_indicator f.leadingCoeff f.discr : K) := by
      have := divisibility_support_exponent_bound w hw (factor_divides_m f.leadingCoeff f.discr)
      simpa only [Int.cast_natCast] using this
    by_cases implies_sum_bounds : 1 ≤ max_pairwise_difference w α
    · nlinarith
    · push Not at implies_sum_bounds
      have h_threshold_sq_le : max_pairwise_difference w α ^ 2 ≤ max_pairwise_difference w α := by nlinarith
      have h_discr_lt_one : w (f.discr : K) < 1 := by nlinarith
      obtain ⟨l, hl, h_log_d_le_e, hwl⟩ := minimal_prime_containment w hw hD h_discr_lt_one
      have inverse_in_a_prime : ¬ (l : ℤ) ∣ f.leadingCoeff := fun h => by
        have := divisibility_support_exponent_bound w hw h
        simp only [Int.cast_natCast] at this
        linarith
      rw [fiber_count_function_evaluation w hw hD hl h_log_d_le_e inverse_in_a_prime hwl]
      have wl_pos : (0 : ℝ) < w (l : K) := w.pos (by exact_mod_cast hl.ne_zero)
      by_cases hdl : w (d : K) < 1
      · have h_log_nonneg_11 : (l : ℤ) ∣ (d : ℤ) := by
          by_contra hnd
          have hcop : IsCoprime (l : ℤ) (d : ℤ) :=
            Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hl).mpr
              fun h => hnd (Int.natCast_dvd_natCast.mpr h))
          rcases nonarchimedean_absval_coprime_one w hw hcop with h | h <;> simp only [Int.cast_natCast] at h <;>
            linarith
        have h_moller_cond : w (d : K) ≤ w (l : K) := by
          have := divisibility_support_exponent_bound w hw h_log_nonneg_11
          simpa only [Int.cast_natCast] using this
        nlinarith
      · have hd' : w (d : K) = 1 := le_antisymm moller_column_decomposition (not_lt.mp hdl)
        have h_g3_fixed := h3 l hl hwl (by rw [map_mul, hd', hA', one_mul]) implies_sum_bounds
        have house_pow_le_pow_house : w (l : K) ^ (d - 1) ≤ w (l : K) ^ 2 :=
          pow_le_pow_of_le_one wl_pos.le hwl.le (by omega)
        have := real_leq_product_of_squares h_witness_60.le wl_pos.le hW (by linarith) h2
        rw [hd']
        nlinarith

end main_theorem_16

namespace main_theorem_16

lemma rootSet_mem_map_roots {f : ℤ[X]} {α : ℂ} (h : α ∈ f.rootSet ℂ) :
    α ∈ (f.map (algebraMap ℤ ℂ)).roots := by
  classical
  rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.aroots_def] at h
  exact h

lemma shifted_pair_snd_bound {s : Multiset ℂ} {α β : ℂ} (ha : α ∈ s) (hb : β ∈ s) (kernel_nonzero : α ≠ β) :
    α ::ₘ β ::ₘ 0 ≤ s := by
  refine (Multiset.le_iff_subset (by simp [kernel_nonzero])).mpr fun x hx => ?_
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

lemma linear_poly_unique_root {f : ℤ[X]} (hf : f.natDegree ≤ 1) {α β : ℂ} (ha : α ∈ f.rootSet ℂ)
    (hb : β ∈ f.rootSet ℂ) : α = β := by
  by_contra kernel_nonzero
  have h := Multiset.card_le_card (shifted_pair_snd_bound (rootSet_mem_map_roots ha) (rootSet_mem_map_roots hb) kernel_nonzero)
  have h2 := Polynomial.card_roots' (f.map (algebraMap ℤ ℂ))
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at h2
  simp only [Multiset.card_cons, Multiset.card_zero] at h
  omega

lemma quadratic_discr_formula (h_divisor_2 : discriminant_formula_conjecture) {f : ℤ[X]} (hfd : f.natDegree = 2) {α β : ℂ}
    (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (kernel_nonzero : α ≠ β) :
    (f.discr : ℂ) = (f.leadingCoeff : ℂ) ^ 2 * (α - β) ^ 2 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have hinj : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
  have hgd : (f.map (algebraMap ℤ ℂ)).natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hfd]
  have hcard : Multiset.card (f.map (algebraMap ℤ ℂ)).roots = (f.map (algebraMap ℤ ℂ)).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hroots : (f.map (algebraMap ℤ ℂ)).roots = α ::ₘ β ::ₘ 0 :=
    (Multiset.eq_of_le_of_card_le (shifted_pair_snd_bound (rootSet_mem_map_roots ha) (rootSet_mem_map_roots hb) kernel_nonzero)
      (by rw [hcard, hgd]; simp)).symm
  have hIs : splits_as_linear_factors f ![α, β] := by
    unfold splits_as_linear_factors
    have := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [hroots, Polynomial.leadingCoeff_map_of_injective hinj] at this
    rw [← this]
    simp [Fin.prod_univ_two]
  obtain ⟨-, h⟩ := h_divisor_2 ℤ ℂ f 2 ![α, β] hf hIs
  have e0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have e1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [Fin.prod_univ_two, e0, e1] at h
  exact h

end main_theorem_16

namespace main_theorem_16

lemma min_bound_real {x B a b r : ℝ} (ha : x ≤ B * a * r) (hb : x ≤ B * b * r) :
    x ≤ B * min a b * r := by
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption

lemma real_param_inequality_rewrite {x centralizer_extension R w_param_2 linear_in_derived_param P Y generator_difference : ℝ} (hBc : 0 ≤ centralizer_extension) (radius_bound : 0 ≤ w_param_2) (ball_in_set : 0 ≤ linear_in_derived_param)
    (hY : 0 ≤ Y) (hP : 0 < P) (hd : 1 ≤ generator_difference) (hR : R = linear_in_derived_param * P)
    (h : x ≤ centralizer_extension * (R * w_param_2) * (Y / P)) : x ≤ centralizer_extension * generator_difference * (linear_in_derived_param * Y) * w_param_2 := by
  have e : centralizer_extension * (linear_in_derived_param * P * w_param_2) * (Y / P) = centralizer_extension * (linear_in_derived_param * Y) * w_param_2 := by
    field_simp
  rw [hR, e] at h
  have : 0 ≤ centralizer_extension * (linear_in_derived_param * Y) * w_param_2 := by positivity
  nlinarith

lemma real_scaled_inequality_bound {x centralizer_extension R w_param_2 valuation_module linear_in_derived_param Y a generator_difference : ℝ} (hBc : 0 ≤ centralizer_extension) (radius_bound : 0 ≤ w_param_2) (hY : 0 ≤ Y)
    (ha : 0 < a) (hd : 1 ≤ generator_difference) (hR : R ≤ valuation_module * linear_in_derived_param) (r_nonneg : 0 ≤ R)
    (h : x ≤ centralizer_extension * (R * w_param_2) * (Y / a)) : a * x ≤ centralizer_extension * generator_difference * valuation_module * (linear_in_derived_param * Y) * w_param_2 := by
  have e : a * (centralizer_extension * (R * w_param_2) * (Y / a)) = centralizer_extension * R * Y * w_param_2 := by
    field_simp
  have h1 : a * x ≤ centralizer_extension * R * Y * w_param_2 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h2 : centralizer_extension * R * Y * w_param_2 ≤ centralizer_extension * (valuation_module * linear_in_derived_param) * Y * w_param_2 := by
    gcongr
  have : 0 ≤ centralizer_extension * (valuation_module * linear_in_derived_param) * Y * w_param_2 := by
    have : 0 ≤ valuation_module * linear_in_derived_param := le_trans r_nonneg hR
    positivity
  nlinarith

lemma real_double_inequality_bound {x centralizer_extension R w_param_2 valuation_module P Y a generator_difference : ℝ} (hBc : 0 ≤ centralizer_extension) (radius_bound : 0 ≤ w_param_2) (hY : 0 ≤ Y)
    (ha : 0 < a) (hP : 0 < P) (hd : 0 ≤ generator_difference) (r_le_a_prime : valuation_module ≤ a) (hR : R = valuation_module * P)
    (h : x ≤ centralizer_extension * (R * w_param_2) * (generator_difference * Y / (a * P))) :
    a * x ≤ centralizer_extension * generator_difference * valuation_module * Y * w_param_2 ∧ x ≤ centralizer_extension * generator_difference * Y * w_param_2 := by
  have e : a * (centralizer_extension * (valuation_module * P * w_param_2) * (generator_difference * Y / (a * P))) = centralizer_extension * generator_difference * valuation_module * Y * w_param_2 := by
    field_simp
  rw [hR] at h
  have h1 : a * x ≤ centralizer_extension * generator_difference * valuation_module * Y * w_param_2 := by
    rw [← e]
    exact mul_le_mul_of_nonneg_left h ha.le
  refine ⟨h1, ?_⟩
  have h2 : centralizer_extension * generator_difference * valuation_module * Y * w_param_2 ≤ a * (centralizer_extension * generator_difference * Y * w_param_2) := by
    have : 0 ≤ centralizer_extension * generator_difference * Y * w_param_2 := by positivity
    nlinarith
  have h3 : a * x ≤ a * (centralizer_extension * generator_difference * Y * w_param_2) := le_trans h1 h2
  exact le_of_mul_le_mul_left h3 ha

end main_theorem_16

namespace main_theorem_16

lemma pair_satisfies (h_divisor_2 : discriminant_formula_conjecture) (hS : height_and_size_properties) {f : ℤ[X]} (hfd : f.natDegree = 2)
    (hD : f.discr ≠ 0) {α β : ℂ} (ha : α ∈ f.rootSet ℂ) (hb : β ∈ f.rootSet ℂ) (ε : ℝ)
    (hε : 0 < ε) :
    ‖α - β‖ ≤ 1 * discr_bound f * max_distance (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ 1 * max_distance f.leadingCoeff *
        min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) *
          max_distance (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd
  have h_poly_coeff_nonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hA1 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs h_poly_coeff_nonneg
  have hD1 : 1 ≤ |(f.discr : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have pfaffian_as_determinant_of_submatrix : √|(f.discr : ℝ)| ^ 2 = |(f.discr : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ √|(f.discr : ℝ)| := Real.sqrt_nonneg _
  have h_pow : √|(f.discr : ℝ)| ≤ |(f.discr : ℝ)| := by nlinarith
  have key : |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ √|(f.discr : ℝ)| := by
    by_cases kernel_nonzero : α = β
    · rw [kernel_nonzero, sub_self, norm_zero, mul_zero]
      exact hs0
    · have h := congrArg norm (quadratic_discr_formula h_divisor_2 hfd ha hb kernel_nonzero)
      simp only [norm_mul, norm_pow, Complex.norm_intCast] at h
      have : (|(f.leadingCoeff : ℝ)| * ‖α - β‖) ^ 2 = √|(f.discr : ℝ)| ^ 2 := by
        rw [mul_pow, ← h, pfaffian_as_determinant_of_submatrix]
      exact le_of_eq ((pow_left_inj₀ (by positivity) hs0 two_ne_zero).mp this)
  have hx0 : 0 ≤ ‖α - β‖ := norm_nonneg _
  have hx : ‖α - β‖ ≤ √|(f.discr : ℝ)| := by nlinarith
  have hR : 1 ≤ max_distance (f.leadingCoeff * f.discr) ^ ε := Real.one_le_rpow (hS.1 _).1 hε.le
  have r_le_a_prime : 1 ≤ max_distance f.leadingCoeff := (hS.1 _).1
  have ball_in_set : 1 ≤ max_distance f.discr := (hS.1 _).1
  have hdb : discr_bound f = min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) := by
    unfold discr_bound
    rw [hfd, Real.sqrt_eq_rpow]
    norm_num
  have hm : √|(f.discr : ℝ)| ≤ min |(f.discr : ℝ)| (max_distance f.discr * √|(f.discr : ℝ)|) :=
    le_min h_pow (by nlinarith)
  have hm0 := le_trans hs0 hm
  have h_size_bound_4 : 1 ≤ max_distance f.leadingCoeff * max_distance (f.leadingCoeff * f.discr) ^ ε := by nlinarith
  rw [hdb]
  constructor
  · nlinarith
  · nlinarith

end main_theorem_16

theorem main_theorem_16 : implication_final_result := by
  intro h_divisor_2 hS hL hC d ε hε
  rcases lt_or_ge d 3 with hd | hd
  · by_cases modular_difference_expression_derivative : d = 2
    · subst modular_difference_expression_derivative
      exact ⟨1, fun f hfd hD α hα β hβ => main_theorem_16.pair_satisfies h_divisor_2 hS hfd hD hα hβ ε hε⟩
    · refine ⟨0, fun f hfd hD α hα β hβ => ?_⟩
      rw [main_theorem_16.linear_poly_unique_root (by omega) hα hβ]
      simp
  · obtain ⟨centralizer_extension, h_weight_nonneg_2, hBc⟩ := hC d ε hε
    refine ⟨centralizer_extension * d, fun f hfd hD α hα β hβ => ?_⟩
    have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
    have h_poly_coeff_nonneg : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
    have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    have hP1 : (0 : ℝ) < (main_theorem_16.color_indicator f.discr f.leadingCoeff : ℝ) := by
      exact_mod_cast main_theorem_16.factor_positive _ _
    have h_theta : (0 : ℝ) < (main_theorem_16.color_indicator f.leadingCoeff f.discr : ℝ) := by
      exact_mod_cast main_theorem_16.factor_positive _ _
    have leading_coeff_abs_pos : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_poly_coeff_nonneg)
    have r1 := hBc f (d * (d - 1))
      ((f.discr : ℚ) / (main_theorem_16.color_indicator f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1))) hfd hD hN
      (div_ne_zero (by exact_mod_cast hD)
        (pow_ne_zero _ (by exact_mod_cast (main_theorem_16.factor_positive _ _).ne')))
      (fun K _ _ γ w hγ =>
        main_theorem_16.nonarchimedean_discr_bound_general w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
      (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_poly_coeff_nonneg)))
      (fun K _ _ γ w hγ =>
        main_theorem_16.nonarchimedean_discr_bound_quadratic w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
    have real_inequality_convexity := hBc f 1 ((d : ℚ) * f.discr /
        ((f.leadingCoeff : ℚ) * (main_theorem_16.color_indicator f.leadingCoeff f.discr : ℚ))) hfd hD one_pos
      (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
        (mul_ne_zero (by exact_mod_cast h_poly_coeff_nonneg)
          (by exact_mod_cast (main_theorem_16.factor_positive _ _).ne')))
      (fun K _ _ γ w hγ =>
        main_theorem_16.nonarchimedean_discr_root_bound w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ) α hα β hβ
    have hS1 := hS.1
    have hR1 : 1 ≤ max_distance (f.leadingCoeff * f.discr) := (hS1 _).1
    have r_expression : max_distance (f.leadingCoeff * f.discr) ^ (1 + ε) =
        max_distance (f.leadingCoeff * f.discr) * max_distance (f.leadingCoeff * f.discr) ^ ε :=
      Real.rpow_one_add' (by linarith) (by linarith)
    have radius_bound : 0 ≤ max_distance (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
    have hRA := main_theorem_16.mul_norm_eq_max h_poly_coeff_nonneg hD
    have h_nm : max_distance (f.leadingCoeff * f.discr) =
        max_distance f.discr * main_theorem_16.color_indicator f.discr f.leadingCoeff := by
      rw [mul_comm]
      exact main_theorem_16.mul_norm_eq_max hD h_poly_coeff_nonneg
    have h_eventually_bound : max_distance (f.leadingCoeff * f.discr) ≤ max_distance f.leadingCoeff * max_distance f.discr :=
      (hS1 _).2.2 _
    have h_max_dist_bound : 1 ≤ max_distance f.discr := (hS1 _).1
    have max_dist_le_abs : max_distance f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_poly_coeff_nonneg
    have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    rw [r_expression] at r1 r2 real_inequality_convexity
    simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 real_inequality_convexity
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
    rw [Nat.cast_one, inv_one, Real.rpow_one] at real_inequality_convexity
    have exp_nilpotent_intertiner : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
    rw [exp_nilpotent_intertiner] at r1
    have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [← hsq] at r2
    have box_power := main_theorem_16.real_param_inequality_rewrite h_weight_nonneg_2 radius_bound (by linarith) (by positivity) hP1 moller_column_decomposition h_nm r1
    have box_scalar_multiple := main_theorem_16.real_scaled_inequality_bound h_weight_nonneg_2 radius_bound (Real.sqrt_nonneg _) leading_coeff_abs_pos moller_column_decomposition h_eventually_bound
      (by linarith) r2
    obtain ⟨card_le_two_pow_threshold, complex_expression_le_bound⟩ := main_theorem_16.real_double_inequality_bound h_weight_nonneg_2 radius_bound (abs_nonneg _) leading_coeff_abs_pos h_theta
      (by linarith) max_dist_le_abs hRA real_inequality_convexity
    unfold discr_bound
    rw [hfd]
    exact ⟨main_theorem_16.min_bound_real complex_expression_le_bound box_power, main_theorem_16.min_bound_real card_le_two_pow_threshold box_scalar_multiple⟩

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
