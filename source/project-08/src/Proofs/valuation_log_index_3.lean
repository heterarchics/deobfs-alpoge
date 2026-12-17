module
public import Proofs.local_height_estimates

@[expose] public section

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace log_valuation_index

variable {F : Type} [Field F] [NumberField F]

lemma valuation_log_index_eq_zero_iff_val_one {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    local_deficiency v x = 0 ↔ v.valuation F x = 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  constructor
  · intro h
    have h' : WithZero.log (v.valuation F x) = 0 := by
      unfold local_deficiency at h; omega
    rw [← WithZero.exp_log h0, h', WithZero.exp_zero]
  · intro h
    simp [local_deficiency, h]

lemma valuation_le_one_iff_log_val_nonneg {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) :
    0 ≤ local_deficiency v x ↔ v.valuation F x ≤ 1 := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  unfold local_deficiency
  rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

lemma order_mul_additive_valuation_height_bounds_5 {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency v (x * y) = local_deficiency v x + local_deficiency v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold local_deficiency
  rw [map_mul, WithZero.log_mul hx0 hy0]
  ring

lemma quotient_subtraction {v : HeightOneSpectrum (𝓞 F)} {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_deficiency v (x / y) = local_deficiency v x - local_deficiency v y := by
  have hx0 : v.valuation F x ≠ 0 := by simpa using hx
  have hy0 : v.valuation F y ≠ 0 := by simpa using hy
  unfold local_deficiency
  rw [map_div₀, WithZero.log_div hx0 hy0]
  ring

lemma order_pow_homogeneous_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) :
    local_deficiency v (x ^ n) = n * local_deficiency v x := by
  unfold local_deficiency
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

lemma valuation_of_natural_le_one_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (n : 𝓞 F)

lemma order_nat_cast_nonneg (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : n ≠ 0) : 0 ≤ local_deficiency v (n : F) :=
  (valuation_le_one_iff_log_val_nonneg (by exact_mod_cast hn)).2 (valuation_of_natural_le_one_valuation_height_bounds_5 v n)

lemma valuation_six_p_implies_1728_unit {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (1728 : F) = 1 := by
  have h_not_in_ideal_2 : local_deficiency v ((6 * p : ℕ) : F) = 0 :=
    (valuation_log_index_eq_zero_iff_val_one (by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp)).2 h
  have six_p_factorization : ((6 * p : ℕ) : F) = 2 * 3 * (p : F) := by push_cast; ring
  have h_1728 : (1728 : F) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have h2 : 0 ≤ local_deficiency v (2 : F) := by simpa using order_nat_cast_nonneg (F := F) v (n := 2) (by norm_num)
  have h3 : 0 ≤ local_deficiency v (3 : F) := by simpa using order_nat_cast_nonneg (F := F) v (n := 3) (by norm_num)
  have hpn := order_nat_cast_nonneg (F := F) v hp
  have shift_two : (2 : F) ≠ 0 := by norm_num
  have degree_triple : (3 : F) ≠ 0 := by norm_num
  have p_is_nonunit : (p : F) ≠ 0 := by exact_mod_cast hp
  rw [six_p_factorization, order_mul_additive_valuation_height_bounds_5 (mul_ne_zero shift_two degree_triple) p_is_nonunit, order_mul_additive_valuation_height_bounds_5 shift_two degree_triple] at h_not_in_ideal_2
  refine (valuation_log_index_eq_zero_iff_val_one (by norm_num)).1 ?_
  rw [h_1728, order_mul_additive_valuation_height_bounds_5 (pow_ne_zero _ shift_two) (pow_ne_zero _ degree_triple), order_pow_homogeneous_valuation_height_bounds_5, order_pow_homogeneous_valuation_height_bounds_5]
  omega

lemma real_inequality_a_b_k_bound {k : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0)
    (hk : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ a) : (1 : ℝ) ≤ a / 3 + b / 2 + (k_mod_a_conductor_value k a b : ℝ) / 24 := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  unfold k_mod_a_conductor_value
  split_ifs with h1 h2 h3
  · have : (b : ℝ) = 1 := by exact_mod_cast h1
    push_cast; linarith
  · have : (a : ℝ) = 1 := by exact_mod_cast h2.2
    push_cast; linarith
  · have : (a : ℝ) = 2 := by exact_mod_cast h3.2
    push_cast; linarith
  · have : 3 ≤ a ∨ 2 ≤ b := by omega
    rcases this with h | h
    · have : (3 : ℝ) ≤ a := by exact_mod_cast h
      push_cast; linarith
    · have : (2 : ℝ) ≤ b := by exact_mod_cast h
      push_cast; linarith

lemma main_valuation_inequality_log_valuation_index (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ local_deficiency v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ local_deficiency v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) + (if 1 < v.valuation F j then (1 : ℝ) else 0) +
        (((max 0 (local_deficiency v j) : ℤ) : ℝ) / 3 + ((max 0 (local_deficiency v (j - 1728)) : ℤ) : ℝ) / 2 +
          (local_height_contribution_modular_forms_eisenstein_galois m k j v : ℝ) / 24) := by
  have hL : (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have hA : (0 : ℝ) ≤ (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hB : (0 : ℝ) ≤ (if 1 < v.valuation F j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have morphism_evaluation_at_points : (0 : ℝ) ≤ ((max 0 (local_deficiency v j) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hZ' : (0 : ℝ) ≤ ((max 0 (local_deficiency v (j - 1728)) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hG : (0 : ℝ) ≤ (local_height_contribution_modular_forms_eisenstein_galois m k j v : ℝ) := by positivity
  by_cases reduction_coordinate_height_dichotomy : v.valuation F (m : F) = 1
  swap
  · rw [ite_eq_left reduction_coordinate_height_dichotomy]; linarith
  by_cases degree_bound_eq_2 : 1 < v.valuation F j
  · rw [ite_eq_left degree_bound_eq_2]; linarith
  have hint : v.valuation F j ≤ 1 := not_lt.1 degree_bound_eq_2
  have h_1728_ne_zero := hm reduction_coordinate_height_dichotomy
  have ha : 0 ≤ local_deficiency v j := (valuation_le_one_iff_log_val_nonneg hj).2 hint
  have hb : 0 ≤ local_deficiency v (j - 1728) := by
    refine (valuation_le_one_iff_log_val_nonneg hj').2 ((Valuation.map_sub _ _ _).trans ?_)
    rw [h_1728_ne_zero]
    exact max_le hint le_rfl
  have cl_plus_aj_bound : local_height_contribution_modular_forms_eisenstein_galois m k j v = k_mod_a_conductor_value k (local_deficiency v j) (local_deficiency v (j - 1728)) := by
    unfold local_height_contribution_modular_forms_eisenstein_galois
    rw [ite_eq_left (⟨reduction_coordinate_height_dichotomy, ha⟩ : _ ∧ _)]
  rw [cl_plus_aj_bound, max_eq_right ha, max_eq_right hb]
  by_cases hab : local_deficiency v j = 0 ∧ local_deficiency v (j - 1728) = 0
  · have e1 : v.valuation F (j / 1728) = 1 := by
      rw [map_div₀, h_1728_ne_zero, div_one]
      exact (valuation_log_index_eq_zero_iff_val_one hj).1 hab.1
    have e2 : v.valuation F (j / 1728 - 1) = 1 := by
      have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
      rw [this, map_div₀, h_1728_ne_zero, div_one]
      exact (valuation_log_index_eq_zero_iff_val_one hj').1 hab.2
    rw [ite_eq_right (by simp [e1, e2])]
    have ha' : (0 : ℝ) ≤ local_deficiency v j := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ local_deficiency v (j - 1728) := by exact_mod_cast hb
    have hg' : (0 : ℝ) ≤ (k_mod_a_conductor_value k (local_deficiency v j) (local_deficiency v (j - 1728)) : ℝ) := by positivity
    linarith
  · have hab' : local_deficiency v j ≠ 0 ∨ local_deficiency v (j - 1728) ≠ 0 := by tauto
    have := real_inequality_a_b_k_bound ha hb hab' (hk reduction_coordinate_height_dichotomy ha)
    linarith


lemma valuation_log_inequality_bound (v : HeightOneSpectrum (𝓞 F)) {j : F} (hj : j ≠ 0) (hj' : j - 1728 ≠ 0) {m k : ℕ}
    (hm : v.valuation F (m : F) = 1 → v.valuation F (1728 : F) = 1)
    (hk : v.valuation F (m : F) = 1 → 0 ≤ local_deficiency v j → k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ local_deficiency v j) :
    (if v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1 then (1 : ℝ) else 0) *
        log (Ideal.absNorm v.asIdeal) ≤
      (if v.valuation F (m : F) ≠ 1 then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        (if 1 < v.valuation F j then (1 : ℝ) else 0) * log (Ideal.absNorm v.asIdeal) +
        ((max 0 (local_deficiency v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 3 +
        ((max 0 (local_deficiency v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) / 2 +
        (local_height_contribution_modular_forms_eisenstein_galois m k j v : ℝ) * log (Ideal.absNorm v.asIdeal) / 24 := by
  have h := mul_le_mul_of_nonneg_right (main_valuation_inequality_log_valuation_index v hj hj' hm hk)
    (Real.log_natCast_nonneg (Ideal.absNorm v.asIdeal))
  calc _ ≤ _ := h
    _ = _ := by ring

lemma height_one_spectrum_infinite_log_valuation_index : Infinite (HeightOneSpectrum (𝓞 F)) := by
  have hinj := FaithfulSMul.algebraMap_injective ℤ (𝓞 F)
  have over_field : ∀ q : Nat.Primes, ∃ Q : Ideal (𝓞 F), Q.IsPrime ∧ Ideal.under ℤ Q = Ideal.span {((q : ℕ) : ℤ)} := by
    intro q
    have : (Ideal.span {((q : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast q.2.ne_zero)).mpr (Nat.prime_iff_prime_int.mp q.2)
    refine Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  choose Q hQ q_rewrite using over_field
  have hmem : ∀ q : Nat.Primes, algebraMap ℤ (𝓞 F) ((q : ℕ) : ℤ) ∈ Q q := fun q => by
    rw [← Ideal.mem_comap]
    change _ ∈ Ideal.under ℤ (Q q)
    rw [q_rewrite q]
    exact Ideal.mem_span_singleton_self _
  let e : Nat.Primes → HeightOneSpectrum (𝓞 F) := fun q => ⟨Q q, hQ q, fun h => by
    have := hmem q
    rw [h, Ideal.mem_bot] at this
    exact q.2.ne_zero (by exact_mod_cast hinj (this.trans (map_zero _).symm))⟩
  refine Infinite.of_injective e fun q r h => ?_
  have h_deformation : Ideal.span {((q : ℕ) : ℤ)} = Ideal.span {((r : ℕ) : ℤ)} := by
    rw [← q_rewrite q, ← q_rewrite r]
    exact congrArg (fun v : HeightOneSpectrum (𝓞 F) => Ideal.under ℤ v.asIdeal) h
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at h_deformation
  exact Subtype.ext (by simpa using h_deformation)

lemma log_absnorm_pos (v : HeightOneSpectrum (𝓞 F)) : 0 < log (Ideal.absNorm v.asIdeal) := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast NumberField.HeightOneSpectrum.absNorm_ne_zero v
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  exact Real.log_pos (by exact_mod_cast Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨h0, h1⟩)

lemma valuation_avoidance_implies_zero_height {x : F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) : normalized_varying_places_height x = 0 := by
  have := height_one_spectrum_infinite_log_valuation_index (F := F)
  unfold normalized_varying_places_height
  rw [finsum_of_infinite_support, zero_div]
  refine Set.infinite_univ.mono fun v _ => ?_
  rw [Function.mem_support, finsum_eq_if, ite_eq_left (h v)]
  exact (log_absnorm_pos v).ne'

lemma valuation_one_outside_support {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v ∉ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹) :
    v.valuation F x = 1 := by
  have h1 : ¬ 1 < v.valuation F x := fun hh => h (Or.inl hh)
  have h2 : ¬ 1 < v.valuation F x⁻¹ := fun hh => h (Or.inr hh)
  rw [map_inv₀] at h2
  have h0 : 0 < v.valuation F x := zero_lt_iff.mpr (by simpa using hx)
  exact le_antisymm (not_lt.1 h1) ((inv_le_one₀ h0).1 (not_lt.1 h2))

omit [NumberField F] in
lemma finsupp_sum_finite_support (s : Finset (HeightOneSpectrum (𝓞 F))) (f : HeightOneSpectrum (𝓞 F) → ℝ)
    (hf : ∀ v, v ∉ s → f v = 0) : ∑ᶠ v, f v = ∑ v ∈ s, f v :=
  finsum_eq_sum_of_support_subset f fun v boolean_component_weight => by
    by_contra h
    exact boolean_component_weight (hf v (by simpa using h))

omit [NumberField F] in
lemma finsupp_sum_with_predicate (s : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → Prop)
    [DecidablePred P] (g : HeightOneSpectrum (𝓞 F) → ℝ) (hP : ∀ v, v ∉ s → ¬ P v) :
    (∑ᶠ (v) (_ : P v), g v) = ∑ v ∈ s, (if P v then (1 : ℝ) else 0) * g v := by
  rw [finsupp_sum_finite_support s _ fun v boolean_component_weight => by rw [finsum_eq_if]; simp [hP v boolean_component_weight]]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [finsum_eq_if]
  split_ifs <;> simp

lemma valuation_j_over_1728_unit {v : HeightOneSpectrum (𝓞 F)} {j : F} (h_1728_ne_zero : v.valuation F (1728 : F) = 1)
    (h1 : v.valuation F j = 1) (h2 : v.valuation F (j - 1728) = 1) :
    v.valuation F (j / 1728) = 1 ∧ v.valuation F (j / 1728 - 1) = 1 := by
  refine ⟨by rw [map_div₀, h_1728_ne_zero, div_one, h1], ?_⟩
  have : j / 1728 - 1 = (j - 1728) / 1728 := by field_simp
  rw [this, map_div₀, h_1728_ne_zero, div_one, h2]

end log_valuation_index

open log_valuation_index in
theorem implication_basic_to_main_height_bound : log_valuation_index := by
  intro h_sum_bound_13 F _ _ W p k hΔ hp hk degree_bound_eq_2 cl_plus_aj_bound
  have hp0 : p ≠ 0 := by omega
  have h_has_fderiv_2 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h_log_le_pj : log 3 ≤ log p := Real.log_le_log (by norm_num) h_has_fderiv_2
  have h_constants_bound : 0 < log 3 := Real.log_pos (by norm_num)
  have h_approx_bound_10 : 0 ≤ ht (j_invariant_variant W) := by unfold ht; positivity
  have hrhs : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (j_invariant_variant W) + 50 * log p := by
    have : 0 ≤ (23 / 24 + 1 / (p : ℝ)) * ht (j_invariant_variant W) := by positivity
    linarith
  set j := j_invariant_variant W with h_j_def_2
  by_cases hj : j = 0
  · rw [valuation_avoidance_implies_zero_height fun v => Or.inl (by simp [hj])]
    exact hrhs
  by_cases hj' : j - 1728 = 0
  · have h0 : j / 1728 - 1 = 0 := by rw [sub_eq_zero.1 hj']; norm_num
    rw [valuation_avoidance_implies_zero_height fun v =>              Or.inr (by simp [h0])]
    exact hrhs
  have h_c_sq_bound : W.c₄ ≠ 0 := fun h => hj (by simp [h_j_def_2, j_invariant_variant, h])
  have hk' : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 → 0 ≤ local_deficiency v j →
      k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ local_deficiency v j := by
    intro v reduction_coordinate_height_dichotomy ha
    rcases hk with hk | ⟨hk, h3⟩
    · exact Or.inl hk
    · refine Or.inr ⟨hk, ?_⟩
      have e : local_deficiency v j = 3 * local_deficiency v W.c₄ - local_deficiency v W.Δ := by
        rw [h_j_def_2, j_invariant_variant, quotient_subtraction (pow_ne_zero _ h_c_sq_bound) hΔ, order_pow_homogeneous_valuation_height_bounds_5]
        push_cast
        ring
      rw [e]
      exact dvd_sub (dvd_mul_right _ _) (h3 v reduction_coordinate_height_dichotomy ha)
  have hc0 : ((6 * p : ℕ) : F) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) hp0
  set s := (((HeightOneSpectrum.Support.finite (𝓞 F) j).union (HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹)).union
    (((HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹)).union
      ((HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)).union
        (HeightOneSpectrum.Support.finite (𝓞 F) ((6 * p : ℕ) : F)⁻¹)))).toFinset with hs
  have hout : ∀ v, v ∉ s → v.valuation F j = 1 ∧ v.valuation F (j - 1728) = 1 ∧
      v.valuation F ((6 * p : ℕ) : F) = 1 := by
    intro v boolean_component_weight
    rw [hs, Set.Finite.mem_toFinset] at boolean_component_weight
    exact ⟨valuation_one_outside_support hj fun h => boolean_component_weight (Or.inl h),
      valuation_one_outside_support hj' fun h => boolean_component_weight (Or.inr (Or.inl h)),
      valuation_one_outside_support hc0 fun h => boolean_component_weight (Or.inr (Or.inr h))⟩
  have schwarz_lemma_monotonicity := finsupp_sum_with_predicate s (fun v => v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v boolean_component_weight => by
      obtain ⟨h1, h2, h3⟩ := hout v boolean_component_weight
      have := valuation_j_over_1728_unit (valuation_six_p_implies_1728_unit hp0 h3) h1 h2
      simp [this.1, this.2]
  have E_le_A := finsupp_sum_with_predicate s (fun v => v.valuation F ((6 * p : ℕ) : F) ≠ 1)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v boolean_component_weight h => h (hout v boolean_component_weight).2.2
  have EB := finsupp_sum_with_predicate s (fun v => 1 < v.valuation F j)
    (fun v => log (Ideal.absNorm v.asIdeal)) fun v boolean_component_weight => by simp [(hout v boolean_component_weight).1]
  have measurable_shifted_pair := finsupp_sum_finite_support s
    (fun v => ((max 0 (local_deficiency v j) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v boolean_component_weight => by
      simp [(valuation_log_index_eq_zero_iff_val_one hj).2 (hout v boolean_component_weight).1]
  have h_finsupp_finite := finsupp_sum_finite_support s
    (fun v => ((max 0 (local_deficiency v (j - 1728)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v boolean_component_weight => by
      simp [(valuation_log_index_eq_zero_iff_val_one hj').2 (hout v boolean_component_weight).2.1]
  have finsupp_sum_finite := finsupp_sum_finite_support s
    (fun v => (local_height_contribution_modular_forms_eisenstein_galois (6 * p) k j v : ℝ) * log (Ideal.absNorm v.asIdeal)) fun v boolean_component_weight => by
      obtain ⟨h1, h2, h3⟩ := hout v boolean_component_weight
      have ha := (valuation_log_index_eq_zero_iff_val_one hj).2 h1
      have hb := (valuation_log_index_eq_zero_iff_val_one hj').2 h2
      have : local_height_contribution_modular_forms_eisenstein_galois (6 * p) k j v = 0 := by
        unfold local_height_contribution_modular_forms_eisenstein_galois
        rw [ite_eq_left (⟨h3, ha.ge⟩ : _ ∧ _), ha, hb]
        simp [k_mod_a_conductor_value]
      simp [this]
  obtain ⟨h_j_in_z, hsub, hM⟩ := h_sum_bound_13 F j (6 * p) (by omega)
  obtain ⟨h_j_prime_in_z, -, -⟩ := h_sum_bound_13 F (j - 1728) 1 le_rfl
  unfold j_point_height at degree_bound_eq_2
  rw [E_le_A] at hM
  rw [EB] at degree_bound_eq_2
  rw [measurable_shifted_pair] at h_j_in_z
  rw [h_finsupp_finite] at h_j_prime_in_z
  rw [finsupp_sum_finite] at cl_plus_aj_bound
  have key := Finset.sum_le_sum (s := s) fun v _ =>
    valuation_log_inequality_bound v hj hj' (m := 6 * p) (k := k) (valuation_six_p_implies_1728_unit hp0) (hk' v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div] at key
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_not_in_ideal_2 : log ((6 * p : ℕ) : ℝ) = log 6 + log p := by
    push_cast
    exact Real.log_mul (by norm_num) (by positivity)
  have reduction_coordinate_height_dichotomy : log 6 ≤ 2 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_log_bound_15 : log 3456 ≤ 8 * log 3 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [h_not_in_ideal_2] at hM
  unfold normalized_varying_places_height
  rw [schwarz_lemma_monotonicity, add_mul]
  have hsplit : ∀ a b c d e D : ℝ,
      (a + b + c / 3 + d / 2 + e / 24) / D = a / D + b / D + c / D / 3 + d / D / 2 + e / D / 24 := by
    intros; ring
  have v_le_bound_expr := div_le_div_of_nonneg_right key hd.le
  rw [hsplit] at v_le_bound_expr
  linarith

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
