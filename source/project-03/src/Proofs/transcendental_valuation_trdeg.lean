module
public import Proofs.valuation_trace_equivalence
public import Proofs.kaehler_differential_transcendental

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
namespace irreducible_polynomial_valuation_ratio

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendental_degree_one {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    Algebra.trdeg k K = 1 := by
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin k ({t} : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({t} : Set K)
  rw [Cardinal.mk_singleton] at hle
  have : Algebra.Transcendental k K := ⟨⟨t, ht⟩⟩
  exact le_antisymm hle (Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr this))

theorem kaehler_differential_generator [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    KaehlerDifferential.D k K t ≠ 0 ∧ ∀ w : Ω[K⁄k], ∃ a : K, w = a • KaehlerDifferential.D k K t := by
  obtain ⟨b, hb⟩ := kaehler_differential_basis.field_linear_independent_basis (transcendental_degree_one ht) t ht
  refine ⟨hb ▸ b.ne_zero (), fun w => ⟨b.repr w (), ?_⟩⟩
  rw [← hb]
  conv_lhs => rw [← b.sum_repr w]
  simp

theorem kaehler_differential_proportional [CharZero k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] {w : K}
    (hw : KaehlerDifferential.D k K w ≠ 0) (u : K) :
    KaehlerDifferential.D k K u = kaehler_differential_ratio_valuation_transcendence_main k K w u • KaehlerDifferential.D k K w := by
  obtain ⟨-, hrep⟩ := kaehler_differential_generator ht
  obtain ⟨a, ha⟩ := hrep (KaehlerDifferential.D k K u)
  obtain ⟨c, hc⟩ := hrep (KaehlerDifferential.D k K w)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hw (by rw [hc, zero_smul])
  have hex : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K w :=
    ⟨a / c, by rw [ha, hc, smul_smul, div_mul_cancel₀ a hc0]⟩
  rw [kaehler_differential_ratio_valuation_transcendence_main, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

variable {t : K} {P : k[X]} {O : ValuationSubring K}

theorem valuation_one_on_units {x : K} (hx : x ≠ 0) (h1 : x ∈ O) (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff x).mpr h1) ?_
  have h := O.valuation.map_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, map_one] at h
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).mpr h2) _
    _ = O.valuation x := mul_one _

theorem aeval_t_in_adjoin_t (hk : valuation_subring_contains_base k K O) (ht : t ∈ O) (f : k[X]) : aeval t f ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hk _) (pow_mem ht _)

theorem valuation_one_of_coprime {f : k[X]} (hO : type_extension_compatible k K t P O) (hc : IsCoprime P f) :
    O.valuation (aeval t f) = 1 := by
  obtain ⟨hk, ht, hq⟩ := hO
  obtain ⟨A, B, hAB⟩ := hc
  have hm : ∀ g : k[X], O.valuation (aeval t g) ≤ 1 := fun g =>
    (O.valuation_le_one_iff _).mpr (aeval_t_in_adjoin_t hk ht g)
  refine le_antisymm (hm f) (not_lt.mp fun hf => ?_)
  have h1 : aeval t A * aeval t P + aeval t B * aeval t f = 1 := by
    simpa using congrArg (aeval t) hAB
  have hA : O.valuation (aeval t A * aeval t P) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm A) _) (by rwa [one_mul])
  have hB : O.valuation (aeval t B * aeval t f) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_left (hm B) _) (by rwa [one_mul])
  have h := O.valuation.map_add_lt hA hB
  rw [h1, map_one] at h
  exact lt_irrefl _ h

theorem valuation_power_of_irreducible (hO : type_extension_compatible k K t P O) (hP : Irreducible P) {f : k[X]}
    (hf : f ≠ 0) : ∃ a : ℕ, O.valuation (aeval t f) = O.valuation (aeval t P) ^ a := by
  obtain ⟨a, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf hP
  refine ⟨a, ?_⟩
  rw [map_mul, map_pow, map_mul, map_pow,
    valuation_one_of_coprime hO ((hP.coprime_iff_not_dvd).mpr hg), mul_one]

theorem valuation_trichotomy_bound (hO : type_extension_compatible k K t P O) (hP : Irreducible P) (zero_character_bounded_denominator : aeval t P ≠ 0) {c : K}
    (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) : 1 ≤ O.valuation c ∨ O.valuation c ≤ O.valuation (aeval t P) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k c).mp hc
  have hs : aeval t s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval t r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  obtain ⟨a, ha⟩ := valuation_power_of_irreducible hO hP (f := r) (by rintro rfl; simp at hr)
  obtain ⟨b, hb⟩ := valuation_power_of_irreducible hO hP (f := s) (by rintro rfl; simp at hs)
  have hx1 : O.valuation (aeval t P) ≤ 1 := hO.2.2.le
  have hx0 : O.valuation (aeval t P) ≠ 0 := (Valuation.ne_zero_iff _).mpr zero_character_bounded_denominator
  rw [map_div₀, ha, hb]
  rcases le_or_gt a b with hab | hab
  · left
    rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hx0)), one_mul]
    exact pow_le_pow_right_of_le_one' hx1 hab
  · right
    obtain ⟨n, hn⟩ : ∃ n, a - b = n + 1 := ⟨a - b - 1, by omega⟩
    rw [div_eq_mul_inv, ← pow_sub₀ _ hx0 hab.le, hn, pow_succ]
    exact (mul_le_mul_left (pow_le_one' hx1 n) _).trans (one_mul _).le

theorem powers_linear_independent (hO : type_extension_compatible k K t P O) (hP : Irreducible P) (zero_character_bounded_denominator : aeval t P ≠ 0)
    {π : K} (hπ : is_uniformizer_valuation_transcendence_main K O π) (h : ∀ n : ℕ, O.valuation (aeval t P) ≤ O.valuation π ^ n) :
    LinearIndependent k⟮t⟯ fun n : ℕ => π ^ n := by
  classical
  obtain ⟨pi_in_ring, pi_ne_zero_2, hiff⟩ := hπ
  have hlt : O.valuation π < 1 := (hiff π pi_in_ring).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have h_val_lt_one : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).mpr pi_ne_zero_2
  have kernel_nonzero : ∀ (c d : k⟮t⟯) (i j : ℕ), c ≠ 0 → d ≠ 0 → i < j →
      O.valuation ((c : K) * π ^ i) ≠ O.valuation ((d : K) * π ^ j) := by
    intro c d i j hc hd hij heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have h_log_le_linear : (d : K) ≠ 0 := by exact_mod_cast hd
    have h_div_ne_zero : ((c / d : k⟮t⟯) : K) ≠ 0 := by exact_mod_cast div_ne_zero hc hd
    have hsplit : O.valuation π ^ (i + m + 1) = O.valuation π ^ (m + 1) * O.valuation π ^ i := by
      rw [← pow_add]
      congr 1
      omega
    rw [map_mul, map_mul, map_pow, map_pow, hsplit, ← mul_assoc] at heq
    have hcd : O.valuation (c : K) = O.valuation π ^ (m + 1) * O.valuation (d : K) := by
      rw [mul_right_cancel₀ (pow_ne_zero i h_val_lt_one) heq, mul_comm]
    have complex_sign_to_zmod2 : O.valuation ((c / d : k⟮t⟯) : K) = O.valuation π ^ (m + 1) := by
      rw [IntermediateField.coe_div, map_div₀]
      exact div_eq_of_eq_mul ((Valuation.ne_zero_iff _).mpr h_log_le_linear) hcd
    rcases valuation_trichotomy_bound hO hP zero_character_bounded_denominator (SetLike.coe_mem _) h_div_ne_zero with h1 | h1
    · rw [complex_sign_to_zmod2] at h1
      exact absurd h1 (not_le.mpr (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero m)))
    · rw [complex_sign_to_zmod2] at h1
      have h2 := h1.trans (h (m + 2))
      rw [pow_succ] at h2
      have h3 := mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr (pow_ne_zero (m + 1) h_val_lt_one))
      rw [mul_one] at h3
      exact absurd h2 (not_le.mpr h3)
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have hsum' : ∑ n ∈ s, (g n : K) * π ^ n = 0 := by
    simpa [Algebra.smul_def] using hsum
  rw [← Finset.sum_filter_of_ne (p := fun n => g n ≠ 0) (fun n _ hn h0 => hn (by simp [h0]))] at hsum'
  obtain ⟨j, hj, hmax⟩ := (s.filter fun n => g n ≠ 0).exists_max_image
    (fun n => O.valuation ((g n : K) * π ^ n)) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have h_gj_eq_zero : g j ≠ 0 := (Finset.mem_filter.mp hj).2
  have heq := O.valuation.map_sum_eq_of_lt hj fun n hn => by
    obtain ⟨hn, hnj⟩ := Finset.mem_sdiff.mp hn
    have hgn : g n ≠ 0 := (Finset.mem_filter.mp hn).2
    have hnj : n ≠ j := by simpa using hnj
    refine lt_of_le_of_ne (hmax n hn) ?_
    rcases lt_or_gt_of_ne hnj with hl | hl
    · exact kernel_nonzero _ _ _ _ hgn h_gj_eq_zero hl
    · exact (kernel_nonzero _ _ _ _ h_gj_eq_zero hgn hl).symm
  rw [hsum', map_zero, eq_comm, Valuation.zero_iff] at heq
  exact mul_ne_zero (by exact_mod_cast h_gj_eq_zero) (pow_ne_zero j pi_ne_zero_2) heq

theorem exists_no_uniform_bound [FiniteDimensional k⟮t⟯ K] (hO : type_extension_compatible k K t P O) (hP : Irreducible P)
    (zero_character_bounded_denominator : aeval t P ≠ 0) {π : K} (hπ : is_uniformizer_valuation_transcendence_main K O π) :
    ∃ n : ℕ, ¬ O.valuation (aeval t P) ≤ O.valuation π ^ n := by
  by_contra! h
  have : Finite ℕ := (powers_linear_independent hO hP zero_character_bounded_denominator hπ h).finite
  exact _root_.not_finite ℕ

theorem factorization_via_valuation [FiniteDimensional k⟮t⟯ K] (hO : type_extension_compatible k K t P O) (hP : Irreducible P)
    (zero_character_bounded_denominator : aeval t P ≠ 0) {π : K} (hπ : is_uniformizer_valuation_transcendence_main K O π) :
    ∃ (m : ℕ) (w : K), w ∈ O ∧ O.valuation w = 1 ∧ aeval t P = π ^ (m + 1) * w := by
  classical
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := exists_no_uniform_bound hO hP zero_character_bounded_denominator hπ
  obtain ⟨pi_in_ring, pi_ne_zero_2, hiff⟩ := hπ
  obtain ⟨hk, ht, integral_valued_implies_bounded_denominator⟩ := hO
  have hle : ∀ x ∈ O, O.valuation x < 1 → O.valuation x ≤ O.valuation π := fun x hx hx1 => by
    obtain ⟨y, hy, rfl⟩ := (hiff x hx).mp hx1
    rw [map_mul]
    exact (mul_le_mul_right ((O.valuation_le_one_iff y).mpr hy) _).trans (mul_one _).le
  have h_q_exists := hle _ (aeval_t_in_adjoin_t hk ht P) integral_valued_implies_bounded_denominator
  have hn := Nat.find_spec homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h0 : Nat.find homogeneous_poly_eval_bound_galois_valuation_analytic_structure ≠ 0 := fun h => hn (by rw [h, pow_zero]; exact integral_valued_implies_bounded_denominator.le)
  have h1 : Nat.find homogeneous_poly_eval_bound_galois_valuation_analytic_structure ≠ 1 := fun h => hn (by rw [h, pow_one]; exact h_q_exists)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find homogeneous_poly_eval_bound_galois_valuation_analytic_structure = m + 2 := ⟨Nat.find homogeneous_poly_eval_bound_galois_valuation_analytic_structure - 2, by omega⟩
  rw [hm] at hn
  have exists_orthogonal_nilpotent_element : O.valuation (aeval t P) ≤ O.valuation π ^ (m + 1) :=
    not_not.mp (Nat.find_min homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by omega : m + 1 < Nat.find homogeneous_poly_eval_bound_galois_valuation_analytic_structure))
  have h_pi_in_subring : π ^ (m + 1) ≠ 0 := pow_ne_zero _ pi_ne_zero_2
  have hq : aeval t P = π ^ (m + 1) * (aeval t P / π ^ (m + 1)) := by field_simp
  set w := aeval t P / π ^ (m + 1)
  have h_val_lt_one : O.valuation π ^ (m + 1) ≠ 0 := by rw [← map_pow]; exact (Valuation.ne_zero_iff _).mpr h_pi_in_subring
  have hw1 : O.valuation w ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr h_val_lt_one)).mpr exists_orthogonal_nilpotent_element
  have h_w_bound_2 : w ∈ O := (O.valuation_le_one_iff w).mp hw1
  refine ⟨m, w, h_w_bound_2, le_antisymm hw1 (not_lt.mp fun hlt => hn ?_), hq⟩
  rw [hq, map_mul, map_pow, pow_succ]
  exact mul_le_mul_right (hle w h_w_bound_2 hlt) _

end irreducible_polynomial_valuation_ratio

open Polynomial irreducible_polynomial_valuation_ratio in
theorem main_result_valuation_transcendence_main_3 : irreducible_polynomial_valuation_ratio := by
  intro hD k K _ _ _ _ t P O π ht hfin hP hO hπ
  set s := kaehler_differential_ratio_valuation_transcendence_main k K t π
  by_cases hs : s = 0
  · simp [hs]
  have zero_character_bounded_denominator : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  obtain ⟨h_diff_det_2, -⟩ := kaehler_differential_generator (K := K) ht
  have h_pi_2 : KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t :=
    kaehler_differential_proportional ht h_diff_det_2 π
  have h_val_bound_4 : KaehlerDifferential.D k K π ≠ 0 := by
    rw [h_pi_2]
    exact smul_ne_zero hs h_diff_det_2
  obtain ⟨m, w, h_w_bound_2, hw1, hqw⟩ := factorization_via_valuation hO hP zero_character_bounded_denominator hπ
  obtain ⟨pi_in_ring, pi_ne_zero_2, hiff⟩ := hπ
  have h_derivation_vanishes : kaehler_differential_ratio_valuation_transcendence_main k K π w ∈ O := hD k K t ht hfin O π hO.1 ⟨pi_in_ring, pi_ne_zero_2, hiff⟩ w h_w_bound_2
  set d := kaehler_differential_ratio_valuation_transcendence_main k K π w
  have diagonal_neg_x : KaehlerDifferential.D k K w = d • KaehlerDifferential.D k K π :=
    kaehler_differential_proportional ht h_val_bound_4 w
  have key : aeval t (derivative P) = π ^ m * (((m + 1 : ℕ) : K) * w + π * d) * s := by
    apply smul_left_injective K h_diff_det_2
    simp only
    rw [← Derivation.map_aeval, hqw, Derivation.leibniz, Derivation.leibniz_pow, diagonal_neg_x, h_pi_2, Nat.add_sub_cancel]
    module
  have h_val_ne_zero : O.valuation π < 1 := (hiff π pi_in_ring).mpr ⟨1, O.one_mem, (mul_one π).symm⟩
  have is_algebraic_adjoin : ((m + 1 : ℕ) : K) = algebraMap k K ((m + 1 : ℕ) : k) := (map_natCast _ _).symm
  have hc0 : ((m + 1 : ℕ) : K) ≠ 0 := by
    rw [is_algebraic_adjoin]
    exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hc1 : O.valuation ((m + 1 : ℕ) : K) = 1 := by
    refine valuation_one_on_units hc0 (by rw [is_algebraic_adjoin]; exact hO.1 _) ?_
    rw [is_algebraic_adjoin, ← map_inv₀]
    exact hO.1 _
  have hU : O.valuation (((m + 1 : ℕ) : K) * w + π * d) = 1 := by
    have hlt : O.valuation (π * d) < O.valuation (((m + 1 : ℕ) : K) * w) := by
      rw [map_mul, map_mul, hc1, hw1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right ((O.valuation_le_one_iff d).mpr h_derivation_vanishes) _)
        (by rwa [mul_one])
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_mul, hc1, hw1, one_mul]
  have hP' : O.valuation (aeval t (derivative P)) = 1 := valuation_one_of_coprime hO hP.separable
  have hX : s * aeval t P / π * (((m + 1 : ℕ) : K) * w + π * d) = aeval t (derivative P) * w := by
    rw [key, hqw]
    field_simp
    ring
  have maps_to_approx : O.valuation (s * aeval t P / π) = 1 := by
    have h := congrArg O.valuation hX
    rwa [map_mul, map_mul, hU, hP', hw1, mul_one, mul_one] at h
  refine ⟨(O.valuation_le_one_iff _).mp maps_to_approx.le, ?_⟩
  rw [← inv_div]
  exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, maps_to_approx, inv_one])

end bounded_height_framework.valuation_transcendence_main
