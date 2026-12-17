import Proofs.diophantine_approximation_frame

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace conic_square_diophantine_lemmas

lemma integer_square_mod_four (a : ℤ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · left
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this]; omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [this]; omega

lemma odd_square_mod_eight (a : ℤ) (h : a % 2 = 1) : ∃ t, a ^ 2 = 8 * t + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨t, by rw [hk]; linear_combination 4 * ht⟩

lemma odd_integer_coprime_to_two (a : ℤ) (h : a % 2 = 1) : IsCoprime a 2 :=
  ⟨1, -(a / 2), by omega⟩

lemma coprime_not_both_even {a b : ℤ} (h : IsCoprime a b) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    False := by
  have := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
  rcases Int.isUnit_iff.mp this with h2 | h2 <;> norm_num at h2

lemma coprime_product_square_factor {a b c : ℤ} (h : IsCoprime a b) (hab : a * b = c ^ 2) (ha : 0 < a) :
    ∃ a0, a = a0 ^ 2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_isCoprime h hab
  · exact ⟨a0, h0⟩
  · nlinarith [sq_nonneg a0]

lemma scaled_square_implies_square {e M Y : ℤ} (he : e ≠ 0) (h : e ^ 2 * M = Y ^ 2) : ∃ t, M = t ^ 2 := by
  have hd : e ^ 2 ∣ Y ^ 2 := ⟨M, h.symm⟩
  obtain ⟨t, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
  refine ⟨t, ?_⟩
  have : e ^ 2 * (M - t ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) he
  · linarith

lemma reduce (m n k : ℤ) (hmn : IsCoprime m n) (hn : n ≠ 0) (hpos : 0 < m ^ 2 - n ^ 2)
    (hk : (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2) :
    ∃ x y d z : ℤ, IsCoprime x y ∧ y ≠ 0 ∧ y % 2 = 0 ∧ x ^ 2 ≤ m ^ 2 ∧
      x ^ 2 - y ^ 2 = d ^ 2 ∧ x ^ 2 + 7 * y ^ 2 = z ^ 2 := by
  have coprime_sq : IsCoprime (m ^ 2) n := hmn.pow_left
  have sq_nonneg_2 : 0 ≤ n ^ 2 := sq_nonneg n
  by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
  · obtain ⟨t1, height_eq_one_when_in_ring⟩ := odd_square_mod_eight m hodd.1
    obtain ⟨t2, height_of_pair_u_one⟩ := odd_square_mod_eight n hodd.2
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = t1 - t2 := ⟨_, rfl⟩
    have z_sub_x_ne_zero : m ^ 2 - n ^ 2 = 8 * κ := by rw [hκ]; linarith
    have h_m_bound : m ^ 2 + 7 * n ^ 2 = 8 * (κ + n ^ 2) := by linarith
    have kappa_pos : 0 < κ := by linarith
    have transfer_prop_a : (8 : ℤ) ^ 2 ∣ k ^ 2 := ⟨κ * (κ + n ^ 2), by rw [← hk, z_sub_x_ne_zero, h_m_bound]; ring⟩
    obtain ⟨k', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp transfer_prop_a
    have H_product_rule : κ * (κ + n ^ 2) = k' ^ 2 := by
      have h_size_bound : (64 : ℤ) * (κ * (κ + n ^ 2)) = 64 * k' ^ 2 := by
        rw [z_sub_x_ne_zero, h_m_bound] at hk; linear_combination hk
      exact mul_left_cancel₀ (by norm_num) h_size_bound
    have hcop : IsCoprime κ (κ + n ^ 2) := by
      have h1 : IsCoprime (8 * κ) n := by
        have := coprime_sq.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = 8 * κ by linarith] at this
      have h2 : IsCoprime κ n := h1.of_isCoprime_of_dvd_left (dvd_mul_left κ 8)
      have h3 : IsCoprime κ (n ^ 2) := h2.pow_right
      have := h3.add_mul_right_right 1
      rwa [show n ^ 2 + 1 * κ = κ + n ^ 2 by ring] at this
    obtain ⟨a0, ha0⟩ := coprime_product_square_factor hcop H_product_rule kappa_pos
    obtain ⟨index_three, corollary_Q⟩ := coprime_product_square_factor hcop.symm (by rw [mul_comm]; exact H_product_rule) (by positivity)
    refine ⟨index_three, a0, n, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : IsCoprime (a0 ^ 2) (index_three ^ 2) := by rw [← ha0, ← corollary_Q]; exact hcop
      exact ((this.of_isCoprime_of_dvd_left (dvd_pow_self a0 two_ne_zero)).of_isCoprime_of_dvd_right
        (dvd_pow_self index_three two_ne_zero)).symm
    · rintro rfl; simp at ha0; linarith
    · have := integer_square_mod_four a0; have := integer_square_mod_four index_three; have := integer_square_mod_four n
      omega
    · linarith
    · linarith
    · linarith
  · have hX : (m ^ 2 - n ^ 2) % 2 = 1 := by
      have := integer_square_mod_four m; have := integer_square_mod_four n
      have kernel_nonzero_3 : ¬ (m % 2 = 0 ∧ n % 2 = 0) := fun h => coprime_not_both_even hmn h.1 h.2
      omega
    have hc : IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + 7 * n ^ 2) := by
      have c1 : IsCoprime (m ^ 2 - n ^ 2) n := by
        have := coprime_sq.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = m ^ 2 - n ^ 2 by ring] at this
      have c2 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3) := (odd_integer_coprime_to_two _ hX).pow_right
      have matrix_divisibility_implies_subspace_preservation : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3 * n ^ 2) := c2.mul_right c1.pow_right
      have := matrix_divisibility_implies_subspace_preservation.add_mul_right_right 1
      rwa [show 2 ^ 3 * n ^ 2 + 1 * (m ^ 2 - n ^ 2) = m ^ 2 + 7 * n ^ 2 by ring] at this
    obtain ⟨d0, moller_character_formula⟩ := coprime_product_square_factor hc hk hpos
    obtain ⟨z0, norm_nonneg_z⟩ := coprime_product_square_factor hc.symm (by rw [mul_comm]; exact hk) (by positivity)
    refine ⟨m, n, d0, z0, hmn, hn, ?_, le_refl _, moller_character_formula, norm_nonneg_z⟩
    have := integer_square_mod_four m; have := integer_square_mod_four n; have := integer_square_mod_four d0
    omega


lemma coprime_hypotenuse_from_sum_seven_squares {X y Z : ℤ} (h_x_eq_four_y_sq : IsCoprime X y) (morphism_evaluation_at_points : Z ^ 2 = X ^ 2 + 7 * y ^ 2) :
    IsCoprime X Z := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpX prime_int_p
  have hX : (p : ℤ) ∣ X := Int.natCast_dvd.mpr hpX
  have hZ' : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr prime_int_p
  have hunit : ∀ w : ℤ, (p : ℤ) ∣ w → IsCoprime X w → False := by
    intro w hw hc
    have := hc.isUnit_of_dvd' hX hw
    rw [Int.isUnit_iff] at this
    rcases this with h | h
    · have : p = 1 := by exact_mod_cast h
      exact hp.one_lt.ne' this
    · have : (0 : ℤ) ≤ p := by positivity
      omega
  have h7 : (p : ℤ) ∣ 7 * y ^ 2 := by
    have : 7 * y ^ 2 = Z * Z - X * X := by linear_combination -morphism_evaluation_at_points
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hZ' _) (dvd_mul_of_dvd_left hX _)
  rcases Int.Prime.dvd_mul hp h7 with h | h
  · have h_nonneg_3 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (by simpa using h)
    subst h_nonneg_3
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨Z', rfl⟩ := hZ'
    have hy2 : ((7 : ℕ) : ℤ) ∣ y ^ 2 := ⟨Z' ^ 2 - X' ^ 2, by
      push_cast at morphism_evaluation_at_points ⊢
      have h' : 7 * (y ^ 2 - 7 * (Z' ^ 2 - X' ^ 2)) = 0 := by linear_combination -morphism_evaluation_at_points
      omega⟩
    exact hunit y (Int.Prime.dvd_pow' hp hy2) h_x_eq_four_y_sq
  · have hy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr h)
    exact hunit y hy h_x_eq_four_y_sq

theorem no_nontrivial_conic_square_solution (N : ℕ) : ∀ m n k : ℤ, m.natAbs = N → IsCoprime m n → n ≠ 0 →
    (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2 → m ^ 2 = n ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n k hN hmn hn hk
  by_contra kernel_nonzero_3
  have hpos : 0 < m ^ 2 - n ^ 2 := by
    rcases lt_or_gt_of_ne kernel_nonzero_3 with h | h
    · exfalso
      have h7 : 0 < m ^ 2 + 7 * n ^ 2 := by positivity
      nlinarith [sq_nonneg k]
    · linarith
  obtain ⟨x, y, d, z, hxy, hy0, h_eventually_dual_zero, hxm, hd, hz⟩ := reduce m n k hmn hn hpos hk
  obtain ⟨X, h_ratio_quantity_eq⟩ : ∃ X, X = |x| := ⟨_, rfl⟩
  have hX2 : X ^ 2 = x ^ 2 := by rw [h_ratio_quantity_eq]; exact sq_abs x
  have h_x_eq_four_y_sq : IsCoprime X y := by
    rcases abs_choice x with h | h <;> rw [h_ratio_quantity_eq, h]
    exacts [hxy, hxy.neg_left]
  have h_x_mod_two : X % 2 = 1 := by
    by_contra h
    exact coprime_not_both_even h_x_eq_four_y_sq (by omega) h_eventually_dual_zero
  have h_log_height_nonneg_3 : 0 < X := by
    have : 0 ≤ X := by rw [h_ratio_quantity_eq]; exact abs_nonneg x
    omega
  have hdy : IsCoprime d y := by
    have h1 : IsCoprime (X ^ 2) y := h_x_eq_four_y_sq.pow_left
    rw [show X ^ 2 = d ^ 2 + y * y by linear_combination hX2 + hd] at h1
    exact (h1.of_add_mul_left_left).of_isCoprime_of_dvd_left (dvd_pow_self d two_ne_zero)
  have d_odd : d % 2 = 1 := by
    have := integer_square_mod_four d; have := integer_square_mod_four X; have := integer_square_mod_four y
    have : d ^ 2 + y ^ 2 = X ^ 2 := by linear_combination -hX2 - hd
    omega
  have existence_special_eigenvector : PythagoreanTriple d y X := by
    unfold PythagoreanTriple; linear_combination -hX2 - hd
  obtain ⟨g, h, main_theorem_assembly_3, hyg, indep_transfer_2, hgh, embed_extended_into_augmented, -⟩ := PythagoreanTriple.coprime_classification' existence_special_eigenvector
    (Int.isCoprime_iff_gcd_eq_one.mp hdy) d_odd h_log_height_nonneg_3
  have hg0 : g ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have four_a_sq_bound : X % 4 = 1 := by
    have := integer_square_mod_four g; have := integer_square_mod_four h
    omega
  obtain ⟨Z, z_def_2⟩ : ∃ Z, Z = |z| := ⟨_, rfl⟩
  have hZ2 : Z ^ 2 = X ^ 2 + 7 * y ^ 2 := by
    rw [z_def_2, sq_abs]; linear_combination -hz - hX2
  have h_y_sq_pos : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
  have h_z_nonneg : 0 ≤ Z := by rw [z_def_2]; exact abs_nonneg z
  have h_subset_3 : X < Z := by nlinarith
  have z_odd : Z % 2 = 1 := by
    have := integer_square_mod_four Z; have := integer_square_mod_four X; have := integer_square_mod_four y
    omega
  obtain ⟨P, hP⟩ : ∃ P, Z - X = 2 * P := ⟨(Z - X) / 2, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Z + X = 2 * Q := ⟨(Z + X) / 2, by omega⟩
  have hXe : X = Q - P := by linarith
  have h_comap_ker : Z = P + Q := by linarith
  have hP0 : 0 < P := by linarith
  have h_log_height_nonneg_2 : 0 < Q := by linarith
  have hPQ : P * Q = 7 * (g * h) ^ 2 := by
    have h4 : 4 * (P * Q) = 4 * (7 * (g * h) ^ 2) := by
      have h' := hZ2
      rw [hXe, h_comap_ker, hyg] at h'; linear_combination h'
    exact mul_left_cancel₀ (by norm_num) h4
  have h_is_coprime_2 : IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := coprime_hypotenuse_from_sum_seven_squares h_x_eq_four_y_sq hZ2
    exact ⟨b - a, a + b, by rw [hXe, h_comap_ker] at hab; linear_combination hab⟩
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hsplit : ∃ i j : ℤ, X = i ^ 2 - 7 * j ^ 2 ∧ i * j = g * h ∧ IsCoprime i j ∧ i ≠ 0 := by
    rcases h7.dvd_or_dvd ⟨(g * h) ^ 2, hPQ⟩ with ⟨P', rfl⟩ | ⟨Q', rfl⟩
    · have h1 : P' * Q = (g * h) ^ 2 := by
        have : 7 * (P' * Q) = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P' Q := h_is_coprime_2.of_isCoprime_of_dvd_left (dvd_mul_left P' 7)
      obtain ⟨ring_int_embedding, hj0⟩ := coprime_product_square_factor hc h1 (by linarith)
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := coprime_product_square_factor hc.symm (by rw [mul_comm]; exact h1) h_log_height_nonneg_2
      have hsq : (i0 * ring_int_embedding) ^ 2 = (g * h) ^ 2 := by rw [mul_pow, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi, ← hj0, ← h1]; ring
      have hij : IsCoprime i0 ring_int_embedding := by
        have : IsCoprime (i0 ^ 2) (ring_int_embedding ^ 2) := by rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi, ← hj0]; exact hc.symm
        exact
          (this.of_isCoprime_of_dvd_left (dvd_pow_self i0 two_ne_zero)).of_isCoprime_of_dvd_right
          (dvd_pow_self ring_int_embedding two_ne_zero)
      have h_not_in_ideal : i0 ≠ 0 := by rintro rfl; simp at kernel_preservation_bounded_height_polynomials_and_eigenform_exi; linarith
      rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact ⟨i0, ring_int_embedding, by rw [hXe, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0], he, hij, h_not_in_ideal⟩
      · exact ⟨i0, -ring_int_embedding, by rw [hXe, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0]; ring, by linear_combination -he, hij.neg_right, h_not_in_ideal⟩
    · exfalso
      have h1 : P * Q' = (g * h) ^ 2 := by
        have : 7 * (P * Q') = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P Q' := h_is_coprime_2.of_isCoprime_of_dvd_right (dvd_mul_left Q' 7)
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := coprime_product_square_factor hc h1 hP0
      obtain ⟨ring_int_embedding, hj0⟩ := coprime_product_square_factor hc.symm (by rw [mul_comm]; exact h1) (by linarith)
      have h_x_eq_e : X = 7 * ring_int_embedding ^ 2 - i0 ^ 2 := by rw [hXe, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0]
      have := integer_square_mod_four i0; have := integer_square_mod_four ring_int_embedding
      omega
  obtain ⟨i, j, h_x_eq_e, hij, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hsplit
  obtain ⟨e, k, ⟨f, rfl⟩, ⟨l, rfl⟩, rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show i ∣ g * h from ⟨j, hij.symm⟩)
  have he0 : e ≠ 0 := left_ne_zero_of_mul kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hj : j = f * l := by
    have : (e * k) * (j - f * l) = 0 := by linear_combination hij
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    · linarith
  subst hj
  have heq : e ^ 2 * (k ^ 2 - f ^ 2) = l ^ 2 * (k ^ 2 + 7 * f ^ 2) := by
    linear_combination indep_transfer_2 - h_x_eq_e
  have rational_in_zmultiples_implies_zero : f ≠ 0 := right_ne_zero_of_mul hg0
  have h_last_bound : l ≠ 0 := right_ne_zero_of_mul height_bound_with_discriminant_height_and_lattice_definitions
  obtain ⟨t, ht⟩ := scaled_square_implies_square he0 (show e ^ 2 * ((k ^ 2 - f ^ 2) * (k ^ 2 + 7 * f ^ 2)) =
    (l * (k ^ 2 + 7 * f ^ 2)) ^ 2 by linear_combination (k ^ 2 + 7 * f ^ 2) * heq)
  have hkf : IsCoprime k f := by
    have hc : IsCoprime (e * f) (k * l) := Int.isCoprime_iff_gcd_eq_one.mpr hgh
    exact ((hc.of_isCoprime_of_dvd_left (dvd_mul_left f e)).of_isCoprime_of_dvd_right
      (dvd_mul_right k l)).symm
  have h_coeff_integrality : k ^ 2 ≤ (k * l) ^ 2 :=
    Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right k l) height_bound_with_discriminant_height_and_lattice_definitions)
  have hg1 : 0 < (e * f) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg0))
  have submodule_inclusion : (k * l) ^ 2 < X ^ 2 := by
    rw [indep_transfer_2]; nlinarith [sq_nonneg (k * l), sq_nonneg ((k * l) ^ 2)]
  have final_assembly_result : k ^ 2 < m ^ 2 := by linarith
  have hlt : k.natAbs < N := by rw [← hN]; exact Int.natAbs_lt_iff_sq_lt.mpr final_assembly_result
  have h_ih_result := ih _ hlt k f t rfl hkf rational_in_zmultiples_implies_zero ht
  rw [h_ih_result, sub_self, mul_zero] at heq
  have hf2 : 0 < f ^ 2 := lt_of_le_of_ne (sq_nonneg f) (Ne.symm (pow_ne_zero 2 rational_in_zmultiples_implies_zero))
  have : l ^ 2 * (f ^ 2 + 7 * f ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h_last_bound) (by
      have z_sub_x_ne_zero : 0 < f ^ 2 + 7 * f ^ 2 := by linarith
      exact z_sub_x_ne_zero.ne')
  exact this heq.symm


lemma sqrt_two_irrational (t : ℚ) : t ^ 2 ≠ 2 := by
  intro h
  have hs : IsSquare ((2 : ℤ) : ℚ) := ⟨t, by push_cast; rw [← h]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp hs
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> norm_num at hr

lemma t_sq_minus_one_times_t_sq_plus_seven_square (t v : ℚ) (h : (t ^ 2 - 1) * (t ^ 2 + 7) = v ^ 2) : t ^ 2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = t.num := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = t.den := ⟨_, rfl⟩
  have h_nonneg_cast : n ≠ 0 := by rw [hn]; exact_mod_cast t.den_nz
  have quadratic_form_real_part_nonnegativity : (n : ℚ) ≠ 0 := by exact_mod_cast h_nonneg_cast
  have hmt : (m : ℚ) = t * n := by rw [hm, hn]; push_cast; exact (Rat.mul_den_eq_num t).symm
  have hsq : IsSquare (((m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) : ℤ) : ℚ) :=
    ⟨v * n ^ 2, by push_cast; rw [hmt]; linear_combination (n : ℚ) ^ 4 * h⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hcop : IsCoprime m n := by
    rw [Int.isCoprime_iff_nat_coprime, hm, hn, Int.natAbs_natCast]; exact t.reduced
  have hmn := no_nontrivial_conic_square_solution _ m n k rfl hcop h_nonneg_cast (by rw [hk]; ring)
  have h' : (m : ℚ) ^ 2 = (n : ℚ) ^ 2 := by exact_mod_cast hmn
  rw [hmt] at h'
  have h2 : (n : ℚ) ^ 2 * (t ^ 2 - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) quadratic_form_real_part_nonnegativity
  · linarith

lemma w_ne_one_and_w_minus_four_is_square (w be d n : ℚ) (hbe : be ≠ 0) (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n)
    (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n) :
    w ≠ 1 ∧ (w ≠ 2 → ∃ r, w * (w - 4) = r ^ 2) := by
  have h_index_one_expand : 0 < be ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hbe))
  refine ⟨?_, fun exists_lift_with_decomposition => ?_⟩
  · rintro rfl
    norm_num at e1 e2
    nlinarith [sq_nonneg d]
  · have hq : w ^ 2 - 4 * w + 2 ≠ 0 := by
      intro h0
      have : be ^ 2 = 0 := by rw [e1, h0]; ring
      exact hbe (pow_eq_zero_iff two_ne_zero |>.mp this)
    have h_pullback_base : (w - 2) * be ≠ 0 := mul_ne_zero (sub_ne_zero.mpr exists_lift_with_decomposition) hbe
    refine ⟨d * (w ^ 2 - 4 * w + 2) / ((w - 2) * be), ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 h_pullback_base)]
    linear_combination w * (w - 4) * (w - 2) ^ 2 * e1 - (w ^ 2 - 4 * w + 2) ^ 2 * e2

lemma no_two_solutions_with_w_and_two_over_w (w be d d' n n' : ℚ) (hbe : be ≠ 0) (hw0 : w ≠ 0)
    (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n) (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n)
    (h_finrank_sum_eq : be ^ 2 = ((2 / w) ^ 2 - 4 * (2 / w) + 2) ^ 2 * n')
    (finrank_dual_sum : d' ^ 2 = (2 / w) * (2 / w - 4) * (2 / w - 2) ^ 2 * n') : False := by
  obtain ⟨h1, h2⟩ := w_ne_one_and_w_minus_four_is_square w be d n hbe e1 e2
  obtain ⟨h_coeff_eq_9, h2'⟩ := w_ne_one_and_w_minus_four_is_square (2 / w) be d' n' hbe h_finrank_sum_eq finrank_dual_sum
  have exists_lift_with_decomposition : w ≠ 2 := by rintro rfl; norm_num at h_coeff_eq_9
  obtain ⟨r, hr⟩ := h2 exists_lift_with_decomposition
  obtain ⟨s, hs⟩ := h2' (by
    intro h
    apply h1
    rw [div_eq_iff hw0] at h
    linarith)
  have ht : (s * w / 2) ^ 2 = 1 - 2 * w := by
    have : s ^ 2 * w ^ 2 = 4 - 8 * w := by
      rw [← hs]; field_simp; ring
    linear_combination this / 4
  have := t_sq_minus_one_times_t_sq_plus_seven_square (s * w / 2) (2 * r) (by rw [ht]; linear_combination 4 * hr)
  rw [ht] at this
  exact hw0 (by linarith)


lemma sum_fourth_powers_identity {R : Type*} [CommRing R] (x y W : R) (h : (x + y) ^ 2 = W * x * y) :
    (x ^ 4 + y ^ 4) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * (x ^ 4 * y ^ 4) ∧
    (x ^ 4 - y ^ 4) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * (x ^ 4 * y ^ 4) := by
  have h1 : x ^ 4 + y ^ 4 = (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2) := by
    linear_combination (x ^ 2 + y ^ 2 + (W - 2) * x * y) * h
  constructor
  · rw [h1]; ring
  · linear_combination (x ^ 4 + y ^ 4 + (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2)) * h1

lemma no_solution_when_w_sq_plus_two_eq_zero {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 + 2 = 0) : False := by
  have h : ((8 * d ^ 2 - 9 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 8 * e2 - 9 * e1 + (n : R) * (-W ^ 2 + 8 * W - 18) * hW
  have h' : (8 * d ^ 2 - 9 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply sqrt_two_irrational (4 * d / (3 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero three_ne_zero hbe))]
  linear_combination 2 * h'

lemma no_solution_when_w_sq_minus_four_w_plus_eight_eq_zero {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 - 4 * W + 8 = 0) :
    False := by
  have h : ((9 * d ^ 2 - 8 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 9 * e2 - 8 * e1 + (n : R) * (W ^ 2 - 4 * W - 4) * hW
  have h' : (9 * d ^ 2 - 8 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply sqrt_two_irrational (3 * d / (2 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hbe))]
  linear_combination h'

lemma combined_construction {R : Type*} [Field R] [CharZero R] (W W' : R) (be d d' n n' : ℚ) (hbe : be ≠ 0)
    (h_w_prime_times_w : W * W' = 2)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n)
    (h_finrank_sum_eq : (be : R) ^ 2 = (W' ^ 2 - 4 * W' + 2) ^ 2 * n')
    (finrank_dual_sum : (d' : R) ^ 2 = W' * (W' - 4) * (W' - 2) ^ 2 * n') : False := by
  have h_sq_ne_zero : (be : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Rat.cast_ne_zero.mpr hbe)
  have h_w_nonneg : W ≠ 0 := by rintro rfl; simp at h_w_prime_times_w
  have hq : W ^ 2 - 4 * W + 2 ≠ 0 := by intro h0; apply h_sq_ne_zero; rw [e1, h0]; ring
  have hn : (n : R) ≠ 0 := by intro h0; apply h_sq_ne_zero; rw [e1, h0]; ring
  have hx : (W' ^ 2 - 4 * W' + 2) * W ^ 2 = 2 * (W ^ 2 - 4 * W + 2) := by
    linear_combination (W' * W + 2 - 4 * W) * h_w_prime_times_w
  have h_delta_bound_4 : W ^ 4 * n = 4 * n' := by
    have key : (W ^ 2 - 4 * W + 2) ^ 2 * (W ^ 4 * n - 4 * n') = 0 := by
      linear_combination (-W ^ 4) * e1 + W ^ 4 * h_finrank_sum_eq +
        (n' : R) * ((W' ^ 2 - 4 * W' + 2) * W ^ 2 + 2 * (W ^ 2 - 4 * W + 2)) * hx
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hq
    · linear_combination h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, W ^ 4 = ρ := ⟨4 * n' / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination h_delta_bound_4⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ, (W ^ 2 - 4 * W + 2) ^ 2 = τ := ⟨be ^ 2 / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination -e1⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ, 2 * W ^ 3 - 5 * W ^ 2 + 4 * W = c := ⟨(ρ + 4 - τ) / 4, by
    push_cast; linear_combination (1 / 4 : R) * hρ - (1 / 4 : R) * hτ⟩
  have h_linear_map_2 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) * W +
      ((5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ : ℚ) : R) = 0 := by
    push_cast
    linear_combination (4 * (c : R) + 45 - 34 * W) * hρ +
      (16 - 5 * (c : R) + (20 - 2 * (c : R)) * W + 17 * W ^ 2) * hc
  by_cases hL : (2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) = 0
  · have hf : 4 * (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1) = 0 := by
      have h0 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) = 0 := by rw [hL]; simp
      push_cast at h0
      linear_combination h0 + (2 * ((c : R) + (2 * W ^ 3 - 5 * W ^ 2 + 4 * W)) - 40) * hc +
        34 * hρ
    rcases mul_eq_zero.mp hf with hf | hf
    · rcases mul_eq_zero.mp hf with hf | hf
      · rcases mul_eq_zero.mp hf with hf | hf
        · norm_num at hf
        · exact no_solution_when_w_sq_plus_two_eq_zero W be d n hbe e1 e2 hf
      · exact no_solution_when_w_sq_minus_four_w_plus_eight_eq_zero W be d n hbe e1 e2 hf
    · have z_sub_x_ne_zero : (W' ^ 2 - 4 * W' + 8) * W ^ 2 = 0 := by
        linear_combination 4 * hf + (W' * W + 2 - 4 * W) * h_w_prime_times_w
      rcases mul_eq_zero.mp z_sub_x_ne_zero with z_sub_x_ne_zero | z_sub_x_ne_zero
      · exact no_solution_when_w_sq_minus_four_w_plus_eight_eq_zero W' be d' n' hbe h_finrank_sum_eq finrank_dual_sum z_sub_x_ne_zero
      · exact h_w_nonneg (pow_eq_zero_iff two_ne_zero |>.mp z_sub_x_ne_zero)
  · obtain ⟨w, hw⟩ : ∃ w : ℚ, W = w :=
      ⟨-(5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ) / (2 * c ^ 2 - 40 * c + 34 * ρ + 64), by
        rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hL)]
        push_cast at h_linear_map_2 ⊢
        linear_combination h_linear_map_2⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact h_w_nonneg hw
    have hW' : W' = ((2 / w : ℚ) : R) := by
      push_cast; rw [← hw, eq_div_iff h_w_nonneg]; linear_combination h_w_prime_times_w
    rw [hw] at e1 e2
    rw [hW'] at h_finrank_sum_eq finrank_dual_sum
    exact no_two_solutions_with_w_and_two_over_w w be d d' n n' hbe hw0 (by exact_mod_cast e1) (by exact_mod_cast e2)
      (by exact_mod_cast h_finrank_sum_eq) (by exact_mod_cast finrank_dual_sum)

end conic_square_diophantine_lemmas
theorem conic_square_diophantine_lemmas : no_rational_independent_solution := by
  intro R _ _ u hu hY
  obtain ⟨σ, α, A, B, C, E, hα, hA, hB, hC, hE, h1, h2⟩ := hY
  obtain ⟨hsum, kernel_nonzero_3, h_lift_preserves_pair⟩ := hu
  beta_reduce at hA hB hC hE
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    rw [← hsum, ← Equiv.sum_comp σ u, Fin.sum_univ_four]
  have h_rs_bound : (u (σ 0) : R) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by exact_mod_cast hs
  have hbe : u (σ 0) + u (σ 1) ≠ 0 := h_lift_preserves_pair _ _ (σ.injective.ne (by decide))
  have h_measure_bound : ∀ i, (u i : R) ≠ 0 := fun i => Rat.cast_ne_zero.mpr (kernel_nonzero_3 i)
  have h_poly_coeff_nonneg : A ≠ 0 := by rintro rfl; apply h_measure_bound (σ 0); linear_combination -hA
  have hB0 : B ≠ 0 := by rintro rfl; apply h_measure_bound (σ 1); linear_combination -hB
  have valuation_compat_2 : C ≠ 0 := by rintro rfl; apply h_measure_bound (σ 2); linear_combination hC
  have h_e_eq_zero : E ≠ 0 := by rintro rfl; apply h_measure_bound (σ 3); linear_combination hE
  have hAB : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 h_poly_coeff_nonneg) (pow_ne_zero 2 hB0)
  have hCE : C ^ 2 * E ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 valuation_compat_2) (pow_ne_zero 2 h_e_eq_zero)
  obtain ⟨W, h_span⟩ : ∃ W : R, W = α ^ 2 * A ^ 2 * B ^ 2 / (C ^ 2 * E ^ 2) := ⟨_, rfl⟩
  obtain ⟨W', h_w_def_3⟩ : ∃ W' : R, W' = α ^ 2 * C ^ 2 * E ^ 2 / (A ^ 2 * B ^ 2) := ⟨_, rfl⟩
  have h_w_prime_times_w : W * W' = 2 := by
    rw [h_span, h_w_def_3, div_mul_div_comm, div_eq_iff (mul_ne_zero hCE hAB)]
    linear_combination (A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2) * hα
  have hxy : (C ^ 2 + E ^ 2) ^ 2 = W * C ^ 2 * E ^ 2 := by
    rw [h2, h_span, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hCE]; ring
  have hab : (A ^ 2 + B ^ 2) ^ 2 = W' * A ^ 2 * B ^ 2 := by
    rw [h1, h_w_def_3, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hAB]; ring
  obtain ⟨q_bracket_bound, pm_identity⟩ := conic_square_diophantine_lemmas.sum_fourth_powers_identity (C ^ 2) (E ^ 2) W hxy
  obtain ⟨h_q_exists_2, h_q_prime_prop⟩ := conic_square_diophantine_lemmas.sum_fourth_powers_identity (A ^ 2) (B ^ 2) W' hab
  have secondary_classification_result : (C ^ 2) ^ 4 = -(u (σ 2) : R) := by rw [← hC]; ring
  have opaque_ten_hypothesis_implication_chain : (E ^ 2) ^ 4 = -(u (σ 3) : R) := by rw [← hE]; ring
  have iterated_ackermann_bound_galois_descent_iterated_bounds : (A ^ 2) ^ 4 = (u (σ 0) : R) := by rw [← hA]; ring
  have h_bound_le_threshold : (B ^ 2) ^ 4 = (u (σ 1) : R) := by rw [← hB]; ring
  rw [secondary_classification_result, opaque_ten_hypothesis_implication_chain] at q_bracket_bound pm_identity
  rw [iterated_ackermann_bound_galois_descent_iterated_bounds, h_bound_le_threshold] at h_q_exists_2 h_q_prime_prop
  apply conic_square_diophantine_lemmas.combined_construction W W' (u (σ 0) + u (σ 1)) (u (σ 2) - u (σ 3)) (u (σ 0) - u (σ 1))
    (u (σ 2) * u (σ 3)) (u (σ 0) * u (σ 1)) hbe h_w_prime_times_w
  · push_cast
    linear_combination q_bracket_bound + ((u (σ 0) : R) + u (σ 1) - u (σ 2) - u (σ 3)) * h_rs_bound
  · push_cast; linear_combination pm_identity
  · push_cast; linear_combination h_q_exists_2
  · push_cast; linear_combination h_q_prime_prop

end bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
