module

public import Proofs.factorization_triple_complex
public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

open UpperHalfPlane

noncomputable section

namespace modular_forms_q_expansion

def quadratic_form_norm_sq (τ : ℍ) (x : ℕ × ℕ × ℕ) (c e : ℤ) : ℝ :=
  ((c : ℝ) * ((x.1 : ℝ) * τ.re + (x.2.1 : ℝ)) + (e : ℝ) * (x.2.2 : ℝ)) ^ 2 +
    ((c : ℝ) * (x.1 : ℝ) * τ.im) ^ 2

theorem quadratic_form_nonneg_modular_forms_q_expansion (τ : ℍ) (x : ℕ × ℕ × ℕ) (c e : ℤ) : 0 ≤ quadratic_form_norm_sq τ x c e := by
  unfold quadratic_form_norm_sq; positivity

theorem arctan_difference_bound {y : ℝ} (hy : 1 / 2 ≤ y) (u : ℝ) :
    1 / (u ^ 2 + y ^ 2) ≤ 9 / y * (Real.arctan ((u + 1) / y) - Real.arctan (u / y)) := by
  have hy0 : 0 < y := by linarith
  have hlt : u / y < (u + 1) / y := div_lt_div_of_pos_right (by linarith) hy0
  obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ 1 / (1 + x ^ 2)) hlt
    Real.continuous_arctan.continuousOn fun x _ ↦ Real.hasDerivAt_arctan x
  have hba : (u + 1) / y - u / y = 1 / y := by field_simp; ring
  rw [hba] at hd
  have hdiff : Real.arctan ((u + 1) / y) - Real.arctan (u / y) = 1 / y * (1 / (1 + ξ ^ 2)) := by
    rw [hd]; field_simp
  rw [hdiff]
  have h1 : u < y * ξ := by
    have := hξ.1; rw [div_lt_iff₀ hy0] at this; linarith
  have h2 : y * ξ < u + 1 := by
    have := hξ.2; rw [lt_div_iff₀ hy0] at this; linarith
  have boolean_component_weight : (y * ξ) ^ 2 ≤ 3 * u ^ 2 + 2 := by
    rcases le_or_gt 0 (y * ξ) with h | h
    · nlinarith [mul_le_mul h2.le h2.le h (by linarith), sq_nonneg (u - 1), sq_nonneg u]
    · nlinarith [mul_le_mul (neg_le_neg h1.le) (neg_le_neg h1.le) (by linarith) (by linarith)]
  have key : y ^ 2 * (1 + ξ ^ 2) ≤ 9 * (u ^ 2 + y ^ 2) := by nlinarith
  rw [show 9 / y * (1 / y * (1 / (1 + ξ ^ 2))) = 9 / (y ^ 2 * (1 + ξ ^ 2)) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem sum_reciprocal_quadratic_bound {y : ℝ} (hy : 1 / 2 ≤ y) (x : ℝ) (S : Finset ℤ) :
    ∑ q ∈ S, 1 / ((x + q) ^ 2 + y ^ 2) ≤ 36 / y := by
  have hy0 : 0 < y := by linarith
  set F : ℤ → ℝ := fun q ↦ Real.arctan ((x + q) / y) with hF
  have hmono : ∀ q : ℤ, 0 ≤ F (q + 1) - F q := fun q ↦ by
    simp only [hF]; push_cast
    exact sub_nonneg.2 (Real.arctan_strictMono.monotone
      (div_le_div_of_nonneg_right (by linarith) hy0.le))
  have existence_special_eigenvector : ∀ q ∈ S, 1 / ((x + q) ^ 2 + y ^ 2) ≤ 9 / y * (F (q + 1) - F q) := fun q _ ↦ by
    have := arctan_difference_bound hy (x + q)
    simp only [hF]; push_cast; rwa [show x + (q + 1) = x + q + 1 by ring]
  set N := S.sup Int.natAbs
  have hsub : S ⊆ (Finset.range (2 * N + 1)).image fun n : ℕ ↦ (n : ℤ) - N := by
    intro q hq
    have : q.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hq
    rw [Finset.mem_image]
    exact ⟨(q + N).toNat, by simp only [Finset.mem_range]; omega, by omega⟩
  have h_telescope_result : ∑ q ∈ S, (F (q + 1) - F q) ≤ Real.pi := by
    calc ∑ q ∈ S, (F (q + 1) - F q)
        ≤ ∑ q ∈ (Finset.range (2 * N + 1)).image (fun n : ℕ ↦ (n : ℤ) - N), (F (q + 1) - F q) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ hmono q
      _ = ∑ n ∈ Finset.range (2 * N + 1), (F (((n + 1 : ℕ) : ℤ) - N) - F ((n : ℤ) - N)) := by
          rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [show ((n : ℤ) - N + 1) = ((n + 1 : ℕ) : ℤ) - N by push_cast; ring]
      _ = F (((2 * N + 1 : ℕ) : ℤ) - N) - F (((0 : ℕ) : ℤ) - N) :=
          Finset.sum_range_sub (fun n : ℕ ↦ F ((n : ℤ) - N)) _
      _ ≤ Real.pi := by
          simp only [hF]
          have h1 := Real.arctan_lt_pi_div_two ((x + ((((2 * N + 1 : ℕ) : ℤ) - N : ℤ) : ℝ)) / y)
          have h2 := Real.neg_pi_div_two_lt_arctan ((x + (((((0 : ℕ) : ℤ) - N : ℤ)) : ℝ)) / y)
          linarith
  calc ∑ q ∈ S, 1 / ((x + q) ^ 2 + y ^ 2) ≤ ∑ q ∈ S, 9 / y * (F (q + 1) - F q) :=
        Finset.sum_le_sum existence_special_eigenvector
    _ = 9 / y * ∑ q ∈ S, (F (q + 1) - F q) := by rw [Finset.mul_sum]
    _ ≤ 9 / y * Real.pi := by gcongr
    _ ≤ 36 / y := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_le_four]) hy0.le


theorem double_sum_quadratic_form_bound {τ : ℍ} (ht : 1 / 2 ≤ τ.im) {a d : ℕ} (ha : 0 < a)
    (hd : 0 < d) {c : ℤ} (hc : c ≠ 0) (E : Finset ℤ) :
    ∑ b ∈ Finset.range d, ∑ e ∈ E, 1 / quadratic_form_norm_sq τ (a, b, d) c e ≤
      36 / (|(c : ℝ)| * a * τ.im) := by
  obtain ⟨g, c', n', hg0, hcop, rfl, hdn⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left (d : ℤ) hc)
  have hc' : c' ≠ 0 := by rintro rfl; simp at hc
  have hn' : 0 < n' := by
    have : (0 : ℤ) < n' * g := by rw [← hdn]; exact_mod_cast hd
    exact pos_of_mul_pos_left this (by positivity)
  have hdR : (d : ℝ) = n' * g := by
    have := congrArg (fun z : ℤ ↦ (z : ℝ)) hdn
    push_cast at this; exact this
  have h_g_le_n_3 : (0 : ℝ) < g := by exact_mod_cast hg0
  have h_ceil_bound_2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hcR : (1 : ℝ) ≤ |(c' : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc'
  set y : ℝ := |(c' : ℝ)| * a * τ.im with hy
  have hy2 : 1 / 2 ≤ y := by
    have : 1 * 1 * τ.im ≤ y := by rw [hy]; gcongr
    linarith
  set G : ℤ → ℝ := fun q ↦ 1 / ((c' * a * τ.re + q) ^ 2 + y ^ 2) with hG
  have h_min_spec : ∀ q, 0 ≤ G q := fun q ↦ by simp only [hG]; positivity
  set ψ : ℕ × ℤ → ℤ := fun p ↦ c' * p.1 + p.2 * n' with hψ
  have log_height_bound_2 : ∀ b : ℕ, ∀ e : ℤ,
      1 / quadratic_form_norm_sq τ (a, b, d) (c' * g) e = 1 / (g : ℝ) ^ 2 * G (ψ (b, e)) := by
    intro b e
    simp only [quadratic_form_norm_sq, hG, hψ, hy, hdR]
    rw [one_div_mul_one_div]
    congr 1
    push_cast
    simp only [mul_pow, sq_abs]
    ring
  have hinj : Set.InjOn (fun p : ℕ × ℤ ↦ ((p.1 : ℤ) / n', ψ p)) ↑(Finset.range d ×ˢ E) := by
    rintro ⟨b, e⟩ _ ⟨b₁, e₁⟩ _ h
    simp only [Prod.mk.injEq, hψ] at h
    obtain ⟨h1, h2⟩ := h
    have hdvd : n' ∣ ((b : ℤ) - b₁) * c' := ⟨e₁ - e, by linarith⟩
    have h_extra_48 : n' ∣ (b : ℤ) - b₁ :=
      Int.dvd_of_dvd_mul_left_of_gcd_one hdvd (by rw [Int.gcd_comm]; exact hcop)
    have infimum_related_value : (b₁ : ℤ) % n' = (b : ℤ) % n' := Int.modEq_iff_dvd.mpr h_extra_48
    have e1 := Int.emod_add_mul_ediv (b : ℤ) n'
    have e2 := Int.emod_add_mul_ediv (b₁ : ℤ) n'
    rw [h1] at e1
    have hb : (b : ℤ) = b₁ := by linarith
    have he : e * n' = e₁ * n' := by rw [hb] at h2; linarith
    have hb' : b = b₁ := by exact_mod_cast hb
    rw [hb', mul_right_cancel₀ hn'.ne' he]
  have hsub : (Finset.range d ×ˢ E).image (fun p : ℕ × ℤ ↦ ((p.1 : ℤ) / n', ψ p)) ⊆
      Finset.Ico 0 (g : ℤ) ×ˢ (Finset.range d ×ˢ E).image ψ := by
    intro z hz
    obtain ⟨⟨b, e⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    have hb : b < d := Finset.mem_range.mp (Finset.mem_product.mp hp).1
    have hb' : (b : ℤ) < g * n' := by
      have : (b : ℤ) < d := by exact_mod_cast hb
      rw [hdn] at this; linarith
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Int.ediv_nonneg (by positivity) hn'.le,
      Int.ediv_lt_of_lt_mul hn' hb'⟩, Finset.mem_image_of_mem _ hp⟩
  calc ∑ b ∈ Finset.range d, ∑ e ∈ E, 1 / quadratic_form_norm_sq τ (a, b, d) (c' * g) e
      = 1 / (g : ℝ) ^ 2 * ∑ p ∈ Finset.range d ×ˢ E, G (ψ p) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ log_height_bound_2 b e
    _ = 1 / (g : ℝ) ^ 2 *
        ∑ z ∈ (Finset.range d ×ˢ E).image (fun p : ℕ × ℤ ↦ ((p.1 : ℤ) / n', ψ p)), G z.2 := by
        rw [Finset.sum_image hinj]
    _ ≤ 1 / (g : ℝ) ^ 2 * ∑ z ∈ Finset.Ico 0 (g : ℤ) ×ˢ (Finset.range d ×ˢ E).image ψ, G z.2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ h_min_spec _) (by positivity)
    _ = 1 / (g : ℝ) ^ 2 * (g * ∑ q ∈ (Finset.range d ×ˢ E).image ψ, G q) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
        simp
    _ ≤ 1 / (g : ℝ) ^ 2 * (g * (36 / y)) := by
        gcongr
        exact sum_reciprocal_quadratic_bound hy2 _ _
    _ = 36 / (|((c' * g : ℤ) : ℝ)| * a * τ.im) := by
        have hc0 : |(c' : ℝ)| ≠ 0 := by positivity
        have height_of_finite_family_nonneg : τ.im ≠ 0 := τ.im_pos.ne'
        push_cast
        rw [abs_mul, Nat.abs_cast, hy]
        field_simp

theorem pointwise_quadratic_form_inequality {m : ℕ} (hm : 0 < m) {τ : ℍ} (height_eq_one_when_in_ring : 1 / 2 ≤ τ.im) (height_of_pair_u_one : τ.im ≤ 2)
    {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2) {E : Finset ℤ} {c e : ℤ} (hce : (c, e) ≠ 0)
    (he : e ∈ E) :
    m * τ.im / quadratic_form_norm_sq τ x c e ≤ 2 * m / (x.2.2 : ℝ) ^ 2 + 2 + m * τ.im *
      ∑ n ∈ Finset.Icc 1 m, ∑ e' ∈ E,
        (1 / quadratic_form_norm_sq τ x n e' + 1 / quadratic_form_norm_sq τ x (-n) e') := by
  have height_of_finite_family_nonneg : 0 < τ.im := τ.im_pos
  have h_abs_m_eq : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_ceil_bound_2 : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
  have hdR : (0 : ℝ) < x.2.2 := by exact_mod_cast hd
  have hinv : ∀ c' e' : ℤ, 0 ≤ 1 / quadratic_form_norm_sq τ x c' e' :=
    fun c' e' ↦ one_div_nonneg.mpr (quadratic_form_nonneg_modular_forms_q_expansion τ x c' e')
  set S := ∑ n ∈ Finset.Icc 1 m, ∑ e' ∈ E,
    (1 / quadratic_form_norm_sq τ x n e' + 1 / quadratic_form_norm_sq τ x (-n) e') with h_s_def_3
  have hS : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun e' _ ↦
    add_nonneg (hinv _ _) (hinv _ _)
  have h_mem_filter_2 : 0 ≤ (m : ℝ) * τ.im * S := mul_nonneg (by positivity) hS
  have modular_difference_expression_derivative : 0 ≤ 2 * (m : ℝ) / (x.2.2 : ℝ) ^ 2 := by positivity
  by_cases hc0 : c = 0
  · subst hc0
    have he0 : e ≠ 0 := fun h ↦ hce (by simp [h])
    have he1 : (1 : ℝ) ≤ (e : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(e : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he0
      nlinarith [sq_abs (e : ℝ)]
    have hq : (x.2.2 : ℝ) ^ 2 ≤ quadratic_form_norm_sq τ x 0 e := by
      have : quadratic_form_norm_sq τ x 0 e = (e : ℝ) ^ 2 * (x.2.2 : ℝ) ^ 2 := by
        simp [quadratic_form_norm_sq]; ring
      rw [this]; nlinarith [sq_nonneg (x.2.2 : ℝ)]
    calc (m : ℝ) * τ.im / quadratic_form_norm_sq τ x 0 e ≤ m * τ.im / (x.2.2 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hq
      _ ≤ 2 * m / (x.2.2 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := by linarith
  · by_cases preservation : c.natAbs ≤ m
    · have hn : c.natAbs ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hc0, preservation⟩
      have hq : 1 / quadratic_form_norm_sq τ x c e ≤
          1 / quadratic_form_norm_sq τ x (c.natAbs : ℤ) e + 1 / quadratic_form_norm_sq τ x (-(c.natAbs : ℤ)) e := by
        rcases Int.natAbs_eq c with h | h
        · rw [← h]; linarith [hinv (-c) e]
        · rw [← h]; linarith [hinv (c.natAbs : ℤ) e]
      have opaque_X_property_from_group_data : 1 / quadratic_form_norm_sq τ x (c.natAbs : ℤ) e +
          1 / quadratic_form_norm_sq τ x (-(c.natAbs : ℤ)) e ≤ S := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun n : ℕ ↦ ∑ e' ∈ E,
          (1 / quadratic_form_norm_sq τ x n e' + 1 / quadratic_form_norm_sq τ x (-n) e'))
          (fun n _ ↦ Finset.sum_nonneg fun e' _ ↦ add_nonneg (hinv _ _) (hinv _ _)) hn)
        exact Finset.single_le_sum (f := fun e' : ℤ ↦
          (1 / quadratic_form_norm_sq τ x (c.natAbs : ℤ) e' + 1 / quadratic_form_norm_sq τ x (-(c.natAbs : ℤ)) e'))
          (fun e' _ ↦ add_nonneg (hinv _ _) (hinv _ _)) he
      calc (m : ℝ) * τ.im / quadratic_form_norm_sq τ x c e = m * τ.im * (1 / quadratic_form_norm_sq τ x c e) := by
            rw [mul_one_div]
        _ ≤ m * τ.im * S := mul_le_mul_of_nonneg_left (hq.trans opaque_X_property_from_group_data) (by positivity)
        _ ≤ _ := by linarith
    · replace preservation := not_le.mp preservation
      have hcR : (m : ℝ) ≤ |(c : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast preservation.le
      have h1 : (m : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := by nlinarith [sq_abs (c : ℝ), abs_nonneg (c : ℝ)]
      have h2 : (1 : ℝ) ≤ (x.1 : ℝ) ^ 2 := by nlinarith
      have h3 : (m : ℝ) ^ 2 * τ.im ^ 2 ≤ ((c : ℝ) * x.1 * τ.im) ^ 2 := by
        have := mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)
        rw [mul_pow, mul_pow]
        nlinarith [sq_nonneg τ.im]
      have hq : (m : ℝ) ^ 2 * τ.im ^ 2 ≤ quadratic_form_norm_sq τ x c e := by
        simp only [quadratic_form_norm_sq]
        nlinarith [sq_nonneg ((c : ℝ) * (x.1 * τ.re + x.2.1) + e * x.2.2)]
      have hpos : 0 < quadratic_form_norm_sq τ x c e := lt_of_lt_of_le (by positivity) hq
      have hmt : 1 / 2 ≤ (m : ℝ) * τ.im := by nlinarith
      have h4 : (m : ℝ) * τ.im ≤ 2 * ((m : ℝ) ^ 2 * τ.im ^ 2) := by nlinarith
      have : (m : ℝ) * τ.im / quadratic_form_norm_sq τ x c e ≤ 2 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith

theorem sum_over_fundamental_domain_bound {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) (w : ℕ × ℕ × ℕ → ℤ × ℤ) (hw : ∀ x ∈ divisors_antidiagonal_triple_set m, w x ≠ 0) :
    ∑ x ∈ divisors_antidiagonal_triple_set m,
        m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  have height_of_finite_family_nonneg : 0 < τ.im := τ.im_pos
  have height_eq_one_when_in_ring : 1 / 2 ≤ τ.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ]
  have h_abs_m_eq : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnorm : ∀ x : ℕ × ℕ × ℕ, ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 =
      quadratic_form_norm_sq τ x (w x).1 (w x).2 := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [quadratic_form_norm_sq]
    ring
  set N₀ : ℕ := (divisors_antidiagonal_triple_set m).sup fun x ↦ (w x).2.natAbs
  set E : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) N₀ with hE
  set U : ℕ × ℕ × ℕ → ℝ := fun x ↦ 2 * m / (x.2.2 : ℝ) ^ 2 + 2 + m * τ.im *
      ∑ n ∈ Finset.Icc 1 m, ∑ e' ∈ E,
        (1 / quadratic_form_norm_sq τ x n e' + 1 / quadratic_form_norm_sq τ x (-n) e') with hU
  have hmem : ∀ x ∈ divisors_antidiagonal_triple_set m, x.1 * x.2.2 = m ∧ 0 < x.1 ∧ 0 < x.2.2 := by
    intro x hx
    simp only [divisors_antidiagonal_triple_set, Finset.mem_biUnion, Finset.mem_image,
      Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨ad, ⟨block_sign_matrix, hm0⟩, b, _, rfl⟩ := hx
    exact ⟨block_sign_matrix, Nat.pos_of_ne_zero fun h ↦ hm0 (by rw [← block_sign_matrix, h, zero_mul]),
      Nat.pos_of_ne_zero fun h ↦ hm0 (by rw [← block_sign_matrix, h, mul_zero])⟩
  have mixed_sub : ∑ x ∈ divisors_antidiagonal_triple_set m,
      m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≤
        ∑ x ∈ divisors_antidiagonal_triple_set m, U x := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    obtain ⟨_, ha, hd⟩ := hmem x hx
    rw [hnorm x]
    have he : (w x).2 ∈ E := by
      have : (w x).2.natAbs ≤ N₀ := Finset.le_sup (f := fun x ↦ (w x).2.natAbs) hx
      rw [hE, Finset.mem_Icc]; omega
    exact pointwise_quadratic_form_inequality hm height_eq_one_when_in_ring hτ2 ha hd (by rw [Prod.mk.eta]; exact hw x hx) he
  have second_order_expansion_identity_derivation_extension : ∑ x ∈ divisors_antidiagonal_triple_set m, U x =
      ∑ ad ∈ m.divisorsAntidiagonal, ∑ b ∈ Finset.range ad.2, U (ad.1, b, ad.2) := by
    rw [divisors_antidiagonal_triple_set, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ad _ ↦ ?_
      rw [Finset.sum_image]
      intro b _ b' _ h
      simpa using h
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨b', _, h⟩ := Finset.mem_image.mp hz'
      simp only [Prod.mk.injEq] at h
      exact hij (Prod.ext h.1.symm h.2.2.symm)
  have hL : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / n ≤ 1 + Real.log m := by
    have := harmonic_le_one_add_log m
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have step3 : ∀ ad ∈ m.divisorsAntidiagonal, ∑ b ∈ Finset.range ad.2, U (ad.1, b, ad.2) ≤
      2 * (ad.1 : ℝ) + 2 * ad.2 + 72 * ad.2 * (1 + Real.log m) := by
    rintro ⟨a, d⟩ block_sign_matrix
    obtain ⟨block_sign_matrix, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp block_sign_matrix
    simp only at block_sign_matrix ⊢
    have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ hm0 (by rw [← block_sign_matrix, h, zero_mul])
    have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ hm0 (by rw [← block_sign_matrix, h, mul_zero])
    have h_diag_entries_eq : (a : ℝ) * d = m := by exact_mod_cast block_sign_matrix
    have h_ceil_bound_2 : (0 : ℝ) < a := by exact_mod_cast ha
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have last_component_2 : ∀ n ∈ Finset.Icc 1 m, ∑ b ∈ Finset.range d, ∑ e' ∈ E,
        (1 / quadratic_form_norm_sq τ (a, b, d) n e' + 1 / quadratic_form_norm_sq τ (a, b, d) (-n) e') ≤
          72 / (a * τ.im) * (1 / (n : ℝ)) := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have quadratic_form_real_part_nonnegativity : (n : ℤ) ≠ 0 := by omega
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 := double_sum_quadratic_form_bound height_eq_one_when_in_ring ha hd quadratic_form_real_part_nonnegativity E
      have h2 := double_sum_quadratic_form_bound height_eq_one_when_in_ring ha hd (neg_ne_zero.mpr quadratic_form_real_part_nonnegativity) E
      push_cast at h1 h2
      rw [abs_neg, Nat.abs_cast] at h2
      rw [Nat.abs_cast] at h1
      simp only [Finset.sum_add_distrib]
      have : 36 / ((n : ℝ) * a * τ.im) = 36 / (a * τ.im) * (1 / n) := by
        field_simp
      have h_ineq_72 : 72 / ((a : ℝ) * τ.im) = 2 * (36 / (a * τ.im)) := by ring
      rw [h_ineq_72]
      linarith
    have hsum : ∑ b ∈ Finset.range d, ∑ n ∈ Finset.Icc 1 m, ∑ e' ∈ E,
        (1 / quadratic_form_norm_sq τ (a, b, d) n e' + 1 / quadratic_form_norm_sq τ (a, b, d) (-n) e') ≤
          72 / (a * τ.im) * (1 + Real.log m) := by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ n ∈ Finset.Icc 1 m, 72 / (a * τ.im) * (1 / (n : ℝ)) := Finset.sum_le_sum last_component_2
        _ = 72 / (a * τ.im) * ∑ n ∈ Finset.Icc 1 m, 1 / (n : ℝ) := by rw [Finset.mul_sum]
        _ ≤ _ := by gcongr
    calc ∑ b ∈ Finset.range d, U (a, b, d)
        = d * (2 * m / (d : ℝ) ^ 2 + 2) + m * τ.im * ∑ b ∈ Finset.range d,
            ∑ n ∈ Finset.Icc 1 m, ∑ e' ∈ E,
              (1 / quadratic_form_norm_sq τ (a, b, d) n e' + 1 / quadratic_form_norm_sq τ (a, b, d) (-n) e') := by
          simp only [hU]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ d * (2 * m / (d : ℝ) ^ 2 + 2) + m * τ.im * (72 / (a * τ.im) * (1 + Real.log m)) := by
          gcongr
      _ = 2 * (a : ℝ) + 2 * d + 72 * d * (1 + Real.log m) := by
          rw [← h_diag_entries_eq]
          field_simp
  have hσ : (ArithmeticFunction.sigma 1 m : ℝ) = ∑ i ∈ m.divisors, (i : ℝ) := by
    rw [ArithmeticFunction.sigma_apply]; push_cast; simp
  have hσ1 : ∑ ad ∈ m.divisorsAntidiagonal, (ad.1 : ℝ) = ∑ i ∈ m.divisors, (i : ℝ) :=
    Nat.sum_divisorsAntidiagonal (f := fun a _ ↦ (a : ℝ))
  have hσ2 : ∑ ad ∈ m.divisorsAntidiagonal, (ad.2 : ℝ) = ∑ i ∈ m.divisors, (i : ℝ) :=
    Nat.sum_divisorsAntidiagonal' (f := fun _ b ↦ (b : ℝ))
  have h_sigma_exists : (0 : ℝ) ≤ ArithmeticFunction.sigma 1 m := by positivity
  have nonvanishing_log_representation : Real.log (2 * m) = Real.log 2 + Real.log m :=
    Real.log_mul (by norm_num) (by positivity)
  have hlm : 0 ≤ Real.log m := Real.log_nonneg h_abs_m_eq
  have linear_le_tower : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at this ⊢; linarith
  calc _ ≤ ∑ x ∈ divisors_antidiagonal_triple_set m, U x := mixed_sub
    _ = ∑ ad ∈ m.divisorsAntidiagonal, ∑ b ∈ Finset.range ad.2, U (ad.1, b, ad.2) := second_order_expansion_identity_derivation_extension
    _ ≤ ∑ ad ∈ m.divisorsAntidiagonal, (2 * (ad.1 : ℝ) + 2 * ad.2 + 72 * ad.2 * (1 + Real.log m)) :=
        Finset.sum_le_sum step3
    _ = (4 + 72 * (1 + Real.log m)) * ArithmeticFunction.sigma 1 m := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hσ1, hσ2, hσ]
        ring
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
        rw [nonvanishing_log_representation]
        nlinarith [mul_nonneg h_sigma_exists hlm]

end modular_forms_q_expansion
