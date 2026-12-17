module
public import Proofs.shifted_box_lattice_injectivity

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.determinant_bound_composition

open IsDedekindDomain NumberField

theorem height_one_spectrum_transitive {L L' L'' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Field L''] [NumberField L''] [Algebra L L'] [Algebra L' L''] [Algebra L L'']
    [IsScalarTower L L' L''] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : compatible_valuations w w') (h' : compatible_valuations w' w'') :
    compatible_valuations w w'' := by
  intro c
  rw [IsScalarTower.algebraMap_apply L L' L'' c]
  exact (h' _).trans (h c)

theorem valuation_subring_comap_le_one {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : compatible_valuations w w') (x : L) :
    w'.valuation L' (algebraMap L L' x) ≤ 1 ↔ w.valuation L x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : algebraMap L L' x ≠ 0 := by simpa using hx
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hx, Valuation.one_lt_val_iff _ hx',
    ← map_inv₀]
  exact not_congr (h x⁻¹)

theorem valuation_of_uniformizer_multiplicativity {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : compatible_valuations w w') {π : L} (hπ : w.valuation L π = WithZero.exp (-1 : ℤ)) (x : L) :
    valuation_log_gaussian_theta_transformations w' (algebraMap L L' x) = valuation_log_gaussian_theta_transformations w x * valuation_log_gaussian_theta_transformations w' (algebraMap L L' π) := by
  by_cases hx : x = 0
  · simp [hx, valuation_log_gaussian_theta_transformations]
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set n := valuation_log_gaussian_theta_transformations w x with hn
  have hwx : w.valuation L x = WithZero.exp (-n) := by
    rw [hn, valuation_log_gaussian_theta_transformations, neg_neg, WithZero.exp_log]
    exact (Valuation.ne_zero_iff _).2 hx
  have h_valuation_pow : w.valuation L (π ^ n) = WithZero.exp (-n) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  set u := x / π ^ n with hu
  have hwu : w.valuation L u = 1 := by
    rw [hu, map_div₀, hwx, h_valuation_pow, div_self WithZero.exp_ne_zero]
  have hle : w'.valuation L' (algebraMap L L' u) ≤ 1 :=
    (valuation_subring_comap_le_one h u).2 hwu.le
  have hnlt : ¬ w'.valuation L' (algebraMap L L' u) < 1 := by
    rw [h u, hwu]
    exact lt_irrefl 1
  have hu1 : w'.valuation L' (algebraMap L L' u) = 1 := le_antisymm hle (not_lt.1 hnlt)
  have theta_diff_eq : x = u * π ^ n := by rw [hu, div_mul_cancel₀ _ (zpow_ne_zero _ pi_ne_zero_2)]
  have boolean_component_weight : w'.valuation L' (algebraMap L L' x) = (w'.valuation L' (algebraMap L L' π)) ^ n := by
    rw [theta_diff_eq, map_mul, map_zpow₀, map_mul, hu1, one_mul, map_zpow₀]
  rw [valuation_log_gaussian_theta_transformations, boolean_component_weight, WithZero.log_zpow, valuation_log_gaussian_theta_transformations, smul_eq_mul]
  ring

theorem cross_valuation_exchange {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}
    (h : compatible_valuations w w') (x z : L) :
    valuation_log_gaussian_theta_transformations w' (algebraMap L L' x) * valuation_log_gaussian_theta_transformations w z =
      valuation_log_gaussian_theta_transformations w x * valuation_log_gaussian_theta_transformations w' (algebraMap L L' z) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  rw [valuation_of_uniformizer_multiplicativity h hπ x, valuation_of_uniformizer_multiplicativity h hπ z]
  ring

theorem log_finite_place_formula_adjoin_transitivity_valuation {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Real.log (FinitePlace.mk w x) = -(valuation_log_gaussian_theta_transformations w x : ℝ) * Real.log (Ideal.absNorm w.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  by_cases hx : x = 0
  · subst hx; simp [valuation_log_gaussian_theta_transformations]
  · have boolean_component_weight : w.valuation L x ≠ 0 := by simpa using hx
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp boolean_component_weight
    have ha' : ((a : Multiplicative ℤ) :      WithZero (Multiplicative ℤ)) ≠ 0 := WithZero.coe_ne_zero
    rw [valuation_log_gaussian_theta_transformations, ← ha, WithZeroMulInt.toNNReal_neg_apply _ ha']
    simp [Real.log_zpow]
    exact Or.inl rfl

theorem abs_norm_nonzero_and_small_valuation {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ((Ideal.absNorm w.asIdeal : ℕ) : L) ≠ 0 ∧
      w.valuation L ((Ideal.absNorm w.asIdeal : ℕ) : L) < 1 := by
  refine ⟨Nat.cast_ne_zero.mpr (by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega), ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L)).mpr
    (Ideal.absNorm_mem _)
  simpa using h

theorem exists_prime_with_small_valuation {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) : ∃ l : ℕ, l.Prime ∧ w.valuation L (l : L) < 1 := by
  have hN := Ideal.absNorm_mem w.asIdeal
  have valuation_bound_submodule_2 : Ideal.absNorm w.asIdeal ≠ 0 := by have := NumberField.HeightOneSpectrum.one_lt_absNorm w; omega
  rw [← Nat.prod_primeFactorsList valuation_bound_submodule_2, Nat.cast_list_prod, ← Multiset.prod_coe] at hN
  obtain ⟨z, hz, hzw⟩ := (w.isPrime.multiset_prod_mem_iff_exists_mem _).1 hN
  rw [Multiset.mem_coe, List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p, Nat.prime_of_mem_primeFactorsList hp, ?_⟩
  have h := (w.valuation_lt_one_iff_mem (K := L) (p : 𝓞 L)).mpr hzw
  simpa using h

theorem prime_power_divides_factorial_power_adjoin_transitivity_valuation (g δ l : ℕ) (hl : l.Prime) :
    l ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2)) ∣
      δ.factorial ^ (4 * g) := by
  split_ifs with h
  · simp
  · have hl' : l ≤ δ := by omega
    have := Fact.mk hl
    have boolean_component_weight : 1 ≤ padicValNat l δ.factorial :=
      one_le_padicValNat_of_dvd (Nat.factorial_pos δ).ne' (Nat.dvd_factorial hl.pos hl')
    calc l ^ (g * (2 * padicValNat l δ.factorial + 2))
          ∣ l ^ (padicValNat l δ.factorial * (4 * g)) := pow_dvd_pow l (by nlinarith)
      _ = (l ^ padicValNat l δ.factorial) ^ (4 * g) := by rw [pow_mul]
      _ ∣ δ.factorial ^ (4 * g) := pow_dvd_pow_of_dvd pow_padicValNat_dvd _

theorem sup_finite_place_attained {L : Type} [Field L] [NumberField L] {ι : Type}
    [Fintype ι] (w : HeightOneSpectrum (𝓞 L)) (y : ι → L) (hy : y ≠ 0) :
    ∃ b, y b ≠ 0 ∧ (⨆ c, FinitePlace.mk w (y c)) = FinitePlace.mk w (y b) ∧
      ∀ c, w.valuation L (y c / y b) ≤ 1 := by
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra! h; exact hy (funext h)
  have : Nonempty ι := ⟨c₀⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun c => FinitePlace.mk w (y c)
  have key : ∀ z : L, FinitePlace.mk w z ≤ 1 ↔ w.valuation L z ≤ 1 := by
    intro z
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_le_coe]
    exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)
  have hpos : 0 < FinitePlace.mk w (y b) :=
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hc₀) (hb c₀)
  have hyb : y b ≠ 0 := FinitePlace.pos_iff.mp hpos
  refine ⟨b, hyb, le_antisymm (ciSup_le hb)
    (le_ciSup (f := fun c => FinitePlace.mk w (y c)) (Finite.bddAbove_range _) b), fun c => ?_⟩
  rw [← key, map_div₀]
  exact (div_le_one hpos).mpr (hb c)

theorem normalized_valuation_mul {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_log_gaussian_theta_transformations w (x * y) = valuation_log_gaussian_theta_transformations w x + valuation_log_gaussian_theta_transformations w y := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_mul, WithZero.log_mul ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem normalized_valuation_div {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_log_gaussian_theta_transformations w (x / y) = valuation_log_gaussian_theta_transformations w x - valuation_log_gaussian_theta_transformations w y := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_div₀, WithZero.log_div ((map_ne_zero _).2 hx) ((map_ne_zero _).2 hy)]
  ring

theorem nonneg_valuation_iff_integral {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 ≤ valuation_log_gaussian_theta_transformations w x ↔ w.valuation L x ≤ 1 := by
  unfold valuation_log_gaussian_theta_transformations
  rw [neg_nonneg, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem pos_valuation_iff_strictly_small {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < valuation_log_gaussian_theta_transformations w x ↔ w.valuation L x < 1 := by
  unfold valuation_log_gaussian_theta_transformations
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((map_ne_zero _).2 hx), WithZero.exp_zero]

theorem natural_number_nonneg_valuation {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (hn : (n : L) ≠ 0) : 0 ≤ valuation_log_gaussian_theta_transformations w (n : L) := by
  rw [nonneg_valuation_iff_integral w hn]
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  simpa using this

theorem log_finite_place_upper_bound {L L'' : Type} [Field L] [NumberField L] [Field L'']
    [NumberField L''] [Algebra L L''] {w : HeightOneSpectrum (𝓞 L)}
    {w'' : HeightOneSpectrum (𝓞 L'')} (h : compatible_valuations w w'') (a yb : L) (c : L'')
    (lE N₁ P : ℕ) (ha : a ≠ 0) (hyb : yb ≠ 0) (hc : c ≠ 0) (h_log_bound_3 : lE ≠ 0) (hN₁ : N₁ ≠ 0)
    (hP : P ≠ 0) (hdvd : lE * N₁ ∣ P)
    (hint : w''.valuation L'' (algebraMap L L'' ((lE : L) * N₁ * a) /
      (c * algebraMap L L'' (yb ^ 2))) ≤ 1) :
    Real.log (FinitePlace.mk w a) - 2 * Real.log (FinitePlace.mk w yb) +
      Real.log (FinitePlace.mk w (P : L)) ≤ local_height_contribution_gaussian_theta_transformations w w'' c := by
  obtain ⟨q, hq⟩ := hdvd
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; simp at hq; exact hP hq
  have h_le_ne_zero : (lE : L) ≠ 0 := Nat.cast_ne_zero.2 h_log_bound_3
  have h_n_ne_zero_3 : (N₁ : L) ≠ 0 := Nat.cast_ne_zero.2 hN₁
  have h_q_ne_zero : (q : L) ≠ 0 := Nat.cast_ne_zero.2 zero_character_bounded_denominator
  obtain ⟨valuation_bound_submodule_2, h_small_valuation⟩ := abs_norm_nonzero_and_small_valuation w
  set N := Ideal.absNorm w.asIdeal with card_def_2
  have hNN : N ≠ 0 := fun h0 => valuation_bound_submodule_2 (by rw [h0]; simp)
  have n_ge_one : N ≠ 1 := fun h1 => by rw [h1] at h_small_valuation; simp at h_small_valuation
  have hN1 : 1 < N := by omega
  have log_bound_2 : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN1)
  have h_valuation_positive : 0 < valuation_log_gaussian_theta_transformations w (N : L) := (pos_valuation_iff_strictly_small w valuation_bound_submodule_2).2 h_small_valuation
  have algebra_map_ne_zero_2 : algebraMap L L'' (N : L) ≠ 0 := (map_ne_zero _).2 valuation_bound_submodule_2
  have h_log_theta_pos : 0 < valuation_log_gaussian_theta_transformations w'' (algebraMap L L'' (N : L)) := by
    rw [pos_valuation_iff_strictly_small w'' algebra_map_ne_zero_2]
    exact (h _).2 h_small_valuation
  have hnum : (lE : L) * N₁ * a ≠ 0 := mul_ne_zero (mul_ne_zero h_le_ne_zero h_n_ne_zero_3) ha
  have hden : c * algebraMap L L'' (yb ^ 2) ≠ 0 :=
    mul_ne_zero hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))
  have hι : algebraMap L L'' ((lE : L) * N₁ * a) ≠ 0 := (map_ne_zero _).2 hnum
  have h0 := (nonneg_valuation_iff_integral w'' (div_ne_zero hι hden)).2 hint
  rw [normalized_valuation_div w'' hι hden, normalized_valuation_mul w'' hc ((map_ne_zero _).2 (pow_ne_zero _ hyb))]
    at h0
  have p1 := cross_valuation_exchange h ((lE : L) * N₁ * a) (N : L)
  have p2 := cross_valuation_exchange h (yb ^ 2) (N : L)
  rw [normalized_valuation_mul w (mul_ne_zero h_le_ne_zero h_n_ne_zero_3) ha, normalized_valuation_mul w h_le_ne_zero h_n_ne_zero_3] at p1
  have hy2 : valuation_log_gaussian_theta_transformations w (yb ^ 2) = 2 * valuation_log_gaussian_theta_transformations w yb := by
    rw [pow_two, normalized_valuation_mul w hyb hyb]; ring
  rw [hy2] at p2
  have hP' : valuation_log_gaussian_theta_transformations w (P : L) = valuation_log_gaussian_theta_transformations w (lE : L) + valuation_log_gaussian_theta_transformations w (N₁ : L) +
      valuation_log_gaussian_theta_transformations w (q : L) := by
    rw [hq]; push_cast
    rw [normalized_valuation_mul w (mul_ne_zero h_le_ne_zero h_n_ne_zero_3) h_q_ne_zero, normalized_valuation_mul w h_le_ne_zero h_n_ne_zero_3]
  have h_valuation_nonneg_3 := natural_number_nonneg_valuation w h_q_ne_zero
  have hPL : (P : L) ≠ 0 := Nat.cast_ne_zero.2 hP
  rw [log_finite_place_formula_adjoin_transitivity_valuation, log_finite_place_formula_adjoin_transitivity_valuation, log_finite_place_formula_adjoin_transitivity_valuation, hP']
  unfold local_height_contribution_gaussian_theta_transformations
  rw [← card_def_2]
  set A := valuation_log_gaussian_theta_transformations w'' (algebraMap L L'' ((lE : L) * N₁ * a))
  set B := valuation_log_gaussian_theta_transformations w'' (algebraMap L L'' (yb ^ 2))
  set integral_valuation_lift := valuation_log_gaussian_theta_transformations w'' c
  set e := valuation_log_gaussian_theta_transformations w'' (algebraMap L L'' (N : L))
  set o := valuation_log_gaussian_theta_transformations w (N : L)
  have key : (integral_valuation_lift : ℝ) * o / e ≤ valuation_log_gaussian_theta_transformations w (lE : L) + valuation_log_gaussian_theta_transformations w (N₁ : L) +
      valuation_log_gaussian_theta_transformations w (q : L) + valuation_log_gaussian_theta_transformations w a - 2 * valuation_log_gaussian_theta_transformations w yb := by
    have he : (0 : ℝ) < e := by exact_mod_cast h_log_theta_pos
    rw [div_le_iff₀ he]
    have k_nonneg : (integral_valuation_lift : ℝ) ≤ A - B := by exact_mod_cast (by linarith : integral_valuation_lift ≤ A - B)
    have ho : (0 : ℝ) ≤ o := by exact_mod_cast h_valuation_positive.le
    have p1' : (A : ℝ) * o = (valuation_log_gaussian_theta_transformations w (lE : L) + valuation_log_gaussian_theta_transformations w (N₁ : L) +
        valuation_log_gaussian_theta_transformations w a) * e := by exact_mod_cast p1
    have p2' : (B : ℝ) * o = (2 * valuation_log_gaussian_theta_transformations w yb) * e := by exact_mod_cast p2
    have hq' : (0 : ℝ) ≤ valuation_log_gaussian_theta_transformations w (q : L) := by exact_mod_cast h_valuation_nonneg_3
    nlinarith
  have := mul_le_mul_of_nonneg_right key log_bound_2.le
  push_cast
  nlinarith

end bounded_height_framework.gaussian_theta_transformations.determinant_bound_composition
