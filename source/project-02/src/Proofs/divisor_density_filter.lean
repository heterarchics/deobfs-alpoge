module

public import Proofs.weighted_sum_measure

@[expose] public section

open Filter Finset
noncomputable section
namespace entropy_decomposition_determinant.divisor_weight_renamings

def filter_no_multiple (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem filter_card_subadditive (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(filter_no_multiple F (q * q')) ≤ #(filter_no_multiple F q) + #(filter_no_multiple F q') := by
  have inj : #(filter_no_multiple F (q * q') \ filter_no_multiple F q) ≤ #(filter_no_multiple F q') := by
    refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hq.bot_lt e
    simp only [filter_no_multiple, coe_sdiff, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at hd ⊢
    exact ⟨hd.2 hd.1.1, by rw [mul_assoc]; exact hd.1.2⟩
  have := le_card_sdiff (filter_no_multiple F q) (filter_no_multiple F (q * q'))
  omega

theorem prime_power_divisor_bound_divisor_weight_renamings {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(filter_no_multiple N.divisors p) * (n + 1) ≤ #N.divisors := by
  have mem : ∀ {d}, d ∈ filter_no_multiple N.divisors p → d ∣ N ∧ N ≠ 0 ∧ ¬d * p ∣ N := fun hd => by
    simp only [filter_no_multiple, mem_filter, Nat.mem_divisors, not_and, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, fun e => hd.1.2 (hd.2 e)⟩
  have dvd : ∀ {d k}, d ∈ filter_no_multiple N.divisors p → k < n + 1 → p ^ k ∣ d := fun {d k} hd hk => by
    obtain ⟨⟨e, rfl⟩, -, out⟩ := mem hd
    have frobenius_composition : Nat.Coprime p e := hp.coprime_iff_not_dvd.2 fun h => out (mul_dvd_mul_left d h)
    exact (pow_dvd_pow p (Nat.lt_succ_iff.1 hk)).trans ((frobenius_composition.pow_left n).dvd_of_dvd_mul_right h)
  have le : ∀ {c k k'}, p ^ k * c ∈ filter_no_multiple N.divisors p → p ^ k' * c ∈ filter_no_multiple N.divisors p → k' ≤ k :=
    fun {c k k'} hk hk' => not_lt.1 fun lt => (mem hk).2.2 (Dvd.dvd.trans (by
      rw [mul_right_comm, ← pow_succ]
      exact mul_dvd_mul_right (pow_dvd_pow p lt) c) (mem hk').1)
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) ?_ ?_
  · rintro ⟨d, k⟩ hz
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (dvd hd (mem_range.1 hk))).trans (mem hd).1, (mem hd).2.1⟩
  · rintro ⟨d, k⟩ hz ⟨d', k'⟩ hz' e
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    obtain ⟨hd', hk'⟩ := mem_product.1 hz'
    obtain ⟨c, rfl⟩ : p ^ k ∣ d := dvd hd (mem_range.1 hk)
    obtain ⟨c', rfl⟩ : p ^ k' ∣ d' := dvd hd' (mem_range.1 hk')
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    subst e
    rw [le_antisymm (le hd hd') (le hd' hd)]

def factorial_power_divisors (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem one_in_factorial_power_divisors (i : ℕ) : 1 ∈ factorial_power_divisors i := Nat.one_mem_divisors.2 (by positivity)

theorem divisor_pos_divisor_weight_renamings {i d : ℕ} (h : d ∈ factorial_power_divisors i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem prime_divisor_count_bound {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(filter_no_multiple (factorial_power_divisors i) p) * (i + 1) ≤ #(factorial_power_divisors i) :=
  prime_power_divisor_bound_divisor_weight_renamings hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

theorem divisor_density_vanishes {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(filter_no_multiple (factorial_power_divisors i) q) : ℝ) ≤ δ * #(factorial_power_divisors i) := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one =>
    refine fun δ hδ => .of_forall fun i => ?_
    rw [filter_no_multiple, filter_false_of_mem (by simp), card_empty, Nat.cast_zero]
    positivity
  | prime p hp =>
    intro δ hδ
    filter_upwards [eventually_ge_atTop p, tendsto_natCast_atTop_atTop.eventually_ge_atTop δ⁻¹] with i hi hi'
    have bound : (#(filter_no_multiple (factorial_power_divisors i) p) : ℝ) * (i + 1) ≤ #(factorial_power_divisors i) := by exact_mod_cast prime_divisor_count_bound hp hi
    have sigma_tendsto_at_top : 1 ≤ δ * (i + 1) := by
      rw [← inv_le_iff_one_le_mul₀' hδ]
      linarith
    calc (#(filter_no_multiple (factorial_power_divisors i) p) : ℝ) ≤ δ * (i + 1) * #(filter_no_multiple (factorial_power_divisors i) p) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) sigma_tendsto_at_top
      _ ≤ δ * #(factorial_power_divisors i) := by
          rw [mul_assoc, mul_comm (i + 1 : ℝ)]
          exact mul_le_mul_of_nonneg_left bound hδ.le
  | mul q q' ih ih' =>
    intro δ hδ
    filter_upwards [ih (left_ne_zero_of_mul hq) _ (half_pos hδ), ih' (right_ne_zero_of_mul hq) _ (half_pos hδ)]
      with i h h'
    have sub : (#(filter_no_multiple (factorial_power_divisors i) (q * q')) : ℝ) ≤ #(filter_no_multiple (factorial_power_divisors i) q) + #(filter_no_multiple (factorial_power_divisors i) q') := by
      exact_mod_cast filter_card_subadditive _ (left_ne_zero_of_mul hq) q'
    linarith

theorem divisor_count_grows {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(factorial_power_divisors i) := by
  filter_upwards [divisor_density_vanishes two_ne_zero δ hδ] with i hi
  refine le_trans ?_ hi
  have ne : (factorial_power_divisors i).Nonempty := ⟨1, one_in_factorial_power_divisors i⟩
  have top : (factorial_power_divisors i).max' ne ∈ filter_no_multiple (factorial_power_divisors i) 2 := mem_filter.2 ⟨max'_mem _ _, fun h => by
    have := le_max' _ _ h
    have := divisor_pos_divisor_weight_renamings (max'_mem _ ne)
    omega⟩
  exact_mod_cast card_pos.2 ⟨_, top⟩

def pair_from_finset (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem mem_pair_from_finset_iff {F : Finset ℕ} {c : ℕ} : c ∈ pair_from_finset F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [pair_from_finset, mem_image, mem_sigma, mem_range]
  refine ⟨?_, fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩⟩
  rintro ⟨z, h, rfl⟩
  simpa only [Nat.unpair_pair] using h

def masked_perturbed_ratio_flat_main_constructions (i c : ℕ) : ℝ := 1 / √(#(factorial_power_divisors i) * c.unpair.1)

theorem weight_squared_sum (i : ℕ) {F : Finset ℕ} (hF : F ⊆ factorial_power_divisors i) :
    ∑ c ∈ pair_from_finset F, masked_perturbed_ratio_flat_main_constructions i c ^ 2 = #F / #(factorial_power_divisors i) := by
  rw [pair_from_finset, sum_image fun z _ z' _ e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Sigma.ext e₁ (heq_of_eq e₂), sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 (divisor_pos_divisor_weight_renamings (hF hd))
  simp only [masked_perturbed_ratio_flat_main_constructions, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  simp

private theorem divisor_count_positive (i : ℕ) : (0 : ℝ) < #(factorial_power_divisors i) := Nat.cast_pos.2 (card_pos.2 ⟨1, one_in_factorial_power_divisors i⟩)

theorem sqrt_coeff_positive {i c : ℕ} (hc : c ∈ pair_from_finset (factorial_power_divisors i)) : 0 < masked_perturbed_ratio_flat_main_constructions i c := by
  have := divisor_count_positive i
  have : (0 : ℝ) < c.unpair.1 := Nat.cast_pos.2 (divisor_pos_divisor_weight_renamings (mem_pair_from_finset_iff.1 hc).1)
  rw [masked_perturbed_ratio_flat_main_constructions]
  positivity

def product_eval (i : ℕ) : weighted_finset_structure where
  s := pair_from_finset (factorial_power_divisors i)
  w := masked_perturbed_ratio_flat_main_constructions i
  pos _ := sqrt_coeff_positive
  sq := by rw [weight_squared_sum i Subset.rfl, div_self (divisor_count_positive i).ne']

theorem weighted_set_property : weighted_finset_structure.approximation_conditions_one_point_action_gl_transform product_eval := by
  intro ε hε
  filter_upwards [divisor_count_grows (pow_pos hε 2)] with i hi c hc
  have one : (1 : ℝ) ≤ c.unpair.1 := Nat.one_le_cast.2 (divisor_pos_divisor_weight_renamings (mem_pair_from_finset_iff.1 hc).1)
  have pos := divisor_count_positive i
  refine le_of_sq_le_sq ?_ hε.le
  change masked_perturbed_ratio_flat_main_constructions i c ^ 2 ≤ _
  rw [masked_perturbed_ratio_flat_main_constructions, div_pow, Real.sq_sqrt (by positivity), one_pow, div_le_iff₀ (by positivity), ← mul_assoc]
  exact hi.trans (le_mul_of_one_le_right (by positivity) one)

structure approximation_data_divisor_weight_renamings (W : weighted_finset_structure) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  epsilon_index : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem approximation_exists_eventually_divisor_weight_renamings {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, approximation_data_divisor_weight_renamings (product_eval i) q δ T e := by
  filter_upwards [divisor_density_vanishes hq.ne' δ hδ] with i hi
  refine ⟨(product_eval i).s \ pair_from_finset (filter_no_multiple (factorial_power_divisors i) q),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + z.1), sdiff_subset, fun k c hc => ?_, ?_,
    fun k c _ => ?_, ?_⟩
  · simp only [product_eval, Finset.mem_sdiff, mem_pair_from_finset_iff, filter_no_multiple, mem_filter, Nat.unpair_pair] at hc ⊢
    refine ⟨by tauto, ?_⟩
    calc c.unpair.2 * q + k < (c.unpair.2 + 1) * q := by rw [add_one_mul]; exact Nat.add_lt_add_left k.2 _
      _ ≤ c.unpair.1 * q := Nat.mul_le_mul_right q hc.1.2
  · rintro ⟨k, c⟩ ⟨k', c'⟩ e
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    have hk : k = k' := Fin.ext (by
      simpa only [Nat.mul_add_mod_of_lt k.2, Nat.mul_add_mod_of_lt k'.2] using congrArg (· % q) e₂)
    subst hk
    have hc : c.unpair = c'.unpair := Prod.ext (Nat.eq_of_mul_eq_mul_right hq e₁)
      (Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel e₂))
    rw [← Nat.pair_unpair c, hc, Nat.pair_unpair]
  · simp only [product_eval, masked_perturbed_ratio_flat_main_constructions, Nat.unpair_pair, Nat.cast_mul]
    rw [← mul_assoc, Real.sqrt_mul' _ (Nat.cast_nonneg q), one_div_mul_one_div]
  · have sub : pair_from_finset (filter_no_multiple (factorial_power_divisors i) q) ⊆ (product_eval i).s := fun c hc =>
      mem_pair_from_finset_iff.2 ⟨filter_subset _ _ (mem_pair_from_finset_iff.1 hc).1, (mem_pair_from_finset_iff.1 hc).2⟩
    rw [Finset.sdiff_sdiff_eq_self sub]
    exact (weight_squared_sum i (filter_subset _ _)).trans_le ((div_le_iff₀ (divisor_count_positive i)).2 hi)

end entropy_decomposition_determinant.divisor_weight_renamings
