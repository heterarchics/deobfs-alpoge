module
public import Proofs.weighted_sum_measure

@[expose] public section

open Filter Finset
noncomputable section
namespace entropy_decomposition_determinant.divisor_weight_renamings

def filter_no_multiple (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem divisor_count_submultiplicative_divisor_weight_renamings (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(filter_no_multiple F (q * q')) ≤ #(filter_no_multiple F q) + #(filter_no_multiple F q') := by
  have hsub : filter_no_multiple F (q * q') ⊆ filter_no_multiple F q ∪ (filter_no_multiple F (q * q')).filter (· * q ∈ F) := by
    intro d hd
    by_cases d * q ∈ F <;> simp_all [filter_no_multiple]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun a _ b _ h => mul_right_cancel₀ hq h
  simp_all [filter_no_multiple, mul_assoc]

theorem prime_power_divisor_lower_bound {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(filter_no_multiple N.divisors p) * (n + 1) ≤ #N.divisors := by
  have key : ∀ d ∈ filter_no_multiple N.divisors p, p ^ n ∣ d ∧ ¬ d * p ∣ N ∧ d ∣ N ∧ N ≠ 0 := by
    intro d hd
    obtain ⟨hd, factorial_smul_divided_power⟩ := mem_filter.1 hd
    obtain ⟨⟨m, rfl⟩, hN⟩ := Nat.mem_divisors.1 hd
    have pm_intertwining : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ => factorial_smul_divided_power (Nat.mem_divisors.2 ⟨⟨r, by rw [hr]; ring⟩, hN⟩)
    exact ⟨(pm_intertwining.pow_left n).dvd_of_dvd_mul_right h,
      fun h' => factorial_smul_divided_power (Nat.mem_divisors.2 ⟨h', hN⟩), dvd_mul_right d m, hN⟩
  have up : ∀ {a b j j' : ℕ}, p ^ j ∣ a → p ^ j' ∣ b → a / p ^ j = b / p ^ j' → j < j' → a * p ∣ b := by
    intro a b j j' ⟨x, ha⟩ ⟨y, hb⟩ e hj
    subst ha hb
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    rw [e, mul_right_comm, ← pow_succ]
    exact mul_dvd_mul_right (pow_dvd_pow p hj) _
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · simp only [mem_coe, mem_product, mem_range] at hz
    obtain ⟨hd, -, term_vespqb, hN⟩ := key _ hz.1
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd ((pow_dvd_pow p (by omega)).trans hd)).trans term_vespqb, hN⟩
  · obtain ⟨a, j⟩ := z
    obtain ⟨b, j'⟩ := z'
    simp only [mem_coe, mem_product, mem_range] at hz hz' e
    have hd := key _ hz.1
    have hd' := key _ hz'.1
    have hk : p ^ j ∣ a := (pow_dvd_pow p (by omega)).trans hd.1
    have hk' : p ^ j' ∣ b := (pow_dvd_pow p (by omega)).trans hd'.1
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd ((up hk hk' e hl).trans hd'.2.2.1) hd.2.1
    · rw [(Nat.div_left_inj hk hk').1 e]
    · exact absurd ((up hk' hk e.symm hl).trans hd.2.2.1) hd'.2.1

def factorial_power_divisors (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem one_in_set_i (i : ℕ) : 1 ∈ factorial_power_divisors i :=
  Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩
theorem divisor_pos_divisor_weight_renamings {i d : ℕ} (h : d ∈ factorial_power_divisors i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem prime_divisor_count_bound {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(filter_no_multiple (factorial_power_divisors i) p) * (i + 1) ≤ #(factorial_power_divisors i) :=
  prime_power_divisor_lower_bound hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

private theorem inverse_error_bounded {q : ℕ} (hq : q ≠ 0) :
    ∃ C m : ℕ, ∀ i ≥ m, #(filter_no_multiple (factorial_power_divisors i) q) * (i + 1) ≤ C * #(factorial_power_divisors i) := by
  induction q using induction_on_primes with
  | zero => exact absurd rfl hq
  | one => exact ⟨0, 0, fun i _ => by simp [filter_no_multiple]⟩
  | prime_mul p a hp ih =>
    obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
    refine ⟨C + 1, max m p, fun i hi => ?_⟩
    have := Nat.mul_le_mul_right (i + 1) (divisor_count_submultiplicative_divisor_weight_renamings (factorial_power_divisors i) hp.ne_zero a)
    nlinarith [prime_divisor_count_bound hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]

theorem divisor_count_density_zero {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(filter_no_multiple (factorial_power_divisors i) q) : ℝ) ≤ δ * #(factorial_power_divisors i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ := inverse_error_bounded hq
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(filter_no_multiple (factorial_power_divisors i) q) : ℝ) * (i + 1) ≤ C * #(factorial_power_divisors i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(factorial_power_divisors i)])
    (by positivity : (0 : ℝ) < i + 1)

theorem set_size_grows {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(factorial_power_divisors i) := by
  filter_upwards [divisor_count_density_zero two_ne_zero δ hδ] with i hi
  have hN : 0 < i.factorial ^ i := pow_pos (Nat.factorial_pos i) i
  have hmem : i.factorial ^ i ∈ filter_no_multiple (factorial_power_divisors i) 2 :=
    mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hN.ne'⟩,
    fun h' => by have := Nat.le_of_dvd hN (Nat.mem_divisors.1 h').1; omega⟩
  exact le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi

def select_by_onepoint (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem pair_set_membership {F : Finset ℕ} {c : ℕ} : c ∈ select_by_onepoint F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [select_by_onepoint, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  · exact fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩

def action_2 (i c : ℕ) : ℝ := 1 / √(#(factorial_power_divisors i) * c.unpair.1)

private theorem weight_squared_formula_divisor_weight_renamings (i c : ℕ) : action_2 i c ^ 2 = 1 / (#(factorial_power_divisors i) * c.unpair.1) := by
  rw [action_2, div_pow, one_pow, Real.sq_sqrt (by positivity)]
private theorem set_size_positive (i : ℕ) : (0 : ℝ) < #(factorial_power_divisors i) := by
  exact_mod_cast card_pos.2 ⟨1, one_in_set_i i⟩

theorem weight_sum_ratio (i : ℕ) {F : Finset ℕ} (hF : F ⊆ factorial_power_divisors i) :
    ∑ c ∈ select_by_onepoint F, action_2 i c ^ 2 = #F / #(factorial_power_divisors i) := by
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => Nat.pair z.1 z.2) ↑(F.sigma range) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h
    rfl
  rw [select_by_onepoint, sum_image hinj, sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have : (a : ℝ) ≠ 0 := by exact_mod_cast (divisor_pos_divisor_weight_renamings (hF ha)).ne'
  have := (set_size_positive i).ne'
  simp only [weight_squared_formula_divisor_weight_renamings, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul, Nat.cast_one]
  field_simp

theorem sqrt_coeff_positive {i c : ℕ} (hc : c ∈ select_by_onepoint (factorial_power_divisors i)) : 0 < action_2 i c := by
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (set_size_positive i)
    (by exact_mod_cast divisor_pos_divisor_weight_renamings (pair_set_membership.1 hc).1)))

def product_eval (i : ℕ) : weighted_finset_structure where
  s := select_by_onepoint (factorial_power_divisors i)
  w := action_2 i
  pos _ := sqrt_coeff_positive
  sq := by rw [weight_sum_ratio i subset_rfl, div_self (set_size_positive i).ne']

theorem base_case_weighted_state_sum_convergence : weighted_finset_structure.field_sieve_data product_eval := by
  intro ε hε
  filter_upwards [set_size_grows (pow_pos hε 2)] with i hi c hc
  have ha : (1 : ℝ) ≤ c.unpair.1 := by exact_mod_cast divisor_pos_divisor_weight_renamings (pair_set_membership.1 hc).1
  have hN := set_size_positive i
  refine (pow_le_pow_iff_left₀ (sqrt_coeff_positive hc).le hε.le two_ne_zero).1 ?_
  show action_2 i c ^ 2 ≤ ε ^ 2
  rw [weight_squared_formula_divisor_weight_renamings, div_le_iff₀ (by positivity)]
  nlinarith

structure approximation_data_divisor_weight_renamings (W : weighted_finset_structure) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  def_complement_element : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem eventually_exists_approximation {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, approximation_data_divisor_weight_renamings (product_eval i) q δ T e := by
  filter_upwards [divisor_count_density_zero hq.ne' δ hδ] with i hi
  refine ⟨select_by_onepoint ((factorial_power_divisors i).filter (· * q ∈ factorial_power_divisors i)),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + (z.1 : ℕ)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp_all [pair_set_membership, product_eval]
  · intro k c hc
    show Nat.pair (c.unpair.1 * q) (c.unpair.2 * q + k) ∈ select_by_onepoint (factorial_power_divisors i)
    obtain ⟨h1, h2⟩ := pair_set_membership.1 hc
    have h3 := Nat.succ_mul _ q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt h2)
    rw [pair_set_membership, Nat.unpair_pair]
    exact ⟨(mem_filter.1 h1).2, by have := k.isLt; omega⟩
  · rintro ⟨k, c⟩ ⟨k', c'⟩ h
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
    rw [add_comm, add_comm (c'.unpair.2 * q)] at h2
    have e1 := congrArg (· % q) h2
    have e2 := congrArg (· / q) h2
    simp [Nat.add_mul_div_right _ _ hq, Nat.mod_eq_of_lt, Nat.div_eq_of_lt] at e1 e2
    refine Prod.ext (Fin.ext e1) ?_
    rw [← Nat.pair_unpair c, ← Nat.pair_unpair c', Nat.eq_of_mul_eq_mul_right hq h1, e2]
  · intro k c _
    show action_2 i _ = action_2 i c * (1 / √q)
    rw [action_2, action_2, Nat.unpair_pair, Nat.cast_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      one_div_mul_one_div]
  · have hsub : (product_eval i).s \ select_by_onepoint ((factorial_power_divisors i).filter (· * q ∈ factorial_power_divisors i)) ⊆
        select_by_onepoint (filter_no_multiple (factorial_power_divisors i) q) := by
      intro c hc
      have := mem_sdiff.1 hc
      simp only [product_eval, pair_set_membership, mem_filter, filter_no_multiple] at this ⊢
      tauto
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
    exact (weight_sum_ratio i (filter_subset _ _)).trans_le ((div_le_iff₀ (set_size_positive i)).2 hi)

end entropy_decomposition_determinant.divisor_weight_renamings
