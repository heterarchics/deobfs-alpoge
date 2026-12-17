module

public import Proofs.empty_module_placeholder_5
import Proofs.cardinality_expectation_bound
import Proofs.central_binom_prime_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def inv_sq (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def scaled_lambda (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def sc_inv_lam_pow_c (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def good_sequence_properties (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def lift_to_extended_index (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def sc_log_nat_ceil_bound (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.lift_to_extended_index n C₀)
end Sc
def good_filter : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.good_sequence_properties C}

theorem Sc.good_sequence_properties.mono {C C' : ℕ} {s : Sc} (h : s.good_sequence_properties C) (hC : C' ≤ C) : s.good_sequence_properties C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem eventually_iff_forall_good {p : Sc → Prop} : (∀ᶠ s in good_filter, p s) ↔ ∃ C, ∀ s : Sc, s.good_sequence_properties C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.good_sequence_properties C} := fun _ _ hC _ hs => Sc.good_sequence_properties.mono hs hC
  simpa [good_filter] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem sc_growth_condition_eventually (C : ℕ) : ∀ᶠ s : Sc in good_filter, s.good_sequence_properties C := eventually_iff_forall_good.2 ⟨C, fun _ h => h⟩
theorem eventually_c_le_t (c : ℝ) : ∀ᶠ s : Sc in good_filter, c ≤ s.t :=
  (sc_growth_condition_eventually ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem lam_dominates_poly_in_t (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in good_filter, c * s.t ^ a ≤ s.lam := by
  filter_upwards [eventually_c_le_t c, eventually_c_le_t 0, sc_growth_condition_eventually (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem eventually_c_le_lam (c : ℝ) : ∀ᶠ s : Sc in good_filter, c ≤ s.lam := by simpa using lam_dominates_poly_in_t c 0
theorem J_dominates_poly_in_lam (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in good_filter, c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_c_le_lam c, eventually_c_le_lam 0, sc_growth_condition_eventually (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem eventually_c_le_J (c : ℝ) : ∀ᶠ s : Sc in good_filter, c ≤ s.J := by simpa using J_dominates_poly_in_lam c 0
theorem eventually_t_le_lam_le_J : ∀ᶠ s : Sc in good_filter, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [eventually_c_le_t 2, sc_growth_condition_eventually 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem power_inverse_inequality_schanuel_constants_2 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem t_power_times_seq_decay (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in good_filter, c * s.t ^ b * s.scaled_lambda (a + b + 1) ≤ s.scaled_lambda a := by
  filter_upwards [eventually_c_le_t c, eventually_c_le_t 1] with s hc h1
  exact power_inverse_inequality_schanuel_constants_2 (one_pos.trans_le h1) hc b a
theorem c_lam_pow_b_w_succ_le_w (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in good_filter, c * s.lam ^ b * s.sc_inv_lam_pow_c (a + b + 1) ≤ s.sc_inv_lam_pow_c a := by
  filter_upwards [eventually_c_le_lam c, eventually_c_le_lam 1] with s hc h1
  exact power_inverse_inequality_schanuel_constants_2 (one_pos.trans_le h1) hc b a
theorem eventually_lam_one_le (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in good_filter, c * s.sc_inv_lam_pow_c 1 ≤ s.scaled_lambda a := by
  filter_upwards [lam_dominates_poly_in_t c a, eventually_c_le_t 1, eventually_c_le_lam 1] with s hc ht hl
  have hypotheses_imply_all_satisfying : 0 < s.t ^ a := by positivity
  rw [Sc.sc_inv_lam_pow_c, Sc.scaled_lambda, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hypotheses_imply_all_satisfying, one_mul]
  exact hc
theorem seq1_times_lam_ge_one (a : ℕ) : ∀ᶠ s : Sc in good_filter, 1 ≤ s.scaled_lambda a * s.lam := by
  filter_upwards [lam_dominates_poly_in_t 1 a, eventually_c_le_t 1] with s hc ht
  rw [Sc.scaled_lambda, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem seqs_positive_antitone : ∀ᶠ s : Sc in good_filter, (∀ a, 0 < s.scaled_lambda a) ∧ Antitone s.scaled_lambda ∧ (∀ a, 0 < s.sc_inv_lam_pow_c a) ∧ Antitone s.sc_inv_lam_pow_c := by
  filter_upwards [eventually_c_le_t 1, eventually_c_le_lam 1] with s ht hl
  refine ⟨fun a => by unfold Sc.scaled_lambda; positivity, fun a b hab => ?_, fun a => by unfold Sc.sc_inv_lam_pow_c; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem triple_bound_on_w_and_v (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in good_filter, 20 * s.t ≤ s.sc_log_nat_ceil_bound n C₀ ∧
    s.sc_log_nat_ceil_bound n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.lift_to_extended_index n C₀ := by
  filter_upwards [eventually_c_le_J 2, eventually_c_le_J (2 ^ (n + 3)), eventually_c_le_t 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have left_kernel_of_one_minus_eps : 0 < s.J := by linarith
  have h_commute_5 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have ideal_restriction_norm_bound : s.J ^ N ≤ s.lift_to_extended_index n C₀ := Nat.le_ceil _
  have homogeneous_poly_norm_bound_variety_ideal_tools : (s.lift_to_extended_index n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.lift_to_extended_index n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ ideal_restriction_norm_bound⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.sc_log_nat_ceil_bound n C₀ := Real.log_le_log (by positivity) ideal_restriction_norm_bound
  · calc s.sc_log_nat_ceil_bound n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) homogeneous_poly_norm_bound_variety_ideal_tools
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventual_implies_log_bound {p : Sc → Prop} (h : ∀ᶠ s in good_filter, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := eventually_iff_forall_good.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have h_j_bound_4 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J left_kernel_of_one_minus_eps h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans left_kernel_of_one_minus_eps
  filter_upwards [h_j_bound_4, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J left_kernel_of_one_minus_eps h_nonneg_prod_3 h2 l hl hl'
  have house_pow_le_pow_house : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨h_nonneg_prod_3, house_pow_le_pow_house, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) house_pow_le_pow_house) hl' C
    _ ≤ J := by rwa [← pow_mul]

def divisibility_constraints_full (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem divisibility_constraints_full.primes_in_interval_injective (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : divisibility_constraints_full C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem divisibility_constraints_full.primes_in_interval_finset_equiv {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : divisibility_constraints_full C₀ J, p.1.1 = q := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, Nat.ceil_le.1 h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨Nat.ceil_le.2 p.2.1, Nat.le_floor p.2.2⟩, p.1.2⟩
theorem divisibility_constraints_full.finite_2 (C₀ : ℕ) (J : ℝ) : Finite (divisibility_constraints_full C₀ J) :=
  Finite.of_injective (β := ↥((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime))
    (fun p => ⟨p.1.1, divisibility_constraints_full.primes_in_interval_finset_equiv.2 ⟨p, rfl⟩⟩) fun _ _ h => divisibility_constraints_full.primes_in_interval_injective C₀ J (Subtype.mk.inj h)
instance (C₀ : ℕ) (J : ℝ) : Finite (divisibility_constraints_full C₀ J) := divisibility_constraints_full.finite_2 C₀ J
def prime_count_in_interval (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem divisibility_constraints_full.nat_exp_growth_bound {C₀ : ℕ} {J : ℝ} (T : Finset (divisibility_constraints_full C₀ J)) : T.card ≤ prime_count_in_interval C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => Finset.mem_coe.2 (divisibility_constraints_full.primes_in_interval_finset_equiv.2 ⟨p, rfl⟩))
    (divisibility_constraints_full.primes_in_interval_injective C₀ J).injOn
def almost_every_def {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : divisibility_constraints_full C₀ J → Prop) : Prop :=
  ∃ option_condition : Finset ℕ, (option_condition.card : ℝ) ≤ ε * prime_count_in_interval C₀ J ∧ ∀ p : divisibility_constraints_full C₀ J, p.1.1 ∉ option_condition → Q p
namespace almost_every_def
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : divisibility_constraints_full C₀ J → Prop}
theorem ramsey_of_always (hε : 0 ≤ ε) (h : ∀ p, Q p) : almost_every_def ε Q := ⟨∅, by simpa using by positivity, fun p _ => h p⟩
theorem mono (h : almost_every_def ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : almost_every_def ε' Q' :=
  let ⟨b, hb, H⟩ := h
  ⟨b, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (H p hp)⟩
theorem almost_every_of_finset_complement (T : Finset (divisibility_constraints_full C₀ J)) (hT : (T.card : ℝ) ≤ ε * prime_count_in_interval C₀ J) (h : ∀ p ∉ T, Q p) : almost_every_def ε Q :=
  ⟨T.image fun p => p.1.1, le_trans (by exact_mod_cast Finset.card_image_le) hT,
    fun p hp => h p fun hpT => hp (Finset.mem_image_of_mem _ hpT)⟩
theorem holds_for_and (h : almost_every_def ε Q) (h' : almost_every_def ε' Q') : almost_every_def (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨b', hb', H'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · have : ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le b b'
    linarith
  · rw [Finset.mem_union, not_or] at hp
    exact ⟨H p hp.1, H' p hp.2⟩
theorem almost_every_finite_intersection {N : ℕ} {Q : Fin N → divisibility_constraints_full C₀ J → Prop} (h : ∀ i, almost_every_def ε (Q i)) :
    almost_every_def (N * ε) fun p => ∀ i, Q i p := by
  choose b hb H using h
  refine ⟨Finset.univ.biUnion b, ?_, fun p hp i => H i p fun hi => hp (Finset.mem_biUnion.2 ⟨i, by simp, hi⟩)⟩
  calc ((Finset.univ.biUnion b).card : ℝ) ≤ ∑ i, ((b i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * prime_count_in_interval C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * prime_count_in_interval C₀ J := by simp [mul_assoc]
theorem almost_every_nonempty (h : almost_every_def ε Q) (hε : ε < 1) (hn : 0 < prime_count_in_interval C₀ J) : ∃ p, Q p := by
  obtain ⟨b, hb, H⟩ := h
  have hn' : (0 : ℝ) < prime_count_in_interval C₀ J := by exact_mod_cast hn
  have hlt : b.card < prime_count_in_interval C₀ J := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn' hε)
  obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, rfl⟩ := divisibility_constraints_full.primes_in_interval_finset_equiv.1 hq
  exact ⟨p, H p hqb⟩
theorem almost_every_log_bound (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B) (hB : 2 * B ≤ ε * δ * prime_count_in_interval C₀ J) :
    almost_every_def (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (divisibility_constraints_full C₀ J)
  have hB0 : 0 ≤ B := by simpa using h ∅
  have hM : 0 ≤ ε * prime_count_in_interval C₀ J := nonneg_of_mul_nonneg_right (a := δ) (by linarith) hδ
  have nonvanishing_log_representation : ∀ p : Nat.Primes, 1 ≤ 2 * Real.log (p : ℕ) := fun p => by
    have : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hsum : ∑ p : divisibility_constraints_full C₀ J, f p.1 ≤ δ * (ε * prime_count_in_interval C₀ J) :=
    calc ∑ p : divisibility_constraints_full C₀ J, f p.1 ≤ ∑ p : divisibility_constraints_full C₀ J, 2 * (f p.1 * Real.log (p.1 : ℕ)) :=
          Finset.sum_le_sum fun p _ => by nlinarith [h0 p.1, nonvanishing_log_representation p.1]
      _ = 2 * ∑ q ∈ Finset.univ.image fun p : divisibility_constraints_full C₀ J => p.1, f q * Real.log (q : ℕ) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
            fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ 2 * B := by gcongr; exact h _
      _ ≤ δ * (ε * prime_count_in_interval C₀ J) := by linarith
  exact almost_every_of_finset_complement _ (ultrafilter_limit_structure_reduction_valuation_roth.card_filter_above_bounded_by_M _ _ (fun p _ => h0 p.1) hδ.le hM hsum) fun p hp => by simpa using hp
theorem almost_every_non_divisor {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * prime_count_in_interval C₀ J) :
    almost_every_def (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m := by
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine ⟨m.natAbs.primeFactors, (ultrafilter_limit_structure_reduction_valuation_roth.prime_factors_card_le_log hm').trans ?_, fun p hp hd => hp ?_⟩
  · rwa [Nat.cast_natAbs, Int.cast_abs]
  · exact Nat.mem_primeFactors.2 ⟨p.1.2, Int.natCast_dvd.1 hd, hm'⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → divisibility_constraints_full C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε)
    (hB : almost_every_def ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ almost_every_def (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (divisibility_constraints_full C₀ J)
  set good : Finset (divisibility_constraints_full C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  have h_sieve_weight : (𝔼 θ, ∑ p ∈ good, f θ p) ≤ B * good.card := by
    rw [Finset.expect_sum_comm, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, hθ₀, hθ⟩ := ultrafilter_limit_structure_reduction_valuation_roth.exists_theta_bounding_both_by_triple f₀ (fun θ => ∑ p ∈ good, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ h_sieve_weight
  refine ⟨θ, hθ₀, ?_⟩
  have hcard : ((good.filter fun p => 3 * B / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    rcases good.eq_empty_or_nonempty with hg | ⟨p, hp⟩
    · simp [hg]
    have hB0 : 0 ≤ B := (Finset.expect_nonneg fun θ _ => h θ p).trans (Finset.mem_filter.1 hp).2
    refine ultrafilter_limit_structure_reduction_valuation_roth.card_filter_above_bounded_by_M _ _ (fun p _ => h θ p) (by positivity) (by positivity) (hθ.trans_eq ?_)
    field_simp
  have ae_bound : almost_every_def ε fun p => p ∈ good → f θ p ≤ 3 * B / ε := by
    refine almost_every_of_finset_complement _ (hcard.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact divisibility_constraints_full.nat_exp_growth_bound good
  exact (ae_bound.holds_for_and hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
end almost_every_def
theorem eventually_J9_le {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, s.J ^ 9 ≤ prime_count_in_interval C₀ s.J := by
  filter_upwards [eventually_c_le_J (361 ^ 2)] with s left_kernel_of_one_minus_eps
  have h1 : 1 ≤ s.J := le_trans (by norm_num) left_kernel_of_one_minus_eps
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : ultrafilter_limit_structure_reduction_valuation_roth.primes_in_interval_prime_counting_binomial_bounds m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast integral_valued_implies_bounded_denominator)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast norm_inv_two_rat_le_one
    linarith
  have h_pow_le : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (ultrafilter_limit_structure_reduction_valuation_roth.prime_count_lower_bound_prime_counting_binomial_bounds left_kernel_of_one_minus_eps h_pow_le).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_positive {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in good_filter, 0 < prime_count_in_interval C₀ s.J := by
  filter_upwards [eventually_J9_le h, eventually_c_le_J 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end entropy_decomposition_determinant.probabilistic_independence_bounds
