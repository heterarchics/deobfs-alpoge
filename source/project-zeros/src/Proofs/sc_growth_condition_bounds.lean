module

public import Proofs.empty_module_placeholder_2
import Proofs.expectation_filter_bound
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
def sc_v_eq_inv_log_j_sq (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def sc_inv_t_pow_a (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def sc_inv_lam_pow_c (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def is_admissible_packing (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def pred_B (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def sc_log_nat_ceil_bound (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.pred_B n C₀)
end Sc
def filter_at_infinity : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.is_admissible_packing C}
theorem Sc.is_admissible_packing.mono {C C' : ℕ} {s : Sc} (h : s.is_admissible_packing C) (hC : C' ≤ C) : s.is_admissible_packing C' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hC' : (C' : ℝ) ≤ C := by exact_mod_cast hC
  have hl : 1 ≤ s.lam := by
    refine le_trans ?_ h2
    rcases C.eq_zero_or_pos with rfl | h0
    · simp
    · exact one_le_pow₀ (le_trans (by exact_mod_cast h0) h1)
  refine ⟨hC'.trans h1, ?_, (pow_le_pow_right₀ hl hC).trans h3⟩
  rcases C'.eq_zero_or_pos with rfl | h0
  · simpa using hl
  · exact (pow_le_pow_right₀ (le_trans (by exact_mod_cast h0) (hC'.trans h1)) hC).trans h2
private theorem filter_has_basis : filter_at_infinity.HasBasis (fun _ => True) fun C => {s : Sc | s.is_admissible_packing C} :=
  hasBasis_iInf_principal fun a b =>
    ⟨max a b, fun _ h => h.mono (le_max_left _ _), fun _ h => h.mono (le_max_right _ _)⟩
theorem eventually_iff_exists_forall {p : Sc → Prop} : (∀ᶠ s in filter_at_infinity, p s) ↔ ∃ C, ∀ s : Sc, s.is_admissible_packing C → p s := by
  simp [filter_has_basis.eventually_iff]
theorem sc_growth_condition_eventually (C : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, s.is_admissible_packing C := eventually_iff_exists_forall.2 ⟨C, fun _ h => h⟩
theorem t_eventually_ge_const (c : ℝ) : ∀ᶠ s : Sc in filter_at_infinity, c ≤ s.t :=
  eventually_iff_exists_forall.2 ⟨⌈c⌉₊, fun _ h => (Nat.le_ceil c).trans h.1⟩
private theorem aux_mul_pow_le {c x y : ℝ} {a : ℕ} (hc : c ≤ x) (hx : 0 ≤ x) (h : x ^ (a + 1) ≤ y) :
    c * x ^ a ≤ y :=
  ((mul_le_mul_of_nonneg_right hc (pow_nonneg hx a)).trans_eq (pow_succ' x a).symm).trans h
theorem lam_dominates_const_times_t_pow (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, c * s.t ^ a ≤ s.lam := by
  filter_upwards [t_eventually_ge_const c, sc_growth_condition_eventually (a + 1)] with s h1 h2
  exact aux_mul_pow_le h1 (le_trans (by positivity) h2.1) h2.2.1
theorem lam_eventually_ge_const (c : ℝ) : ∀ᶠ s : Sc in filter_at_infinity, c ≤ s.lam :=
  (lam_dominates_const_times_t_pow c 0).mono fun s h => by simpa using h
theorem J_dominates_const_times_lam_pow (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, c * s.lam ^ a ≤ s.J := by
  filter_upwards [lam_eventually_ge_const c, sc_growth_condition_eventually (a + 1)] with s h1 h2
  exact aux_mul_pow_le h1 ((pow_nonneg (le_trans (by positivity) h2.1) _).trans h2.2.1) h2.2.2
theorem J_eventually_ge_const (c : ℝ) : ∀ᶠ s : Sc in filter_at_infinity, c ≤ s.J := (J_dominates_const_times_lam_pow c 0).mono fun s h => by simpa using h
theorem u_eventually_positive_approximate_embedding_pairing : ∀ᶠ s : Sc in filter_at_infinity, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [sc_growth_condition_eventually 2] with s ⟨h1, h2, h3⟩
  have h_coeff_eq_5 : (2 : ℝ) ≤ s.t := by simpa using h1
  exact ⟨h_coeff_eq_5, by nlinarith, by nlinarith [show (1 : ℝ) ≤ s.lam by nlinarith]⟩
private theorem aux_inv_pow_inequality {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a := by
  rw [show c * x ^ b * x⁻¹ ^ (a + b + 1) = c / x * x⁻¹ ^ a by
    simp only [inv_pow, pow_add, pow_one]; field_simp]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hx).2 hc)
theorem decay_inequality_probabilistic_independence_bounds_2 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, c * s.t ^ b * s.sc_inv_t_pow_a (a + b + 1) ≤ s.sc_inv_t_pow_a a := by
  filter_upwards [t_eventually_ge_const c, u_eventually_positive_approximate_embedding_pairing] with s h1 h2
  exact aux_inv_pow_inequality (by linarith [h2.1]) h1 b a
theorem decay_inequality_probabilistic_independence_bounds_3 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, c * s.lam ^ b * s.sc_inv_lam_pow_c (a + b + 1) ≤ s.sc_inv_lam_pow_c a := by
  filter_upwards [lam_eventually_ge_const c, u_eventually_positive_approximate_embedding_pairing] with s h1 h2
  exact aux_inv_pow_inequality (by linarith [h2.1, h2.2.1]) h1 b a
theorem dominates_probabilistic_independence_bounds (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, c * s.sc_inv_lam_pow_c 1 ≤ s.sc_inv_t_pow_a a := by
  filter_upwards [lam_dominates_const_times_t_pow c a, u_eventually_positive_approximate_embedding_pairing] with s h1 h2
  simp only [Sc.sc_inv_t_pow_a, Sc.sc_inv_lam_pow_c, pow_one, inv_pow, ← div_eq_mul_inv]
  rwa [div_le_iff₀ (by linarith [h2.1, h2.2.1]), inv_mul_eq_div,
    le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
theorem times_lam_ge_one (a : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, 1 ≤ s.sc_inv_t_pow_a a * s.lam := by
  filter_upwards [lam_dominates_const_times_t_pow 1 a, u_eventually_positive_approximate_embedding_pairing] with s h1 h2
  rw [Sc.sc_inv_t_pow_a, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
  simpa using h1
private theorem aux_inv_pow_positive_antitone {x : ℝ} (h : 1 ≤ x) : (∀ a, 0 < x⁻¹ ^ a) ∧ Antitone (x⁻¹ ^ ·) :=
  ⟨fun a => pow_pos (inv_pos.2 (by linarith)) a, fun _ _ hmn =>
    pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h) hmn⟩
theorem eventually_positive_antitone_sequences_probabilistic_independence_bounds :
    ∀ᶠ s : Sc in filter_at_infinity, (∀ a, 0 < s.sc_inv_t_pow_a a) ∧ Antitone s.sc_inv_t_pow_a ∧ (∀ a, 0 < s.sc_inv_lam_pow_c a) ∧ Antitone s.sc_inv_lam_pow_c := by
  filter_upwards [u_eventually_positive_approximate_embedding_pairing] with s h
  exact ⟨(aux_inv_pow_positive_antitone (by linarith [h.1])).1, (aux_inv_pow_positive_antitone (by linarith [h.1])).2,
    (aux_inv_pow_positive_antitone (by linarith [h.1, h.2.1])).1, (aux_inv_pow_positive_antitone (by linarith [h.1, h.2.1])).2⟩
theorem eventually_bounded_quantities (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, 20 * s.t ≤ s.sc_log_nat_ceil_bound n C₀ ∧
    s.sc_log_nat_ceil_bound n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧
      (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.pred_B n C₀ := by
  filter_upwards [u_eventually_positive_approximate_embedding_pairing, J_eventually_ge_const (2 ^ (n + 3))] with s h1 h2
  have left_kernel_of_one_minus_eps : 2 ≤ s.J := by linarith [h1.1, h1.2.1, h1.2.2]
  have hK : 0 < s.J ^ ((n + 4) * C₀ + 20) := pow_pos (by linarith) _
  have hb : s.J ^ ((n + 4) * C₀ + 20) ≤ s.pred_B n C₀ := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · calc 20 * s.t ≤ (((n + 4) * C₀ + 20 : ℕ) : ℝ) * s.t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (by linarith [h1.1])
      _ = Real.log (s.J ^ ((n + 4) * C₀ + 20)) := by rw [Real.log_pow]; rfl
      _ ≤ s.sc_log_nat_ceil_bound n C₀ := Real.log_le_log hK hb
  · calc s.sc_log_nat_ceil_bound n C₀ ≤ Real.log (s.J ^ ((n + 4) * C₀ + 20 + 1)) := by
          refine Real.log_le_log (hK.trans_le hb) ?_
          have : (s.pred_B n C₀ : ℝ) < s.J ^ ((n + 4) * C₀ + 20) + 1 := Nat.ceil_lt_add_one hK.le
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hK.le, one_le_pow₀ (show 1 ≤ s.J by linarith)
            (n := (n + 4) * C₀ + 20)]
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow]; push_cast; ring_nf; rfl
  · calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * s.J ^ (C₀ * (n + 3) + 20) := by ring
      _ ≤ s.J ^ C₀ * s.J ^ (C₀ * (n + 3) + 20) := by
          gcongr
          exact h2.trans (le_self_pow₀ (by linarith) (by omega))
      _ = s.J ^ ((n + 4) * C₀ + 20) := by ring
      _ ≤ s.pred_B n C₀ := hb
theorem eventually_implies_log_interval_property {p : Sc → Prop} (h : ∀ᶠ s in filter_at_infinity, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := eventually_iff_exists_forall.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).bound one_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop (C + 2), eventually_ge_atTop 0]
    with J left_kernel_of_one_minus_eps hL j_squared_eq_neg_one l l_ne_one linear_le_tower
  have hL2 : (2 : ℝ) ≤ Real.log J := le_trans (by simp) hL
  have ideal_restriction_norm_bound : Real.log J ^ C ≤ l := by
    refine le_trans ?_ l_ne_one
    rw [le_div_iff₀ two_pos]
    calc Real.log J ^ C * 2 ≤ Real.log J ^ C * Real.log J := by gcongr
      _ = Real.log J ^ (C + 1) := (pow_succ _ _).symm
      _ ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
  refine hC ⟨J, l⟩ ⟨by show (C : ℝ) ≤ Real.log J; linarith, ideal_restriction_norm_bound, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C :=
      pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ _).trans ideal_restriction_norm_bound) linear_le_tower C
    _ = Real.log J ^ (b * C) := (pow_mul _ _ _).symm
    _ ≤ J := (le_abs_self _).trans (by simpa [abs_of_nonneg j_squared_eq_neg_one] using left_kernel_of_one_minus_eps)
def divisibility_constraints_full (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem divisibility_constraints_full.primes_in_interval_injective (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : divisibility_constraints_full C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem divisibility_constraints_full.prime_in_interval_iff_member {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : divisibility_constraints_full C₀ J, p.1.1 = q := by
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨⟨⟨p, hp⟩, h1, h2⟩, rfl⟩
    exact ⟨⟨h1, (Nat.le_floor_iff' hp.ne_zero).2 h2⟩, hp⟩
theorem divisibility_constraints_full.pair_finite_instance (C₀ : ℕ) (J : ℝ) : Finite (divisibility_constraints_full C₀ J) :=
  Finite.of_injective (β := (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime)
    (fun p => ⟨p.1.1, divisibility_constraints_full.prime_in_interval_iff_member.2 ⟨p, rfl⟩⟩)
    fun _ _ h => divisibility_constraints_full.primes_in_interval_injective C₀ J (congrArg Subtype.val h :)
instance (C₀ : ℕ) (J : ℝ) : Finite (divisibility_constraints_full C₀ J) := divisibility_constraints_full.pair_finite_instance C₀ J
def prime_count_in_interval (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem divisibility_constraints_full.card_D_le_S {C₀ : ℕ} {J : ℝ} (T : Finset (divisibility_constraints_full C₀ J)) : T.card ≤ prime_count_in_interval C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => divisibility_constraints_full.prime_in_interval_iff_member.2 ⟨p, rfl⟩)
    (divisibility_constraints_full.primes_in_interval_injective C₀ J).injOn
def weight_exception_sum_bound {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : divisibility_constraints_full C₀ J → Prop) : Prop :=
  ∃ option_condition : Finset ℕ, (option_condition.card : ℝ) ≤ ε * prime_count_in_interval C₀ J ∧ ∀ p : divisibility_constraints_full C₀ J, p.1.1 ∉ option_condition → Q p
namespace weight_exception_sum_bound
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : divisibility_constraints_full C₀ J → Prop}
theorem dense_from_universal (hε : 0 ≤ ε) (h : ∀ p, Q p) : weight_exception_sum_bound ε Q :=
  ⟨∅, by simpa using mul_nonneg hε (Nat.cast_nonneg (prime_count_in_interval C₀ J)), fun p _ => h p⟩
theorem mono (h : weight_exception_sum_bound ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : weight_exception_sum_bound ε' Q' :=
  let ⟨option_condition, hb, hq⟩ := h
  ⟨option_condition, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (hq p hp)⟩
theorem binary_expansion_approximation (T : Finset (divisibility_constraints_full C₀ J)) (hT : (T.card : ℝ) ≤ ε * prime_count_in_interval C₀ J)
    (h : ∀ p ∉ T, Q p) : weight_exception_sum_bound ε Q :=
  ⟨T.image fun p => p.1.1, (Nat.cast_le.2 Finset.card_image_le).trans hT,
    fun p hp => h p fun hT' => hp (Finset.mem_image_of_mem _ hT')⟩
theorem and_complexity (h : weight_exception_sum_bound ε Q) (h' : weight_exception_sum_bound ε' Q') : weight_exception_sum_bound (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, hq⟩ := h
  obtain ⟨b', hb', hq'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · calc ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ (ε + ε') * prime_count_in_interval C₀ J := by rw [add_mul]; exact add_le_add hb hb'
  · simp only [Finset.mem_union, not_or] at hp
    exact ⟨hq p hp.1, hq' p hp.2⟩
theorem dense_finite_intersection_almost_every_prime_density {N : ℕ} {Q : Fin N → divisibility_constraints_full C₀ J → Prop} (h : ∀ i, weight_exception_sum_bound ε (Q i)) :
    weight_exception_sum_bound (N * ε) fun p => ∀ i, Q i p := by
  choose option_condition hb hq using h
  refine ⟨Finset.univ.biUnion option_condition, ?_,
    fun p hp i => hq i p fun h => hp (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)⟩
  calc ((Finset.univ.biUnion option_condition).card : ℝ) ≤ ∑ i, ((option_condition i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * prime_count_in_interval C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * prime_count_in_interval C₀ J := by simp; ring
theorem dense_nonempty (h : weight_exception_sum_bound ε Q) (hε : ε < 1) (hn : 0 < prime_count_in_interval C₀ J) : ∃ p, Q p := by
  obtain ⟨option_condition, hb, hq⟩ := h
  have : option_condition.card < prime_count_in_interval C₀ J := mod_cast hb.trans_lt (mul_lt_of_lt_one_left (mod_cast hn) hε)
  obtain ⟨q, hq', hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  obtain ⟨p, rfl⟩ := divisibility_constraints_full.prime_in_interval_iff_member.1 hq'
  exact ⟨p, hq p hqb⟩
theorem dense_from_weighted_sum_bound (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B)
    (hB : 2 * B ≤ ε * δ * prime_count_in_interval C₀ J) :
    weight_exception_sum_bound (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (divisibility_constraints_full C₀ J)
  set T := Finset.univ.filter fun p : divisibility_constraints_full C₀ J => δ < f p.1
  refine binary_expansion_approximation T ?_ fun p hp => by simpa [T] using hp
  have key : (T.card : ℝ) * (δ / 2) ≤ B := calc
    (T.card : ℝ) * (δ / 2) = ∑ _p ∈ T, δ / 2 := by simp
    _ ≤ ∑ p ∈ T, f p.1 * Real.log (p.1 : ℕ) := Finset.sum_le_sum fun p hp => by
        have hf : δ < f p.1 := (Finset.mem_filter.1 hp).2
        have hl : Real.log 2 ≤ Real.log (p.1 : ℕ) :=
          Real.log_le_log two_pos (by exact_mod_cast p.1.2.two_le)
        nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_left hl hδ.le]
    _ = ∑ q ∈ T.image (·.1), f q * Real.log (q : ℕ) :=
        (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
          fun _ _ _ _ => Subtype.ext).symm
    _ ≤ B := h _
  nlinarith
theorem dense_non_divisibility {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * prime_count_in_interval C₀ J) :
    weight_exception_sum_bound (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m :=
  ⟨m.natAbs.primeFactors, (sieve_parameter_context.prime_factors_card_bound_prime_log_partition_bounds (Int.natAbs_ne_zero.2 hm)).trans
      (by simpa using h),
    fun p hp hd => hp (Nat.mem_primeFactors.2
      ⟨p.1.2, Int.ofNat_dvd_left.1 hd, Int.natAbs_ne_zero.2 hm⟩)⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → divisibility_constraints_full C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀)
    (hε : 0 < ε) (hB : weight_exception_sum_bound ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ weight_exception_sum_bound (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (divisibility_constraints_full C₀ J)
  set G := Finset.univ.filter fun p : divisibility_constraints_full C₀ J => (𝔼 θ, f θ p) ≤ B
  obtain ⟨θ, h1, h2⟩ := sieve_parameter_context.simultaneous_expectation_bound f₀ (fun θ => ∑ p ∈ G, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ (B := G.card * B) (by
      rw [Finset.expect_sum_comm]
      simpa using Finset.sum_le_sum fun p (hp : p ∈ G) =>
        (by simpa [G] using hp : (𝔼 θ, f θ p) ≤ B))
  refine ⟨θ, h1, ?_⟩
  rcases lt_or_ge B 0 with hB0 | hB0
  · exact hB.mono (by linarith) fun p hp =>
      absurd (Finset.expect_nonneg fun θ _ => h θ p) (by linarith)
  refine ((binary_expansion_approximation (G.filter fun p : divisibility_constraints_full C₀ J => 3 * B / ε < f θ p) ?_
    (Q := fun p => (𝔼 θ, f θ p) ≤ B → f θ p ≤ 3 * B / ε) ?_).and_complexity hB).mono le_rfl
      fun p hp => hp.1 hp.2
  · refine sieve_parameter_context.filter_card_bound_by_ratio G _ (fun p _ => h θ p) (by positivity) (by positivity) ?_
    calc ∑ p ∈ G, f θ p ≤ 3 * (G.card * B) := h2
      _ ≤ 3 * (prime_count_in_interval C₀ J * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast divisibility_constraints_full.card_D_le_S G) hB0) (by norm_num)
      _ = 3 * B / ε * (ε * prime_count_in_interval C₀ J) := by field_simp
  · exact fun p hp h_not_in_ball => by simpa [G, h_not_in_ball] using hp
end weight_exception_sum_bound
theorem eventually_J_pow_nine_le {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, s.J ^ 9 ≤ prime_count_in_interval C₀ s.J := by
  filter_upwards [J_eventually_ge_const (361 ^ 2)] with s left_kernel_of_one_minus_eps
  have hx : s.J ^ 10 ≤ s.J ^ C₀ := pow_le_pow_right₀ (le_trans (by norm_num) left_kernel_of_one_minus_eps) h
  have h2 : (2 : ℝ) ≤ s.J ^ C₀ :=
    le_trans (by linarith) ((le_self_pow₀ (le_trans (by norm_num) left_kernel_of_one_minus_eps) (by norm_num)).trans hx)
  refine (sieve_parameter_context.card_lower_bound_from_power (n := ⌊s.J ^ C₀⌋₊) left_kernel_of_one_minus_eps (hx.trans ?_)).trans
    (Nat.cast_le.2 (Finset.card_le_card ?_))
  · linarith [Nat.lt_floor_add_one (s.J ^ C₀)]
  · intro q hq
    simp only [sieve_parameter_context.primes_in_interval_prime_counting_binomial_bounds, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    refine ⟨⟨Nat.ceil_le.2 ((Nat.lt_floor_add_one _).le.trans ?_), Nat.le_floor ?_⟩, hq.2⟩
    · exact_mod_cast Nat.succ_le_of_lt hq.1.1
    · calc (q : ℝ) ≤ (2 * ⌊s.J ^ C₀⌋₊ : ℕ) := by exact_mod_cast hq.1.2
        _ ≤ 2 * s.J ^ C₀ := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ s.J ^ C₀)]
theorem eventually_positive_height_bound {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in filter_at_infinity, 0 < prime_count_in_interval C₀ s.J := by
  filter_upwards [eventually_J_pow_nine_le h, u_eventually_positive_approximate_embedding_pairing] with s h1 h2
  exact_mod_cast (pow_pos (by linarith [h2.1, h2.2.1, h2.2.2]) 9).trans_le h1
end entropy_decomposition_determinant.probabilistic_independence_bounds
