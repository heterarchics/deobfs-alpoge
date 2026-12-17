module

public import Proofs.entropy_degree_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

structure divergence_data where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  analytic_vanishing_tendsto : Tendsto u 𝒰 atTop

def exp_approx_rational (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace approximate_embedding_pairing

theorem exp_ceil_pos (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by
  exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem exp_approx_rational_positive (u ϑ : ℝ) : 0 < exp_approx_rational u ϑ := by
  unfold exp_approx_rational
  split_ifs
  exacts [exp_ceil_pos _, inv_pos.2 (exp_ceil_pos _)]

theorem log_ceil_exp_bound_approximate_embedding_pairing {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have hle : Real.exp x ≤ (⌈Real.exp x⌉ : ℝ) := Int.le_ceil _
  have lo := Real.log_le_log (Real.exp_pos x) hle
  have hi := Real.log_le_log ((Real.exp_pos x).trans_le hle) (y := 2 * Real.exp x)
    (by linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx])
  rw [Real.log_exp] at lo
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero x), Real.log_exp] at hi
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

theorem log_approx_bound {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) :
    |Real.log (exp_approx_rational u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold exp_approx_rational
  split_ifs with h
  · rw [Rat.cast_intCast]
    exact log_ceil_exp_bound_approximate_embedding_pairing (mul_nonneg h hu)
  · rw [Rat.cast_inv, Rat.cast_intCast, Real.log_inv, ← abs_neg]
    convert log_ceil_exp_bound_approximate_embedding_pairing (x := -ϑ * u) (by nlinarith) using 2
    ring

variable {σ : divergence_data}

theorem u_eventually_positive_approximate_embedding_pairing (σ : divergence_data) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.analytic_vanishing_tendsto.eventually_gt_atTop 0

theorem u_dominates_constant (σ : divergence_data) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.analytic_vanishing_tendsto.eventually_ge_atTop (C / ε)).mono fun J left_kernel_of_one_minus_eps => by
    rw [div_le_iff₀ hε] at left_kernel_of_one_minus_eps
    linarith

def approx_le (σ : divergence_data) (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section approx_le
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem approx_le.approx_le_of_scaled {K : ℝ} (hK : 0 < K)
    (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    approx_le σ f g := by
  intro ε hε
  filter_upwards [H (ε / K) (div_pos hε hK)] with J left_kernel_of_one_minus_eps
  have e : K * (ε / K * σ.u J) = ε * σ.u J := by field_simp
  linarith

theorem approx_le.trans (h₁ : approx_le σ f g) (h₂ : approx_le σ g h) : approx_le σ f h := by
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with J a b
  linarith

theorem approx_le.approx_le_div (H : approx_le σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, u_eventually_positive_approximate_embedding_pairing σ] with J h hu
  rw [div_add' _ _ _ hu.ne']
  exact div_le_div_of_nonneg_right h hu.le

theorem approx_le.almost_leq_limit (H : approx_le σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.approx_le_div hε)

theorem squeeze_approx_le (h₁ : approx_le σ f g) (h₂ : approx_le σ g h)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultrafilter_limit_ennreal σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_to_supremum σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.approx_le_div one_pos, h₂.approx_le_div one_pos,
    hf.eventually (eventually_gt_nhds (sub_one_lt a)),
    hh.eventually (eventually_lt_nhds (lt_add_one b))] with J x y z w
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem squeeze_equiv (h₁ : approx_le σ f g) (h₂ : approx_le σ g f)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := squeeze_approx_le h₁ h₂ hf hf
  rwa [le_antisymm (h₂.almost_leq_limit hg hf) (h₁.almost_leq_limit hf hg)] at hg

theorem const_times_u_over_u (σ : divergence_data) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((u_eventually_positive_approximate_embedding_pairing σ).mono fun J left_kernel_of_one_minus_eps => by
    show a = a * σ.u J / σ.u J
    rw [mul_div_assoc, div_self left_kernel_of_one_minus_eps.ne', mul_one])

theorem log_approx_over_u_tends (σ : divergence_data) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (exp_approx_rational (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  have hb : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |Real.log (exp_approx_rational (σ.u J) ϑ) - ϑ * σ.u J| ≤ Real.log 2 :=
    (u_eventually_positive_approximate_embedding_pairing σ).mono fun J left_kernel_of_one_minus_eps => log_approx_bound left_kernel_of_one_minus_eps.le ϑ
  refine squeeze_equiv (f := fun J => ϑ * σ.u J) ?_ ?_ (const_times_u_over_u σ ϑ)
  all_goals
    intro ε hε
    filter_upwards [hb, u_dominates_constant σ (Real.log 2) hε] with J h₁ h₂
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₁).2]

end approx_le

def cubic_dominated_by_u_approximate_embedding_pairing (σ : divergence_data) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section cubic_dominated_by_u_approximate_embedding_pairing
variable {m m' : ℕ → ℕ}

theorem const_cubic_dominated_approximate_embedding_pairing_3 (σ : divergence_data) (k : ℕ) : cubic_dominated_by_u_approximate_embedding_pairing σ fun _ => k :=
  ⟨(k : ℝ) ^ 3, (σ.analytic_vanishing_tendsto.eventually_ge_atTop 1).mono fun _ left_kernel_of_one_minus_eps =>
    le_mul_of_one_le_right (by positivity) left_kernel_of_one_minus_eps⟩

theorem cubic_dominated_by_u_approximate_embedding_pairing.add (h : cubic_dominated_by_u_approximate_embedding_pairing σ m) (h' : cubic_dominated_by_u_approximate_embedding_pairing σ m') : cubic_dominated_by_u_approximate_embedding_pairing σ fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h₁ h₂
  have ha : (0 : ℝ) ≤ m J := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m' J := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((m J : ℝ) - m' J))]

theorem cubic_dominated_by_u_approximate_embedding_pairing.marginalize {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, cubic_dominated_by_u_approximate_embedding_pairing σ (m i)) :
    cubic_dominated_by_u_approximate_embedding_pairing σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_cubic_dominated_approximate_embedding_pairing_3 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem linear_times_log_le_cubic {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ m : ℕ, m * entropy_bound_m m ≤ δ * (m : ℝ) ^ 3 + C := by
  set L := |Real.log (4 / δ)|
  set a := 4 * L / (3 * δ) with ha
  have hL : 0 ≤ L := abs_nonneg _
  have ha0 : 0 ≤ a := by positivity
  have h_analytic_on_ball : L = 3 * δ * a / 4 := by rw [ha]; field_simp
  refine ⟨δ * a ^ 3 / 4, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, entropy_bound_m, zero_mul]
    positivity
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have nonvanishing_log_representation : Real.log (2 * m) ≤ δ * m / 2 + 3 * δ * a / 4 := by
    have h2 : (2 * m : ℝ) = (δ * m / 2) * (4 / δ) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), ← h_analytic_on_ball]
    linarith [Real.log_le_sub_one_of_pos (show 0 < δ * m / 2 by positivity),
      le_abs_self (Real.log (4 / δ))]
  have key : 0 ≤ δ / 2 * ((m : ℝ) - a) ^ 2 * (m + a / 2) := by positivity
  unfold entropy_bound_m
  nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity : (0 : ℝ) ≤ m * m)]

theorem cubic_dominated_by_u_approximate_embedding_pairing.subadditive_naturals_bound (h : cubic_dominated_by_u_approximate_embedding_pairing σ m) : approx_le σ (fun J => m J * entropy_bound_m (m J)) fun _ => 0 := by
  obtain ⟨c, hc⟩ := h
  have hc' : (0 : ℝ) < max c 1 := one_pos.trans_le (le_max_right _ _)
  refine approx_le.approx_le_of_scaled (mul_pos two_pos hc') fun ε hε => ?_
  obtain ⟨C, hC⟩ := linear_times_log_le_cubic hε
  filter_upwards [hc, u_eventually_positive_approximate_embedding_pairing σ, u_dominates_constant σ C (mul_pos hc' hε)] with J h₁ h₂ h₃
  linarith [hC (m J), mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_pos hε h₂).le]

private theorem log_two_bounds (m : ℕ) : m * Real.log 2 ≤ entropy_bound_m m ∧ entropy_bound_m m ≤ m * entropy_bound_m m := by
  unfold entropy_bound_m
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * m)
  exact ⟨mul_le_mul_of_nonneg_left this (by positivity),
    le_mul_of_one_le_left (mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans this)) hm⟩

theorem cubic_dominated_by_u_approximate_embedding_pairing.entropy_bound_log_upper (h : cubic_dominated_by_u_approximate_embedding_pairing σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), entropy_bound_m (m J) ≤ ε * σ.u J := by
  filter_upwards [h.subadditive_naturals_bound ε hε] with J h₁
  linarith [(log_two_bounds (m J)).2]

theorem cubic_dominated_by_u_approximate_embedding_pairing.subadditive_exp_bound (h : cubic_dominated_by_u_approximate_embedding_pairing σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  have h2 := Real.log_pos one_lt_two
  filter_upwards [h.entropy_bound_log_upper (mul_pos hε h2)] with J left_kernel_of_one_minus_eps
  have : (m J : ℝ) ≤ ε * σ.u J := by nlinarith [(log_two_bounds (m J)).1]
  linarith [Real.add_one_le_exp (ε * σ.u J)]

end cubic_dominated_by_u_approximate_embedding_pairing

def subexponential_rational_sequence (σ : divergence_data) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def subexponential_matrix (σ : divergence_data) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp ((a + ε) * σ.u J))

section subexponential_matrix
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem constant_le_exp_sigma_u (σ : divergence_data) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (u_dominates_constant σ C hε).mono fun J left_kernel_of_one_minus_eps => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_product_identity (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem constant_rational_is_exponential (σ : divergence_data) (x : ℚ) : subexponential_rational_sequence σ 0 fun _ => x := fun ε hε =>
  (constant_le_exp_sigma_u σ |(x : ℝ)| hε).mono fun J left_kernel_of_one_minus_eps => by rwa [zero_add]

theorem subexponential_rational_sequence.mul (h : subexponential_rational_sequence σ a c) (h' : subexponential_rational_sequence σ b c') :
    subexponential_rational_sequence σ (a + b) fun J => c J * c' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with J h₁ h₂
  rw [Rat.cast_mul, abs_mul, ← exp_product_identity a b ε]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

theorem log_bound_implies_exponential (pos : ∀ J, 0 < c J)
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    subexponential_rational_sequence σ a c := by
  intro ε hε
  filter_upwards [h, u_dominates_constant σ (Real.log 2) hε] with J h₁ h₂
  have hc : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos hc, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 (by linarith)

theorem theta_exponential_bound (σ : divergence_data) (ϑ : ℝ) : subexponential_rational_sequence σ ϑ fun J => exp_approx_rational (σ.u J) ϑ :=
  log_bound_implies_exponential (fun _ => exp_approx_rational_positive _ _) ((u_eventually_positive_approximate_embedding_pairing σ).mono fun J left_kernel_of_one_minus_eps => by
    linarith [(abs_le.1 (log_approx_bound left_kernel_of_one_minus_eps.le ϑ)).2])

theorem neg_theta_exponential_bound (σ : divergence_data) (ϑ : ℝ) : subexponential_rational_sequence σ (-ϑ) fun J => (exp_approx_rational (σ.u J) ϑ)⁻¹ :=
  log_bound_implies_exponential (fun _ => inv_pos.2 (exp_approx_rational_positive _ _)) ((u_eventually_positive_approximate_embedding_pairing σ).mono fun J left_kernel_of_one_minus_eps => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_approx_bound left_kernel_of_one_minus_eps.le ϑ)).1])

theorem subexponential_matrix.mono (h : subexponential_matrix σ a g) (le : a ≤ b) : subexponential_matrix σ b g := fun ε hε =>
  ((h ε hε).and (u_eventually_positive_approximate_embedding_pairing σ)).mono fun _ left_kernel_of_one_minus_eps k i =>
    (left_kernel_of_one_minus_eps.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [left_kernel_of_one_minus_eps.2]))

theorem pointwise_exp_implies_growth_bound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp (a * σ.u J))) :
    subexponential_matrix σ a g := fun ε hε => (h.and (u_eventually_positive_approximate_embedding_pairing σ)).mono fun _ left_kernel_of_one_minus_eps k i =>
  (left_kernel_of_one_minus_eps.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [left_kernel_of_one_minus_eps.2]))

theorem uniformly_bounded_implies_zero_growth {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : subexponential_matrix σ 0 g := by
  intro ε hε
  filter_upwards [constant_le_exp_sigma_u σ C hε] with J left_kernel_of_one_minus_eps
  exact fun k i => (h J k i).trans (by rwa [zero_add])

theorem zero_matrix_zero_growth : subexponential_matrix σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => Eventually.of_forall fun _ _ _ => by simp [(Real.exp_pos _).le]

theorem permutation_matrix_zero_growth (f : ∀ J, κ J → ι J) : subexponential_matrix σ 0 fun J => ite_choice ℚ (f J) := by
  refine uniformly_bounded_implies_zero_growth (C := 1) fun J k i => ?_
  simp only [ite_choice]
  split_ifs <;> simp

theorem constant_matrix_zero_growth {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) :
    subexponential_matrix σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|).bddAbove
  exact uniformly_bounded_implies_zero_growth fun _ k i => hC ⟨(k, i), rfl⟩

theorem subexponential_matrix.hasSubexpMatrix_transpose (h : subexponential_matrix σ a g) : subexponential_matrix σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ left_kernel_of_one_minus_eps k i => left_kernel_of_one_minus_eps i k

theorem subexponential_matrix.smul (hc : subexponential_rational_sequence σ a c) (h : subexponential_matrix σ b g) : subexponential_matrix σ (a + b) fun J => c J • g J := by
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε), h (ε / 2) (half_pos hε)] with J h₁ h₂
  intro k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_product_identity a b ε]
  exact mul_le_mul h₁ (h₂ k i) (abs_nonneg _) (Real.exp_pos _).le

theorem subexponential_matrix.add (h : subexponential_matrix σ a g) (h' : subexponential_matrix σ a g') : subexponential_matrix σ a fun J => g J + g' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε),
    u_dominates_constant σ (Real.log 2) (half_pos hε)] with J h₁ h₂ h₃ k i
  have := Real.exp_le_exp.2 (show Real.log 2 + (a + ε / 2) * σ.u J ≤ (a + ε) * σ.u J by linarith)
  rw [Real.exp_add, Real.exp_log two_pos] at this
  rw [Matrix.add_apply, Rat.cast_add]
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h₁ k i, h₂ k i]

theorem subexponential_matrix.mul [∀ J, Fintype (κ J)] (card_fin_m_fintype : cubic_dominated_by_u_approximate_embedding_pairing σ fun J => Fintype.card (κ J))
    {s : ∀ J, Matrix (μ J) (κ J) ℚ} (hs : subexponential_matrix σ a s) (h : subexponential_matrix σ b g) :
    subexponential_matrix σ (a + b) fun J => s J * g J := by
  intro ε hε
  have h_eps_cubed_le_eps : 0 < ε / 3 := by positivity
  filter_upwards [hs (ε / 3) h_eps_cubed_le_eps, h (ε / 3) h_eps_cubed_le_eps, card_fin_m_fintype.subadditive_exp_bound h_eps_cubed_le_eps] with J h₁ h₂ h₃
  intro k i
  set A := Real.exp ((a + ε / 3) * σ.u J) * Real.exp ((b + ε / 3) * σ.u J)
  rw [Matrix.mul_apply, Rat.cast_sum]
  calc _ ≤ ∑ j, |((s J k j * g J j i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ J, A := Finset.sum_le_sum fun j _ => by
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul (h₁ k j) (h₂ j i) (abs_nonneg _) (by positivity)
    _ ≤ Real.exp (ε / 3 * σ.u J) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr
    _ = _ := by simp only [A, ← Real.exp_add]; congr 1; ring

theorem subexponential_matrix.approx_from_cols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : subexponential_matrix σ a g) (h' : subexponential_matrix σ a g') :
    subexponential_matrix σ a fun J => Matrix.fromCols (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h₁ h₂
  rintro k (i | i)
  exacts [h₁ k i, h₂ k i]

theorem subexponential_matrix.sigma_family {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, subexponential_matrix σ a (g i)) :
    subexponential_matrix σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 := by
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i => h i ε hε] with J left_kernel_of_one_minus_eps
  intro k p
  exact left_kernel_of_one_minus_eps p.1 k p.2

end subexponential_matrix

end approximate_embedding_pairing
end entropy_decomposition_determinant
