module

public import Proofs.entropy_determinant_submodule_degree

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

theorem ceil_exp_positive (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem exp_approx_rational_positive (u ϑ : ℝ) : 0 < exp_approx_rational u ϑ := by
  unfold exp_approx_rational
  split_ifs
  exacts [ceil_exp_positive _, inv_pos.2 (ceil_exp_positive _)]

theorem log_ceil_exp_close {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem log_exp_approx_close {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (exp_approx_rational u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold exp_approx_rational
  split_ifs with h
  · simpa using log_ceil_exp_close (mul_nonneg h hu)
  · have := log_ceil_exp_close (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : divergence_data}

theorem eventually_two_le_t_le_lam_le_J (σ : divergence_data) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.analytic_vanishing_tendsto.eventually_gt_atTop 0

theorem divergence_data_dominates_constant (σ : divergence_data) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.analytic_vanishing_tendsto.const_mul_atTop hε).eventually_ge_atTop C

def almost_leq (σ : divergence_data) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section almost_leq
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem almost_leq.almost_leq_of_scaled {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    almost_leq σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J left_kernel_of_one_minus_eps => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at left_kernel_of_one_minus_eps

theorem almost_leq.trans (h₁ : almost_leq σ f g) (h₂ : almost_leq σ g h) : almost_leq σ f h :=
  .almost_leq_of_scaled two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem almost_leq.almost_leq_div (H : almost_leq σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, eventually_two_le_t_le_lam_le_J σ] with J left_kernel_of_one_minus_eps pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem almost_leq.almost_leq_limit (H : almost_leq σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.almost_leq_div hε)

theorem squeeze_tendsto_normalized (h₁ : almost_leq σ f g) (h₂ : almost_leq σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultrafilter_limit_ennreal σ.𝒰 fun J => g J / σ.u J)) := by
  refine ultrafilter_limit_tendsto_ultrafilter_limit_completeness σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.almost_leq_div one_pos, h₂.almost_leq_div one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem equiv_tendsto_same_limit (h₁ : almost_leq σ f g) (h₂ : almost_leq σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := squeeze_tendsto_normalized h₁ h₂ hf hf
  rwa [le_antisymm (h₁.almost_leq_limit hf hg) (h₂.almost_leq_limit hg hf)]

theorem const_normalized_tendsto (σ : divergence_data) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((eventually_two_le_t_le_lam_le_J σ).mono fun _ left_kernel_of_one_minus_eps => (mul_div_cancel_right₀ _ left_kernel_of_one_minus_eps.ne').symm)

theorem log_normalized_tendsto (σ : divergence_data) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (exp_approx_rational (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine equiv_tendsto_same_limit (fun ε hε => ?_) (fun ε hε => ?_) (const_normalized_tendsto σ ϑ) <;>
  filter_upwards [eventually_two_le_t_le_lam_le_J σ, divergence_data_dominates_constant σ (Real.log 2) hε] with J pos left_kernel_of_one_minus_eps <;>
  linarith [abs_le.1 (log_exp_approx_close pos.le ϑ)]
end almost_leq

def cubic_dominated (σ : divergence_data) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section cubic_dominated
variable {m m' : ℕ → ℕ}

theorem const_cubic_dominated_approximate_embedding_pairing_2 (σ : divergence_data) (k : ℕ) : cubic_dominated σ fun _ => k :=
  ⟨1, divergence_data_dominates_constant σ _ one_pos⟩

theorem cubic_dominated.add (h : cubic_dominated σ m) (h' : cubic_dominated σ m') : cubic_dominated σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem cubic_dominated.finsum_x {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, cubic_dominated σ (m i)) :
    cubic_dominated σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_cubic_dominated_approximate_embedding_pairing_2 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem linear_bounded_by_cubic_plus_const {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * entropy_bound_m m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * entropy_bound_m k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (nonneg_entropy_decomposition_determinant_3 k)
    rw [entropy_bound_m]
    nlinarith
  · have : (m : ℝ) * entropy_bound_m m ≤ k * entropy_bound_m k :=
      mul_le_mul (by exact_mod_cast h) (scaled_c0_times_lambda_sq_is_monotone h) (nonneg_entropy_decomposition_determinant_3 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem cubic_dominated.cubic_dominated_mul_subexponential_tendsto_zero (h : cubic_dominated σ m) : almost_leq σ (fun J => m J * entropy_bound_m (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .almost_leq_of_scaled (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := linear_bounded_by_cubic_plus_const hε
  filter_upwards [h, eventually_two_le_t_le_lam_le_J σ, divergence_data_dominates_constant σ C hε] with J left_kernel_of_one_minus_eps pos h_nonneg_prod
  have := mul_le_mul_of_nonneg_left (left_kernel_of_one_minus_eps.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem cubic_dominated.bound_log_quadratic (h : cubic_dominated σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), entropy_bound_m (m J) ≤ ε * σ.u J := by
  filter_upwards [h.cubic_dominated_mul_subexponential_tendsto_zero ε hε] with J left_kernel_of_one_minus_eps
  refine le_trans ?_ (left_kernel_of_one_minus_eps.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, entropy_bound_m]
  · exact le_mul_of_one_le_left (nonneg_entropy_decomposition_determinant_3 _) (by exact_mod_cast pos)

theorem cubic_dominated.cubic_dominated_exp_bound (h : cubic_dominated σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.bound_log_quadratic hε, eventually_two_le_t_le_lam_le_J σ] with J left_kernel_of_one_minus_eps pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) left_kernel_of_one_minus_eps
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end cubic_dominated

def subexponential_rational_sequence (σ : divergence_data) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def subexponential_matrix (σ : divergence_data) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp ((a + ε) * σ.u J))

section subexponential_matrix
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem constant_le_exp_sigma_u (σ : divergence_data) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (divergence_data_dominates_constant σ C hε).mono fun J left_kernel_of_one_minus_eps => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_product_split (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf

theorem hasSubexpConstant_zero (σ : divergence_data) (x : ℚ) : subexponential_rational_sequence σ 0 fun _ => x := fun ε hε => by
  simpa using constant_le_exp_sigma_u σ _ hε

theorem subexponential_rational_sequence.mul (h : subexponential_rational_sequence σ a c) (h' : subexponential_rational_sequence σ b c') : subexponential_rational_sequence σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← exp_product_split]
  gcongr

theorem hasSubexpConstant_of_log_bound (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    subexponential_rational_sequence σ a c := fun ε hε => by
  filter_upwards [h, divergence_data_dominates_constant σ (Real.log 2) hε] with J h left_kernel_of_one_minus_eps
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem hasSubexpConstant_exp (σ : divergence_data) (ϑ : ℝ) : subexponential_rational_sequence σ ϑ fun J => exp_approx_rational (σ.u J) ϑ :=
  hasSubexpConstant_of_log_bound (fun _ => exp_approx_rational_positive _ _) <| (eventually_two_le_t_le_lam_le_J σ).mono fun J left_kernel_of_one_minus_eps => by
    linarith [(abs_le.1 (log_exp_approx_close left_kernel_of_one_minus_eps.le ϑ)).2]

theorem hasSubexpConstant_inv_exp (σ : divergence_data) (ϑ : ℝ) : subexponential_rational_sequence σ (-ϑ) fun J => (exp_approx_rational (σ.u J) ϑ)⁻¹ :=
  hasSubexpConstant_of_log_bound (fun _ => inv_pos.2 (exp_approx_rational_positive _ _)) <| (eventually_two_le_t_le_lam_le_J σ).mono fun J left_kernel_of_one_minus_eps => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_exp_approx_close left_kernel_of_one_minus_eps.le ϑ)).1]

theorem subexponential_matrix.mono (h : subexponential_matrix σ a g) (le : a ≤ b) : subexponential_matrix σ b g := fun ε hε => by
  filter_upwards [h ε hε, eventually_two_le_t_le_lam_le_J σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem hasSubexpMatrix_of_entrywise_bound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp (a * σ.u J))) : subexponential_matrix σ a g :=
  fun ε hε => by
    filter_upwards [h, eventually_two_le_t_le_lam_le_J σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem hasSubexpMatrix_bounded {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : subexponential_matrix σ 0 g := fun ε hε => by
  filter_upwards [constant_le_exp_sigma_u σ C hε] with J left_kernel_of_one_minus_eps k i
  rw [zero_add]
  exact (h J k i).trans left_kernel_of_one_minus_eps

theorem hasSubexpMatrix_zero : subexponential_matrix σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem hasSubexpMatrix_indicator (f : ∀ J, κ J → ι J) : subexponential_matrix σ 0 fun J => if_then_pick ℚ (f J) :=
  hasSubexpMatrix_bounded (C := 1) fun J k i => by unfold if_then_pick; split_ifs <;> simp

theorem hasSubexpMatrix_constant {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : subexponential_matrix σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact hasSubexpMatrix_bounded fun _ k i => hC ⟨(k, i), rfl⟩

theorem subexponential_matrix.hasSubexpMatrix_transpose (h : subexponential_matrix σ a g) : subexponential_matrix σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ left_kernel_of_one_minus_eps k i => left_kernel_of_one_minus_eps i k

theorem subexponential_matrix.smul (hc : subexponential_rational_sequence σ a c) (h : subexponential_matrix σ b g) : subexponential_matrix σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_product_split]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem subexponential_matrix.add (h : subexponential_matrix σ a g) (h' : subexponential_matrix σ a g') : subexponential_matrix σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), constant_le_exp_sigma_u σ 2 (half_pos hε)] with J h h' two k i
  have e := exp_product_split a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem subexponential_matrix.mul [∀ J, Fintype (κ J)] (card_is_finite : cubic_dominated σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : subexponential_matrix σ a s) (h : subexponential_matrix σ b g) : subexponential_matrix σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', card_is_finite.cubic_dominated_exp_bound (half_pos hε)] with J hs h hm k i
  have e := exp_product_split (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← exp_product_split]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem subexponential_matrix.hasSubexpMatrix_fromCols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : subexponential_matrix σ a g) (h' : subexponential_matrix σ a g') :
    subexponential_matrix σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem subexponential_matrix.approx_pi {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, subexponential_matrix σ a (g i)) : subexponential_matrix σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ left_kernel_of_one_minus_eps k p => left_kernel_of_one_minus_eps p.1 k p.2
end subexponential_matrix

end approximate_embedding_pairing
end entropy_decomposition_determinant
