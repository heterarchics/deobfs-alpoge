module
public import Proofs.eisenstein_nonvanishing

@[expose] public section

namespace valuation_height_bounds_4.integral_taylor_coefficients

open UpperHalfPlane Filter Topology Metric

noncomputable def taylor_coefficient_integral_taylor_coefficients (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  iteratedDeriv m f 0 / (m.factorial : ℂ)

def has_integral_taylor_coefficients (R : Subring ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ ∀ m, taylor_coefficient_integral_taylor_coefficients f m ∈ R

lemma differentiable_on_implies_contDiff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    ContDiffAt ℂ n f 0 :=
  (hf.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)

lemma has_integral_taylor_coefficients.taylor_series_converges_integral_taylor_coefficients {R : Subring ℂ} {f : ℂ → ℂ} (h : has_integral_taylor_coefficients R f) {x : ℂ}
    (hx : ‖x‖ < 1) : HasSum (fun m => taylor_coefficient_integral_taylor_coefficients f m * x ^ m) (f x) := by
  have := Complex.hasSum_taylorSeries_on_ball h.1 (z := x) (by simpa using hx)
  convert this using 1
  funext m
  simp only [taylor_coefficient_integral_taylor_coefficients, sub_zero, smul_eq_mul]
  ring

lemma taylor_coefficient_local_eq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (m : ℕ) :
    taylor_coefficient_integral_taylor_coefficients f m = taylor_coefficient_integral_taylor_coefficients g m := by
  simp only [taylor_coefficient_integral_taylor_coefficients, h.iteratedDeriv_eq]

lemma taylor_coefficient_product {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (m : ℕ) :
    taylor_coefficient_integral_taylor_coefficients (fun x => f x * g x) m =
      ∑ i ∈ Finset.range (m + 1), taylor_coefficient_integral_taylor_coefficients f i * taylor_coefficient_integral_taylor_coefficients g (m - i) := by
  unfold taylor_coefficient_integral_taylor_coefficients
  rw [iteratedDeriv_fun_mul (differentiable_on_implies_contDiff hf m) (differentiable_on_implies_contDiff hg m), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : (m.choose i : ℂ) * i.factorial * (m - i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← hc]
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((m - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (m - i).factorial_ne_zero
  have h3 : (m.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  field_simp

lemma has_integral_taylor_coefficients.mul {R : Subring ℂ} {f g : ℂ → ℂ} (hf : has_integral_taylor_coefficients R f)
    (hg : has_integral_taylor_coefficients R g) : has_integral_taylor_coefficients R (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun m => by
    rw [taylor_coefficient_product hf.1 hg.1]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf.2 i) (hg.2 _)⟩

lemma taylor_coefficient_constant (c : ℂ) (m : ℕ) :
    taylor_coefficient_integral_taylor_coefficients (fun _ => c) m = if m = 0 then c else 0 := by
  unfold taylor_coefficient_integral_taylor_coefficients
  rw [iteratedDeriv_const]
  split_ifs with h <;> simp [h]

lemma constant_has_integral_taylor {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    has_integral_taylor_coefficients R (fun _ => c) :=
  ⟨differentiableOn_const c, fun m => by
    rw [taylor_coefficient_constant]; split_ifs
    · exact hc
    · exact Subring.zero_mem _⟩

lemma taylor_coefficient_one_minus_cxk (c : ℂ) (k m : ℕ) :
    taylor_coefficient_integral_taylor_coefficients (fun x => 1 - c * x ^ k) m =
      (if m = 0 then 1 else 0) - c * (if m = k then 1 else 0) := by
  unfold taylor_coefficient_integral_taylor_coefficients
  have h1 : ContDiffAt ℂ m (fun _ : ℂ => (1 : ℂ)) 0 := contDiffAt_const
  have h2 : ContDiffAt ℂ m (fun x : ℂ => x ^ k) 0 := by fun_prop
  have h3 : ContDiffAt ℂ m (fun x : ℂ => c * x ^ k) 0 := by fun_prop
  rw [iteratedDeriv_fun_sub h1 h3, iteratedDeriv_const, iteratedDeriv_const_mul c h2,
    iteratedDeriv_pow]
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rcases lt_trichotomy m k with main_conjunction_third_group_holds | rfl | main_conjunction_third_group_holds
  · have : k - m ≠ 0 := by omega
    rw [ite_eq_right main_conjunction_third_group_holds.ne, zero_pow this]
    split_ifs with h0
    · subst h0; simp
    · simp
  · rw [ite_eq_left rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero]
    split_ifs with h0
    · subst h0; simp
    · field_simp; ring
  · rw [ite_eq_right main_conjunction_third_group_holds.ne', (Nat.descFactorial_eq_zero_iff_lt).mpr main_conjunction_third_group_holds]
    split_ifs with h0
    · subst h0; simp
    · simp

lemma one_minus_cxk_integral_taylor {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) (k : ℕ) :
    has_integral_taylor_coefficients R (fun x => 1 - c * x ^ k) :=
  ⟨by fun_prop, fun m => by
    rw [taylor_coefficient_one_minus_cxk]
    refine Subring.sub_mem _ ?_ (Subring.mul_mem _ hc ?_) <;> split_ifs <;>
      first | exact Subring.one_mem _ | exact Subring.zero_mem _⟩

lemma has_integral_taylor_coefficients.pow {R : Subring ℂ} {f : ℂ → ℂ} (hf : has_integral_taylor_coefficients R f) (n : ℕ) :
    has_integral_taylor_coefficients R (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using constant_has_integral_taylor (Subring.one_mem R)
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma has_integral_taylor_coefficients.mem_inv_x {R : Subring ℂ} {f : ℂ → ℂ} (h : has_integral_taylor_coefficients R f)
    (kernel_nonzero : ∀ x, ‖x‖ < 1 → f x ≠ 0) (h0 : f 0 = 1) : has_integral_taylor_coefficients R (fun x => (f x)⁻¹) := by
  have hd : DifferentiableOn ℂ (fun x => (f x)⁻¹) (ball 0 1) :=
    h.1.inv fun x hx => kernel_nonzero x (by simpa using hx)
  refine ⟨hd, ?_⟩
  have H_product_rule : ∀ m, ∑ i ∈ Finset.range (m + 1),
      taylor_coefficient_integral_taylor_coefficients f i * taylor_coefficient_integral_taylor_coefficients (fun x => (f x)⁻¹) (m - i) = if m = 0 then 1 else 0 := by
    intro m
    rw [← taylor_coefficient_product h.1 hd, ← taylor_coefficient_constant]
    apply taylor_coefficient_local_eq
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with x hx
    exact mul_inv_cancel₀ (kernel_nonzero x (by simpa using hx))
  have rational_in_zmultiples_implies_zero : taylor_coefficient_integral_taylor_coefficients f 0 = 1 := by simp [taylor_coefficient_integral_taylor_coefficients, h0]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := H_product_rule m
    rw [Finset.sum_range_succ', rational_in_zmultiples_implies_zero, one_mul, Nat.sub_zero] at hm
    have he : taylor_coefficient_integral_taylor_coefficients (fun x => (f x)⁻¹) m = (if m = 0 then 1 else 0) -
        ∑ i ∈ Finset.range m, taylor_coefficient_integral_taylor_coefficients f (i + 1) *
          taylor_coefficient_integral_taylor_coefficients (fun x => (f x)⁻¹) (m - (i + 1)) := by
      rw [← hm]; ring
    rw [he]
    refine Subring.sub_mem _ (by split_ifs <;> first | exact Subring.one_mem _ |
      exact Subring.zero_mem _) (Subring.sum_mem _ fun i hi => Subring.mul_mem _ (h.2 _) ?_)
    have := Finset.mem_range.mp hi
    exact ih _ (by omega)

lemma finite_product_integral_taylor {R : Subring ℂ} (u : ℕ → ℂ) (k : ℕ → ℕ) (hu : ∀ n, u n ∈ R)
    (N : ℕ) : has_integral_taylor_coefficients R (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) := by
  induction N with
  | zero => simpa using constant_has_integral_taylor (Subring.one_mem R)
  | succ N ih => simpa [Finset.prod_range_succ] using ih.mul (one_minus_cxk_integral_taylor (hu N) (k N))

lemma coeff_invariant_under_polynomial_factor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (c : ℂ) {k m : ℕ} (main_conjunction_third_group_holds : m < k) :
    taylor_coefficient_integral_taylor_coefficients (fun x => f x * (1 - c * x ^ k)) m = taylor_coefficient_integral_taylor_coefficients f m := by
  rw [taylor_coefficient_product hf (by fun_prop), Finset.sum_eq_single m]
  · rw [Nat.sub_self, taylor_coefficient_one_minus_cxk, ite_eq_left rfl, ite_eq_right (by omega)]; ring
  · intro i hi hasFDeriv_im_of_hasDerivAt
    have := Finset.mem_range.mp hi
    rw [taylor_coefficient_one_minus_cxk, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

lemma infinite_product_over_subring {R : Subring ℂ} (u : ℕ → ℂ) (k : ℕ → ℕ) (hu : ∀ n, u n ∈ R)
    (hu1 : ∀ n, ‖u n‖ ≤ 1) (hk : ∀ n, n + 1 ≤ k n) :
    has_integral_taylor_coefficients R (fun x => ∏' n, (1 - u n * x ^ k n)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → ∏' n, (1 - u n * x ^ k n) ≠ 0) ∧ ∏' n, (1 - u n * (0 : ℂ) ^ k n) = 1 := by
  have hbound : ∀ x : ℂ, ∀ r : ℝ, ‖x‖ ≤ r → r < 1 → ∀ n, ‖-(u n * x ^ k n)‖ ≤ r ^ (n + 1) := by
    intro x r hxr hr n
    have hx1 : ‖x‖ ≤ 1 := hxr.trans hr.le
    rw [norm_neg, norm_mul, norm_pow]
    calc ‖u n‖ * ‖x‖ ^ k n ≤ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul (hu1 n) (pow_le_pow_of_le_one (norm_nonneg _) hx1 (hk n))
            (by positivity) zero_le_one
      _ ≤ r ^ (n + 1) := by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hxr _
  have hloc : HasProdLocallyUniformlyOn (fun n x => 1 - u n * x ^ k n)
      (fun x => ∏' n, (1 - u n * x ^ k n)) (ball (0 : ℂ) 1) := by
    simp_rw [sub_eq_add_neg]
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball
    intro K hK h_alg_map_in_e
    rcases K.eq_empty_or_nonempty with hN | hN
    · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
    · obtain ⟨q₀, hq₀, _, ultrametric_germ_davenport⟩ := h_alg_map_in_e.exists_sSup_image_eq_and_ge hN
        (show ContinuousOn (fun q : ℂ ↦ ‖q‖) K by fun_prop)
      have hr : ‖q₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hK hq₀
      exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _)
        hr)).hasProdUniformlyOn_nat_one_add h_alg_map_in_e
        (.of_forall fun n x hx ↦ hbound x _ (ultrametric_germ_davenport x hx) hr n) (fun _ ↦ by fun_prop)
  have product_diffbl : ∀ N, Differentiable ℂ (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) :=
    fun N => by fun_prop
  have htend := hloc.tendstoLocallyUniformlyOn_finsetRange
  have hdiff : DifferentiableOn ℂ (fun x => ∏' n, (1 - u n * x ^ k n)) (ball 0 1) :=
    htend.differentiableOn (.of_forall fun N ↦ (product_diffbl N).differentiableOn) isOpen_ball
  have tower_growth_result : ∀ m, TendstoLocallyUniformlyOn
      (fun N => iteratedDeriv m (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)))
      (iteratedDeriv m (fun x => ∏' n, (1 - u n * x ^ k n))) atTop (ball 0 1) := by
    intro m
    induction m with
    | zero => simpa [iteratedDeriv_zero, Finset.prod_fn] using htend
    | succ m ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (.of_forall fun N => (ContDiff.differentiable_iteratedDeriv' m
        (product_diffbl N).contDiff).differentiableOn) isOpen_ball
  have hstab : ∀ m N, m ≤ N → taylor_coefficient_integral_taylor_coefficients (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) m =
      taylor_coefficient_integral_taylor_coefficients (fun x => ∏ n ∈ Finset.range m, (1 - u n * x ^ k n)) m := by
    intro m N hmN
    induction N, hmN using Nat.le_induction with
    | base => rfl
    | succ N hmN ih =>
      rw [← ih]
      simp only [Finset.prod_range_succ]
      exact coeff_invariant_under_polynomial_factor (product_diffbl N).differentiableOn _ (by have := hk N; omega)
  refine ⟨⟨hdiff, fun m => ?_⟩, fun x hx => ?_, ?_⟩
  · have h1 := (tower_growth_result m).tendsto_at (mem_ball_self one_pos)
    have h2 : Tendsto (fun N => iteratedDeriv m
        (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) 0) atTop
        (𝓝 (iteratedDeriv m (fun x => ∏ n ∈ Finset.range m, (1 - u n * x ^ k n)) 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with N hN
      have := hstab m N hN
      have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      simp only [taylor_coefficient_integral_taylor_coefficients, div_left_inj' hf] at this
      exact this.symm
    have he := tendsto_nhds_unique h1 h2
    have hmem := (finite_product_integral_taylor u k hu m).2 m
    simp only [taylor_coefficient_integral_taylor_coefficients] at hmem ⊢
    rw [he]; exact hmem
  · refine tprod_one_add_ne_zero_of_summable (f := fun n => -(u n * x ^ k n)) ?_ ?_
    · intro n h
      have := hbound x ‖x‖ le_rfl hx n
      have h' : -(u n * x ^ k n) = -1 := by linear_combination h
      rw [h', norm_neg, norm_one] at this
      exact absurd this (not_le.mpr (pow_lt_one₀ (norm_nonneg _) hx (by omega)))
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound x ‖x‖ le_rfl hx)
        ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx))
  · have : ∀ n, (1 : ℂ) - u n * 0 ^ k n = 1 := fun n => by
      rw [zero_pow (by have := hk n; omega)]; ring
    simp [this]

noncomputable def euler_product_integral_taylor_coefficients (w : ℂ) : ℂ := ∏' n : ℕ, (1 - w ^ (n + 1))

lemma discriminant_in_terms_of_euler_product (z : ℍ) :
    ModularForm.discriminant z =
      Function.Periodic.qParam 1 z * euler_product_integral_taylor_coefficients (Function.Periodic.qParam 1 z) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod, euler_product_integral_taylor_coefficients,
    ← (ModularForm.multipliable_one_sub_pow (Function.Periodic.norm_qParam_lt_one one_pos
      (by simpa using z.im_pos))).tprod_pow]

lemma euler_product_power_subring (R : Subring ℂ) {e : ℕ} (he : 1 ≤ e) :
    has_integral_taylor_coefficients R (fun x => euler_product_integral_taylor_coefficients (x ^ e)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → euler_product_integral_taylor_coefficients (x ^ e) ≠ 0) ∧ euler_product_integral_taylor_coefficients ((0 : ℂ) ^ e) = 1 := by
  have h := infinite_product_over_subring (R := R) (fun _ => 1) (fun n => e * (n + 1))
    (fun _ => Subring.one_mem R) (fun _ => by simp) (fun n => by nlinarith)
  have h_sum_elim_eq : ∀ x : ℂ, euler_product_integral_taylor_coefficients (x ^ e) = ∏' n, (1 - 1 * x ^ (e * (n + 1))) := fun x => by
    simp only [euler_product_integral_taylor_coefficients, one_mul, pow_mul]
  simp only [h_sum_elim_eq]
  exact h

lemma euler_product_scaled_subring {R : Subring ℂ} {ζ : ℂ} (hζ : ζ ∈ R) (hζ1 : ‖ζ‖ = 1) :
    has_integral_taylor_coefficients R (fun x => euler_product_integral_taylor_coefficients (ζ * x)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → euler_product_integral_taylor_coefficients (ζ * x) ≠ 0) ∧ euler_product_integral_taylor_coefficients (ζ * 0) = 1 := by
  have h := infinite_product_over_subring (R := R) (fun n => ζ ^ (n + 1)) (fun n => n + 1)
    (fun n => Subring.pow_mem _ hζ _) (fun n => by simp [hζ1]) (fun n => le_rfl)
  have h_sum_elim_eq : ∀ x : ℂ, euler_product_integral_taylor_coefficients (ζ * x) = ∏' n, (1 - ζ ^ (n + 1) * x ^ (n + 1)) := fun x => by
    simp only [euler_product_integral_taylor_coefficients, mul_pow]
  simp only [h_sum_elim_eq]
  exact h

lemma monomial_has_subring_coefficients (R : Subring ℂ) (k : ℕ) : has_integral_taylor_coefficients R (fun x => x ^ k) := by
  have h := one_minus_cxk_integral_taylor (R := R) (c := -1) (Subring.neg_mem _ (Subring.one_mem _)) k
  have h1 := (constant_has_integral_taylor (R := R) (Subring.one_mem R)).2
  refine ⟨by fun_prop, fun m => ?_⟩
  have e1 : (fun x : ℂ => x ^ k) = fun x => (1 - -1 * x ^ k) - 1 := by funext x; ring
  unfold taylor_coefficient_integral_taylor_coefficients
  rw [e1, iteratedDeriv_fun_sub (by fun_prop) contDiffAt_const, sub_div]
  exact Subring.sub_mem _ (h.2 m) (h1 m)

lemma std_add_char_as_exp (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one]
  simp

end valuation_height_bounds_4.integral_taylor_coefficients
