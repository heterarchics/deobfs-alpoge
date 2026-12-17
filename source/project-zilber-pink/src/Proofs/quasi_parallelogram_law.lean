import Proofs.height_theta_series_approximation

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.valuation_gauss_sum_transcendence

lemma prime_ideal_maximal {α : Type} [LinearOrder α] (f : ℤ → α) {n : ℕ} (hn : 0 < n) (hf : ∀ a k, f (a + n * k) = f a) :
    ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨a, -, ha⟩ := (Finset.Icc (0 : ℤ) n).exists_max_image f ⟨0, by simp⟩
  refine ⟨a, fun b => ?_⟩
  rw [← Int.emod_add_mul_ediv b n, hf]
  exact ha _ (Finset.mem_Icc.2 ⟨Int.emod_nonneg _ (by omega), (Int.emod_lt_of_pos _ (by omega)).le⟩)

section
variable {A G : Type} [AddCommGroup A] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
lemma unit_factor_two {a b : G} (h : a + a ≤ b + b) : a ≤ b := by
  by_contra! c
  exact (add_lt_add c c).not_ge h
structure quasi_parallelogram_law (f : A → G) (ε : G) : Prop where
  pos : 0 ≤ ε
  even : ∀ a, f (-a) = f a
  up : ∀ P Q, f (P + Q) + f (P - Q) ≤ ε + (f P + f P + f Q + f Q)
  lo : ∀ P Q, f P + f P + f Q + f Q ≤ ε + (f (P + Q) + f (P - Q))
variable {f : A → G} {ε : G}
lemma quasi_parallelogram_law.neg_2 (h : quasi_parallelogram_law f ε) : quasi_parallelogram_law (fun a => -f a) ε :=
  ⟨h.pos, fun a => by rw [h.even], fun P Q => by linear_combination (norm := (apply le_of_eq; module)) h.lo P Q, fun P Q => by linear_combination (norm := (apply le_of_eq; module)) h.up P Q⟩
lemma quasi_parallelogram_law.integrable_zero_2 (h : quasi_parallelogram_law f ε) : f 0 ≤ ε := by
  have := h.lo 0 0
  rw [add_zero, sub_zero] at this
  exact unit_factor_two (by linear_combination (norm := (apply le_of_eq; module)) this + h.pos)
lemma quasi_parallelogram_law.tor_eigenvector_unique (h : quasi_parallelogram_law f ε) {x : A} {n : ℕ} (hn : 0 < n) (p : ∀ a (k : ℤ), f (a + (n * k) • x) = f a) (k : ℤ) :
    f (k • x) ≤ ε := by
  obtain ⟨a, ha⟩ := prime_ideal_maximal (fun k => f (k • x)) hn fun a k => by rw [add_smul, p]
  have h1 := h.lo (a • x) (a • x)
  rw [← add_smul, ← sub_smul] at h1
  exact (ha k).trans (unit_factor_two (by linear_combination (norm := (apply le_of_eq; module)) h1 + ha (a + a) + ha (a - a) + h.pos))
lemma quasi_parallelogram_law.tor (h : quasi_parallelogram_law f ε) {x : A} {n : ℕ} (hn : 0 < n) (p : ∀ a (k : ℤ), f (a + (n * k) • x) = f a) (P : A) :
    f (P + x) ≤ ε + ε + ε + f P := by
  obtain ⟨a, ha⟩ := prime_ideal_maximal (fun k => f (P + k • x)) hn fun a k => by rw [add_smul, ← add_assoc, p]
  have h1 := h.lo (P + a • x) (a • x)
  rw [add_assoc P, ← add_smul, add_sub_cancel_right] at h1
  have h2 := h.neg_2.tor_eigenvector_unique hn (fun a k => by rw [p]) a
  have h3 := ha 1
  rw [one_smul] at h3
  linear_combination (norm := (apply le_of_eq; module)) h1 + h2 + h2 + h3 + ha (a + a)
lemma quasi_parallelogram_law.mul (h : quasi_parallelogram_law f ε) (P : A) (n : ℕ) : f (n • P) ≤ (n ^ 2 + 1) • ε + n ^ 2 • f P := by
  have d : ∀ n : ℕ, f ((n + 1) • P) ≤ f (n • P) + (n + 1) • ε + (2 * n + 1) • f P := fun n => by
    induction n with
    | zero => rw [zero_add, one_smul, zero_smul]; linear_combination (norm := (apply le_of_eq; module)) h.neg_2.integrable_zero_2
    | succ n ih =>
      have := h.up ((n + 1) • P) P
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by module] at this
      linear_combination (norm := (apply le_of_eq; module)) this + ih
  induction n with
  | zero => rw [zero_smul]; linear_combination (norm := (apply le_of_eq; module)) h.integrable_zero_2
  | succ n ih => linear_combination (norm := (apply le_of_eq; module)) d n + ih + nsmul_nonneg h.pos n
lemma quasi_parallelogram_law.bilinear_deriv_lift (h : quasi_parallelogram_law f ε) (a b y : A) :
    f (a + b + y) - f (a + b - y) ≤ f (a + y) - f (a - y) + (f (b + y) - f (b - y)) + (ε + ε + ε) := by
  have h1 := h.lo (a + b + y) (a - b)
  have h2 := h.up (a + b - y) (a - b)
  have h3 := h.up (a + y) a
  have h4 := h.lo (a - y) a
  have h5 := h.up (b + y) b
  have reduction_coordinate_height_dichotomy := h.lo (b - y) b
  rw [show a + b + y + (a - b) = a + y + a by module, show a + b + y - (a - b) = b + y + b by module] at h1
  rw [show a + b - y + (a - b) = a - y + a by module, show a + b - y - (a - b) = b - y + b by module] at h2
  rw [add_sub_cancel_left] at h3 h5
  rw [sub_sub_cancel_left, h.even] at h4 reduction_coordinate_height_dichotomy
  exact unit_factor_two (by linear_combination (norm := (apply le_of_eq; module)) h1 + h2 + h3 + h4 + h5 + reduction_coordinate_height_dichotomy)
lemma quasi_parallelogram_law.height_sum_le_bounded_arithmetic_instances_3 (h : quasi_parallelogram_law f ε) {r : ℕ} (p : Fin r → A) {β : G} (h_beta_3 : 0 ≤ β) (h1 : ∀ i, f (p i) ≤ β ∧ -f (p i) ≤ β)
    (h2 : ∀ i i', i ≠ i' → f (p i + p i') ≤ β ∧ -f (p i + p i') ≤ β) (n : ℕ) (m : Fin r → ℤ) (hm : ∑ i, |m i| ≤ n) :
    f (∑ i, m i • p i) ≤ (2 * (n ^ 2 + 1)) • (β + ε) := by
  have w := add_nonneg h_beta_3 h.pos
  have e := h.pos
  have index_three : ∀ i i', f (p i + p i') - f (p i - p i') ≤ 6 • β + 3 • ε ∧ f (p i - p i') - f (p i + p i') ≤ 6 • β + 3 • ε := by
    intro i i'
    obtain ⟨a1, a2⟩ := h1 i
    obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := h1 i'
    have u := h.up (p i) (p i')
    have l := h.lo (p i) (p i')
    by_cases c : i = i'
    · subst c
      rw [sub_self] at u l ⊢
      exact ⟨by linear_combination (norm := (apply le_of_eq; module)) u + a1 + a1 + a1 + a1 + h.neg_2.integrable_zero_2 + h.neg_2.integrable_zero_2 + h_beta_3 + h_beta_3,
        by linear_combination (norm := (apply le_of_eq; module)) l + a2 + a2 + a2 + a2 + h.integrable_zero_2 + h.integrable_zero_2 + h_beta_3 + h_beta_3⟩
    · obtain ⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩ := h2 i i' c
      exact ⟨by linear_combination (norm := (apply le_of_eq; module)) l + ackermann_bound_by_A + ackermann_bound_by_A + a2 + a2 + a_le_t_minus_invR_times_J_with_Q + a_le_t_minus_invR_times_J_with_Q + e + e, by linear_combination (norm := (apply le_of_eq; module)) u + iterate_ack_four_le_ack_six + iterate_ack_four_le_ack_six + a1 + a1 + a3 + a3 + e + e⟩
  have bound_iterated : ∀ s t, (∃ i, s = p i ∨ s = -p i) → (∃ i, t = p i ∨ t = -p i) → f (s + t) - f (s - t) ≤ 6 • β + 3 • ε := by
    rintro _ _ ⟨i, rfl | rfl⟩ ⟨i', rfl | rfl⟩
    · exact (index_three i i').1
    · rw [← sub_eq_add_neg, sub_neg_eq_add]; exact (index_three i i').2
    · rw [show -p i + p i' = -(p i - p i') by module, show -p i - p i' = -(p i + p i') by module, h.even, h.even]
      exact (index_three i i').2
    · rw [show -p i + -p i' = -(p i + p i') by module, show -p i - -p i' = -(p i - p i') by module, h.even, h.even]
      exact (index_three i i').1
  suffices k : (∀ t, (∃ i, t = p i ∨ t = -p i) →
      f (∑ i, m i • p i + t) - f (∑ i, m i • p i - t) ≤ (6 * n) • (β + ε)) ∧
      f (∑ i, m i • p i) ≤ (2 * (n ^ 2 + 1)) • (β + ε) from k.2
  have z : ∀ n : ℕ, (∀ t, (∃ i, t = p i ∨ t = -p i) → f (0 + t) - f (0 - t) ≤ (6 * n) • (β + ε)) ∧
      f 0 ≤ (2 * (n ^ 2 + 1)) • (β + ε) := fun n =>
    ⟨fun t _ => by rw [zero_add, zero_sub, h.even, sub_self]; exact nsmul_nonneg w _,
      by linear_combination (norm := (apply le_of_eq; module)) h.integrable_zero_2 + h_beta_3 + nsmul_nonneg w (2 * n ^ 2 + 1)⟩
  induction n generalizing m with
  | zero =>
    have : ∀ i, m i = 0 := fun i => abs_nonpos_iff.1
      ((Finset.single_le_sum (f := fun i => |m i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hm)
    simpa only [this, zero_smul, Finset.sum_const_zero] using z 0
  | succ n ih =>
    by_cases c : ∀ i, m i = 0
    · simpa only [c, zero_smul, Finset.sum_const_zero] using z (n + 1)
    obtain ⟨i, hi⟩ := not_forall.1 c
    obtain ⟨s, hs, s1⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ |m i - s| + 1 = |m i| := by
      rcases lt_or_gt_of_ne hi with c | c
      · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos (by omega), abs_of_neg c]; ring⟩
      · exact ⟨1, .inl rfl, by rw [abs_of_nonneg (by omega), abs_of_pos c]; ring⟩
    obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := ih (Function.update m i (m i - s)) (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hm ⊢
      rw [Function.update_self, Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      push_cast at hm; omega)
    have ex : ∑ j, m j • p j = ∑ j, Function.update m i (m i - s) j • p j + s • p i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self, Finset.sum_congr (f := fun j => Function.update m i (m i - s) j • p j) rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      module
    rw [ex]
    generalize ∑ j, Function.update m i (m i - s) j • p j = x at i_two_ge_one inv_gamma_mul_eq_one
    have eta_to_fourth : ∃ j, s • p i = p j ∨ s • p i = -p j := ⟨i, hs.imp (fun e => by simp [e]) fun e => by simp [e]⟩
    have sβ : f (s • p i) ≤ β := by
      obtain ⟨j, e | e⟩ := eta_to_fourth <;> rw [e]
      exacts [(h1 j).1, (h.even _).trans_le (h1 j).1]
    generalize s • p i = y at eta_to_fourth sβ
    exact ⟨fun t ht => by linear_combination (norm := (apply le_of_eq; module)) h.bilinear_deriv_lift x y t + i_two_ge_one t ht + bound_iterated y t eta_to_fourth ht,
      unit_factor_two (by linear_combination (norm := (apply le_of_eq; module)) h.up x y + i_two_ge_one y eta_to_fourth + inv_gamma_mul_eq_one + inv_gamma_mul_eq_one + sβ + sβ + e + nsmul_nonneg w (2 * n + 2))⟩
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
open Classical in
def theta_log_map (a : Γ) : Additive Γˣ := if h : a = 0 then 0 else Additive.ofMul (Units.mk0 a h)
lemma log_bound_by_cubic {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : theta_log_map a ≤ theta_log_map b ↔ a ≤ b := by
  rw [theta_log_map, theta_log_map, dif_neg ha, dif_neg hb]; rfl
lemma valuation_to_additive_mul {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : theta_log_map (a * b) = theta_log_map a + theta_log_map b := by
  rw [theta_log_map, theta_log_map, theta_log_map, dif_neg ha, dif_neg hb, dif_neg (mul_ne_zero ha hb), ← ofMul_mul]; congr 1; ext; simp
lemma theta_constant_function_zero : theta_log_map (1 : Γ) = 0 := by rw [theta_log_map, dif_neg one_ne_zero]; simp
lemma sub_measure_pow_scaling {a : Γ} (ha : a ≠ 0) (n : ℕ) : theta_log_map (a ^ n) = n • theta_log_map a := by
  induction n with
  | zero => simp [theta_constant_function_zero]
  | succ n ih => rw [pow_succ, valuation_to_additive_mul (pow_ne_zero _ ha) ha, ih, succ_nsmul]
end

theorem transpose_2 : height_bounds_and_theta_series_approximation.lie_algebra_padic_definitions := by
  refine ⟨6, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have r_le_f_r : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have phi_le_psi_of_neg_shift : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have affine_transform : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact r_le_f_r _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact r_le_f_r _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact phi_le_psi_of_neg_shift _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have p_adic_prime_nonzero : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 p_adic_prime_nonzero
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.base_case_trivial_2 (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (r_le_f_r Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (phi_le_psi_of_neg_shift Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (phi_le_psi_of_neg_shift P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (phi_le_psi_of_neg_shift P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.base_case_trivial_2 (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (r_le_f_r 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (phi_le_psi_of_neg_shift (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (phi_le_psi_of_neg_shift (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ theta_log_map c := theta_constant_function_zero (Γ := Γ) ▸ (log_bound_by_cubic one_ne_zero c0).2 c1
  have Q : quasi_parallelogram_law (fun a => theta_log_map (ψ a)) (theta_log_map c + theta_log_map c) := ⟨add_nonneg cp cp,
    fun a => congrArg theta_log_map (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [valuation_to_additive_mul, h0, c0] using (log_bound_by_cubic (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [valuation_to_additive_mul, h0, c0] using (log_bound_by_cubic (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have main_result_final : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' main_result_final le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' main_result_final le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n germ_valuation_axioms h1 h2 hm => ?_⟩
  · rw [← log_bound_by_cubic (h0 _) (by simp [h0, c0]), valuation_to_additive_mul (by simp [c0]) (h0 _), sub_measure_pow_scaling c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, affine_transform]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← log_bound_by_cubic (by simp [h0]) (by simp [h0, c0]), valuation_to_additive_mul (by simp [c0]) (h0 _), sub_measure_pow_scaling c0, sub_measure_pow_scaling (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.neg_2.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← log_bound_by_cubic (h0 _) (by simp [h0, c0]), valuation_to_additive_mul (by simp [c0]) (by simp [h0]), sub_measure_pow_scaling c0, sub_measure_pow_scaling (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have e_base_sequence : B ≠ 0 := (zero_lt_one.trans_le germ_valuation_axioms).ne'
    have bp : 0 ≤ theta_log_map B := theta_constant_function_zero (Γ := Γ) ▸ (log_bound_by_cubic one_ne_zero e_base_sequence).2 germ_valuation_axioms
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → theta_log_map (ψ a) ≤ theta_log_map B ∧ -theta_log_map (ψ a) ≤ theta_log_map B := fun a h => by
      have := (log_bound_by_cubic one_ne_zero (mul_ne_zero e_base_sequence (h0 a))).2 h.2
      rw [theta_constant_function_zero, valuation_to_additive_mul e_base_sequence (h0 a)] at this
      exact ⟨(log_bound_by_cubic (h0 a) e_base_sequence).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have quarter_min := mul_ne_zero e_base_sequence c0
    constructor
    · rw [← log_bound_by_cubic (h0 _) (pow_ne_zero _ quarter_min), sub_measure_pow_scaling quarter_min, valuation_to_additive_mul e_base_sequence c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.height_sum_le_bounded_arithmetic_instances_3 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← log_bound_by_cubic one_ne_zero (mul_ne_zero (pow_ne_zero _ quarter_min) (h0 _)), theta_constant_function_zero, valuation_to_additive_mul (pow_ne_zero _ quarter_min) (h0 _),
        sub_measure_pow_scaling quarter_min, valuation_to_additive_mul e_base_sequence c0]
      have := Q.neg_2.height_sum_le_bounded_arithmetic_instances_3 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))

end theta_series_lie_algebra.valuation_gauss_sum_transcendence
