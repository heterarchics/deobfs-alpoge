import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.approximation_maps_construction
open Matrix Finset
variable {a : ℕ}

abbrev nat_matrix_to_int : Matrix (Fin a) (Fin a) ℕ →+* Matrix (Fin a) (Fin a) ℤ := (Nat.castRingHom ℤ).mapMatrix
abbrev nat_matrix_to_real : Matrix (Fin a) (Fin a) ℕ →+* Matrix (Fin a) (Fin a) ℝ := (Nat.castRingHom ℝ).mapMatrix
def differential_matrix_data (B : ℕ) (t : Fin a → ℝ) (M : Matrix (Fin a) (Fin a) ℕ) (s : Fin a → ℝ) : Prop :=
  (∀ i j, M i j ≤ B) ∧ (nat_matrix_to_int M).det ≠ 0 ∧ 0 ≤ s ∧ nat_matrix_to_real M *ᵥ s = t
def scaled_bounded_def (g : Fin a → ℤ) : Prop := 0 ≤ g ∨ g ≤ 0
theorem differential_matrix_data.one_2 {t : Fin a → ℝ} (h : 0 ≤ t) : differential_matrix_data 1 t 1 t :=
  ⟨fun i j => by rw [one_apply]; split_ifs <;> simp, by rw [map_one, det_one]; exact one_ne_zero, h, by rw [map_one, one_mulVec]⟩
theorem differential_matrix_data.mono {B B' t M} {s : Fin a → ℝ} (h : differential_matrix_data B t M s) (e : B ≤ B') : differential_matrix_data B' t M s := ⟨fun i j => (h.1 i j).trans e, h.2⟩
theorem differential_matrix_data.mul {B B' t M M' s} {s' : Fin a → ℝ} (h : differential_matrix_data B t M s) (h' : differential_matrix_data B' s M' s') : differential_matrix_data (a * (B * B')) t (M * M') s' :=
  ⟨fun i j => by simpa [mul_apply] using sum_le_card_nsmul univ _ _ fun k _ => Nat.mul_le_mul (h.1 i k) (h'.1 k j),
    by rw [map_mul, det_mul]; exact mul_ne_zero h.2.1 h'.2.1, h'.2.2.1, by rw [map_mul, ← mulVec_mulVec, h'.2.2.2, h.2.2.2]⟩
theorem scaled_bounded_def.mul {g : Fin a → ℤ} (h : scaled_bounded_def g) (M) : scaled_bounded_def (g ᵥ* nat_matrix_to_int M) :=
  h.imp (fun h j => sum_nonneg (s := univ) fun k _ => mul_nonneg (h k) (Nat.cast_nonneg (M k j))) fun h j =>
    sum_nonpos (s := univ) fun k _ => mul_nonpos_of_nonpos_of_nonneg (h k) (Nat.cast_nonneg (M k j))
theorem approximate_function {G : ℕ} {g : Fin a → ℤ} {t : Fin a → ℝ} (b : ∀ i, (g i).natAbs ≤ G) (h : 0 ≤ t) {i j} (o : g i * g j < 0)
    (l : t j * (g j).natAbs ≤ t i * (g i).natAbs) : ∃ M s, differential_matrix_data G t M s ∧ g ᵥ* nat_matrix_to_int M = Function.update g j 0 := by
  have n : i ≠ j := fun e => by subst e; exact o.not_ge (mul_self_nonneg _)
  have p : 0 < (g i).natAbs := Int.natAbs_pos.2 (left_ne_zero_of_mul o.ne)
  have p' : (0 : ℝ) < (g i).natAbs := Nat.cast_pos.2 p
  refine ⟨updateCol 1 j (Pi.single i (g j).natAbs + Pi.single j (g i).natAbs),
    Function.update (t - Pi.single i (t j * (g j).natAbs / (g i).natAbs)) j (t j / (g i).natAbs), ⟨fun k m => ?_, ?_, fun k => ?_, ?_⟩, ?_⟩
  · have := b i
    have := b j
    simp only [updateCol_apply, one_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> omega
  · rw [RingHom.mapMatrix_apply, map_updateCol, Matrix.map_one _ (map_zero _) (map_one _), ← cramer_apply, cramer_one]
    simpa [n.symm] using left_ne_zero_of_mul o.ne
  · have := h k
    simp only [Function.update_apply, Pi.sub_apply, Pi.single_apply, Pi.zero_apply] at this ⊢
    split_ifs with e e'
    · exact div_nonneg (h j) p'.le
    · rw [e', sub_nonneg, div_le_iff₀ p']; exact l
    · rwa [sub_zero]
  · funext k
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun m q => show _ = if k = m then
      (t - Pi.single i (t j * (g j).natAbs / (g i).natAbs) : Fin a → ℝ) m else 0 by
        simp [ne_of_mem_erase q, one_apply], sum_ite_eq]
    generalize (g i).natAbs = u at p' ⊢
    generalize (g j).natAbs = v
    by_cases e : k = j
    · subst e; simp [n.symm]; field_simp
    · by_cases e' : k = i
      · subst e'; simp [n]; field_simp; ring
      · simp [e, e']
  · funext m
    by_cases e : m = j
    · subst e
      simp only [vecMul, dotProduct, RingHom.mapMatrix_apply, map_apply, updateCol_self, Pi.add_apply, Pi.single_apply, map_add,
        apply_ite (Nat.castRingHom ℤ), map_zero, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
        Function.update_self, eq_natCast, Int.natCast_natAbs]
      rcases mul_neg_iff.1 o with ⟨x, y⟩ | ⟨x, y⟩
      · rw [abs_of_pos x, abs_of_neg y]; ring
      · rw [abs_of_neg x, abs_of_pos y]; ring
    · simp [vecMul, dotProduct, e, one_apply]
theorem one_2 {G : ℕ} (k : ℕ) : ∀ (g : Fin a → ℤ) (t : Fin a → ℝ), #{i | g i ≠ 0} ≤ k → (∀ i, (g i).natAbs ≤ G) → 0 ≤ t →
    ∃ M s, differential_matrix_data ((a * G + 1) ^ k) t M s ∧ scaled_bounded_def (g ᵥ* nat_matrix_to_int M) := by
  induction k with
  | zero =>
    refine fun g t c _ h => ⟨1, t, .one_2 h, .mul (.inl fun i => ?_) _⟩
    have : g i = 0 := by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 c)) (mem_univ i)
    exact this.ge
  | succ k ih =>
    intro g t c b h
    by_cases snoc_extend : scaled_bounded_def g
    · exact ⟨1, t, (differential_matrix_data.one_2 h).mono (Nat.one_le_pow _ _ (Nat.succ_pos _)), snoc_extend.mul _⟩
    obtain ⟨i, j, o, l⟩ : ∃ i j, g i * g j < 0 ∧ t j * (g j).natAbs ≤ t i * (g i).natAbs := by
      simp only [scaled_bounded_def, Pi.le_def, not_or, not_forall, not_le, Pi.zero_apply] at snoc_extend
      obtain ⟨⟨i, x⟩, j, y⟩ := snoc_extend
      exact (le_total _ _).elim (fun l => ⟨i, j, mul_neg_of_neg_of_pos x y, l⟩) fun l => ⟨j, i, mul_neg_of_pos_of_neg y x, l⟩
    obtain ⟨M, s, p, e⟩ := approximate_function b h o l
    obtain ⟨M', s', p', q⟩ := ih (Function.update g j 0) s (Nat.le_of_lt_succ ((card_lt_card ⟨fun m => by
      by_cases x : m = j <;> simp [x], fun x => by
        simpa using x (mem_filter.2 ⟨mem_univ j, right_ne_zero_of_mul o.ne⟩)⟩).trans_le c))
      (fun m => by by_cases x : m = j <;> simp [x, b]) p.2.2.1
    refine ⟨_, _, (p.mul p').mono ?_, by rwa [map_mul, ← vecMul_vecMul, e]⟩
    rw [pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
theorem all {R : ℕ} (r : 7 ≤ R) (n : a ≤ R) {t : Fin a → ℝ} (h : 0 ≤ t) (Γ : Finset (Fin a → ℤ)) : (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) →
    ∃ M s, differential_matrix_data (R ^ (R ^ 2) ^ #Γ) t M s ∧ ∀ γ ∈ Γ, scaled_bounded_def (γ ᵥ* nat_matrix_to_int M) := by
  induction Γ using Finset.induction_on with
  | empty => exact fun _ => ⟨1, t, (differential_matrix_data.one_2 h).mono (Nat.one_le_pow _ _ (by omega)), by simp⟩
  | insert γ Γ m ih =>
    intro b
    obtain ⟨M, s, p, q⟩ := ih fun γ m => b γ (mem_insert_of_mem m)
    rw [card_insert_of_notMem m, pow_succ (R ^ 2)]
    have e1 : 1 ≤ (R ^ 2) ^ #Γ := Nat.one_le_pow _ _ (by positivity)
    generalize (R ^ 2) ^ #Γ = e at *
    obtain ⟨M', s', p', q'⟩ := one_2 (G := R * (R * R ^ e)) R (γ ᵥ* nat_matrix_to_int M) s ((card_le_univ _).trans (by simpa using n)) (fun i =>
      (Int.natAbs_sum_le univ fun k => γ k * (M k i : ℤ)).trans ((sum_le_card_nsmul _ _ (R * R ^ e) fun k _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (by have := b γ (mem_insert_self _ _) k; rw [← Int.natCast_natAbs] at this; exact_mod_cast this)
          (p.1 k i)).trans (show _ ≤ R * (R * R ^ e) by simpa using Nat.mul_le_mul_right _ n))) p.2.2.1
    refine ⟨_, _, (p.mul p').mono ?_, forall_mem_insert _ _ _ |>.2 ⟨by rwa [map_mul, ← vecMul_vecMul], fun δ m => by
      rw [map_mul, ← vecMul_vecMul]; exact (q δ m).mul _⟩⟩
    have x : a * (R * (R * R ^ e)) + 1 ≤ R ^ (e + 4) :=
      calc _ ≤ R ^ (e + 3) + 1 := Nat.succ_le_succ ((Nat.mul_le_mul_right _ n).trans_eq (by ring))
        _ ≤ _ := Nat.pow_lt_pow_right (by omega) (by omega)
    calc _ ≤ R * (R ^ e * (R ^ (e + 4)) ^ R) := Nat.mul_le_mul n (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _))
      _ = R ^ (e + (e + 4) * R + 1) := by rw [← pow_mul, ← pow_add, ← pow_succ']
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul e1 r, Nat.mul_le_mul_right R (Nat.mul_le_mul_left e r)])
theorem factorization_exponent_stability_result {B M s} {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) (h : differential_matrix_data B (fun j => -Real.log ‖x j‖) M s) :
    ∃ w : Fin a → ℂ, (∀ j, w j ≠ 0 ∧ ‖w j‖ ≤ 1) ∧ ∀ j, ∏ i, w i ^ M j i = x j := by
  have d : IsUnit (nat_matrix_to_real M).det := Ne.isUnit (by
    have := (Int.castRingHom ℝ).map_det (nat_matrix_to_int M)
    rw [show (Int.castRingHom ℝ).mapMatrix (nat_matrix_to_int M) = nat_matrix_to_real M from Matrix.ext fun _ _ => Int.cast_natCast _] at this
    rw [← this]; exact Int.cast_ne_zero.2 h.2.1)
  obtain ⟨u, e⟩ : ∃ u, nat_matrix_to_real M *ᵥ u = fun j => (x j).arg := ⟨(nat_matrix_to_real M)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ d, one_mulVec]⟩
  refine ⟨fun i => Complex.exp (-s i + u i * Complex.I), fun j => ⟨Complex.exp_ne_zero _, ?_⟩, fun j => ?_⟩
  · rw [Complex.norm_exp]; simpa using h.2.2.1 j
  · have p := congrArg Complex.ofReal (congrFun h.2.2.2 j)
    have q := congrArg Complex.ofReal (congrFun e j)
    simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, map_apply, eq_natCast, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_neg] at p q
    simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib, ← mul_assoc, ← sum_mul, p, q,
      neg_neg]
    exact Complex.exp_log (x0 j)
theorem has_fderiv_at_product_pow (m : Fin a → ℕ) {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) (S : Finset (Fin a)) : ∃ L : (Fin a → ℂ) →L[ℂ] ℂ,
    HasFDerivAt (fun w : Fin a → ℂ => ∏ i ∈ S, w i ^ m i) L x ∧ ∀ v, L v = (∏ i ∈ S, x i ^ m i) * ∑ i ∈ S, m i * (v i * (x i)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simpa using hasFDerivAt_const _ _, by simp⟩
  | insert j S n ih =>
    obtain ⟨L, h, e⟩ := ih
    simp only [prod_insert n, sum_insert n]
    refine ⟨_, ((hasFDerivAt_apply j x).pow (m j)).mul h, fun v => ?_⟩
    have := x0 j
    rcases m j with _ | k
    · simp [e]
    · simp [e]; field_simp; ring
theorem analytic_at_eval_mvpoly (j : Fin a) (x : Fin a → ℂ) : AnalyticAt ℂ (fun w : Fin a → ℂ => w j) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).analyticAt x
variable (M : Matrix (Fin a) (Fin a) ℕ)
theorem inj (d : (nat_matrix_to_int M).det ≠ 0) {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) :
    Function.Injective (fderiv ℂ (fun (w : Fin a → ℂ) j => ∏ i, w i ^ M j i) x) := by
  choose L h e using fun j => has_fderiv_at_product_pow (M j) x0 univ
  rw [(hasFDerivAt_pi.2 h).fderiv, injective_iff_map_eq_zero]
  intro v z
  have := eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom ℂ).mapMatrix (nat_matrix_to_int M)) (v := fun i => v i * (x i)⁻¹)
    (by rw [← RingHom.map_det]; exact Int.cast_ne_zero.2 d) (funext fun j => by
      simpa [mulVec, dotProduct] using (mul_eq_zero.1 ((e j v).symm.trans (congrFun z j))).resolve_left
        (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (x0 i)))
  exact funext fun i => (mul_eq_zero.1 (congrFun this i)).resolve_right (inv_ne_zero (x0 i))
def monomial_inverse_map (w : Fin a → ℂ) : Fin (a + a) → ℂ := Fin.append (fun j => ∏ i, w i ^ M j i) fun j => (w j)⁻¹
theorem monomial_inverse_analytic {x : Fin a → ℂ} (x0 : ∀ j, x j ≠ 0) : AnalyticAt ℂ (monomial_inverse_map M) x := analyticAt_pi_iff.2 fun k => by
  induction k using Fin.addCases with
  | left j => simp only [monomial_inverse_map, Fin.append_left]; exact Finset.analyticAt_fun_prod _ fun i _ => (analytic_at_eval_mvpoly i x).pow _
  | right j => simp only [monomial_inverse_map, Fin.append_right]; exact (analytic_at_eval_mvpoly j x).inv (x0 j)
theorem fderiv_monomial_inverse_factorization (k i) : ∃ (c : ℂ) (u v : _), ∀ x : Fin a → ℂ, (∀ j, x j ≠ 0) →
    fderiv ℂ (monomial_inverse_map M) x (Pi.single i 1) k = c * (monomial_inverse_map M x u * monomial_inverse_map M x v) := by
  have e : ∀ x, (∀ j, x j ≠ 0) → ∀ L, HasFDerivAt (fun w => monomial_inverse_map M w k) L x → fderiv ℂ (monomial_inverse_map M) x (Pi.single i 1) k = L (Pi.single i 1) :=
    fun x x0 L h => congrArg (· (Pi.single i 1)) ((hasFDerivAt_pi'.1 (monomial_inverse_analytic M x0).differentiableAt.hasFDerivAt k).unique h)
  induction k using Fin.addCases with
  | left j =>
    refine ⟨M j i, .castAdd a j, .natAdd a i, fun x x0 => ?_⟩
    obtain ⟨L, h, q⟩ := has_fderiv_at_product_pow (M j) x0 univ
    rw [e x x0 L (by simpa only [monomial_inverse_map, Fin.append_left] using h), q]
    simp only [monomial_inverse_map, Fin.append_left, Fin.append_right, Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  | right j =>
    refine ⟨-(Pi.single i 1 : Fin a → ℂ) j, .natAdd a j, .natAdd a j, fun x x0 => ?_⟩
    rw [e x x0 _ (by
      simp only [monomial_inverse_map, Fin.append_right]; exact (hasDerivAt_inv (x0 j)).comp_hasFDerivAt x (hasFDerivAt_apply j x))]
    simp only [monomial_inverse_map, Fin.append_right]
    simp [pow_two, mul_comm]
theorem affine_map_injective_derivative (c : Fin a → ℂ) {e : Fin a → ℂ} {N : ℂ} (e0 : ∀ j, e j ≠ 0) (triangular_action_conditions : N ≠ 0) : ∃ L : (Fin a → ℂ) →L[ℂ] Fin a → ℂ,
    Function.Injective L ∧ ∀ x, AnalyticAt ℂ (fun (w : Fin a → ℂ) j => (c j + e j * w j) / N) x ∧
      fderiv ℂ (fun (w : Fin a → ℂ) j => (c j + e j * w j) / N) x = L :=
  ⟨.pi fun j => N⁻¹ • e j • .proj j, fun v w h => funext fun j => by simpa [e0, triangular_action_conditions] using congrFun h j, fun x =>
    ⟨analyticAt_pi_iff.2 fun j => (analyticAt_const.add (analyticAt_const.mul (analytic_at_eval_mvpoly j x))).div_const,
      (hasFDerivAt_pi.2 fun j => (((hasFDerivAt_apply j x).const_mul (e j)).const_add (c j)).mul_const N⁻¹).fderiv⟩⟩

def matrix_entry_bound_conjTranspose (t : ℤ × ℤ × ℕ) : ℂ := t.1 + t.2.1 * Complex.I
def base_change_data (N : ℕ) (t : ℤ × ℤ × ℕ) : Prop := 0 < t.2.2 ∧ t.2.2 ≤ 2002 ∧ ‖matrix_entry_bound_conjTranspose t‖ ≤ N + 2 ∧ (matrix_entry_bound_conjTranspose t = 0 ∨ 1000 * t.2.2 ≤ ‖matrix_entry_bound_conjTranspose t‖)
theorem scaled_product_sum {N : ℕ} {y : ℂ} (y0_in_domain_X : y ≠ 0) (one_le_y_x : ‖y‖ ≤ N) : ∃ t w, base_change_data N t ∧ (w ≠ 0 ∧ ‖w‖ ≤ 1) ∧ matrix_entry_bound_conjTranspose t + t.2.2 * w = y := by
  rcases le_total ‖y‖ 2002 with h | h
  · refine ⟨(0, 0, 2002), y / 2002, ⟨by simp, le_rfl, by simp [matrix_entry_bound_conjTranspose]; positivity, .inl (by simp [matrix_entry_bound_conjTranspose])⟩, ⟨by simpa, ?_⟩, by simp [matrix_entry_bound_conjTranspose]; ring⟩
    rw [norm_div, div_le_one (by simp)]; simpa
  · have p := Int.lt_floor_add_one y.re
    have k : ‖y - matrix_entry_bound_conjTranspose (⌊y.re⌋ + 1, ⌊y.im⌋, 2)‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      have := Int.floor_le y.re
      have := Int.floor_le y.im
      have := Int.lt_floor_add_one y.im
      have u : |y.re - (⌊y.re⌋ + 1)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have v : |y.im - ⌊y.im⌋| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      simpa [matrix_entry_bound_conjTranspose, -Int.self_sub_floor, one_add_one_eq_two] using add_le_add u v)
    have k' := abs_le.1 ((abs_norm_sub_norm_le _ _).trans k)
    refine ⟨(⌊y.re⌋ + 1, ⌊y.im⌋, 2), (y - matrix_entry_bound_conjTranspose (⌊y.re⌋ + 1, ⌊y.im⌋, 2)) / 2, ⟨two_pos, by simp, by linarith [k'.1],
      .inr (by push_cast; linarith [k'.2])⟩, ⟨div_ne_zero (fun e => p.ne ?_) two_ne_zero, ?_⟩, by push_cast; ring⟩
    · simpa [matrix_entry_bound_conjTranspose] using congrArg Complex.re (sub_eq_zero.1 e)
    · rw [norm_div, div_le_one (by simp)]; simpa using k
theorem base_change_data.box {N t} (h : base_change_data N t) : t.1.natAbs ≤ N + 2 ∧ t.2.1.natAbs ≤ N + 2 := by
  have a := (Complex.abs_re_le_norm _).trans h.2.2.1
  have b := (Complex.abs_im_le_norm _).trans h.2.2.1
  simp [matrix_entry_bound_conjTranspose] at a b
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at a b
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
theorem base_change_data.p_adic_norm_bound {R t} (r : 0 < R) (h : base_change_data (4004000 * R) t) {w w' : ℂ} (p : w ≠ 0 ∧ ‖w‖ < 1000) (p' : ‖w'‖ < 1000) :
    ((matrix_entry_bound_conjTranspose t + t.2.2 * w) / (4004000 * R : ℕ) ≠ 0 ∧ ‖(matrix_entry_bound_conjTranspose t + t.2.2 * w) / (4004000 * R : ℕ)‖ < 1 + 1 / R) ∧
      ‖(matrix_entry_bound_conjTranspose t + t.2.2 * w) / (4004000 * R : ℕ) - (matrix_entry_bound_conjTranspose t + t.2.2 * w') / (4004000 * R : ℕ)‖ ≤ 1 / R := by
  obtain ⟨e0, e1, c, o⟩ := h
  have pair_relation_def : (0 : ℝ) < R := Nat.cast_pos.2 r
  have mu_prime_at_base : (0 : ℝ) < t.2.2 := Nat.cast_pos.2 e0
  have A_succ2_E1 : (t.2.2 : ℝ) ≤ 2002 := by exact_mod_cast e1
  have k : ‖(t.2.2 : ℂ) * w‖ < 1000 * t.2.2 := by rw [norm_mul, Complex.norm_natCast]; nlinarith [p.2]
  have u : 1 / (R : ℝ) * (4004000 * R) = 4004000 := by field_simp
  refine ⟨⟨div_ne_zero (fun z => ?_) (Nat.cast_ne_zero.2 (by omega)), ?_⟩, ?_⟩
  · rcases o with o | o
    · rw [o, zero_add] at z; exact mul_ne_zero (Nat.cast_ne_zero.2 e0.ne') p.1 z
    · rw [eq_neg_of_add_eq_zero_left z, norm_neg] at o; exact k.not_ge o
  · rw [norm_div, Complex.norm_natCast, div_lt_iff₀ (by positivity)]
    push_cast at c ⊢
    linarith [norm_add_le (matrix_entry_bound_conjTranspose t) (t.2.2 * w)]
  · rw [← sub_div, add_sub_add_left_eq_sub, ← mul_sub, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [norm_sub_le w w', norm_nonneg (w - w'), p.2]

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.approximation_maps_construction
