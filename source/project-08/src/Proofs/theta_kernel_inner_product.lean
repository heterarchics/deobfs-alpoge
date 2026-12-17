module
public import Proofs.stabilizer_bilinear_form

@[expose] public section

namespace valuation_height_bounds_4

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace theta_energy_estimates

open height_bound_system stabilizer_bilinear_form_bound

namespace theta_kernel_operator_norm

variable {p : ℕ} [Fact p.Prime]


noncomputable def evaluate_kappa_at_c (κ : (Fin 3 → ℤ) → ℤ) (c : Fin 3 → ZMod 48) : ℂ := (κ fun i => ((c i).val : ℤ) : ℂ)

theorem inner_product_expansion_via_kappa {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p)) (τ : ℍ) :
    star (theta_series_mod_p κ τ) ⬝ᵥ weil_tensor_action ρ g (theta_series_mod_p κ τ) =
      ∑ c, ∑ c', evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' *
        ∏ i, star (fun x : ZMod p => theta_series_component (c' i) τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component (c i) τ x) := by
  have hθ : theta_series_mod_p κ τ = fun x : Fin 3 → ZMod p =>
      ∑ c, evaluate_kappa_at_c κ c * ∏ i, theta_series_component (c i) τ (x i) := funext (theta_sum_expansion hκ τ)
  have hW : weil_tensor_action ρ g (theta_series_mod_p κ τ) = fun x => ∑ c, evaluate_kappa_at_c κ c *
      ∏ i, (ρ g *ᵥ fun x : ZMod p => theta_series_component (c i) τ x) (x i) := by
    funext x
    rw [hθ]
    calc _ = ∑ c, evaluate_kappa_at_c κ c * weil_tensor_action ρ g (fun y => ∏ i, (fun x : ZMod p => theta_series_component (c i) τ x) (y i)) x := by
          simp only [weil_tensor_action, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by simp only [sl2_action_on_product]
  have hs : ∀ c, star (evaluate_kappa_at_c κ c) = evaluate_kappa_at_c κ c := fun c => by simp [evaluate_kappa_at_c]
  rw [hW, hθ]
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', hs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have := inner_product_of_product_functions (fun i => ρ g *ᵥ fun x : ZMod p => theta_series_component (c i) τ x)
    (fun i => fun x : ZMod p => theta_series_component (c' i) τ x)
  simp only [dotProduct, Pi.star_apply] at this
  rw [← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_prod]
  ring

theorem double_sum_bound_by_product (w : (Fin 3 → ZMod 48) → ℝ) (hw : ∀ c, 0 ≤ w c) (exists_lift_with_decomposition : ∀ c, w c ^ 2 = w c)
    (m : ZMod 48 → ℝ) (E : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hE : ∀ c c', w c ≠ 0 → w c' ≠ 0 → E c c' ≤ δ * ((∏ i, m (c i)) * ∏ i, m (c' i))) :
    ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * 48 ^ 3 * ∑ c, w c * ∏ i, m (c i) ^ 2 := by
  set X : (Fin 3 → ZMod 48) → ℝ := fun c => ∏ i, m (c i) with hX
  have h1 : ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * (∑ c, w c * X c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ => ?_
    by_cases hc : w c = 0
    · simp [hc]
    by_cases hc' : w c' = 0
    · simp [hc']
    calc w c * w c' * E c c' ≤ w c * w c' * (δ * (X c * X c')) :=
          mul_le_mul_of_nonneg_left (hE c c' hc hc') (mul_nonneg (hw c) (hw c'))
      _ = δ * (w c * X c * (w c' * X c')) := by ring
  have hle : ∀ c, w c ≤ 1 := fun c => by
    have h := exists_lift_with_decomposition c
    have h0 := hw c
    nlinarith
  have h2 : (∑ c, w c * X c) ^ 2 ≤ 48 ^ 3 * ∑ c, w c * X c ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun c => w c * X c)
    have e1 : ∑ c, w c * (w c * X c) = ∑ c, w c * X c :=
      Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, ← sq, exists_lift_with_decomposition]
    have e2 : ∑ c, (w c * X c) ^ 2 = ∑ c, w c * X c ^ 2 :=
      Finset.sum_congr rfl fun c _ => by rw [mul_pow, exists_lift_with_decomposition]
    have eval_rename_sum_inr_eq_aeval_map : ∑ c, w c ^ 2 ≤ 48 ^ 3 := by
      calc ∑ c, w c ^ 2 = ∑ c, w c := Finset.sum_congr rfl fun c _ => exists_lift_with_decomposition c
        _ ≤ ∑ _c : Fin 3 → ZMod 48, (1 : ℝ) := Finset.sum_le_sum fun c _ => hle c
        _ = 48 ^ 3 := by simp; norm_num
    rw [e1, e2] at hcs
    have h0 : 0 ≤ ∑ c, w c * X c ^ 2 := Finset.sum_nonneg fun c _ => mul_nonneg (hw c) (sq_nonneg _)
    nlinarith
  have bounded_rational_projection_from_linear_map : ∀ c, X c ^ 2 = ∏ i, m (c i) ^ 2 := fun c => by rw [hX, Finset.prod_pow]
  calc ∑ c, ∑ c', w c * w c' * E c c' ≤ δ * (∑ c, w c * X c) ^ 2 := h1
    _ ≤ δ * (48 ^ 3 * ∑ c, w c * X c ^ 2) := mul_le_mul_of_nonneg_left h2 hδ
    _ = δ * 48 ^ 3 * ∑ c, w c * ∏ i, m (c i) ^ 2 := by simp only [bounded_rational_projection_from_linear_map]; ring

theorem kappa_value_norm_is_real {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (c : Fin 3 → ZMod 48) :
    ‖evaluate_kappa_at_c κ c‖ ^ 2 = ‖evaluate_kappa_at_c κ c‖ ∧ evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c = (‖evaluate_kappa_at_c κ c‖ : ℂ) := by
  have h := hκ.1 fun i => ((c i).val : ℤ)
  set k := κ fun i => ((c i).val : ℤ) with hk
  have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by
    split_ifs at h
    · have : (k - 1) * (k + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · right; left; linarith
      · right; right; linarith
    · left; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  simp only [evaluate_kappa_at_c, ← hk]
  rcases hk' with h0 | h0 | h0 <;> simp [h0]

theorem kappa_vanishes_at_zero_for_special_n {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    evaluate_kappa_at_c κ 0 = 0 := by
  have h := hκ.1 0
  have hc : ¬ ((6 : ℤ) ∣ ∑ i, (0 : Fin 3 → ℤ) i ∧ (0 : Fin 3 → ℤ) ⬝ᵥ (0 : Fin 3 → ℤ) ≡ 2 * n [ZMOD 48]) := by
    rintro ⟨-, h2⟩
    simp only [zero_dotProduct] at h2
    rcases hn with rfl | rfl | rfl | rfl <;> revert h2 <;> decide
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc)] at h
  have h0 : κ 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  have h1 : (fun _ : Fin 3 => (0 : ℤ)) = 0 := rfl
  simp only [evaluate_kappa_at_c, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rw [h1, h0]
  simp

theorem cauchy_schwarz_complex {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ √(squared_norm_sum_theta_sum_energy_bound u) * √(squared_norm_sum_theta_sum_energy_bound v) := by
  calc ‖star u ⬝ᵥ v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        simp [Pi.star_apply]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem product_bound_from_component_bound {a b : Fin 3 → ℝ} {δ : ℝ} (i : Fin 3) (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hi : a i ≤ δ * b i) : ∏ j, a j ≤ δ * ∏ j, b j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ b (Finset.mem_univ i)]
  have h1 : ∏ j ∈ Finset.univ.erase i, a j ≤ ∏ j ∈ Finset.univ.erase i, b j :=
    Finset.prod_le_prod₀ (fun j _ => ha j) fun j _ => hab j
  have h2 : 0 ≤ ∏ j ∈ Finset.univ.erase i, a j := Finset.prod_nonneg fun j _ => ha j
  calc a i * ∏ j ∈ Finset.univ.erase i, a j ≤ (δ * b i) * ∏ j ∈ Finset.univ.erase i, b j :=
        mul_le_mul hi h1 h2 ((ha i).trans hi)
    _ = _ := by ring

theorem group_action_identity_element (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    weil_tensor_action (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) g φ = φ := by
  funext x
  have h : ∀ y : Fin 3 → ZMod p,
      (∏ i, (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) g (x i) (y i)) = if x = y then 1 else 0 := by
    intro y
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hxy)]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [weil_tensor_action, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem theta_series_norm_lower_bound {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) :
    (1 - 48 ^ 3 * (Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 /
        (Real.exp (-(200 * π * τ.im / p)) / 4))) *
      ∑ c : Fin 3 → ZMod 48, ‖evaluate_kappa_at_c κ c‖ * ∏ i, squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component (c i) τ x) ≤
    ∑ x, ‖theta_series_mod_p (p := p) κ τ x‖ ^ 2 := by
  set t : ZMod 48 → ZMod p → ℂ := fun d x => theta_series_component d τ x with ht
  set s : ZMod 48 → ℝ := fun d => squared_norm_sum_theta_sum_energy_bound (t d) with hs
  set M : ℝ := Real.exp (-(200 * π * τ.im / p)) / 4 with hM
  set δ : ℝ := Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 / M with hδ
  set θ := theta_series_mod_p (p := p) κ τ with hθ
  set S : ℝ := ∑ c : Fin 3 → ZMod 48, ‖evaluate_kappa_at_c κ c‖ * ∏ i, s (c i) with hS
  have hs0 : ∀ d, 0 ≤ s d := fun d => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hMs : ∀ d, M ≤ s d := fun d => theta_energy_lower_bound d τ hy hp
  have omega1_relation : 0 < M := by positivity
  have h_delta_nonneg : 0 ≤ δ := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set D : (Fin 3 → ZMod 48) → (Fin 3 → ZMod 48) → ℂ := fun c c' => ∏ i, star (t (c' i)) ⬝ᵥ t (c i) with hD
  have from_membership : ((∑ x, ‖θ x‖ ^ 2 : ℝ) : ℂ) = ∑ c, ∑ c', evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' * D c c' := by
    have := inner_product_expansion_via_kappa hκ (1 : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) 1 τ
    rw [group_action_identity_element] at this
    simp only [map_one, one_mulVec] at this
    rw [← this]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
    rfl
  have hdiag : ∀ d, star (t d) ⬝ᵥ t d = (s d : ℂ) := fun d => by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', hs, squared_norm_sum_theta_sum_energy_bound, Complex.ofReal_sum,
      Complex.ofReal_pow]
  have hSc : ((S : ℝ) : ℂ) = ∑ c, ∑ c', evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' * (if c = c' then D c c' else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hS, hD, hdiag,
      (kappa_value_norm_is_real hκ _).2, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  have hdiff : ‖((∑ x, ‖θ x‖ ^ 2 : ℝ) : ℂ) - (S : ℂ)‖ ≤ δ * 48 ^ 3 * ∑ c, ‖evaluate_kappa_at_c κ c‖ * ∏ i, √(s (c i)) ^ 2 := by
    rw [from_membership, hSc, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun c _ => (by
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le _ _ : _ ≤ ∑ c', ‖evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' * D c c' -
        evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' * (if c = c' then D c c' else 0)‖)) ?_
    have heq : ∀ c c', ‖evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' * D c c' -
        evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' * (if c = c' then D c c' else 0)‖ =
        ‖evaluate_kappa_at_c κ c‖ * ‖evaluate_kappa_at_c κ c'‖ * (if c = c' then 0 else ‖D c c'‖) := by
      intro c c'
      split_ifs <;> simp
    simp only [heq]
    refine double_sum_bound_by_product (fun c => ‖evaluate_kappa_at_c κ c‖) (fun c => norm_nonneg _) (fun c => (kappa_value_norm_is_real hκ c).1)
      (fun d => √(s d)) _ h_delta_nonneg ?_
    intro c c' _ _
    split_ifs with hcc
    · exact mul_nonneg h_delta_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hcc
    simp only [hD, norm_prod, ← Finset.prod_mul_distrib]
    refine product_bound_from_component_bound i (fun j => norm_nonneg _) (fun j => ?_) ?_
    · exact (cauchy_schwarz_complex _ _).trans (le_of_eq (mul_comm _ _))
    ·
      have h_lift_preserves_pair := cross_term_exponential_bound τ 1 (c i) (c' i) ((p : ℝ) ^ 2 / 2) (by
        intro m m' hm hm' hmm
        have hmm' : (m : ZMod p) = m' := hmm.trans (one_mul _)
        have kernel_nonzero : m ≠ m' := by rintro rfl; exact hi (hm.symm.trans hm')
        have hdvd : (p : ℤ) ∣ m - m' := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hmm', sub_self]
        have hle : (p : ℤ) ≤ |m - m'| := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr kernel_nonzero)) ((dvd_abs _ _).mpr hdvd)
        have hle' : (p : ℝ) ≤ |(m : ℝ) - m'| := by exact_mod_cast hle
        have hsq : (p : ℝ) ^ 2 ≤ ((m : ℝ) - m') ^ 2 := by
          rw [← sq_abs ((m : ℝ) - m')]; exact pow_le_pow_left₀ hp0.le hle' 2
        nlinarith [sq_nonneg ((m : ℝ) + m')])
      have hG := theta_sum_bound (p := p) τ hy
      have h_min_spec : 0 ≤ theta_sum p τ := tsum_nonneg fun m => (Real.exp_pos _).le
      have hmm : M ≤ √(s (c i)) * √(s (c' i)) := by
        rw [← Real.sqrt_mul (hs0 _)]
        exact Real.le_sqrt_of_sq_le (by nlinarith [hMs (c i), hMs (c' i), omega1_relation])
      have h1 : ‖star (t (c' i)) ⬝ᵥ t (c i)‖ ≤ ∑ x : ZMod p, ‖theta_series_component (c i) τ ((1 : ZMod p) * x)‖ * ‖theta_series_component (c' i) τ x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        simp [ht, Pi.star_apply, mul_comm]
      calc ‖star (t (c' i)) ⬝ᵥ t (c i)‖
          ≤ Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * theta_sum p τ ^ 2 := h1.trans h_lift_preserves_pair
        _ ≤ Real.exp (-(π * τ.im * ((p : ℝ) ^ 2 / 2) / (48 * p))) * (40 * p) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_min_spec hG 2) (Real.exp_pos _).le
        _ = δ * M := by rw [hδ]; field_simp
        _ ≤ δ * (√(s (c i)) * √(s (c' i))) := mul_le_mul_of_nonneg_left hmm h_delta_nonneg
  have hsq : ∀ c : Fin 3 → ZMod 48, ∏ i, √(s (c i)) ^ 2 = ∏ i, s (c i) := fun c =>
    Finset.prod_congr rfl fun i _ => Real.sq_sqrt (hs0 _)
  simp only [hsq] at hdiff
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hdiff
  have := (abs_le.mp hdiff).1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => hs0 _)
  nlinarith
private theorem inner_product_bound_lower_triangular {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ)
    {g : SL(2, ZMod p)} (eval_sum_result : g 1 0 = 0) (φ φ' : ZMod p → ℂ) :
    ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ≤ ∑ x, ‖φ (g 0 0 * x)‖ * ‖φ' x‖ := by
  unfold dotProduct
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul, Pi.star_apply, norm_star, lower_triangular_action_preserves_norm hρ eval_sum_result, mul_comm]

private theorem cauchy_schwarz_multiplicative_shift {a : ZMod p} (ha : a ≠ 0) (φ φ' : ZMod p → ℂ) :
    ∑ x, ‖φ (a * x)‖ * ‖φ' x‖ ≤ √(squared_norm_sum_theta_sum_energy_bound φ) * √(squared_norm_sum_theta_sum_energy_bound φ') := by
  have h1 : ∑ x, ‖φ (a * x)‖ ^ 2 = squared_norm_sum_theta_sum_energy_bound φ := by
    unfold squared_norm_sum_theta_sum_energy_bound
    exact Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x => rfl
  rw [← h1]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

private theorem mod48_lift_lower_bound {a : ZMod p} (ha : a ^ 2 = -1) {d d' : ZMod 48} (hd : d ≠ 0) (m m' : ℤ)
    (hm : (m : ZMod 48) = d) (mod_eq_d : (m' : ZMod 48) = d') (hmm : (m : ZMod p) = a * m') :
    (p : ℝ) ≤ (m : ℝ) ^ 2 + (m' : ℝ) ^ 2 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero] at hm
    exact hd hm.symm
  have hdvd : (p : ℤ) ∣ m ^ 2 + m' ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hmm, mul_pow, ha]
    ring
  have hpos : 0 < m ^ 2 + m' ^ 2 := by
    have := pow_pos (abs_pos.mpr hm0) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg m']
  have := Int.le_of_dvd hpos hdvd
  exact_mod_cast this

private theorem product_inequality_fin3 {f g : Fin 3 → ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) {δ : ℝ} (i0 : Fin 3)
    (h0 : f i0 ≤ δ * g i0) : ∏ i, f i ≤ δ * ∏ i, g i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i0)]
  calc f i0 * ∏ i ∈ Finset.univ.erase i0, f i ≤ (δ * g i0) * ∏ i ∈ Finset.univ.erase i0, g i :=
        mul_le_mul h0 (Finset.prod_le_prod₀ (fun i _ => hf i) fun i _ => hfg i)
          (Finset.prod_nonneg fun i _ => hf i) ((hf i0).trans h0)
    _ = δ * (g i0 * ∏ i ∈ Finset.univ.erase i0, g i) := by ring

theorem theta_function_matrix_coefficient_bound {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ) (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (left_kernel_of_one_minus_eps : trace_zero_nonsingular_det J) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) {g : SL(2, ZMod p)} (hg : g ∈ stabilizer_orbit_set J)
    (eval_sum_result : g 1 0 = 0) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ‖star (theta_series_mod_p κ τ) ⬝ᵥ weil_tensor_action ρ g (theta_series_mod_p κ τ)‖ ≤
      48 ^ 3 * (Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 / (Real.exp (-(200 * π * τ.im / p)) / 4)) *
        ∑ c : Fin 3 → ZMod 48, ‖evaluate_kappa_at_c κ c‖ * ∏ i, squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component (c i) τ x) := by
  have ha := upper_triangular_stabilizer_square_is_neg_one left_kernel_of_one_minus_eps hg eval_sum_result h1 h2
  have ha0 : g 0 0 ≠ 0 := by
    intro h
    rw [h] at ha
    have h' : (1 : ZMod p) = 0 := by linear_combination ha
    exact one_ne_zero h'
  set M := Real.exp (-(200 * π * τ.im / p)) / 4 with hM
  have m_pos_x : 0 < M := by positivity
  have hs : ∀ d : ZMod 48, M ≤ squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) :=
    fun d => theta_energy_lower_bound d τ hy hp
  set δ := Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 / M with hδ
  have h_delta_nonneg : 0 ≤ δ := by positivity
  have hG := theta_sum_bound (p := p) τ hy
  have h_min_spec : 0 ≤ theta_sum p τ := tsum_nonneg fun m => (Real.exp_pos _).le
  have h_factorization_6 : ∀ d d' : ZMod 48,
      ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ≤
        √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x)) * √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x)) :=
    fun d d' => (inner_product_bound_lower_triangular hρ eval_sum_result _ _).trans (cauchy_schwarz_multiplicative_shift ha0 _ _)
  have h_forall_y_in_s1 : ∀ d d' : ZMod 48, d ≠ 0 →
      ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ≤
        δ * (√(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x)) *
          √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x))) := by
    intro d d' hd
    refine (inner_product_bound_lower_triangular hρ eval_sum_result _ _).trans ?_
    have h_lift_preserves_pair := cross_term_exponential_bound τ (g 0 0) d d' (p : ℝ) (mod48_lift_lower_bound ha hd)
    have place_log_norm_bound : M ≤ √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x)) *
        √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x)) := by
      rw [← Real.sqrt_mul (m_pos_x.le.trans (hs d))]
      calc M = √(M * M) := (Real.sqrt_mul_self m_pos_x.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul (hs d) (hs d') m_pos_x.le (m_pos_x.le.trans (hs d)))
    calc _ ≤ Real.exp (-(π * τ.im * p / (48 * p))) * theta_sum p τ ^ 2 := h_lift_preserves_pair
      _ ≤ Real.exp (-(π * τ.im * p / (48 * p))) * (40 * p) ^ 2 := by gcongr
      _ = δ * M := by rw [hδ]; field_simp
      _ ≤ _ := by gcongr
  have hsq : ∀ d : ZMod 48, √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x)) ^ 2 =
      squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) :=
    fun d => Real.sq_sqrt (Finset.sum_nonneg fun x _ => by positivity)
  rw [inner_product_expansion_via_kappa hκ ρ g τ]
  calc _ ≤ ∑ c : Fin 3 → ZMod 48, ∑ c' : Fin 3 → ZMod 48, ‖evaluate_kappa_at_c κ c‖ * ‖evaluate_kappa_at_c κ c'‖ *
        ∏ i, ‖star (fun x : ZMod p => theta_series_component (c' i) τ x) ⬝ᵥ
          (ρ g *ᵥ fun x : ZMod p => theta_series_component (c i) τ x)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_))
        rw [norm_mul, norm_mul, norm_prod]
    _ ≤ δ * 48 ^ 3 * ∑ c : Fin 3 → ZMod 48, ‖evaluate_kappa_at_c κ c‖ *
        ∏ i, √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component (c i) τ x)) ^ 2 := by
      refine double_sum_bound_by_product _ (fun c => norm_nonneg _) (fun c => (kappa_value_norm_is_real hκ c).1)
        (fun d => √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x))) _ h_delta_nonneg ?_
      intro c c' hc _
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hc (by rw [kappa_vanishes_at_zero_for_special_n hκ hn, norm_zero])
      obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i, c i ≠ 0 := by
        by_contra h
        exact hc0 (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
      rw [← Finset.prod_mul_distrib]
      exact product_inequality_fin3 (fun i => norm_nonneg _) (fun i => h_factorization_6 _ _) i0 (h_forall_y_in_s1 _ _ kernel_preservation_bounded_height_polynomials_and_eigenform_exi)
    _ = _ := by
      simp only [hsq]
      ring


noncomputable def operator_norm_quantity (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) : ℝ :=
  √(∑ d : ZMod 48, ∑ d' : ZMod 48,
    ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ^ 2 /
      (squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x)))

private theorem norm_sq_nonneg_theta_kernel_operator_norm {ι : Type*} [Fintype ι] (φ : ι → ℂ) : 0 ≤ squared_norm_sum_theta_sum_energy_bound φ :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem operator_norm_sq_expansion (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p)) :
    operator_norm_quantity ρ τ g ^ 2 = ∑ d : ZMod 48, ∑ d' : ZMod 48,
      ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ^ 2 /
        (squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x)) := by
  rw [operator_norm_quantity, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (by positivity) (mul_nonneg (norm_sq_nonneg_theta_kernel_operator_norm _) (norm_sq_nonneg_theta_kernel_operator_norm _))

private theorem operator_norm_sq_upper_bound (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ d d' : ZMod 48,
      ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ^ 2 ≤
        b * (squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x))) :
    operator_norm_quantity ρ τ g ^ 2 ≤ 48 ^ 2 * b := by
  rw [operator_norm_sq_expansion]
  calc _ ≤ ∑ _d : ZMod 48, ∑ zmod_sum_var : ZMod 48, b :=
        Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun d' _ =>
          div_le_of_le_mul₀ (mul_nonneg (norm_sq_nonneg_theta_kernel_operator_norm _) (norm_sq_nonneg_theta_kernel_operator_norm _)) hb (h d d')
    _ = 48 ^ 2 * b := by simp [Finset.sum_const, ZMod.card]; ring

private theorem inner_product_cauchy_schwarz_operator (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (g : SL(2, ZMod p))
    (d d' : ZMod 48) (hd : 0 < squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x))
    (hd' : 0 < squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x)) :
    ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ≤
      operator_norm_quantity ρ τ g * (√(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x)) *
        √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x))) := by
  set F : ZMod 48 → ZMod 48 → ℝ := fun a b =>
    ‖star (fun x : ZMod p => theta_series_component b τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component a τ x)‖ ^ 2 /
      (squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component a τ x) * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component b τ x)) with hF
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b =>
    div_nonneg (by positivity) (mul_nonneg (norm_sq_nonneg_theta_kernel_operator_norm _) (norm_sq_nonneg_theta_kernel_operator_norm _))
  have log_height_bound : F d d' ≤ operator_norm_quantity ρ τ g ^ 2 := by
    rw [operator_norm_sq_expansion]
    calc F d d' ≤ ∑ b, F d b := Finset.single_le_sum (fun b _ => hF0 d b) (Finset.mem_univ d')
      _ ≤ ∑ a, ∑ b, F a b :=
        Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun a _ => Finset.sum_nonneg fun b _ => hF0 a b)
          (Finset.mem_univ d)
  rw [hF] at log_height_bound
  simp only at log_height_bound
  rw [div_le_iff₀ (mul_pos hd hd')] at log_height_bound
  have hε : 0 ≤ operator_norm_quantity ρ τ g := Real.sqrt_nonneg _
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hd'.le]
  exact log_height_bound

theorem theta_function_coefficient_bound_general {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : is_valid_theta_kernel n κ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) (g : SL(2, ZMod p)) :
    ‖star (theta_series_mod_p κ τ) ⬝ᵥ weil_tensor_action ρ g (theta_series_mod_p κ τ)‖ ≤
      operator_norm_quantity ρ τ g ^ 3 * 48 ^ 3 *
        ∑ c : Fin 3 → ZMod 48, ‖evaluate_kappa_at_c κ c‖ * ∏ i, squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component (c i) τ x) := by
  have hpos : ∀ d : ZMod 48, 0 < squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) := fun d =>
    lt_of_lt_of_le (by positivity) (theta_energy_lower_bound d τ hy hp)
  have hε : 0 ≤ operator_norm_quantity ρ τ g := Real.sqrt_nonneg _
  rw [inner_product_expansion_via_kappa hκ ρ g τ]
  set E : ZMod 48 → ZMod 48 → ℂ := fun a b =>
    star (fun x : ZMod p => theta_series_component b τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component a τ x) with hE
  set m : ZMod 48 → ℝ := fun d => √(squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x)) with hm
  have key := double_sum_bound_by_product (fun c => ‖evaluate_kappa_at_c κ c‖) (fun c => norm_nonneg _)
    (fun c => (kappa_value_norm_is_real hκ c).1) m
    (fun c c' => ∏ i, ‖E (c i) (c' i)‖) (pow_nonneg hε 3) (by
      intro c c' _ _
      calc ∏ i, ‖E (c i) (c' i)‖ ≤ ∏ i, (operator_norm_quantity ρ τ g * (m (c i) * m (c' i))) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
              (fun i _ => inner_product_cauchy_schwarz_operator ρ τ g (c i) (c' i) (hpos _) (hpos _))
        _ = operator_norm_quantity ρ τ g ^ 3 * ((∏ i, m (c i)) * ∏ i, m (c' i)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin])
  calc ‖∑ c, ∑ c', evaluate_kappa_at_c κ c * evaluate_kappa_at_c κ c' * ∏ i, E (c i) (c' i)‖
      ≤ ∑ c, ∑ c', ‖evaluate_kappa_at_c κ c‖ * ‖evaluate_kappa_at_c κ c'‖ * ∏ i, ‖E (c i) (c' i)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)))
        rw [norm_mul, norm_mul, norm_prod]
    _ ≤ operator_norm_quantity ρ τ g ^ 3 * 48 ^ 3 * ∑ c, ‖evaluate_kappa_at_c κ c‖ * ∏ i, m (c i) ^ 2 := key
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hm]
        exact Real.sq_sqrt (hpos _).le

theorem operator_norm_bound_nonzero_lower_entry (hU : theta_sum_and_bilinear_bound) (hp : security_parameter_bound ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    {g : SL(2, ZMod p)} (eval_sum_result : g 1 0 ≠ 0) :
    operator_norm_quantity ρ τ g ^ 2 ≤ 48 ^ 2 * (10 ^ 4 * (1 + √(p / τ.im)) ^ 2 / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine operator_norm_sq_upper_bound ρ τ g (by positivity) fun d d' => ?_
  have h1 := (hU p d τ hp hτ).1
  have h2 := (hU p d' τ hp hτ).1
  have psi_single_dot_v_eq_psi_v := upper_triangular_inner_product_bound hρ eval_sum_result (fun x : ZMod p => theta_series_component d τ x) (fun x : ZMod p => theta_series_component d' τ x)
  set a := ∑ x : ZMod p, ‖theta_series_component d τ x‖
  set b := ∑ x : ZMod p, ‖theta_series_component d' τ x‖
  set u := 1 + √(p / τ.im)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : ‖star (fun x : ZMod p => theta_series_component d' τ x) ⬝ᵥ (ρ g *ᵥ fun x : ZMod p => theta_series_component d τ x)‖ ^ 2 ≤
      a ^ 2 * b ^ 2 / p := by
    calc _ ≤ (a * b / √p) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) psi_single_dot_v_eq_psi_v 2
      _ = a ^ 2 * b ^ 2 / p := by rw [div_pow, Real.sq_sqrt hp0.le]; ring
  have hs1 : a ^ 2 ≤ 100 * u * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x) := h1
  have pfaffian_as_determinant_of_submatrix : b ^ 2 ≤ 100 * u * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x) := h2
  have hu : 0 ≤ u := by positivity
  calc _ ≤ a ^ 2 * b ^ 2 / p := hsq
    _ ≤ (100 * u * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d τ x)) *
          (100 * u * squared_norm_sum_theta_sum_energy_bound (fun x : ZMod p => theta_series_component d' τ x)) / p := by
        gcongr
        · exact mul_nonneg (by positivity) (norm_sq_nonneg_theta_kernel_operator_norm _)
    _ = _ := by ring

theorem operator_norm_bound_small_im (hW : spectral_norm_inequality) (hU : theta_sum_and_bilinear_bound) (hp : security_parameter_bound ≤ p)
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : is_valid_weil_representation ρ) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hy' : τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ)) (g : SL(2, ZMod p)) :
    operator_norm_quantity ρ τ g ^ 2 ≤ 48 ^ 2 * ((2 * (p : ℝ) ^ 2 / (p : ℝ) ^ 9 +
      ((quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).filter
          fun v => g.1 *ᵥ v ∈ quadratic_residue_pairs p ⌊Real.log p * √(p / τ.im)⌋₊ ⌊100 * Real.log p * √(p * τ.im)⌋₊).card) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine operator_norm_sq_upper_bound ρ τ g (by positivity) fun d d' => ?_
  have h := cusp_form_inner_product_bound hW hU hp hρ hτ hy' d d' g
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  linarith


end theta_kernel_operator_norm

end theta_energy_estimates

end valuation_height_bounds_4
