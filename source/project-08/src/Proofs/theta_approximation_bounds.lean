module

public import Proofs.theta_orthogonality_bounds
import Proofs.gauss_sum_order_bounds
import Proofs.gaussian_sum_estimates

@[expose] public section

namespace valuation_height_bounds_4

open Real UpperHalfPlane Finset gaussian_sum_estimates

private lemma exp_norm_formula {p : ℕ} (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      rexp (-(π * τ.im / (24 * p)) * m ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have : (2 * π * Complex.I * τ * m ^ 2 / (48 * p) : ℂ) =
      ((2 * π * m ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma Lp_has_measurable_rep {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p) (d : ZMod 48)
    (x : ZMod p) : ∃ r : ℤ, (r : ZMod 48) = d ∧ (r : ZMod p) = x ∧ |r| ≤ 24 * p := by
  have : NeZero (48 * p) := ⟨by positivity⟩
  set z := (ZMod.chineseRemainder hcop).symm (d, x)
  refine ⟨z.valMinAbs, ?_⟩
  have h := map_intCast (ZMod.chineseRemainder hcop) z.valMinAbs
  rw [ZMod.coe_valMinAbs, RingEquiv.apply_symm_apply] at h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg Prod.fst h
    simpa using this.symm
  · have := congrArg Prod.snd h
    simpa using this.symm
  · have := ZMod.natAbs_valMinAbs_le z
    have h_four_le_b_pow : 48 * p / 2 = 24 * p := by omega
    rw [h_four_le_b_pow] at this
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this

private lemma congruence_implies_divisibility {p : ℕ} (hcop : Nat.Coprime 48 p) {k m : ℤ}
    (h_four_le_b_pow : (k : ZMod 48) = m) (hp : (k : ZMod p) = m) : (48 * p : ℤ) ∣ m - k := by
  have a := (ZMod.intCast_eq_intCast_iff_dvd_sub k m 48).1 h_four_le_b_pow
  have b := (ZMod.intCast_eq_intCast_iff_dvd_sub k m p).1 hp
  have hc : IsCoprime (48 : ℤ) (p : ℤ) := by
    rw [show (48 : ℤ) = ((48 : ℕ) : ℤ) by norm_num]
    exact Nat.isCoprime_iff_coprime.2 hcop
  exact_mod_cast hc.mul_dvd (by exact_mod_cast a) b

private lemma theta_approximation_bound {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p)
    (c : ZMod 48) (τ : ℍ) (hy : 1 ≤ τ.im) (x : ZMod p) (m : ℤ) (h_m_eq_c : (m : ZMod 48) = c)
    (hmp : (m : ZMod p) = x) (hm : |m| ≤ 24 * p) :
    ‖theta_series_component c τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤
      3 * rexp (-(12 * π * p * τ.im)) := by
  set β := π * τ.im / (24 * p) with h_degree_bound_19
  have h_has_fderiv_2 : (0 : ℝ) < p := by exact_mod_cast hp
  have hβ : 0 < β := by positivity
  set e : ℤ → ℂ := fun k => Complex.exp (2 * π * Complex.I * τ * k ^ 2 / (48 * p)) with he
  set f : ℤ → ℂ := fun k => if (k : ZMod 48) = c ∧ (k : ZMod p) = x then e k else 0 with hf
  have hu : theta_series_component c τ x = ∑' k, f k := rfl
  have kernel_nonzero : ∀ k, ‖e k‖ = rexp (-β * k ^ 2) := fun k => exp_norm_formula τ k
  set ρ := rexp (-β)
  have rho_cont_diff : ρ < 1 := by
    have := Real.exp_lt_exp.2 (show -β < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hD : Summable (fun k : ℤ => ρ ^ k.natAbs) := (summable_nat_abs_power (by positivity) rho_cont_diff).summable
  have bilinear_form_neg_left : ∀ k, ‖f k‖ ≤ ρ ^ k.natAbs := by
    intro k
    simp only [hf]
    split_ifs
    · rw [kernel_nonzero]; exact gaussian_exponential_bound hβ.le k
    · simp only [norm_zero]; positivity
  have bilinear_form_sub_left : Summable f := Summable.of_norm_bounded hD bilinear_form_neg_left
  have hfm : f m = e m := by simp [hf, h_m_eq_c, hmp]
  rw [hu, bilinear_form_sub_left.tsum_eq_add_tsum_ite m, hfm, add_sub_cancel_left]
  set r := rexp (-(π * τ.im / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have norm_inv_two_real_le_one : r ≤ 1 / 2 := by
    have h1 : π / 2 + 1 ≤ rexp (π / 2) := by have := Real.add_one_le_exp (π / 2); linarith
    have h2 : rexp (π * τ.im / 2) ≥ rexp (π / 2) := by
      apply Real.exp_le_exp.2; nlinarith [Real.pi_pos]
    have h3 : r * rexp (π * τ.im / 2) = 1 := by
      simp only [r]; rw [← Real.exp_add]; simp
    have := Real.pi_gt_three
    nlinarith [Real.exp_pos (π * τ.im / 2)]
  have hg : ∀ k : ℤ, ‖if k = m then (0 : ℂ) else f k‖ ≤ r ^ (24 * p) * r ^ k.natAbs := by
    intro k
    split_ifs with final_assembly_result
    · simp only [norm_zero]; positivity
    simp only [hf]
    split_ifs with hk
    · rw [kernel_nonzero]
      obtain ⟨hkp_witness, hkp⟩ := hk
      have hdvd := congruence_implies_divisibility hcop (k := k) (m := m) (by rw [hkp_witness, h_m_eq_c]) (by rw [hkp, hmp])
      obtain ⟨j, hj⟩ := hdvd
      have hj0 : j ≠ 0 := by rintro rfl; apply final_assembly_result; linarith
      have h_lower_bound : (24 * p : ℤ) ≤ |k| := by
        rcases abs_le.1 hm with ⟨hm1, exponential_inverse_for_level_two⟩
        rcases lt_or_gt_of_ne hj0 with h | h
        · have : j ≤ -1 := by omega
          have : (48 * p : ℤ) * j ≤ -(48 * p) := by nlinarith
          rw [abs_of_pos (by nlinarith)]; linarith
        · have : (48 * p : ℤ) * j ≥ 48 * p := by nlinarith
          rw [abs_of_neg (by nlinarith)]; linarith
      have k_lower_bound : (24 * p : ℝ) ≤ |(k : ℝ)| := by
        have : ((24 * p : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h_lower_bound
        push_cast at this; exact this
      rw [← pow_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have h4 : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      push_cast
      rw [h4, h2, h_degree_bound_19]
      have hy0 : 0 < τ.im := by linarith
      set t := |(k : ℝ)|
      have key : 12 * (p : ℝ) * (24 * p + t) ≤ t ^ 2 := by nlinarith
      have hc : 0 < π * τ.im / (24 * p) := by positivity
      calc -(π * τ.im / (24 * ↑p)) * t ^ 2
          ≤ -(π * τ.im / (24 * ↑p)) * (12 * p * (24 * p + t)) := by nlinarith
        _ = (24 * ↑p + t) * -(π * τ.im / 2) := by field_simp; ring
    · simp only [norm_zero]; positivity
  have hr1 : r < 1 := by linarith
  have hsum := (summable_nat_abs_power hr0 hr1).mul_left (r ^ (24 * p))
  have hgs : Summable (fun k : ℤ => ‖if k = m then (0 : ℂ) else f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hsum.summable
  have h3 : (1 - r)⁻¹ + r * (1 - r)⁻¹ ≤ 3 := by
    have h1r : 0 < 1 - r := by linarith
    rw [show (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) by ring, div_le_iff₀ h1r]
    linarith
  calc ‖∑' k, (if k = m then (0 : ℂ) else f k)‖
      ≤ ∑' k, ‖if k = m then (0 : ℂ) else f k‖ := norm_tsum_le_tsum_norm hgs
    _ ≤ ∑' k : ℤ, r ^ (24 * p) * r ^ k.natAbs := Summable.tsum_le_tsum hg hgs hsum.summable
    _ = r ^ (24 * p) * ((1 - r)⁻¹ + r * (1 - r)⁻¹) := hsum.tsum_eq
    _ ≤ r ^ (24 * p) * 3 := by gcongr
    _ = 3 * rexp (-(12 * π * p * τ.im)) := by
      rw [mul_comm, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

private def iterated_power_of_two_valuation_height_bounds_5 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma iterated_power_of_two_lower_bound_valuation_height_bounds_5_2 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ iterated_power_of_two_valuation_height_bounds_5 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private lemma security_parameter_bound_equals_iterated_power : security_parameter_bound = iterated_power_of_two_valuation_height_bounds_5 160 := rfl

private lemma big_const_lower_bound : 2 ^ 200 ≤ security_parameter_bound :=
  security_parameter_bound_equals_iterated_power ▸ iterated_power_of_two_lower_bound_valuation_height_bounds_5_2 160 (by norm_num)

private lemma sum_of_norms_squared_lower_bound {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ} (J K : ℕ)
    (hJK : 48 * J ≤ K) (h_eta : K < p) (hβ : 0 ≤ β) (preimage_elem : β * (K : ℝ) ^ 2 ≤ 1) (hT : T ≤ 1 / 100)
    (ideal_restriction_norm_bound : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖theta_series_component d τ x‖) :
    (J : ℝ) / 9 ≤ ∑ x : ZMod p, ‖theta_series_component d τ x‖ ^ 2 := by
  set g : ℕ → ZMod p := fun j => ((d.val + 48 * j : ℕ) : ZMod p)
  have h_forall_k_j : d.val < 48 := ZMod.val_lt d
  have h_m_le_j : ∀ j ∈ range J, d.val + 48 * j < K := by
    intro j hj; rw [mem_range] at hj; omega
  have hinj : Set.InjOn g (range J) := by
    intro i hi j hj hij
    simp only [g] at hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij
    have hi' := h_m_le_j i hi
    have hj' := h_m_le_j j hj
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    omega
  have h_four_le_b_pow : ((48 : ℕ) : ZMod 48) = 0 := ZMod.natCast_self 48
  have log_height_bound : ∀ j ∈ range J, (1 : ℝ) / 9 ≤ ‖theta_series_component d τ (g j)‖ ^ 2 := by
    intro j hj
    have hlt := h_m_le_j j hj
    have mod_48_congruence : (((d.val + 48 * j : ℕ) : ℤ) : ZMod 48) = d := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h_four_le_b_pow, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hcp : (((d.val + 48 * j : ℕ) : ℤ) : ZMod p) = g j := by
      rw [Int.cast_natCast]
    have habs : |((d.val + 48 * j : ℕ) : ℤ)| ≤ 24 * p := by
      rw [abs_of_nonneg (by positivity)]
      have : d.val + 48 * j ≤ 24 * p := by omega
      exact_mod_cast this
    have h1 := ideal_restriction_norm_bound (g j) _ mod_48_congruence hcp habs
    have h2 : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ≤ K := by
        rw [Int.cast_natCast]; exact_mod_cast hlt.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have h3 : -1 ≤ -β * ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 := by nlinarith
    have h4 := Real.exp_le_exp.2 h3
    have h5 := Real.exp_neg_one_gt_d9
    have reduction_coordinate_height_dichotomy : (1 : ℝ) / 3 ≤ ‖theta_series_component d τ (g j)‖ := by linarith
    nlinarith
  calc (J : ℝ) / 9 = ∑ j ∈ range J, (1 : ℝ) / 9 := by simp; ring
    _ ≤ ∑ j ∈ range J, ‖theta_series_component d τ (g j)‖ ^ 2 := sum_le_sum log_height_bound
    _ = ∑ x ∈ (range J).image g, ‖theta_series_component d τ x‖ ^ 2 :=
        (sum_image (f := fun x => ‖theta_series_component d τ x‖ ^ 2) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

private lemma sum_of_norms_squared_exp_lower_bound {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ}
    (p_lower_bound : 48 ≤ p) (hβ : 0 ≤ β) (hT : T ≤ rexp (-(2209 * β)) / 2)
    (ideal_restriction_norm_bound : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖theta_series_component d τ x‖) :
    (rexp (-(2209 * β)) / 2) ^ 2 ≤ ∑ x : ZMod p, ‖theta_series_component d τ x‖ ^ 2 := by
  have h_forall_k_j := ZMod.val_lt d
  have habs : |((d.val : ℕ) : ℤ)| ≤ 24 * p := by
    rw [abs_of_nonneg (by positivity)]
    have : d.val ≤ 24 * p := by omega
    exact_mod_cast this
  have h1 := ideal_restriction_norm_bound ((d.val : ℕ) : ZMod p) ((d.val : ℕ) : ℤ)
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]) (by rw [Int.cast_natCast]) habs
  have h2 : rexp (-(2209 * β)) ≤ rexp (-β * (((d.val : ℕ) : ℤ) : ℝ) ^ 2) := by
    apply Real.exp_le_exp.2
    have iterate_succ_eq : (((d.val : ℕ) : ℤ) : ℝ) ≤ 47 := by
      rw [Int.cast_natCast]; exact_mod_cast (by omega : d.val ≤ 47)
    have h0 : (0 : ℝ) ≤ (((d.val : ℕ) : ℤ) : ℝ) := by positivity
    have hsq : (((d.val : ℕ) : ℤ) : ℝ) ^ 2 ≤ 2209 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hβ]
  have h_e_eq_zero : 0 ≤ rexp (-(2209 * β)) / 2 := by positivity
  have h3 : rexp (-(2209 * β)) / 2 ≤ ‖theta_series_component d τ ((d.val : ℕ) : ZMod p)‖ := by linarith
  calc (rexp (-(2209 * β)) / 2) ^ 2 ≤ ‖theta_series_component d τ ((d.val : ℕ) : ZMod p)‖ ^ 2 :=
        pow_le_pow_left₀ h_e_eq_zero h3 2
    _ ≤ _ := single_le_sum (f := fun x => ‖theta_series_component d τ x‖ ^ 2) (fun _ _ => by positivity)
        (mem_univ _)

theorem theta_torsion_shift_bound_instance : theta_torsion_shift_bound := by
  intro p _ τ a hp _ hyL imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer hn c c' hc
  have one_le_x_pow : 2 ^ 200 ≤ p := big_const_lower_bound.trans hp
  clear hp
  have p_lower_bound : 48 < p := lt_of_lt_of_le (by norm_num) one_le_x_pow
  have hpp : p.Prime := Fact.out
  have hcop : Nat.Coprime 48 p := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  obtain ⟨sixteen_le_s, h_sqrt_bound, h_sqrt_bound_3⟩ := iterated_sqrt_bounds_large_p p one_le_x_pow
  set S := Nat.sqrt (Nat.sqrt p) / 2
  have h_has_fderiv_2 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast one_le_x_pow
  have hp0 : (0 : ℝ) < p := by linarith [pow_pos (two_pos : (0 : ℝ) < 2) 200]
  have hp1 : (1 : ℝ) ≤ p := by linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := 200)]
  have ten_pow_le_p : (10 : ℝ) ^ 6 ≤ p := le_trans (by norm_num) h_has_fderiv_2
  set L := Real.log p with hessian_def
  have hL : 138 ≤ L := by
    have h1 : Real.log ((2 : ℝ) ^ 200) ≤ L := Real.log_le_log (by positivity) h_has_fderiv_2
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hLp : L ≤ p := by have := Real.log_le_sub_one_of_pos hp0; linarith
  have l_pos : 0 < L := by linarith
  set y := τ.im with h_y_def_2
  have h_pow_le_10 : (138 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
  have hy1 : 1 ≤ y := le_trans (by norm_num) (h_pow_le_10.trans hyL)
  have h_s4_bound : 16 * (S : ℝ) ^ 4 ≤ p := by exact_mod_cast sixteen_le_s
  have h_p_lt : (p : ℝ) < 256 * (S : ℝ) ^ 4 := by exact_mod_cast h_sqrt_bound
  have hSR : (10 : ℝ) ^ 14 ≤ S := by exact_mod_cast h_sqrt_bound_3
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) h_sqrt_bound_3
  set β := π * y / (24 * p) with h_degree_bound_19
  have hβ : 0 < β := by positivity
  set T := 3 * rexp (-(12 * π * p * y)) with ht_def
  have hT' : T ≤ 18 / (p : ℝ) ^ 3 * rexp (-(π * y)) := gaussian_rel_value_exp_bound hp1 hy1
  have valuation_subring_integral_2 : 0 ≤ T := by positivity
  have rexp_neg_pi_y_le_one : rexp (-(π * y)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := Real.pi_pos; nlinarith
  have hTs := small_T_bounds ten_pow_le_p rexp_neg_pi_y_le_one valuation_subring_integral_2 hT'
  have hrep : ∀ (d : ZMod 48) (x : ZMod p), ∃ r : ℤ,
      (r : ZMod 48) = d ∧ (r : ZMod p) = x ∧ |r| ≤ 24 * p :=
    fun d x => Lp_has_measurable_rep hcop (by omega) d x
  choose rep h_rep_2 rep_witness h_rep_3 using hrep
  have hsub : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p →
        ‖theta_series_component d τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤ T :=
    fun d x m h1 h2 h3 => theta_approximation_bound hcop (by omega) d τ hy1 x m h1 h2 h3
  have bound_monotone_exponent : ∀ (d : ZMod 48) (x : ZMod p),
      ‖theta_series_component d τ x‖ ≤ rexp (-β * (rep d x : ℝ) ^ 2) + T := by
    intro d x
    have h1 := hsub d x (rep d x) (h_rep_2 d x) (rep_witness d x) (h_rep_3 d x)
    have h2 := norm_sub_norm_le (theta_series_component d τ x)
      (Complex.exp (2 * π * Complex.I * τ * (rep d x : ℤ) ^ 2 / (48 * p)))
    rw [exp_norm_formula] at h2
    linarith
  have ideal_restriction_norm_bound : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p → rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖theta_series_component d τ x‖ := by
    intro d x m h1 h2 h3
    have h4 := hsub d x m h1 h2 h3
    have h5 := norm_sub_norm_le (Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)))
      (theta_series_component d τ x)
    rw [exp_norm_formula, norm_sub_rev] at h5
    linarith
  have h_j_bound_2 : ∀ d : ℤ, |d| < S → 16 * d ^ 4 ≤ p := by
    intro d hd
    have h1 : |d| ^ 4 ≤ (S : ℤ) ^ 4 := pow_le_pow_left₀ (abs_nonneg d) hd.le 4
    rw [Even.pow_abs (by decide)] at h1
    have h2 : 16 * (S : ℤ) ^ 4 ≤ p := by exact_mod_cast sixteen_le_s
    linarith
  set m : ZMod p → ℤ := fun x => rep c (a * x) with h_m_def
  set m' : ZMod p → ℤ := fun x => rep c' x with def_m_eq
  have h_lift_preserves_pair : ∀ x, ((m x : ℤ) : ZMod p) = a * (m' x : ℤ) := by
    intro x; simp only [h_m_def, def_m_eq, rep_witness]
  have hsep : ∀ x ∈ (univ : Finset (ZMod p)), ∀ x' ∈ (univ : Finset (ZMod p)),
      |m x - m x'| < S → |m' x - m' x'| < S → x = x' := by
    intro x _ x' _ h1 h2
    have hd : (((m x - m x' : ℤ)) : ZMod p) = a * ((m' x - m' x' : ℤ) : ZMod p) := by
      push_cast; rw [h_lift_preserves_pair x, h_lift_preserves_pair x']; ring
    obtain ⟨-, h⟩ := small_rep_of_low_order_element_is_zero p a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer hn _ _ hd
      (h_j_bound_2 _ h1) (h_j_bound_2 _ h2)
    have : m' x = m' x' := by linarith
    rw [← rep_witness c' x, ← rep_witness c' x']
    exact congrArg (fun r : ℤ => (r : ZMod p)) this
  have h_integrable_4 : ∀ x, (S : ℝ) ^ 2 ≤ (m x : ℝ) ^ 2 + (m' x : ℝ) ^ 2 := by
    intro x
    have : (S : ℤ) ^ 2 ≤ (m x) ^ 2 + (m' x) ^ 2 := by
      by_contra hcon
      replace hcon := not_le.1 hcon
      have h1 : |m x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m' x)]) (by positivity)
      have h2 : |m' x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m x)]) (by positivity)
      obtain ⟨h3, -⟩ := small_rep_of_low_order_element_is_zero p a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer hn _ _ (h_lift_preserves_pair x)
        (h_j_bound_2 _ h1) (h_j_bound_2 _ h2)
      apply hc
      rw [← h_rep_2 c (a * x)]
      have : rep c (a * x) = 0 := h3
      rw [this, Int.cast_zero]
    exact_mod_cast this
  have hN : ∀ x ∈ (univ : Finset (ZMod p)), (m x).natAbs ≤ 24 * p ∧ (m' x).natAbs ≤ 24 * p := by
    intro x _
    constructor
    · have := h_rep_3 c (a * x); rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    · have := h_rep_3 c' x; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have house_degree_bound := separated_pair_gaussian_exponential_bound univ m m' hS0 hβ (24 * p) hN hsep (fun x _ => h_integrable_4 x)
  have hv1 : ∀ r : ℤ, rexp (-β * (r : ℝ) ^ 2) ≤ 1 := fun r => by
    rw [Real.exp_le_one_iff]; have := sq_nonneg (r : ℝ); nlinarith
  have h_vanishes_2 : ∑ x : ZMod p, ‖theta_series_component c τ (a * x)‖ * ‖theta_series_component c' τ x‖ ≤
      ∑ x : ZMod p, rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * p * T := by
    have h : ∀ x : ZMod p, ‖theta_series_component c τ (a * x)‖ * ‖theta_series_component c' τ x‖ ≤
        rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T := by
      intro x
      have h1 := bound_monotone_exponent c (a * x)
      have h2 := bound_monotone_exponent c' x
      have e1 := hv1 (m x)
      have e2 := hv1 (m' x)
      have p1 := Real.exp_pos (-β * (m x : ℝ) ^ 2)
      have p2 := Real.exp_pos (-β * (m' x : ℝ) ^ 2)
      have analytic_approx := hTs.2
      calc ‖theta_series_component c τ (a * x)‖ * ‖theta_series_component c' τ x‖
          ≤ (rexp (-β * (m x : ℝ) ^ 2) + T) * (rexp (-β * (m' x : ℝ) ^ 2) + T) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith
    calc _ ≤ ∑ x : ZMod p, (rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T) :=
          sum_le_sum fun x _ => h x
      _ = _ := by
          simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have h_beta_eq : β * (24 * p) = π * y := by rw [h_degree_bound_19]; field_simp
  have h_u_pos : (0 : ℝ) < S := by exact_mod_cast hS0
  rcases le_or_gt β (1 / 10 ^ 4) with support_subset_s | h_bound_21
  · obtain ⟨r, hr0, h_sum_eq_7⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = β :=
      ⟨√β, Real.sqrt_pos.2 hβ, Real.sq_sqrt hβ.le⟩
    have hr : r ≤ 1 / 100 := by
      by_contra h
      have h1 : (1 / 100 : ℝ) ^ 2 < r ^ 2 := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) two_ne_zero
      norm_num at h1 support_subset_s
      linarith
    have h_inv_in_w : 100 ≤ r⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hr0]; norm_num; linarith
    set K := ⌊r⁻¹⌋₊
    have hK1 : (K : ℝ) ≤ r⁻¹ := Nat.floor_le (by positivity)
    have hK2 : r⁻¹ - 1 < K := Nat.sub_one_lt_floor _
    set J := K / 48
    have hJK : 48 * J ≤ K := Nat.mul_div_le K 48
    have left_kernel_of_one_minus_eps : r⁻¹ / 96 ≤ (J : ℝ) := by
      have h1 : K < 48 * (J + 1) := by omega
      have h2 : (K : ℝ) < 48 * ((J : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have h_r_le_r_prime : r⁻¹ ≤ r⁻¹ ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    have beta_is_root : β * r⁻¹ ^ 2 = 1 := by rw [← h_sum_eq_7]; field_simp
    have preimage_elem : β * (K : ℝ) ^ 2 ≤ 1 := by
      have : (K : ℝ) ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
      calc β * (K : ℝ) ^ 2 ≤ β * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left this hβ.le
        _ = 1 := beta_is_root
    have h_eta : K < p := by
      have h_pow_eq_k : (8 : ℝ) ≤ y := le_trans (by norm_num) (h_pow_le_10.trans hyL)
      have h1 : (K : ℝ) * β ≤ 1 := by
        calc (K : ℝ) * β ≤ r⁻¹ ^ 2 * β := mul_le_mul_of_nonneg_right (hK1.trans h_r_le_r_prime) hβ.le
          _ = 1 := by rw [mul_comm]; exact beta_is_root
      have h2 : 1 < (p : ℝ) * β := by
        have h4 := mul_lt_mul_of_pos_right Real.pi_gt_three (by linarith : (0 : ℝ) < y)
        have h5 : β * (24 * p) = 24 * ((p : ℝ) * β) := by ring
        linarith
      have h3 : (K : ℝ) < p := lt_of_mul_lt_mul_right (by linarith) hβ.le
      exact_mod_cast h3
    have hnum := main_estimate_combined ten_pow_le_p hL hLp hyL h_beta_eq hr0 h_sum_eq_7 hr h_u_pos h_p_lt house_degree_bound valuation_subring_integral_2
      hTs.1 left_kernel_of_one_minus_eps
    exact product_bound_via_sqrt l_pos (by positivity)
      (sum_of_norms_squared_lower_bound c τ J K hJK h_eta hβ.le preimage_elem hTs.2 (ideal_restriction_norm_bound c))
      (sum_of_norms_squared_lower_bound c' τ J K hJK h_eta hβ.le preimage_elem hTs.2 (ideal_restriction_norm_bound c'))
      ((mul_le_mul_of_nonneg_right h_vanishes_2 l_pos.le).trans hnum)
  · obtain ⟨hfin, h_21⟩ :=
      main_estimate_with_exponential_decay ten_pow_le_p (by linarith) hLp h_beta_eq h_bound_21 hSR h_p_lt house_degree_bound valuation_subring_integral_2 hT'
    exact product_bound_via_sqrt l_pos (by positivity)
      (sum_of_norms_squared_exp_lower_bound c τ p_lower_bound.le hβ.le h_21 (ideal_restriction_norm_bound c))
      (sum_of_norms_squared_exp_lower_bound c' τ p_lower_bound.le hβ.le h_21 (ideal_restriction_norm_bound c'))
      ((mul_le_mul_of_nonneg_right h_vanishes_2 l_pos.le).trans hfin)

end valuation_height_bounds_4
