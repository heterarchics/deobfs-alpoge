import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K.direct_sum_decomposition
open Complex Metric Finset Function
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : (ι → ℂ) → ℂ} {G : ℂ → ℂ} {ρ S C c δ : ℝ} {w : ι → ℂ} {q x : ℂ} {m ν : ℕ}

theorem product_update_split (h : w ∈ closedBall 0 ρ) (j : ι) (k : q ∈ closedBall 0 ρ) : update w j q ∈ closedBall 0 ρ := by
  rw [mem_closedBall_zero_iff] at *
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun i => ?_
  rw [update_apply]
  split_ifs
  exacts [k, (norm_le_pi_norm w i).trans h]
theorem rescaled_function (d : DifferentiableOn ℂ F (closedBall 0 ρ)) (h : w ∈ closedBall 0 ρ) (j : ι) :
    DifferentiableOn ℂ (fun z => F (update w j z)) (closedBall 0 ρ) :=
  d.comp (fun z _ => (hasDerivAt_update w j z).differentiableAt.differentiableWithinAt) fun _ k => product_update_split h j k
theorem update_is_differentiable (j : ι) (q : ℂ) : Differentiable ℂ fun w : ι → ℂ => update w j q := differentiable_pi.2 fun i => by
  simp only [update_apply]
  split_ifs
  exacts [differentiable_const _, differentiable_apply i]
theorem differentiable_division_by_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {s : Set E} (h : DifferentiableOn ℂ f s) (c : ℂ) :
    DifferentiableOn ℂ (fun w => f w / c) s := by simpa only [div_eq_mul_inv] using h.mul_const c⁻¹
theorem imaginary_axis_bound (r : 0 < ρ) (d : DifferentiableOn ℂ F (closedBall 0 ρ)) (h : ∀ w, (∀ j, ‖w j‖ = ρ) → ‖F w‖ ≤ S) :
    ∀ w ∈ closedBall 0 ρ, ‖F w‖ ≤ S := by
  have key : ∀ s : Finset ι, ∀ w ∈ closedBall 0 ρ, (∀ j ∉ s, ‖w j‖ = ρ) → ‖F w‖ ≤ S := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun w _ e => h w fun j => e j (notMem_empty j)
    | insert j s n ih =>
      intro w k e
      have c := closure_ball (0 : ℂ) r.ne'
      have := norm_le_of_forall_mem_frontier_norm_le (f := fun z => F (update w j z)) isBounded_ball
        (DifferentiableOn.diffContOnCl (c.symm ▸ rescaled_function d k j)) (C := S) (fun z u => by
          rw [frontier_ball _ r.ne'] at u
          refine ih _ (product_update_split k j (sphere_subset_closedBall u)) fun i hi => ?_
          rw [update_apply]
          split_ifs with a
          exacts [mem_sphere_zero_iff_norm.1 u, e i (by simp [a, hi])]) (z := w j)
        (c.symm ▸ mem_closedBall_zero_iff.2 ((norm_le_pi_norm w j).trans (mem_closedBall_zero_iff.1 k)))
      rwa [update_eq_self] at this
  exact fun w k => key univ w k fun j n => absurd (mem_univ j) n

def compose_single (G : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n G 0 / n.factorial
def epsilon_M (m : ℕ) : ℂ := exp (2 * Real.pi * I / m)
def basis_product (m ν : ℕ) (G : ℂ → ℂ) (q : ℂ) : ℂ := (∑ b ∈ range m, epsilon_M m ^ (b * (m - ν)) * G (epsilon_M m ^ b * q)) / m
theorem root_of_unity_unit_norm_taylor_fourier_coordinate_update (h : ν < m) (k : ℕ) : ‖epsilon_M m ^ k‖ = 1 := by
  rw [norm_pow, epsilon_M, (isPrimitiveRoot_exp m (by omega)).norm'_eq_one (by omega), one_pow]
theorem computable_list_tail {u : ℕ → ℂ} (C1 : 1 ≤ C) (r : 1 + 1 / C ≤ ρ) (c0 : 0 ≤ c) (h : HasSum u x) (N : ℕ)
    (b : ∀ n, N ≤ n → ‖u n‖ ≤ c * ρ⁻¹ ^ n) : N * ‖x - ∑ n ∈ range N, u n‖ ≤ c * (2 * C ^ 2) := by
  have p : 0 < 1 / C := by positivity
  have e : C * (1 / C) = 1 := by field_simp
  have r1 : 1 < ρ := by linarith
  have i_two_ge_one := inv_lt_one_of_one_lt₀ r1
  have k := ((hasSum_nat_add_iff' N).2 h).norm_le_of_bounded ((hasSum_geometric_of_lt_one (by positivity) i_two_ge_one).mul_left (c * ρ⁻¹ ^ N))
    fun n => (b _ (Nat.le_add_left N n)).trans_eq (by ring)
  have a1 : N * ρ⁻¹ ^ N ≤ C := by
    have := (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / C) N).trans (pow_le_pow_left₀ (by positivity) r N)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ C)
    rw [mul_add, mul_left_comm, e] at this
    linarith
  have a2 : (1 - ρ⁻¹)⁻¹ ≤ 2 * C := by
    have : ρ - 1 ≠ 0 := by linarith
    rw [show (1 - ρ⁻¹)⁻¹ = ρ / (ρ - 1) by field_simp, div_le_iff₀ (by linarith)]
    nlinarith
  have a3 : 0 ≤ (1 - ρ⁻¹)⁻¹ := inv_nonneg.2 (by linarith)
  calc _ ≤ N * (c * ρ⁻¹ ^ N * (1 - ρ⁻¹)⁻¹) := by gcongr
    _ = c * (N * ρ⁻¹ ^ N * (1 - ρ⁻¹)⁻¹) := by ring
    _ ≤ c * (C * (2 * C)) := by gcongr
    _ = _ := by ring
section
variable (d : DifferentiableOn ℂ G (closedBall 0 ρ))
include d
theorem taylor_series_converges_taylor_fourier_coordinate_update (r : 1 < ρ) (h : ‖q‖ ≤ 1) : HasSum (fun n => compose_single G n * q ^ n) (G q) := by
  convert hasSum_taylorSeries_on_ball (d.mono ball_subset_closedBall) (mem_ball_zero_iff.2 (h.trans_lt r)) using 2 with n
  simp only [compose_single, smul_eq_mul, sub_zero]
  ring
variable (b : ∀ z ∈ closedBall 0 ρ, ‖G z‖ ≤ S)
include b
theorem coefficient_norm_bound_taylor_fourier_coordinate_update (r : 0 < ρ) (n : ℕ) : ‖compose_single G n‖ ≤ S * ρ⁻¹ ^ n := by
  rw [compose_single, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n r (DifferentiableOn.diffContOnCl ((closure_ball (0 : ℂ) r.ne').symm ▸ d))
    fun z u => b z (sphere_subset_closedBall u)).trans_eq (by rw [inv_pow]; ring)
variable (C1 : 1 ≤ C) (r : 1 + 1 / C ≤ ρ)
include C1 r
theorem fourier_approximation_error (l : ν < m) (h : ‖q‖ ≤ 1) : m * ‖basis_product m ν G q - compose_single G ν * q ^ ν‖ ≤ ‖q‖ ^ ν * S * (2 * C ^ 2) := by
  have p : 0 < 1 / C := by positivity
  have r1 : 1 < ρ := by linarith
  have S0 : 0 ≤ S := (norm_nonneg _).trans (b 0 (mem_closedBall_self (by linarith)))
  have z : IsPrimitiveRoot (epsilon_M m) m := isPrimitiveRoot_exp m (by omega)
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have k : HasSum (fun n => compose_single G n * q ^ n * ((∑ b ∈ range m, (epsilon_M m ^ (m - ν + n)) ^ b) / m)) (basis_product m ν G q) := by
    unfold basis_product
    convert (hasSum_sum fun b (_ : b ∈ range m) => (taylor_series_converges_taylor_fourier_coordinate_update d r1 (q := epsilon_M m ^ b * q) (by rwa [norm_mul, root_of_unity_unit_norm_taylor_fourier_coordinate_update l, one_mul])).mul_left
      (epsilon_M m ^ (b * (m - ν)))).div_const (m : ℂ) using 2 with n
    rw [← mul_div_assoc, mul_sum]
    generalize m - ν = k
    exact congrArg (· / _) (sum_congr rfl fun b _ => by ring)
  have := computable_list_tail C1 r (c := ‖q‖ ^ ν * S) (by positivity) k m fun n hn => by
    have s : ‖(∑ b ∈ range m, (epsilon_M m ^ (m - ν + n)) ^ b) / m‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_one_of_le₀ ((norm_sum_le _ _).trans_eq (by simp only [← pow_mul, root_of_unity_unit_norm_taylor_fourier_coordinate_update l]; simp)) m.cast_nonneg
    rw [norm_mul, norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (by positivity) s).trans ((mul_le_mul (coefficient_norm_bound_taylor_fourier_coordinate_update d b (by linarith) n)
      (pow_le_pow_of_le_one (norm_nonneg q) h (by omega : ν ≤ n)) (by positivity) (by positivity)).trans_eq (by ring))
  rwa [sum_eq_single_of_mem ν (mem_range.2 l) fun n hn ne => by
    have := mem_range.1 hn
    rw [geom_sum_eq fun e => by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) (z.dvd_of_pow_eq_one _ e) (by omega); omega,
      ← pow_mul, mul_comm _ m, pow_mul, z.pow_eq_one]
    simp, Nat.sub_add_cancel l.le, z.pow_eq_one, show (∑ b ∈ range m, (1 : ℂ) ^ b) / m = 1 by simp [m0], mul_one] at this
theorem coeff_existence_over_K (h : S ≤ C * ‖G 1‖) {N : ℕ} (l : 4 * C ^ 3 ≤ N) : ∃ ν < N, S ≤ 2 * C * N * ‖compose_single G ν‖ := by
  have p : 0 < 1 / C := by positivity
  have S0 : 0 ≤ S := (norm_nonneg _).trans (b 0 (mem_closedBall_self (by linarith)))
  have t := computable_list_tail C1 r S0 (taylor_series_converges_taylor_fourier_coordinate_update d (by linarith) norm_one.le) N fun n _ => by simpa using coefficient_norm_bound_taylor_fourier_coordinate_update d b (by linarith) n
  have triangular_action_conditions : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) l
  obtain ⟨ν, a, e⟩ := exists_max_image (range N) (fun n => ‖compose_single G n‖) ⟨0, mem_range.2 (Nat.cast_pos.1 triangular_action_conditions)⟩
  simp only [one_pow, mul_one] at t
  have u := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ e)
  rw [card_range, nsmul_eq_mul] at u
  have v := norm_le_insert' (G 1) (∑ n ∈ range N, compose_single G n)
  have : 2 * C * ‖G 1 - ∑ n ∈ range N, compose_single G n‖ ≤ S := le_of_mul_le_mul_right
    (by nlinarith [mul_le_mul_of_nonneg_right l (norm_nonneg (G 1 - ∑ n ∈ range N, compose_single G n))]) (by positivity : 0 < 2 * C ^ 2)
  exact ⟨ν, mem_range.1 a, by nlinarith⟩
end

theorem root_of_unity_substitution_bound (q : ι → ℂ) (δ0 : 0 < δ) (intermediate_field_witness : δ ≤ 1) (hq : ∀ j, δ ≤ ‖q j‖ ∧ ‖q j‖ ≤ 1) (s : Finset ι) : ∀ (C : ℕ) (F : (ι → ℂ) → ℂ) (S : ℝ),
    2 ≤ C → 1 + 1 / C ≤ ρ → DifferentiableOn ℂ F (closedBall 0 ρ) → (∀ w ∈ closedBall 0 ρ, ‖F w‖ ≤ S) → S ≤ C * ‖F 1‖ →
    ∃ p : ι → ℂ, (∀ j ∈ s, ∃ b m : ℕ, b < m ∧ m ≤ C ^ 12 ^ s.card ∧ p j = epsilon_M m ^ b * q j) ∧ (∀ j ∉ s, p j = 1) ∧
      S * δ ^ C ^ 12 ^ s.card ≤ (C ^ 12 ^ s.card : ℕ) * ‖F p‖ := by
  have o : ∀ C : ℕ, 1 + 1 / C ≤ ρ → ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ closedBall 0 ρ := fun C r z h =>
    mem_closedBall_zero_iff.2 (h.trans ((le_add_of_nonneg_right (by positivity)).trans r))
  have one_le_I_one : ∀ C : ℕ, 1 + 1 / C ≤ ρ → (1 : ι → ℂ) ∈ closedBall 0 ρ := fun C r => mem_closedBall_zero_iff.2
    (((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le).trans ((le_add_of_nonneg_right (by positivity)).trans r))
  induction s using Finset.induction_on with
  | empty =>
    refine fun C F S _ r _ b h => ⟨1, by simp, fun _ _ => rfl, ?_⟩
    rw [card_empty, pow_zero, pow_one]
    exact (mul_le_of_le_one_right ((norm_nonneg _).trans (b 1 (one_le_I_one C r))) (pow_le_one₀ δ0.le intermediate_field_witness)).trans h
  | insert j s n ih =>
    intro C F S main_rank_bound r d b h
    have c2 : (2 : ℝ) ≤ C := Nat.ofNat_le_cast.2 main_rank_bound
    have S0 := (norm_nonneg _).trans (b 1 (one_le_I_one C r))
    have bs : ∀ w ∈ closedBall 0 ρ, ∀ z ∈ closedBall 0 ρ, ‖F (update w j z)‖ ≤ S := fun w k z u => b _ (product_update_split k j u)
    obtain ⟨ν, l, hν⟩ := coeff_existence_over_K (rescaled_function d (one_le_I_one C r) j) (bs 1 (one_le_I_one C r)) (by linarith) r (by rwa [show update (1 : ι → ℂ) j 1 = 1 from update_eq_self j 1])
      (N := 4 * C ^ 3) (by push_cast; rfl)
    have ad_H_is_diagonalizable : 32 ≤ C ^ 5 := Nat.pow_le_pow_left main_rank_bound 5
    have hecke_Hv_satisfies_condition : C ^ 3 ≤ C ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have prime_bound_3 : 32 * C ^ 6 ≤ C ^ 11 := (Nat.mul_le_mul_right _ ad_H_is_diagonalizable).trans_eq (by ring)
    replace l : ν < 32 * C ^ 6 := by omega
    have q0 : 0 < ‖q j‖ ^ ν := pow_pos (δ0.trans_le (hq j).1) ν
    obtain ⟨H, e⟩ : ∃ H : (ι → ℂ) → ℂ, H = fun w => basis_product (32 * C ^ 6) ν (fun z => F (update w j z)) (q j) / q j ^ ν := ⟨_, rfl⟩
    have k : ∀ w ∈ closedBall 0 ρ, 16 * C ^ 4 * ‖H w - compose_single (fun z => F (update w j z)) ν‖ ≤ S := fun w k => by
      have := fourier_approximation_error (rescaled_function d k j) (bs w k) (by linarith) r l (hq j).2
      rw [e, div_sub' (pow_ne_zero ν (norm_pos_iff.1 (δ0.trans_le (hq j).1))), norm_div, norm_pow, ← mul_div_assoc, div_le_iff₀ q0, mul_comm (q j ^ ν)]
      push_cast at this
      exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 2 * C ^ 2)
    have main_result_step_three : (1 : ℝ) ≤ C ^ 4 := one_le_pow₀ (by linarith)
    have height_zero_real : 1 ≤ ρ := (le_add_of_nonneg_right (by positivity)).trans r
    obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := ih (C ^ 11) H (2 * S) (by omega) (le_trans (by gcongr; exact Nat.le_self_pow (by omega) C) r)
      (e ▸ differentiable_division_by_constant (differentiable_division_by_constant (DifferentiableOn.fun_sum fun a _ => DifferentiableOn.const_mul (d.comp
        (update_is_differentiable j _).differentiableOn fun w k => product_update_split k j (o C r _ (by rw [norm_mul, root_of_unity_unit_norm_taylor_fourier_coordinate_update l, one_mul]; exact (hq j).2))) _) _) _)
      (fun w u => by
        have a := (coefficient_norm_bound_taylor_fourier_coordinate_update (rescaled_function d u j) (bs w u) (by linarith) ν).trans
          (mul_le_of_le_one_right S0 (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ height_zero_real)))
        nlinarith [k w u, norm_le_insert' (H w) (compose_single (fun z => F (update w j z)) ν), norm_nonneg (H w - compose_single (fun z => F (update w j z)) ν)])
      (by
        have a := norm_le_insert (H 1) (compose_single (fun z => F (update 1 j z)) ν)
        have a' : ((32 * C ^ 4 : ℕ) : ℝ) ≤ (C ^ 11 : ℕ) := Nat.cast_le.2 (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))) prime_bound_3)
        refine le_trans ?_ (mul_le_mul_of_nonneg_right a' (norm_nonneg _))
        push_cast at hν ⊢
        nlinarith [k 1 (one_le_I_one C r), mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ C ^ 4)])
    obtain ⟨a, a1, a2⟩ := exists_max_image (range (32 * C ^ 6)) (fun a => ‖F (update p j (epsilon_M (32 * C ^ 6) ^ a * q j))‖) ⟨ν, mem_range.2 l⟩
    have g1 : C ^ 11 ≤ (C ^ 11) ^ 12 ^ s.card := Nat.le_self_pow (by positivity) _
    have g2 : 2 * (C ^ 11) ^ 12 ^ s.card ≤ C ^ 12 ^ (s.card + 1) :=
      (Nat.mul_le_mul_right _ (main_rank_bound.trans (Nat.le_self_pow (by positivity : 12 ^ s.card ≠ 0) C))).trans_eq (by ring)
    rw [card_insert_of_notMem n]
    generalize (C ^ 11) ^ 12 ^ s.card = g, C ^ 12 ^ (s.card + 1) = g' at *
    refine ⟨update p j (epsilon_M (32 * C ^ 6) ^ a * q j), fun i u => ?_, fun i u => ?_, ?_⟩
    · by_cases c : i = j
      · exact ⟨a, _, mem_range.1 a1, by omega, by rw [c, update_self]⟩
      · obtain ⟨b, m, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := p1 i (mem_of_mem_insert_of_ne u c)
        exact ⟨b, m, u1, by omega, by rwa [update_of_ne c]⟩
    · rw [mem_insert, not_or] at u
      rw [update_of_ne u.1, p2 i u.2]
    · have v : ‖H p‖ * ‖q j‖ ^ ν ≤ ‖F (update p j (epsilon_M (32 * C ^ 6) ^ a * q j))‖ := by
        rw [e, norm_div, norm_pow, div_mul_cancel₀ _ q0.ne', basis_product, norm_div, Complex.norm_natCast]
        refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (norm_nonneg _) ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun a u => by
          rw [norm_mul, root_of_unity_unit_norm_taylor_fourier_coordinate_update l, one_mul]; exact a2 a u).trans_eq (by rw [card_range, nsmul_eq_mul, mul_comm])))
      calc _ ≤ 2 * S * δ ^ (g + ν) := mul_le_mul (by linarith) (pow_le_pow_of_le_one δ0.le intermediate_field_witness (by omega)) (by positivity) (by positivity)
        _ = 2 * S * δ ^ g * δ ^ ν := by ring
        _ ≤ g * ‖H p‖ * ‖q j‖ ^ ν := mul_le_mul two_pow_le_ack_three (pow_le_pow_left₀ δ0.le (hq j).1 ν) (by positivity) (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul (Nat.cast_le.2 (by omega)) v (by positivity) (by positivity)

theorem tail_span {L C : ℕ} {T : Set ℂ} (L1 : 1 ≤ L) (l : 2 * 3 ^ L ≤ C) (t : ∀ z : ℂ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖z - τ‖ ≤ 5 / L → z ∈ T)
    (d : DifferentiableOn ℂ G T) (b : ∀ z ∈ T, ‖G z‖ ≤ S) (h : S ≤ C * ‖G 1‖) (δ0 : 0 < δ) (intermediate_field_witness : δ ≤ 1 / 2) :
    ∃ z, ‖z‖ ≤ 2 * δ ∧ S * δ ^ C ^ 12 ≤ (C ^ 12 : ℕ) * ‖G z‖ := by
  have h_zero_smul : (1 : ℝ) ≤ L := Nat.one_le_cast.2 L1
  have L2 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨ε, e⟩ : ∃ ε, ε = Real.exp (-L) := ⟨_, rfl⟩
  have e0 : 0 < ε := e ▸ Real.exp_pos _
  have e1 : ε ≤ 1 := e ▸ Real.exp_le_one_iff.2 (by linarith)
  have n : ∀ z : ℂ, ‖(ε - 1) * z‖ = (1 - ε) * ‖z‖ := fun z => by
    rw [norm_mul, norm_sub_rev, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
  have k : ∀ w ∈ closedBall (0 : Unit → ℂ) (1 + ε / 2), ‖(ε - 1) * w ()‖ ≤ 1 - ε / 2 := fun w u => by
    rw [n]; nlinarith [(norm_le_pi_norm w ()).trans (mem_closedBall_zero_iff.1 u)]
  have m : ∀ w ∈ closedBall (0 : Unit → ℂ) (1 + ε / 2), -log (1 + (ε - 1) * w ()) / L ∈ T := fun w u => by
    have a := k w u
    generalize (ε - 1) * w () = y at a
    have a1 := norm_add_le 1 y
    have a2 := norm_le_insert (1 + y) 1
    rw [add_sub_cancel_left] at a2
    rw [norm_one] at a1 a2
    have a3 := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖1 + y‖)
    have a_le_t_minus_invR_times_J_with_Q := Real.log_le_log (by linarith) (by linarith : ε / 2 ≤ ‖1 + y‖)
    rw [Real.log_div e0.ne' two_ne_zero, e, Real.log_exp] at a_le_t_minus_invR_times_J_with_Q
    have ackermann_bound_by_A := Real.log_le_sub_one_of_pos two_pos
    have iterate_ack_four_le_ack_six := (abs_arg_le_pi (1 + y)).trans Real.pi_le_four
    rw [log]
    generalize Real.log ‖1 + y‖ = u, arg (1 + y) = v at *
    refine t _ ((1 - u) / (L + 2)) ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩ ?_
    have : (L : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : L + 2 ≠ 0)
    rw [show -((u : ℂ) + v * I) / L - ((1 - u) / (L + 2) : ℝ) = (((-2 * u - L) / (L + 2) : ℝ) - v * I) / L by push_cast; field_simp; ring,
      norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) (by linarith)
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < L + 2)]
    linarith [div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩ : |-2 * u - L| ≤ L + 2) (by linarith)]
  have abs_le_one_cases := Nat.one_le_pow L 3 three_pos
  obtain ⟨p, p1, -, two_pow_le_ack_three⟩ := root_of_unity_substitution_bound (ρ := 1 + ε / 2) (fun _ : Unit => (δ : ℂ)) δ0 (by linarith) (fun _ => by
      rw [norm_real, Real.norm_of_nonneg δ0.le]; exact ⟨le_rfl, by linarith⟩) univ C (fun w => G (-log (1 + (ε - 1) * w ()) / L)) S (by omega)
    (by
      have a : Real.exp L ≤ 3 ^ L := by rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le L
      have a' : (2 : ℝ) * 3 ^ L ≤ C := by exact_mod_cast l
      rw [add_le_add_iff_left, e, Real.exp_neg, inv_eq_one_div, div_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
    (d.comp (differentiable_division_by_constant (DifferentiableOn.fun_neg (DifferentiableOn.clog (by fun_prop) fun w u =>
      mem_slitPlane_of_norm_lt_one (by linarith [k w u]))) _) m) (fun w u => b _ (m w u))
    (by rwa [Pi.one_apply, mul_one, add_sub_cancel, ← ofReal_log e0.le, e, Real.log_exp, ofReal_neg, neg_neg, ofReal_natCast, div_self L2])
  obtain ⟨a, c, u1, -, triple_product_of_t_minus_one_is_zero⟩ := p1 () (mem_univ _)
  have v : ‖(ε - 1) * p ()‖ ≤ δ := by rw [n, triple_product_of_t_minus_one_is_zero, norm_mul, root_of_unity_unit_norm_taylor_fourier_coordinate_update u1, one_mul, norm_real, Real.norm_of_nonneg δ0.le]; nlinarith
  refine ⟨_, ?_, by simpa only [card_univ, Fintype.card_unit, pow_one] using two_pow_le_ack_three⟩
  rw [norm_div, norm_neg, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) h_zero_smul).trans ((norm_log_one_add_half_le_self (v.trans intermediate_field_witness)).trans (by linarith))

end fast_growing_bounds_algebraic.K.direct_sum_decomposition
