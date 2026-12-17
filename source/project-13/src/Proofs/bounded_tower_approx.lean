import Proofs.auxiliary_main_estimate
import Proofs.polynomial_height_bounds_2

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller birational_geometry_bundle_main_estimates_and_descent
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)
open bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.finsupp_degree_bounds (finsupp_degree_eq finsupp_degree_eq_card_bound)
open Fintype (card)

def birational_geometry_bundle_main_estimates_and_descent.is_upper_bound_valuation (Q z i x : ℕ) : Prop := x ≤ (Q + 2) ^ (z + 2) ^ i

namespace birational_geometry_bundle_main_estimates_and_descent.is_upper_bound_valuation
variable {Q z i j x x' : ℕ}

theorem mono (h : is_upper_bound_valuation Q z i x) (hij : i ≤ j) : is_upper_bound_valuation Q z j x :=
  le_trans h (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij))

theorem weight_dominate (h : x ≤ z + 2) : is_upper_bound_valuation Q z 1 x :=
  (Nat.lt_pow_self (by omega : 1 < Q + 2)).le.trans
      (Nat.pow_le_pow_right (by omega) (by rwa [pow_one]))

theorem pow (h : is_upper_bound_valuation Q z i x) {e : ℕ} (he : e ≤ z + 2) : is_upper_bound_valuation Q z (i + 1) (x ^ e) :=
  (Nat.pow_le_pow_left h e).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ he)))

theorem mul (h : is_upper_bound_valuation Q z i x) (h' : is_upper_bound_valuation Q z j x') : is_upper_bound_valuation Q z (max i j + 1) (x * x') :=
  (Nat.mul_le_mul (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
    ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))

theorem add (h : is_upper_bound_valuation Q z i x) (h' : is_upper_bound_valuation Q z j x') : is_upper_bound_valuation Q z (max i j + 1) (x + x') :=
  (Nat.add_le_add (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
      ((two_mul _).ge.trans
    ((Nat.mul_le_mul_right _ ((Nat.le_add_left 2 Q).trans
        (Nat.le_self_pow (by positivity) _))).trans
      ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))))

theorem approximation_main_bound {G : ℕ → ℕ} {g₀ g n k b a' κ E m c₀ W Γ h k' y : ℕ}
    (grow_function : ∀ x, G x ≤ (x + 2) ^ G 0) (h₀ : G 0 ≤ z)
    (h₁ : 2 ≤ z) (h₂ : g₀ ≤ z) (h₃ : n + k + b + a' + κ + E ≤ g₀) (h₄ : m ≤ z) (h₅ : y ≤ z)
    (hg : g = g₀ + (Q + 1))
    (hc : c₀ ≤ G (g + n + k + b + a' + κ + E)) (hW : W = κ * k + G m + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hh : h = g * g + g + 4) (hk : k' = G (g + n + k + b + a' + κ + E + Γ) +
        (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G m + k + G g * (k + 1) + m * (W + G m) + m.factorial + h)) :
    is_upper_bound_valuation Q z 100 (2 * g * (G m + 1)) ∧ is_upper_bound_valuation Q z 100 (G h * (k' + 2) ^ y) := by
  have o : ∀ x, (h : x ≤ z + 2 := by omega) → is_upper_bound_valuation Q z 1 x := fun _ => weight_dominate
  have app : ∀ {i x}, is_upper_bound_valuation Q z i x → is_upper_bound_valuation Q z (max i 1 + 1 + 1) (G x) := fun h =>
    le_trans (grow_function _) ((h.add (o 2)).pow (by omega))
  have log_cubed_bound : is_upper_bound_valuation Q z 2 g := hg ▸ ((o g₀).add (j := 0) ((Nat.le_succ _).trans (pow_one _).ge)).mono
      (by decide)
  have lm := (app (o m)).mono (j := 3) (by decide)
  have phi_one_is_lift := ((((((log_cubed_bound.add (o n)).add (o k)).add (o b)).add (o a')).add (o κ)).add (o E)).mono
      (j := 8) (by decide)
  have lc := (mul (le_trans hc (app phi_one_is_lift)) (o k)).mono (j := 11) (by decide)
  have lift_p_exists : is_upper_bound_valuation Q z 5 W := hW ▸ ((((o κ).mul (o k)).add lm).add (o 2)).mono (by decide)
  have upper_bound_val : is_upper_bound_valuation Q z 14 Γ := hΓ ▸ (((o 2).mul log_cubed_bound).mul
      ((lc.add ((o a').mul (lift_p_exists.add (o 1)))).add (o 1))).mono (by decide)
  have valuation_extension_property_via_adjoin := ((app log_cubed_bound).mul (o (k + 1))).mono (j := 5) (by decide)
  have log_house : is_upper_bound_valuation Q z 5 h := hh ▸ (((log_cubed_bound.mul log_cubed_bound).add log_cubed_bound).add (o 4)).mono (by decide)
  have restrict_to_left_component : is_upper_bound_valuation Q z 2 m.factorial := (Nat.factorial_le_pow m).trans ((o m).pow (by omega))
  have l₁ := ((((lc.add (o 4)).add ((o E).mul valuation_extension_property_via_adjoin)).add ((o 2).mul lift_p_exists)).add lm).mono (j := 15)
      (by decide)
  have l₂ := (((((l₁.add (o k)).add valuation_extension_property_via_adjoin).add ((o m).mul (lift_p_exists.add lm))).add restrict_to_left_component).add log_house).mono (j := 20)
      (by decide)
  have is_upper_bound : is_upper_bound_valuation Q z 21 k' := hk ▸ ((app (phi_one_is_lift.add upper_bound_val)).add l₂).mono (by decide)
  exact ⟨(((o 2).mul log_cubed_bound).mul (lm.add (o 1))).mono (by decide),
    ((app log_house).mul ((is_upper_bound.add (o 2)).pow (by omega))).mono (by decide)⟩

end birational_geometry_bundle_main_estimates_and_descent.is_upper_bound_valuation

set_option maxHeartbeats 800000 in
theorem prop_implication_to_rational_bound_field_jacobian_criterion_main_3 : step_algebra_to_rational := by
  intro f_is_additive cancel a G G' step grow_function wide algebra short bound γ α β σ _ _ _ _ den num e u n k b a' κ
      E g₀ Q r hσ hn hsize
    hden hnum h_one_le_gr
  classical
  have poly : ∀ x c, c ≤ (a + 10) ^ 2 → (x + 2) ^ c ≤ G x := fun x c hc => le_trans
    ((Nat.pow_le_pow_left (by omega) c).trans (Nat.pow_le_pow_right (by omega) hc)) (step.1.2 x)
  have hundred : 100 ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
  have up : ∀ x, x ≤ G x := fun x => le_trans (by omega)
      ((pow_one _).ge.trans (poly x 1 (by omega)))
  obtain ⟨g, g_def⟩ : ∃ g, g = g₀ + (Q + 1) := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have h_g_le_n_2 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hgr : 1 ≤ g * r := h_one_le_gr.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : Q + 1 ≤ g))
    (pos_of_mul_pos_right (one_pos.trans_le h_one_le_gr) (by positivity)).le)
  have build_step_result : ∀ {P : MvPolynomial (γ ⊕ α) ℤ}, main_estimates_and_descent g₀ P → main_estimates_and_descent g P := fun h =>
    ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  set μ := finsupp_degree_eq σ κ with hμ
  obtain ⟨c₀, c0_le_t1, hc₀⟩ := algebra g n k b a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + b + a' + κ + E + Γ) +
      (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  obtain ⟨ρ', h_wide_result, h_one_le_rho⟩ := wide (variable_index_type_number_field_p_adic_transfer α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn (by omega)
  set N := card (variable_index_type_number_field_p_adic_transfer α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 with hN
  have lm : m ≤ G g₀ := (finsupp_degree_eq_card_bound σ κ).trans
      (((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hσ)).trans
    (poly g₀ a ((Nat.le_add_right a 10).trans (Nat.le_self_pow two_ne_zero _))))
  have s_eq_lam : N ≤ G (G g₀) := by
    refine le_trans ?_ (poly _ 3 (by omega))
    have := up g₀
    have := Nat.mul_le_mul lm lm
    simp only [hN, variable_index_type_number_field_p_adic_transfer, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_unit,
      ← hm]
    rw [show (G g₀ + 2) ^ 3 = G g₀ ^ 3 + 6 * (G g₀ * G g₀) + 12 * G g₀ + 8 by ring, ← mul_assoc]
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = G (G (G g₀)) := ⟨_, rfl⟩
  have h_g_le_z : G N ≤ z := hz ▸ step.1.1 s_eq_lam
  have z₁ : G g₀ ≤ z := hz ▸ (up _).trans (up _)
  have z₀ := up g₀
  have z₂ : 2 ≤ G g₀ := le_trans (by omega) ((pow_one _).ge.trans (poly g₀ 1 (by omega)))
  have top : G z ≤ G' g₀ := hz ▸ (Function.id_le_iterate_of_id_le up 5 _).trans (step.2 g₀)
  have h_growth_conditions : G N ≤ G' g₀ := h_g_le_z.trans ((up z).trans top)
  have fin : ∀ {x}, is_upper_bound_valuation Q z 100 x → x ≤ (Q + 2) ^ G' g₀ := fun h =>
    le_trans h (Nat.pow_le_pow_right (Nat.succ_pos _) ((poly z 100 hundred).trans top))
  obtain ⟨complexification_tensor_lift, hL2⟩ := (is_upper_bound_valuation.approximation_main_bound (fun x => by simpa using grow_function 0 x)
      ((step.1.1 (Nat.zero_le g₀)).trans z₁) (z₂.trans z₁)
    (z₀.trans z₁) (show n + k + b + a' + κ + E ≤ g₀ by omega)
        (lm.trans z₁) h_g_le_z g_def c0_le_t1 hW hΓ hh hk').imp fin fin
  clear hW hΓ hh hk' hN hcs
  have one : 1 ≤ G' g₀ := by
    have := up z
    omega
  have h_one_le_g : 1 ≤ G h := (up h).trans' (Nat.succ_pos _)
  have h_nonneg_pow : (0 : ℝ) ≤ ((k' : ℝ) + 2) ^ G N := by positivity
  have h_rho_prime_pos : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos h_nonneg_pow (not_lt.1 hle)
    linarith
  have h_one_le_g_2 : (1 : ℝ) ≤ G h := by exact_mod_cast h_one_le_g
  have h_pos_4 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have h_delta_bound_2 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos h_rho_prime_pos (by linarith))
  have rho_cont_diff : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_rho_bound_2 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤
        1 / (2 * g * (cs + 1)))
      h_pos_4.le
    rwa [one_div_mul_cancel h_pos_4.ne'] at this
  have h_main_hyp : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h)
        (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have rho_le_rho_prime : ρ ≤ ρ' := by nlinarith
  have one_le_pow_bound : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := one_le_pow₀ (by linarith [Q.cast_nonneg (α := ℝ)])
  refine ⟨ρ, ?_, ?_⟩
  · have h_pow_nonneg : (0 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := by linarith
    rw [hρ, mul_min_of_nonneg _ _ h_pow_nonneg, mul_min_of_nonneg _ _ h_pow_nonneg]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ h_pos_4, one_mul]
      exact_mod_cast complexification_tensor_lift
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * (k' + 2) ^ G N : ℕ) : ℝ) ≤ ((Q    + 2) ^ G' g₀ : ℕ) := Nat.cast_le.2 hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h_wide_result (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' h_det_norm_lower_bound h_forall_b_y
  have j_squared_eq_neg_one : 0 ≤ J := by
    have h1 := ((f_is_additive F).2 (G' g₀)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.lift_scale_factor)) h_delta_bound_2.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, co_intertwining, homogeneous_form_eval_diophantine_approximation_main_2⟩ := auxiliary_main_estimate f_is_additive cancel up bound short den num e u n k
      b a' κ E g c₀ W Γ
    k' (G' g₀) (1 / g) ρ ρ' hn hg (build_step_result hden) (fun l => build_step_result (hnum l)) (by omega)
        (by omega) hc₀ rfl rfl le_rfl h_one_le_rho
    (by omega) h_growth_conditions h_delta_bound_2 rho_cont_diff h_rho_bound_2 h_main_hyp rho_le_rho_prime hr₀ F J γ' c z τ M hP hγ' h_det_norm_lower_bound h_forall_b_y
  exact ⟨H, hH, hhom, fun i => (co_intertwining i).trans (mul_le_mul_of_nonneg_right hr₀r j_squared_eq_neg_one), homogeneous_form_eval_diophantine_approximation_main_2⟩

end bounded_height_framework.field_jacobian_criterion_main
