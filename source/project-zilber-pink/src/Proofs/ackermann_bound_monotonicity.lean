import Proofs.subvariety_filtration
import Proofs.ackermann_approximation_bounds

set_option autoImplicit false
namespace approximation_growth_bounds.U
open matrix_quadratic_form_bounds

theorem ackermann_monotone_step (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem E_le_ack6 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := E_ackermann5_bound (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem le_of_le_R (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem A_succ_ack_step {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (ackermann_monotone_step (m + 5) h)
theorem single_index (pair_set_bounded_dependence_structure : growth_param_conditions x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (A_succ_ack_step (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (E_le_ack6 1 _)).trans (h1.A_succ_ack_step (by omega))
theorem tower_one_lower_bound (pair_set_bounded_dependence_structure : growth_param_conditions x) : growth_param_conditions (_root_.ack (m + 6) (x + k)) := pair_set_bounded_dependence_structure.mono (le_of_le_R le_rfl)
theorem submodule_of_sub (pair_set_bounded_dependence_structure : growth_param_conditions x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := single_index pair_set_bounded_dependence_structure (le_one_of_le_enum (tower_one_lower_bound pair_set_bounded_dependence_structure) h)
theorem iterated_power_tower_bounded_height_finiteness {n : ℕ} (pair_set_bounded_dependence_structure : growth_param_conditions x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (iterated_power_tower_bounded_height_finiteness n a) :=
  single_index pair_set_bounded_dependence_structure ((iterated_op_monotone hn _).trans (mono_right_2 _ h))
theorem A_succ2_E1 (pair_set_bounded_dependence_structure : growth_param_conditions x) (h : A m x k a) : A m x (k + 2) (E 1 a) := single_index pair_set_bounded_dependence_structure (E_monotone 1 h)
end A

theorem divisibility_monotone_subvariety_transcendence_framework {g g' : ℕ} (h : g ≤ g') : tag_of g ∣ tag_of g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem divides_implies_bound {g M : ℕ} (hM : 0 < M) (hd : tag_of g ∣ M) : growth_param_conditions M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem nonvanishing_polynomial_condition_subvariety_transcendence_framework.mono {g M D D' : ℕ} {V : Set (triplet_structure g)} (h : nonvanishing_polynomial_condition_subvariety_transcendence_framework M D V) (hD : D ≤ D') : nonvanishing_polynomial_condition_subvariety_transcendence_framework M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem reflexive_relation_implies_property (key : degree_growth_transfer) (lv : subring_containment_property) (par : auxiliary_system_transfer) (down : approximation_descent) (equivariant_cancellation : lattice_element_comparison_property) {g M : ℕ} (hM : 0 < M) (hd : tag_of g ∣ M) (e : ℕ)
    (V : Set (triplet_structure g)) (hV : Sub M V) (he : sparse_generator_exists Set.univ M (good_dim M V) (e : ℕ) V) : nonvanishing_polynomial_condition_subvariety_transcendence_framework M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, ceil_ratio_k⟩ := divides_implies_bound hM hd
  have pair_set_bounded_dependence_structure : growth_param_conditions (e + M) := bM.mono (Nat.le_add_left _ _)
  have idempotent_commutes_with_ad : ∀ {k}, A 0 (e + M) k e := A.le_of_le_R (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.le_of_le_R (Nat.le_add_left _ _)
  have weighted_product_sum : ∀ {k}, A 0 (e + M) k g := A.le_of_le_R (ceil_ratio_k.trans (Nat.le_add_left _ _))
  have h_submodule_bound_2 : A 0 (e + M) 2 (filter_mul_step g M e) := A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul (Le.pow (Le.le_of_le_R xM) (Le.mul Le.rational_num_bound (Le.le_of_le_R weighted_product_sum)))
    (Le.pow (Le.add (Le.le_of_le_R idempotent_commutes_with_ad) Le.rational_num_bound) (Le.add (Le.pow (Le.le_of_le_R xM) (Le.mul Le.rational_num_bound (Le.le_of_le_R weighted_product_sum))) Le.rational_num_bound)))
  generalize hμ : filter_mul_step g M e = μ at h_submodule_bound_2
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.le_of_le_R h_submodule_bound_2) (Le.mul Le.rational_num_bound (Le.pow (Le.le_of_le_R weighted_product_sum) Le.rational_num_bound))) Le.rational_num_bound)
  have g_elem_2 : A 0 (e + M) 6 (j * g) := A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul (Le.le_of_le_R xj) (Le.le_of_le_R weighted_product_sum))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R g_elem_2) Le.rational_num_bound)).A_succ_ack_step
  have h_log_cubed_2 : A 0 (e + M) 11 (M * tag_of (j * g)) := A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul (Le.le_of_le_R xM) (Le.le_factorial (Le.le_of_le_R x1)))
  have hN : 0 < M * tag_of (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * tag_of (j * g) := dvd_mul_right _ _
  have d2 : tag_of (j * g) ∣ M * tag_of (j * g) := dvd_mul_left _ _
  generalize M * tag_of (j * g) = N at h_log_cubed_2 hN d1 d2
  have c0_prime_bound : A 0 (e + M) 13 (N ^ (2 * g)) := A.submodule_of_sub pair_set_bounded_dependence_structure (Le.pow (Le.le_of_le_R h_log_cubed_2) (Le.mul Le.rational_num_bound (Le.le_of_le_R weighted_product_sum)))
  have n0_times_c0_cubed_bound : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.submodule_of_sub pair_set_bounded_dependence_structure (Le.pow (Le.le_of_le_R h_log_cubed_2) (Le.mul Le.rational_num_bound (Le.le_of_le_R g_elem_2.mono)))
  have p_adic_prime_nonzero := (equivariant_cancellation.1 g M 0 hM hd).1
  have l1 := (equivariant_cancellation.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := lv g M N V p_adic_prime_nonzero l1 d1 hV
  obtain ⟨choice_q_H_pi_bound, -, few_optimal_unfold⟩ := equivariant_cancellation.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' p_adic_prime_nonzero l1 choice_q_H_pi_bound d1 (A.tower_one_lower_bound pair_set_bounded_dependence_structure) (xj.mono (k' := 13)) h_log_cubed_2.mono c0_prime_bound (hμ ▸ h_submodule_bound_2.mono) hV s1 s2 he
  have gauss_embedding : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.single_index pair_set_bounded_dependence_structure le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at few_optimal_unfold p gauss_embedding
  have entropy_bound_3 : A 0 (e + M) 14 (entropy_bound_function N) := (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R h_log_cubed_2) Le.rational_num_bound)).A_succ_ack_step
  have h_product_finite_2 : A 0 (e + M) 19 (saturation_set (j * g) N δ 1) :=
    A.iterated_power_tower_bounded_height_finiteness pair_set_bounded_dependence_structure (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.mul Le.rational_num_bound (Le.pow (Le.le_of_le_R g_elem_2.mono) Le.rational_num_bound)) Le.rational_num_bound))
      (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.le_of_le_R gauss_embedding) Le.rational_num_bound) (Le.le_of_le_R entropy_bound_3.mono)))
  rw [hμ, ← cancellation_mod_three] at p
  have k := key g j N μ δ _ _ V' l1 choice_q_H_pi_bound (A.tower_one_lower_bound pair_set_bounded_dependence_structure) (n0_times_c0_cubed_bound.mono (k' := 19)) h_product_finite_2 (by omega) s1 few_optimal_unfold p
  have bounded_eigenvector_unit_properties : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← E_add_cancel 1 1]; exact A.A_succ2_E1 pair_set_bounded_dependence_structure (A.single_index pair_set_bounded_dependence_structure le_rfl)
  exact (down g M N e _ V V' p_adic_prime_nonzero l1 d1 (A.tower_one_lower_bound pair_set_bounded_dependence_structure) (h_log_cubed_2.mono (k' := 23)) c0_prime_bound.mono idempotent_commutes_with_ad hV s1 s2 existence_bound_nat_param he (k.mono bounded_eigenvector_unit_properties)).mono
    (A.single_index pair_set_bounded_dependence_structure le_rfl).mono

theorem top : goal_g := by
  intro key lv par down main_convergence_proved equivariant_cancellation g M hM hd
  obtain ⟨bM, ceil_ratio_k⟩ := divides_implies_bound hM hd
  obtain ⟨p_adic_prime_nonzero, eq, -⟩ := equivariant_cancellation.1 g M 0 hM hd
  have bound_iterated : E 1 M ≤ entropy_bound_function M := (E_le_ack6 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := main_convergence_proved g M _ (fun e => ack 6 (e + M + 40)) p_adic_prime_nonzero eq ((bM.E 1).mono bound_iterated)
    ((le_one_of_le_enum bM (Le.pow (Le.le_of_le_R le_rfl) (Le.mul Le.rational_num_bound (Le.le_of_le_R ceil_ratio_k)))).trans bound_iterated)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (reflexive_relation_implies_property key lv par down equivariant_cancellation hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := equivariant_cancellation.2 g M _ p_adic_prime_nonzero t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[entropy_bound_function M + 2] (δ + entropy_bound_function M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ entropy_bound_function M := (E_geq_R_monotone_lower_bound 1 M).trans bound_iterated
    have it : ∀ y, growth_param_conditions y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_b_le_y my n => by
      induction n with
      | zero => exact A.le_of_le_R le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.A_succ2_E1 h_b_le_y (A.submodule_of_sub h_b_le_y (Le.add (Le.add (Le.le_of_le_R ih) (Le.le_of_le_R (A.le_of_le_R my))) Le.rational_num_bound)).A_succ_ack_step
    have my : M ≤ δ + entropy_bound_function M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.submodule_of_sub (bM.mono my) (Le.pow (Le.le_of_le_R (it _ (bM.mono my) my (entropy_bound_function M + 2))) (Le.rational_num_bound (a := 2)))
    refine h1.trans ?_
    have pair_set_bounded_dependence_structure : growth_param_conditions (δ + M) := bM.mono (Nat.le_add_left _ _)
    have entropy_bound_3 : A 0 (δ + M) 3 (entropy_bound_function M) := (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R (A.le_of_le_R (Nat.le_add_left M δ))) Le.rational_num_bound)).A_succ_ack_step
    have h2 : A 0 (δ + M) 5 (δ + entropy_bound_function M + 1 + (5 * (entropy_bound_function M + 2) + 2)) :=
      A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.add (Le.le_of_le_R (A.le_of_le_R (Nat.le_add_right δ M))) (Le.le_of_le_R entropy_bound_3)) Le.rational_num_bound)
        (Le.add (Le.mul Le.rational_num_bound (Le.add (Le.le_of_le_R entropy_bound_3) Le.rational_num_bound)) Le.rational_num_bound))
    generalize δ + entropy_bound_function M + 1 + (5 * (entropy_bound_function M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := pair_set_bounded_dependence_structure; omega⟩
    rw [hw] at h2 ⊢
    refine ackermann_monotone_step 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackermann_monotone_step 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end approximation_growth_bounds.U
