module
public import Proofs.iterate_average_gap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.iterate_step_gap_bounds.relation_path_of_length

theorem zero_base_density_concentration_iteration (γ e : ℝ) : fold_list γ e 0 = 0 := rfl

theorem succ_step_weighted_analytic_order_sum_bounds_2 (γ e : ℝ) (N : ℕ) : fold_list γ e (N + 1) = scaled_length γ e (fold_list γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem base_case_weighted_analytic_order_sum_bounds_3 (γ : ℝ) (om : ℕ → ℝ) : fin_pred γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem succ_step_weighted_analytic_order_sum_bounds_3 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : fin_pred γ om (i + 1) = om i := by
  simp [fin_pred]

theorem max_inequality_with_addend {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem max_sub_inequality {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem max_mul_nonneg_distrib {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem nonneg_depth_threshold_counting_4 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ scaled_length γ e om i := by
  have h1 := le_max_right ((fin_pred γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
  linarith

theorem antitone_weighted_analytic_order_sum_bounds_2 {γ e : ℝ} {om : ℕ → ℝ} (h : Antitone om) : Antitone (scaled_length γ e om) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : fin_pred γ om (i + 1) ≤ fin_pred γ om i := by
    rw [succ_step_weighted_analytic_order_sum_bounds_3]
    cases i with
    | zero => rw [base_case_weighted_analytic_order_sum_bounds_3]; linarith [le_max_right γ 0]
    | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3]; exact h (Nat.le_succ k)
  have h1 : om (i + 1) ≤ om i := h (Nat.le_succ i)
  have h2 : om (i + 1 + 1) ≤ om (i + 1) := h (Nat.le_succ (i + 1))
  have a1 : max ((fin_pred γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((fin_pred γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
  linarith

theorem monotone_in_om_weighted_analytic_order_sum_bounds_2 {γ : ℝ} {om subspace_membership_implies_domain : ℕ → ℝ} (h : ∀ i, om i ≤ subspace_membership_implies_domain i) (i : ℕ) : fin_pred γ om i ≤ fin_pred γ subspace_membership_implies_domain i := by
  cases i with
  | zero => rw [base_case_weighted_analytic_order_sum_bounds_3, base_case_weighted_analytic_order_sum_bounds_3]; linarith [h 0]
  | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3, succ_step_weighted_analytic_order_sum_bounds_3]; exact h k

theorem mono_weighted_analytic_order_sum {γ e : ℝ} {om subspace_membership_implies_domain : ℕ → ℝ} (h : ∀ i, om i ≤ subspace_membership_implies_domain i) (i : ℕ) :
    scaled_length γ e om i ≤ scaled_length γ e subspace_membership_implies_domain i := by
  have hp := monotone_in_om_weighted_analytic_order_sum_bounds_2 (γ := γ) h i
  have a1 : max ((fin_pred γ om i + om i) / 2 - e) 0 ≤ max ((fin_pred γ subspace_membership_implies_domain i + subspace_membership_implies_domain i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((subspace_membership_implies_domain i + subspace_membership_implies_domain (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
  linarith

theorem antitone_in_e_weighted_analytic_order_sum_bounds {γ e e' : ℝ} (he : e ≤ e') (om : ℕ → ℝ) (i : ℕ) : scaled_length γ e' om i ≤ scaled_length γ e om i := by
  have a1 : max ((fin_pred γ om i + om i) / 2 - e') 0 ≤ max ((fin_pred γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
  linarith

theorem lower_bound_e {γ e : ℝ} (he : 0 ≤ e) (om : ℕ → ℝ) (i : ℕ) : scaled_length γ 0 om i - e ≤ scaled_length γ e om i := by
  have a1 := max_sub_inequality (x := (fin_pred γ om i + om i) / 2) he
  have a2 := max_sub_inequality (x := (om i + om (i + 1)) / 2) he
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma, sub_zero]
  linarith

theorem shift_lower_bound {γ c : ℝ} (hc : 0 ≤ c) (om : ℕ → ℝ) (i : ℕ) :
    scaled_length γ 0 om i - c ≤ scaled_length γ 0 (fun k => om k - c) i := by
  have hp : fin_pred γ (fun k => om k - c) i = fin_pred γ om i - c := by
    cases i with
    | zero => rw [base_case_weighted_analytic_order_sum_bounds_3, base_case_weighted_analytic_order_sum_bounds_3]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3, succ_step_weighted_analytic_order_sum_bounds_3]
  have a1 := max_sub_inequality (x := (fin_pred γ om i + om i) / 2) hc
  have a2 := max_sub_inequality (x := (om i + om (i + 1)) / 2) hc
  rw [show (fin_pred γ om i + om i) / 2 - c = (fin_pred γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma, sub_zero, hp]
  linarith

theorem smul_character_orthogonality_independence {γ : ℝ} (hγ : 0 ≤ γ) (om : ℕ → ℝ) (i : ℕ) :
    scaled_length γ 0 (fun k => γ * om k) i = γ * scaled_length 1 0 om i := by
  have hp : fin_pred γ (fun k => γ * om k) i = γ * fin_pred 1 om i := by
    cases i with
    | zero =>
      rw [base_case_weighted_analytic_order_sum_bounds_3, base_case_weighted_analytic_order_sum_bounds_3, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3, succ_step_weighted_analytic_order_sum_bounds_3]
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma, sub_zero, hp]
  rw [show (γ * fin_pred 1 om i + γ * om i) / 2 = γ * ((fin_pred 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    max_mul_nonneg_distrib hγ, max_mul_nonneg_distrib hγ]
  ring

theorem nonneg_iterate_step_gap_bounds (γ e : ℝ) (N i : ℕ) : 0 ≤ fold_list γ e N i := by
  cases N with
  | zero => simp [zero_base_density_concentration_iteration]
  | succ N => rw [succ_step_weighted_analytic_order_sum_bounds_2]; exact nonneg_depth_threshold_counting_4 _ _ _ _

theorem antitone_in_i {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (fold_list γ e N) := by
  induction N with
  | zero => intro a b _; simp [zero_base_density_concentration_iteration]
  | succ N ih => rw [succ_step_weighted_analytic_order_sum_bounds_2]; exact antitone_weighted_analytic_order_sum_bounds_2 ih

theorem step_bound_iterate_step_gap_bounds {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : fold_list γ e N i ≤ fold_list γ e N (i + 1) + max γ 0 := by
  have hg : 0 ≤ max γ 0 := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [zero_base_density_concentration_iteration, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : fin_pred γ (fold_list γ e N) i ≤ fin_pred γ (fold_list γ e N) (i + 1) + max γ 0 := by
      rw [succ_step_weighted_analytic_order_sum_bounds_3]
      cases i with
      | zero => rw [base_case_weighted_analytic_order_sum_bounds_3]
      | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3]; exact ih k
    have a1 := max_inequality_with_addend hg (show (fin_pred γ (fold_list γ e N) i + fold_list γ e N i) / 2 - e ≤
      (fin_pred γ (fold_list γ e N) (i + 1) + fold_list γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := max_inequality_with_addend hg (show (fold_list γ e N i + fold_list γ e N (i + 1)) / 2 - e ≤
      (fold_list γ e N (i + 1) + fold_list γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [succ_step_weighted_analytic_order_sum_bounds_2]
    simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
    linarith

theorem upper_bound_N4 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : fold_list γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, fold_list γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [zero_base_density_concentration_iteration]
    | succ N ih =>
      have n0 := nonneg_iterate_step_gap_bounds γ e N 0
      have n1 := nonneg_iterate_step_gap_bounds γ e N 1
      have a1 : fold_list γ e N 1 ≤ fold_list γ e N 0 := antitone_in_i he N (Nat.zero_le 1)
      have hg : max γ 0 ≤ 1 := max_le hγ zero_le_one
      have hg0 : 0 ≤ max γ 0 := le_max_right γ 0
      have bound_iterated : scaled_error_bound_gamma γ e (fold_list γ e N) 0 ≤ (fold_list γ e N 0 + max γ 0 + fold_list γ e N 0) / 2 := by
        unfold scaled_error_bound_gamma; rw [base_case_weighted_analytic_order_sum_bounds_3]; exact max_le (by linarith) (by linarith)
      have k_leq_R_bound : error_bound_no_gamma e (fold_list γ e N) 0 ≤ (fold_list γ e N 0 + fold_list γ e N 1) / 2 := by
        show max ((fold_list γ e N 0 + fold_list γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : fold_list γ e (N + 1) 0 = (scaled_error_bound_gamma γ e (fold_list γ e N) 0 + error_bound_no_gamma e (fold_list γ e N) 0) / 2 := by
        rw [succ_step_weighted_analytic_order_sum_bounds_2]; rfl
      rw [ht]
      push_cast
      linarith
  exact (antitone_in_i he N (Nat.zero_le i)).trans (h0 N)

theorem zero_gamma {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : fold_list γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [succ_step_weighted_analytic_order_sum_bounds_2, ih]
    funext i
    have hg : max γ 0 = 0 := max_eq_right hγ
    have hp : fin_pred γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [base_case_weighted_analytic_order_sum_bounds_3, hg]; simp
      | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((fin_pred γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem measurable_in_gamma {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => fold_list (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [zero_base_density_concentration_iteration, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ => fin_pred (γ μ) (fold_list (γ μ) e N) i := by
      cases i with
      | zero => simp only [base_case_weighted_analytic_order_sum_bounds_3]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [succ_step_weighted_analytic_order_sum_bounds_3]; exact ih k
    have hx : Measurable fun μ => max ((fin_pred (γ μ) (fold_list (γ μ) e N) i + fold_list (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ => max ((fold_list (γ μ) e N i + fold_list (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [succ_step_weighted_analytic_order_sum_bounds_2, scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
    exact (hx.add hy).div_const 2

theorem homogeneous_depth_threshold_counting_2 {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : fold_list γ 0 N = fun i => γ * fold_list 1 0 N i := by
  induction N with
  | zero => funext i; simp [zero_base_density_concentration_iteration]
  | succ N ih => rw [succ_step_weighted_analytic_order_sum_bounds_2, succ_step_weighted_analytic_order_sum_bounds_2, ih]; funext i; exact smul_character_orthogonality_independence hγ _ i

theorem monotone_in_e_weighted_analytic_order_sum_bounds {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : fold_list γ e N i ≤ fold_list γ 0 N i := by
  induction N generalizing i with
  | zero => simp [zero_base_density_concentration_iteration]
  | succ N ih =>
    rw [succ_step_weighted_analytic_order_sum_bounds_2, succ_step_weighted_analytic_order_sum_bounds_2]
    exact (antitone_in_e_weighted_analytic_order_sum_bounds he _ i).trans (mono_weighted_analytic_order_sum ih i)

theorem lower_bound_with_e {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : fold_list γ 0 N i - e * N ≤ fold_list γ e N i := by
  induction N generalizing i with
  | zero => simp [zero_base_density_concentration_iteration]
  | succ N ih =>
    have hc : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := shift_lower_bound (γ := γ) hc (fold_list γ 0 N) i
    have h2 := mono_weighted_analytic_order_sum (γ := γ) (e := 0) (om := fun k => fold_list γ 0 N k - e * N) (subspace_membership_implies_domain := fold_list γ e N)
      (fun k => by show fold_list γ 0 N k - e * N ≤ fold_list γ e N k; linarith [ih k]) i
    have h3 := lower_bound_e (γ := γ) he (fold_list γ e N) i
    rw [succ_step_weighted_analytic_order_sum_bounds_2, succ_step_weighted_analytic_order_sum_bounds_2]
    push_cast
    linarith

theorem gamma_scaling_bounds_iterate_step_gap_bounds {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * fold_list 1 0 N i - e * N ≤ fold_list γ e N i ∧ fold_list γ e N i ≤ γ * fold_list 1 0 N i := by
  have hs : fold_list γ 0 N i = γ * fold_list 1 0 N i := by rw [homogeneous_depth_threshold_counting_2 hγ N]
  exact ⟨hs ▸ lower_bound_with_e he N i, hs ▸ monotone_in_e_weighted_analytic_order_sum_bounds he N i⟩

theorem lipschitz_in_om_weighted_analytic_order_sum_bounds_2 {γ γ' D : ℝ} {om subspace_membership_implies_domain : ℕ → ℝ} (h : ∀ i, |om i - subspace_membership_implies_domain i| ≤ D) (i : ℕ) :
    |fin_pred γ om i - fin_pred γ' subspace_membership_implies_domain i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [base_case_weighted_analytic_order_sum_bounds_3, base_case_weighted_analytic_order_sum_bounds_3, show om 0 + max γ 0 - (subspace_membership_implies_domain 0 + max γ' 0) = (om 0 - subspace_membership_implies_domain 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [succ_step_weighted_analytic_order_sum_bounds_3, succ_step_weighted_analytic_order_sum_bounds_3]; linarith [h k]

theorem lipschitz_in_om_weighted_analytic_order_sum_bounds_3 {γ γ' e D : ℝ} {om subspace_membership_implies_domain : ℕ → ℝ} (h : ∀ i, |om i - subspace_membership_implies_domain i| ≤ D) (i : ℕ) :
    |scaled_length γ e om i - scaled_length γ' e subspace_membership_implies_domain i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (lipschitz_in_om_weighted_analytic_order_sum_bounds_2 (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((fin_pred γ om i + om i) / 2 - e) ((fin_pred γ' subspace_membership_implies_domain i + subspace_membership_implies_domain i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(fin_pred γ om i + om i) / 2 - e - ((fin_pred γ' subspace_membership_implies_domain i + subspace_membership_implies_domain i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have double_poly_map := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((subspace_membership_implies_domain i + subspace_membership_implies_domain (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((subspace_membership_implies_domain i + subspace_membership_implies_domain (i + 1)) / 2 - e)| ≤ D)
  have h_mem_lattice_2 := abs_le.1 m1
  have h_mem_lattice_4 := abs_le.1 double_poly_map
  simp only [scaled_length, scaled_error_bound_gamma, error_bound_no_gamma]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem gamma_lipschitz {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |fold_list γ e N i - fold_list γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [zero_base_density_concentration_iteration]
  | succ N ih =>
    rw [succ_step_weighted_analytic_order_sum_bounds_2, succ_step_weighted_analytic_order_sum_bounds_2]
    refine (lipschitz_in_om_weighted_analytic_order_sum_bounds_3 ih i).trans (le_of_eq ?_)
    push_cast
    ring

end additive_combinatorics_sieve.iterate_step_gap_bounds.relation_path_of_length
