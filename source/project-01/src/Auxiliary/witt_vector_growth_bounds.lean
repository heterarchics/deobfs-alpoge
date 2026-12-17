module
public import Auxiliary.factorization_divisibility
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace cone_color_count
open Finset Filter
set_option linter.unusedSectionVars false

lemma exponential_growth_implies_leq {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra hc
  have hr : 1 < x / y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx : 0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ : indexed_function K V → ℝ}

noncomputable def teichm_ller_lift (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  is_unit_of_is_unit_submodule (x u = x v ∧ x u = x w)

noncomputable def g (φ : indexed_function K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (matrix_power (teichm_ller_lift K Bool u v w))) / Real.log 2
noncomputable def d (φ : indexed_function K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma multiplicative_submultiplicative.monotone_in_card (h : multiplicative_submultiplicative φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (matrix_power (teichm_ller_lift K X u v w)) ≤ φ (matrix_power (teichm_ller_lift K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.project_x (approximation_data_structure_inner_product_convergence.sub' (fun _ => e) fun x => by simp [teichm_ller_lift])

lemma multiplicative_submultiplicative.power_of_card (h : multiplicative_submultiplicative φ) (n u v w) :
    φ (matrix_power (teichm_ller_lift K (Fin n → X) u v w)) = φ (matrix_power (teichm_ller_lift K X u v w)) ^ n := by
  rw [← h.pow]; congr 2; ext z
  simp [teichm_ller_lift, power_sum_product_bound, prod_ite_eq_ite_all, funext_iff, forall_and]

lemma multiplicative_submultiplicative.phi_ge_one (h : multiplicative_submultiplicative φ) [Nonempty X] (u v w) : 1 ≤ φ (matrix_power (teichm_ller_lift K X u v w)) :=
  h.lam_ge_1 _ (fun _ => Classical.arbitrary X) (by simp [teichm_ller_lift])

lemma multiplicative_submultiplicative.g_nonneg_cone_color_count (h : multiplicative_submultiplicative φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.phi_ge_one u v w)) (Real.log_nonneg one_le_two)
lemma multiplicative_submultiplicative.d_nonneg_cone_color_count (h : multiplicative_submultiplicative φ) (u v) : 0 ≤ d φ u v := h.g_nonneg_cone_color_count ..

lemma multiplicative_submultiplicative.phi_bool_eq_two_pow_g (h : multiplicative_submultiplicative φ) (u v w) : φ (matrix_power (teichm_ller_lift K Bool u v w)) = 2 ^ g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.phi_ge_one u v w))]

lemma multiplicative_submultiplicative.phi_eq_card_pow_g (h : multiplicative_submultiplicative φ) [Nonempty X] (u v w) :
    φ (matrix_power (teichm_ller_lift K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have hq : 0 < Fintype.card X := Fintype.card_pos
  have hg := h.g_nonneg_cone_color_count u v w
  have e : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (a ^ g φ u v w) ^ n = (a ^ n) ^ g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (exponential_growth_implies_leq (C := 2 ^ g φ u v w) 0 (by positivity) fun n => ?_)
    (exponential_growth_implies_leq (C := 2 ^ g φ u v w) 0 (one_pos.trans_le (h.phi_ge_one u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.power_of_card, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.monotone_in_card (Y := Fin (k + 1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.power_of_card, h.phi_bool_eq_two_pow_g, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.monotone_in_card (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.power_of_card, h.phi_bool_eq_two_pow_g, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2

lemma multiplicative_submultiplicative.upper_bound_via_r (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (matrix_power (teichm_ller_lift K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (teichm_ller_lift K X u v w) 0, h.zero]; positivity
  · rw [h.phi_eq_card_pow_g, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg_cone_color_count ..)

lemma multiplicative_submultiplicative.lower_bound_via_r (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (matrix_power (teichm_ller_lift K X u v w)) := by
  have : Nonempty X := Fintype.card_pos_iff.1 (by
    have : (0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.phi_eq_card_pow_g, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.g_nonneg_cone_color_count ..)

lemma rpow_le_iff_le {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma approximation_data_structure_inner_product_convergence.move (u v : V) (G : X → (V → Y) → K) : approximation_data_structure_inner_product_convergence (valuation_comap_exists_bound u G) (kronecker_2 (teichm_ller_lift K X u v v) (valuation_comap_exists_bound v G)) := by
  classical
  by_cases huv : u = v
  · subst huv
    exact approximation_data_structure_inner_product_convergence.sub' (fun _ s => (s.1, s)) fun x => by simp [kronecker_2, teichm_ller_lift]
  · refine approximation_data_structure_inner_product_convergence.trans (T := valuation_comap_exists_bound v fun (t : X) (z : V → X × Y) =>
      is_unit_of_is_unit_submodule ((z u).1 = t) * G t fun w => (z w).2) ?_ ?_
    · exact approximation_data_structure_inner_product_convergence.divides_sum_general v (fun _ _ => (1:K)) fun z => by simp [valuation_comap_exists_bound]
    · exact approximation_data_structure_inner_product_convergence.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [kronecker_2, teichm_ller_lift, valuation_comap_exists_bound, huv]

lemma multiplicative_submultiplicative.move (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (matrix_power (valuation_comap_exists_bound u G)) ≤ 2 ^ (r * d φ u v) * φ (matrix_power (valuation_comap_exists_bound v G)) := by
  refine (h.project_x (approximation_data_structure_inner_product_convergence.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.upper_bound_via_r hr ..) (h.nonneg_s _)

lemma d_symm (u v) : d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [teichm_ller_lift]; congr 1; grind

lemma multiplicative_submultiplicative.d_self_eq_zero (h : multiplicative_submultiplicative φ) (u) : d φ u u = 0 := by
  refine le_antisymm (rpow_le_iff_le ?_) (h.d_nonneg_cone_color_count ..)
  rw [d, ← h.phi_bool_eq_two_pow_g, Real.rpow_zero]
  convert h.multiplicative_coord_bound u fun _ : Bool => (1:K) using 3; ext; simp [teichm_ller_lift]

lemma multiplicative_submultiplicative.pseudo_metric_bounded_by_one (h : multiplicative_submultiplicative φ) (u v) : d φ u v ≤ 1 := by
  refine rpow_le_iff_le ?_
  rw [d, ← h.phi_bool_eq_two_pow_g, Real.rpow_one]
  refine (h.norm_finset_sum_le_padic_norm_bounds_and_embeddings (fun (b : Bool) x => (if x u = b then 1 else 0) * if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [teichm_ller_lift]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.multiplicative_coord_bound v fun s => if s = b then 1 else 0)
    exact h.project_x (approximation_data_structure_inner_product_convergence.implies_loc u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)

lemma multiplicative_submultiplicative.triangular_map (h : multiplicative_submultiplicative φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  refine rpow_le_iff_le ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z : V → Bool) => is_unit_of_is_unit_submodule (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.phi_bool_eq_two_pow_g u w, ← h.phi_bool_eq_two_pow_g v w]
  refine (h.project_x (approximation_data_structure_inner_product_convergence.sub' (fun _ s => (s, s)) fun x => by simp [teichm_ller_lift, valuation_comap_exists_bound])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases ratio_le_sum_cross : v = w
  · subst ratio_le_sum_cross
    exact (h.multiplicative_coord_bound v fun s : Bool × Bool => is_unit_of_is_unit_submodule (s.1 = s.2)).trans (h.phi_ge_one ..)
  · exact h.project_x (approximation_data_structure_inner_product_convergence.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [teichm_ller_lift, valuation_comap_exists_bound, ratio_le_sum_cross])

lemma multiplicative_submultiplicative.lifts_to_property (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (matrix_power fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) := by
  refine (h.project_x (approximation_data_structure_inner_product_convergence.weighted_sum_eq p a fun i z => b (z q) i)).trans 
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.multiplicative_coord_bound q fun s : X × Y => b s.2 s.1)

end cone_color_count
