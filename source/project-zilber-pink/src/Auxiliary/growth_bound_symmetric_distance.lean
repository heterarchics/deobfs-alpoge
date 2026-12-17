module
public import Auxiliary.factorization_relations
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace cone_color_count
open Finset Filter
set_option linter.unusedSectionVars false

lemma growth_bound_implies_base_inequality {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  simp only [Function.comp]
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' hr0.le]

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : indexed_function K V → ℝ}

noncomputable def teichm_ller_lift (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  lift_equiv (x u = x v ∧ x u = x w)

noncomputable def g (φ : indexed_function K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (mk_indexed_function (teichm_ller_lift K Bool u v w))) / Real.log 2
noncomputable def d (φ : indexed_function K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma multiplicative_submultiplicative.phi_monotone_in_cardinality (h : multiplicative_submultiplicative φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (mk_indexed_function (teichm_ller_lift K X u v w)) ≤ φ (mk_indexed_function (teichm_ller_lift K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.sub_2 (fun _ => f) fun x => by simp [teichm_ller_lift]

lemma multiplicative_submultiplicative.phi_power_over_function_space (h : multiplicative_submultiplicative φ) (n u v w) :
    φ (mk_indexed_function (teichm_ller_lift K (Fin n → X) u v w)) = φ (mk_indexed_function (teichm_ller_lift K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [nat_poly_bound_growth_bound_predicates, teichm_ller_lift, indicator_prod_eq_forall, funext_iff, forall_and]

lemma multiplicative_submultiplicative.phi_ge_one (h : multiplicative_submultiplicative φ) [Nonempty X] (u v w) : 1 ≤ φ (mk_indexed_function (teichm_ller_lift K X u v w)) :=
  h.lam_ge_1 _ (fun _ => Classical.arbitrary X) (by simp [teichm_ller_lift])

lemma multiplicative_submultiplicative.g_is_nonneg (h : multiplicative_submultiplicative φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.phi_ge_one (X := Bool) u v w)) (by positivity)
lemma multiplicative_submultiplicative.d_is_nonneg (h : multiplicative_submultiplicative φ) (u v) : 0 ≤ d φ u v := h.g_is_nonneg u v v

lemma multiplicative_submultiplicative.phi_on_bool_equals_two_pow_g (h : multiplicative_submultiplicative φ) (u v w) : φ (mk_indexed_function (teichm_ller_lift K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (by linarith [h.phi_ge_one (X := Bool) u v w])).symm

private lemma exponential_growth_comparison_cone_color_count {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  growth_bound_implies_base_inequality 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma multiplicative_submultiplicative.augmentation_equals_unipotent (h : multiplicative_submultiplicative φ) [Nonempty X] (u v w) :
    φ (mk_indexed_function (teichm_ller_lift K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.phi_monotone_in_cardinality hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.g_is_nonneg u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.phi_power_over_function_space, h.phi_on_bool_equals_two_pow_g, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (exponential_growth_comparison_cone_color_count Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (exponential_growth_comparison_cone_color_count Fintype.card_ne_zero (zero_lt_one.trans_le (h.phi_ge_one u v w)) (by positivity)
      q.2 p.1)

lemma multiplicative_submultiplicative.phi_upper_bound_by_two_pow (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (mk_indexed_function (teichm_ller_lift K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show teichm_ller_lift K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  · rw [h.augmentation_equals_unipotent, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) hr (h.g_is_nonneg u v w)

lemma multiplicative_submultiplicative.phi_lower_bound_by_two_pow (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (mk_indexed_function (teichm_ller_lift K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.augmentation_equals_unipotent, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.g_is_nonneg u v w)

lemma le_of_pairwise_le_left {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma approximation_data_structure_inner_product_convergence.move (u v : V) (G : X → (V → Y) → K) : approximation_data_structure_inner_product_convergence (eval_at_o u G) (proj_second_component (teichm_ller_lift K X u v v) (eval_at_o v G)) := by
  rcases eq_or_ne u v with rfl | huv
  · exact approximation_data_structure_inner_product_convergence.sub' (fun _ p => (p.1, p)) fun z => by simp [proj_second_component, eval_at_o, teichm_ller_lift]
  · exact (approximation_data_structure_inner_product_convergence.factorization_sum_product_general v (fun _ _ => 1) (G := fun t z => lift_equiv ((z u).1 = t) * G t fun w => (z w).2)
      fun z => by simp [eval_at_o]).trans
      (approximation_data_structure_inner_product_convergence.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
        simp [eval_at_o, proj_second_component, teichm_ller_lift, Ne.symm huv])

lemma multiplicative_submultiplicative.move (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (mk_indexed_function (eval_at_o u G)) ≤ 2 ^ (r * d φ u v) * φ (mk_indexed_function (eval_at_o v G)) :=
  (h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.move u v G)).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.phi_upper_bound_by_two_pow hr u v v) (h.s_nonneg _)

lemma distance_symmetric_cone_color_count (u v) : d φ u v = d φ v u := by
  unfold d g teichm_ller_lift
  simp only [and_self, eq_comm]

lemma multiplicative_submultiplicative.distance_self_zero_cone_color_count (h : multiplicative_submultiplicative φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.sub_2 (fun _ => @id Bool) fun x => by simp [teichm_ller_lift]).trans
    (h.log_height_bound_by_absolute_values u fun _ : Bool => (1:K))) (h.phi_ge_one (X := Bool) u u u)]

lemma multiplicative_submultiplicative.distance_bounded_by_one (h : multiplicative_submultiplicative φ) (u v) : d φ u v ≤ 1 := by
  have := h.sum_beta_bound (G := teichm_ller_lift K Bool u v v)
    (fun b x => lift_equiv (x u = b) * lift_equiv (x v = b))
    (fun x => by simp only [teichm_ller_lift, Fintype.sum_bool]; cases x u <;> cases x v <;> simp)
    fun b => (h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.unit_avoidance_subset u (fun t => lift_equiv (t = b)) (fun _ t => t) fun x => rfl)).trans
      (h.log_height_bound_by_absolute_values v fun t : Bool => lift_equiv (t = b))
  exact le_of_pairwise_le_left ((h.phi_on_bool_equals_two_pow_g u v v).symm.trans_le (by simpa using this))

lemma multiplicative_submultiplicative.three_way_shifted_sum (h : multiplicative_submultiplicative φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := lift_equiv (s = z w)
  have h2 : φ (mk_indexed_function (eval_at_o v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.distance_self_zero_cone_color_count, Real.rpow_zero]; exact h.log_height_bound_by_absolute_values v fun p : Bool × Bool => lift_equiv (p.1 = p.2)
    · exact (h.sub_2 (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [teichm_ller_lift, eval_at_o, G, Ne.symm hvw]).trans (h.phi_on_bool_equals_two_pow_g v w w).le
  refine le_of_pairwise_le_left ((h.phi_on_bool_equals_two_pow_g u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.sub_2 (fun _ b => (b, b)) fun x => by simp [teichm_ller_lift, eval_at_o, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma multiplicative_submultiplicative.matrix_full_rank (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (mk_indexed_function fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.weighted_sum_eq p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.log_height_bound_by_absolute_values q fun pr : X × Y => b pr.2 pr.1)))

end cone_color_count
