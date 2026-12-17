module
public import Auxiliary.metric_preserving_lift
public import Auxiliary.molin_kernel_matrix
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Auxiliary.sorting_network

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X] [Fintype Y]
  {φ : indexed_function K V → ℝ}

lemma multiplicative_submultiplicative.height_mul_bound_cone_color_count (h : multiplicative_submultiplicative φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (matrix_power F) ≤ 2 ^ a)
    (hb : φ (matrix_power G) ≤ 2 ^ b) : φ (matrix_power fun x => F x * G x) ≤ 2 ^ (a + b) := by
  refine (h.sub_2 (T := kronecker_2 F G) (fun _ s => (s, s)) fun _ => rfl).trans ?_
  rw [h.mul', Real.rpow_add two_pos]; exact mul_le_mul ha hb (h.nonneg_s _) (by positivity)
lemma multiplicative_submultiplicative.height_equality_test_bound (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (matrix_power fun x => is_unit_of_is_unit_submodule (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa only [sum_ite_eq_left] using h.lifts_to_property hr u v (fun s i => is_unit_of_is_unit_submodule (f s = i)) fun s i => is_unit_of_is_unit_submodule (i = g s)

open Classical in
lemma triangle_inequality_preserved_by_linear_functional (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn g_at_base log2_color_count gt
  rcases ({p : V × V | g p.1 p.2 ≠ 0} : Finset _).eq_empty_or_nonempty with e | e
  · have : ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]; exact (map_zero L).ge
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p : V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have theta_nonvanishing_teichmuller_lift_congruence : 0 < g a b := (g_at_base ..).lt_of_ne' h1
  have tr : ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gt ..)
  have ge : ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (log2_color_count .. ▸ p) q).ne'
  have := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => by split_ifs with q; exacts [sub_nonneg.2 (ge q.1 q.2), by simp [g_at_base]])
    (fun u v => by simp only [log2_color_count u v, and_comm]) fun u v w => by
      have := gt u v w; have := g_at_base u v; have := g_at_base v w; have := g_at_base u w
      have := @tr a u v; have := @ge u w
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  · refine (add_nonneg this (mul_nonneg theta_nonvanishing_teichmuller_lift_congruence.le (hL fun u => 0 < g a u))).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  · rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      rw [e, if_neg fun q => (theta_nonvanishing_teichmuller_lift_congruence.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · simpa [theta_nonvanishing_teichmuller_lift_congruence, tr theta_nonvanishing_teichmuller_lift_congruence (log2_color_count .. ▸ theta_nonvanishing_teichmuller_lift_congruence)] using q (x := (a, b)) (by simpa using h1)

noncomputable def ν' (T : (V → Y) → K) (U : indexed_function K V) : ℝ :=
  (sInf {J | representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f} : ℕ)
lemma min_cut_rank_attained {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : indexed_function K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f := by
  classical
  refine ⟨_, rfl, Nat.sInf_mem (s := {J | representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f})
    ⟨_, representable_as_sum.of_le_pow_two (P := fun S => approximation_data_structure_inner_product_convergence S T) (fun y x => if x = y then U.f y else 0) (fun y => ?_) rfl
      (by ext x; simp)⟩⟩
  convert indicator_relation U.f y T t ht
lemma min_cut_rank_upper_bound {T : (V → Y) → K} {J} {U : indexed_function K V} (h : representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f) :
    ν' T U ≤ J := Nat.cast_le.2 (Nat.sInf_le h)
lemma min_cut_rank_monotone {T : (V → Y) → K} {t} (ht : T t ≠ 0) : subadditive_monotone_functional (ν' T) where
  mono S U := by
    rintro ⟨A, hA⟩
    obtain ⟨J, e, t, h, hT⟩ := min_cut_rank_attained ht U
    rw [e]
    refine min_cut_rank_upper_bound ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * t i y,
      fun i => approximation_data_structure_inner_product_convergence.trans ⟨A, fun _ => rfl⟩ (h i), funext fun x => ?_⟩
    simp only [hA, hT, Finset.sum_apply, mul_sum]; exact sum_comm
  add X _ F G := by
    obtain ⟨J, e, h⟩ := min_cut_rank_attained ht (matrix_power F); obtain ⟨J', e', h'⟩ := min_cut_rank_attained ht (matrix_power G)
    rw [e, e', ← Nat.cast_add]; exact min_cut_rank_upper_bound (h.add h')
  zero X _ := le_antisymm (by simpa using min_cut_rank_upper_bound (J := 0) ⟨default, fun i => i.elim0, by simp⟩)
    (Nat.cast_nonneg _)

theorem global_map (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, multiplicative_submultiplicative φ → φ (matrix_power S) ≤ φ (matrix_power T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ representable_as_sum (fun R => approximation_data_structure_inner_product_convergence R (power_sum_product_bound m T)) J (power_sum_product_bound m S) := by
  by_contra h
  have ne : ∀ m, power_sum_product_bound m T (fun v _ => t v) ≠ 0 := fun m => by simp [power_sum_product_bound, ht]
  let p : ℕ → indexed_function K V → ℝ := fun m => ((2:ℝ) ^ m)⁻¹ • fun W => ν' (power_sum_product_bound m T) (matrix_power (power_sum_product_bound m S) * W)
  have hp : ∀ m, p m ∈ {ψ | subadditive_monotone_functional ψ} := fun m =>
    cone_submultiplicative_closed.smul _ (cone_submultiplicative_closed.tr _ (min_cut_rank_monotone (ne m)) _) _ (by positivity)
  have h1 : ∀ m, 1 ≤ p (m + 1) 1 := fun m => by
    obtain ⟨J, e, hW⟩ := min_cut_rank_attained (ne (m + 1)) (matrix_power (power_sum_product_bound (m + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [cone_submultiplicative_closed.one _ (min_cut_rank_monotone (ne _)), e, le_inv_mul_iff₀ (by positivity), mul_one]
    exact le_of_not_ge fun hc => h ⟨m + 1, J, by omega, by exact_mod_cast hc, hW⟩
  have step : ∀ m (W : indexed_function K V), ν' (power_sum_product_bound (m + 1) T) (matrix_power (power_sum_product_bound (m + 1) S) * (matrix_power T * W)) ≤
      ν' (power_sum_product_bound m T) (matrix_power (power_sum_product_bound m S) * (matrix_power S * W)) := fun m W => by
    refine ((min_cut_rank_monotone (ne _)).sub_2 (S := kronecker_2 _ (kronecker_2 T W.f)) (T := kronecker_2 T (kronecker_2 (power_sum_product_bound m S) (kronecker_2 S W.f)))
      (fun _ s => (s.2.1, Fin.tail s.1, s.1 0, s.2.2)) fun x => by
        simp only [kronecker_2, power_sum_product_bound, Fin.prod_univ_succ, Fin.tail]; ring).trans ?_
    obtain ⟨J, e, t, ht, hW⟩ := min_cut_rank_attained (ne m) (matrix_power (power_sum_product_bound m S) * (matrix_power S * W))
    rw [e]
    refine min_cut_rank_upper_bound ⟨fun i => kronecker_2 T (t i), fun i => ((approximation_data_structure_inner_product_convergence.Le_refl _).mul (ht i)).trans (approximation_data_structure_inner_product_convergence.sub'
      (fun _ z => Fin.cons z.1 z.2) fun x => by simp [power_sum_product_bound, kronecker_2, Fin.prod_univ_succ]),
      funext fun x => ?_⟩
    have := congrFun hW fun v => (x v).2
    simp only [Finset.sum_apply, kronecker_2, ← mul_sum] at this ⊢
    rw [← this]; rfl
  obtain ⟨f, hf, f1, hR⟩ := cone_submultiplicative_closed.limsup_ratio {r | ∃ W, r = (2, matrix_power T * W, 1, matrix_power S * W)}
      (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hB : (N : ℝ) ≤ (∑ m ∈ range (N + 1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_ : m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [(hp 0).nonneg_s 1]
    refine ⟨_, cone_submultiplicative_closed.G_sum p hp (N + 1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have a1 : ∀ m ∈ range N, 2 * p (m + 1) (matrix_power T * W) ≤ p m (matrix_power S * W) := fun m _ => by
      simp only [p, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show (2:ℝ) * (2 ^ (m + 1))⁻¹ = (2 ^ m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (step m W) (by positivity)
    have a2 := sum_le_sum a1
    have a3 : 1 ≤ ε * (∑ m ∈ range (N + 1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN; nlinarith
    have a_le_t_minus_invR_times_J_with_Q := mul_le_mul_of_nonneg_left a3 ((hp 0).nonneg_s (matrix_power T * W))
    generalize (∑ m ∈ range (N + 1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [(hp N).nonneg_s (matrix_power S * W)]
  obtain ⟨φ, hφ, G⟩ := subadditive_monotone_functional.card_product_bound_T hf f1 {(2, matrix_power T, 1, matrix_power S)} (by rintro _ rfl W; exact hR _ ⟨W, rfl⟩)
  have := G _ rfl
  simp only at this
  linarith [H φ hφ, hφ.lam_ge_1 T t ht]

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, approximation_data_structure_inner_product_convergence (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    approximation_data_structure_inner_product_convergence (∑ t, S t) T := by
  choose A hA using h
  refine approximation_data_structure_inner_product_convergence.trans ⟨fun v x z => A z.1 v x z.2, fun x => ?_⟩ (approximation_data_structure_inner_product_convergence.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma' fun t (y : V → Z t) => (∏ v, A t v (x v) (y v)) * T fun v => g v ⟨t, y v⟩]
  refine Fintype.sum_of_injective (fun q v => ⟨q.1, q.2 v⟩) ?_ _ _
    (fun z hz => by_contra fun hc => hz ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl : t = t' := congrArg Sigma.fst (congrFun e default)
    exact congrArg _ (funext fun v => by simpa using congrFun e v)
  · have := H z (right_ne_zero_of_mul hc)
    exact ⟨⟨_, fun v => cast (congrArg Z (this v)) (z v).2⟩,
      funext fun v => Sigma.ext (this v).symm (cast_heq ..)⟩

end cone_color_count
