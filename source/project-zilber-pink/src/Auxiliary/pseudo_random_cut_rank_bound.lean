module
public import Auxiliary.cone_transfer_extension
public import Auxiliary.molin_kernel_matrix
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Algebra.ZMod
public import Auxiliary.sorting_network

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X]
  [Fintype Y] {φ : indexed_function K V → ℝ}

lemma multiplicative_submultiplicative.pseudo_random_multiplicative_bound (h : multiplicative_submultiplicative φ) (F G : (V → X) → K) {a b : ℝ} (ha : φ (mk_indexed_function F) ≤ 2 ^ a)
    (hb : φ (mk_indexed_function G) ≤ 2 ^ b) : φ (mk_indexed_function fun x => F x * G x) ≤ 2 ^ (a + b) := by
  rw [Real.rpow_add two_pos]
  exact (h.sub_2 (fun _ x => (x, x)) fun _ => rfl).trans
    ((h.mul' F G).trans_le (mul_le_mul ha hb (h.s_nonneg _) (by positivity)))
lemma multiplicative_submultiplicative.pseudo_random_equality_bound (h : multiplicative_submultiplicative φ) {r : ℝ} (hr : (Fintype.card Y : ℝ) ≤ 2 ^ r) (u v : V) (f g : X → Y) :
    φ (mk_indexed_function fun x => lift_equiv (f (x u) = g (x v))) ≤ 2 ^ (r * d φ u v) := by
  simpa using h.matrix_full_rank hr u v (fun y i => lift_equiv (f y = i)) fun y i => lift_equiv (i = g y)

open Classical in
lemma linear_functional_nonneg_on_metrics (L : (V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ S : V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n : ℕ) :
    ∀ g : V → V → ℝ, #{p : V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) →
    (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u + g v v - 2 * g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn h0 hs ht
  by_cases hE : (univ.filter fun p : V × V => g p.1 p.2 ≠ 0).Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hE
    rw [show (fun u v => g u u + g v v - 2 * g u v) = 0 by ext; simp [hE], map_zero]
  obtain ⟨⟨a, b⟩, hab, hm⟩ := Finset.exists_min_image _ (fun p => g p.1 p.2) hE
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at hab hm
  have hθ : 0 < g a b := (h0 a b).lt_of_ne' hab
  have hC : ∀ u v, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun u v hu boolean_component_weight =>
    (le_min (hm _ _ hu.ne') (hm _ _ boolean_component_weight.ne')).trans (by rw [hs a u]; exact ht u a v)
  have key := ih _ ?_ (fun u v => g u v - if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => sub_nonneg.2 (by split_ifs with h; exacts [hC u v h.1 h.2, h0 u v]))
    (fun u v => by rw [hs u v, if_congr and_comm rfl rfl]) fun u v w => by
    by_cases huw : 0 < g a u ∧ 0 < g a w
    · by_cases boolean_component_weight : 0 < g a v
      · rw [if_pos ⟨huw.1, boolean_component_weight⟩, if_pos ⟨boolean_component_weight, huw.2⟩, if_pos huw, min_sub_sub_right]
        linarith [ht u v w]
      · rw [if_pos huw, if_neg fun h => boolean_component_weight h.2, le_antisymm (not_lt.1 fun hc =>
          boolean_component_weight ((lt_min huw.1 hc).trans_le (ht a u v))) (h0 u v)]
        exact (min_le_left _ _).trans (by linarith [hC u w huw.1 huw.2])
    · rw [if_neg huw, sub_zero]
      refine (min_le_min ?_ ?_).trans (ht u v w) <;> split_ifs <;> linarith
  · convert add_nonneg key (smul_nonneg hθ.le (hL fun u => 0 < g a u)) using 1
    rw [← map_smul, ← map_add]
    congr 1
    ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu : 0 < g a u <;> by_cases boolean_component_weight : 0 < g a v <;> simp [hu, boolean_component_weight] <;> ring
  rw [← hn]
  refine card_lt_card ((ssubset_iff_of_subset fun p => ?_).2 ⟨(a, b), by simpa using hab, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun hp h => hp (by rw [h, if_neg fun c => by linarith [hC _ _ c.1 c.2]]; simp)
  · have h_idempotent_11 : 0 < g a a := (lt_min hθ (hs a b ▸ hθ : 0 < g b a)).trans_le (ht a b a)
    simp [h_idempotent_11, hθ]

noncomputable def ν' (T : (V → Y) → K) (U : indexed_function K V) : ℝ :=
  (sInf {J | representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f} : ℕ)
lemma nu_prime_witnessed {T : (V → Y) → K} {t} (ht : T t ≠ 0) (U : indexed_function K V) :
    ∃ J, ν' T U = (J : ℕ) ∧ representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f := by
  classical
  exact ⟨_, rfl, Nat.sInf_mem (s := {J | representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f}) ⟨_,
    representable_as_sum.of_exists_and_bound (P := (approximation_data_structure_inner_product_convergence · T)) _ (fun y => delta_cone_dominates U.f y T t ht) rfl
      (funext fun x => by simp [Finset.sum_apply])⟩⟩
lemma nu_prime_le_witness {T : (V → Y) → K} {J} {U : indexed_function K V} (h : representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f) :
    ν' T U ≤ J := by
  unfold ν'
  exact_mod_cast Nat.sInf_le (s := {J | representable_as_sum (fun S => approximation_data_structure_inner_product_convergence S T) J U.f}) h
lemma nu_prime_is_natural {T : (V → Y) → K} {t} (ht : T t ≠ 0) : subadditive_monotone_functional (ν' T) := by
  refine ⟨fun S U h => ?_, fun X _ F G => ?_, fun X _ => ?_⟩
  · obtain ⟨A, hA⟩ := h
    obtain ⟨J, e, s, hs, hU⟩ := nu_prime_witnessed ht U
    rw [e]
    refine nu_prime_le_witness ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v)) * s i y,
      fun i => approximation_data_structure_inner_product_convergence.trans ⟨A, fun _ => rfl⟩ (hs i), funext fun x => ?_⟩
    simp only [hA, hU, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  · obtain ⟨J, e, left_kernel_of_one_minus_eps⟩ := nu_prime_witnessed ht (mk_indexed_function F)
    obtain ⟨J', e', hJ'⟩ := nu_prime_witnessed ht (mk_indexed_function G)
    rw [e, e']
    exact_mod_cast nu_prime_le_witness (left_kernel_of_one_minus_eps.add hJ')
  · simp only [ν', Nat.cast_eq_zero, Nat.sInf_eq_zero]
    exact .inl ⟨Fin.elim0, fun i => i.elim0, by simp⟩

theorem dual_rep (S : (V → X) → K) (T : (V → Y) → K) {t} (ht : T t ≠ 0)
    (H : ∀ φ, multiplicative_submultiplicative φ → φ (mk_indexed_function S) ≤ φ (mk_indexed_function T)) :
    ∃ m J, 0 < m ∧ J ≤ 2 ^ m ∧ representable_as_sum (fun R => approximation_data_structure_inner_product_convergence R (nat_poly_bound_growth_bound_predicates m T)) J (nat_poly_bound_growth_bound_predicates m S) := by
  by_contra! kernel_nonzero
  have existence_special_eigenvector : ∀ m, nat_poly_bound_growth_bound_predicates m T (fun v _ => t v) ≠ 0 := fun m => by simp [nat_poly_bound_growth_bound_predicates, ht]
  let p : ℕ → indexed_function K V → ℝ := fun m => ((2 : ℝ) ^ m)⁻¹ • fun W => ν' (nat_poly_bound_growth_bound_predicates m T) (mk_indexed_function (nat_poly_bound_growth_bound_predicates m S) * W)
  have h_map_algebra : ∀ m, subadditive_monotone_functional (p m) := fun m =>
    card_function_is_cone.smul _ (card_function_is_cone.tr _ (nu_prime_is_natural (existence_special_eigenvector m)) _) _ (by positivity)
  have hp1 : ∀ n, 1 ≤ p (n + 1) 1 := fun n => by
    obtain ⟨J, e, left_kernel_of_one_minus_eps⟩ := nu_prime_witnessed (existence_special_eigenvector (n + 1)) (mk_indexed_function (nat_poly_bound_growth_bound_predicates (n + 1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul, card_function_is_cone.one _ (nu_prime_is_natural (existence_special_eigenvector _)), e]
    rw [le_inv_mul_iff₀ (by positivity), mul_one]
    exact_mod_cast (not_le.1 fun h => kernel_nonzero _ _ n.succ_pos h left_kernel_of_one_minus_eps).le
  have hst : ∀ n W, 2 * p (n + 1) (mk_indexed_function T * W) ≤ p n (mk_indexed_function S * W) := fun n W => by
    obtain ⟨J, e, s, hs, hG⟩ := nu_prime_witnessed (existence_special_eigenvector n) (mk_indexed_function (nat_poly_bound_growth_bound_predicates n S) * (mk_indexed_function S * W))
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      show (2 : ℝ) * (2 ^ (n + 1))⁻¹ = (2 ^ n)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (((nu_prime_is_natural (existence_special_eigenvector (n + 1))).mono
      (mk_indexed_function (nat_poly_bound_growth_bound_predicates (n + 1) S) * (mk_indexed_function T * W)) (mk_indexed_function (proj_second_component (proj_second_component (nat_poly_bound_growth_bound_predicates n S) (proj_second_component S W.f)) T))
      (approximation_data_structure_inner_product_convergence.sub' (S := proj_second_component (nat_poly_bound_growth_bound_predicates (n + 1) S) (proj_second_component T W.f))
        (fun _ z => ((Fin.tail z.1, z.1 0, z.2.2), z.2.1)) fun z => by
        simp [proj_second_component, nat_poly_bound_growth_bound_predicates, Fin.prod_univ_succ, Fin.tail]; ring)).trans
      (e ▸ nu_prime_le_witness ⟨fun i => proj_second_component (s i) T, fun i => (approximation_data_structure_inner_product_convergence.mul (hs i) (approximation_data_structure_inner_product_convergence.identity_2 T)).trans
        (approximation_data_structure_inner_product_convergence.sub' (fun _ q => Fin.cons q.2 q.1) fun z => by
          simp [proj_second_component, nat_poly_bound_growth_bound_predicates, Fin.prod_univ_succ, mul_comm]), funext fun z => ?_⟩)) (by positivity)
    have := congrFun hG fun v => (z v).1
    simp only [proj_second_component, Finset.sum_apply, ← Finset.sum_mul] at this ⊢
    rw [← this]
    rfl
  obtain ⟨f, hf, f1, hR⟩ := card_function_is_cone.ultralimit
    (Set.range fun W : indexed_function K V => ((2 : ℝ), mk_indexed_function T * W, (1 : ℝ), mk_indexed_function S * W))
    (fun r => 2 * p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    have e1 : 1 ≤ ε * ∑ n ∈ range (N + 1), p n 1 := by
      have := Finset.sum_le_sum fun n (_ : n ∈ range N) => hp1 n
      rw [sum_range_succ', ← mul_inv_cancel₀ hε.ne']
      simp at this
      gcongr
      linarith [(h_map_algebra 0).s_nonneg 1]
    refine ⟨_, card_function_is_cone.height_sum_le_bounded_arithmetic_instances_3 p h_map_algebra (N + 1), ?_, ?_⟩
    · rw [Finset.sum_apply]
      exact pos_of_mul_pos_right (one_pos.trans_le e1) hε.le
    rintro _ ⟨W, rfl⟩
    have e2 := Finset.sum_le_sum fun n (_ : n ∈ range N) => hst n W
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_left e1 ((h_map_algebra 0).s_nonneg (mk_indexed_function T * W))
    dsimp only
    simp only [Finset.sum_apply, ← Finset.mul_sum] at e2 ⊢
    rw [sum_range_succ' (fun n => p n (mk_indexed_function T * W)), sum_range_succ (fun n => p n (mk_indexed_function S * W))]
    linarith [(h_map_algebra N).s_nonneg (mk_indexed_function S * W)]
  obtain ⟨φ, hφ, card_le_k⟩ := subadditive_monotone_functional.closure_transfer_across_spans hf f1 {((2 : ℝ), mk_indexed_function T, (1 : ℝ), mk_indexed_function S)} (by
    rintro _ rfl U
    exact hR _ ⟨U, rfl⟩)
  have h1 : 2 * φ (mk_indexed_function T) ≤ 1 * φ (mk_indexed_function S) := card_le_k _ rfl
  linarith [H φ hφ, hφ.lam_ge_1 T t ht]

omit [Fintype X] in
lemma approximation_data_structure_inner_product_convergence.name {τ : Type} [Fintype τ] {Z : τ → Type} [∀ t, Fintype (Z t)] {S : τ → (V → X) → K}
    {T : (V → Y) → K} (g : V → (Σ t, Z t) → Y) (h : ∀ t, approximation_data_structure_inner_product_convergence (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H : ∀ z : V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    approximation_data_structure_inner_product_convergence (∑ t, S t) T := by
  choose A hA using h
  refine .trans (T := fun z : V → Σ t, Z t => T fun v => g v (z v))
    ⟨fun v x s => A s.1 v x s.2, fun x => ?_⟩ (approximation_data_structure_inner_product_convergence.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_of_injective (fun s v => ⟨s.1, s.2 v⟩) ?_ _ _ (fun z hz => ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl := congrArg Sigma.fst (congrFun e default)
    simp_all [funext_iff]
  · exact mul_eq_zero_of_right _ (Classical.byContradiction fun hT =>
      hz ⟨⟨_, fun v => cast (congrArg Z (H z hT v)) (z v).2⟩,
        funext fun v => Sigma.ext (H z hT v).symm (cast_heq _ _)⟩)

end cone_color_count
