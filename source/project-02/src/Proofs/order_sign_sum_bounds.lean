import Proofs.order_weight_cocycle_props

noncomputable section

open Finset

namespace bounded_height_framework.height_bound_conjectures_2.Order

private def order_sign {α : Type} [LinearOrder α] (a b : α) : ℝ :=
  if a < b then 1 else if b < a then -1 else 0

private lemma order_sign_cyclic_bound {α : Type} [LinearOrder α] (a b c : α) :
    |order_sign a b + order_sign b c + order_sign c a| ≤ 1 := by
  unfold order_sign
  split_ifs <;> first | (exfalso; order) | norm_num

private lemma reindex_sum_by_injection {k m : ℕ} (ι : Fin k → Fin m) (H : Fin m → ℝ)
    (b : Fin k → ℝ) : ∑ j, H (ι j) * b j = ∑ q, H q * ∑ j with ι j = q, b j := by
  rw [← Finset.sum_fiberwise Finset.univ ι (fun j => H (ι j) * b j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

private lemma double_sum_reindex_by_injection {k m : ℕ} (ι : Fin k → Fin m) (G : Fin m → Fin m → ℝ)
    (a b : Fin k → ℝ) : ∑ i, ∑ j, G (ι i) (ι j) * a i * b j =
      ∑ p, ∑ q, G p q * (∑ i with ι i = p, a i) * ∑ j with ι j = q, b j := by
  have h1 : ∀ i, ∑ j, G (ι i) (ι j) * a i * b j =
      (∑ q, G (ι i) q * ∑ j with ι j = q, b j) * a i := by
    intro i
    rw [← reindex_sum_by_injection ι (G (ι i)) b, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have h2 := reindex_sum_by_injection ι (fun p => ∑ q, G p q * ∑ j with ι j = q, b j) a
  rw [h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => by ring

private lemma sign_weighted_imaginary_sum {m : ℕ} (w : Fin m → ℂ) :
    ∑ p, ∑ q, order_sign p q * (w p).re * (w q).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
  have hsplit : ∀ p q : Fin m, order_sign p q * (w p).re * (w q).im =
      (if p < q then (w p).re * (w q).im else 0) - if q < p then (w p).re * (w q).im else 0 := by
    intro p q
    unfold order_sign
    split_ifs <;> first | (exfalso; order) | ring
  have ha_applied : ∀ p q : Fin m, (if p < q then (star (w p) * w q).im else 0) =
      (if p < q then (w p).re * (w q).im else 0) - if p < q then (w q).re * (w p).im else 0 := by
    intro p q
    split_ifs
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    · ring
  simp_rw [Finset.sum_filter, ha_applied, hsplit, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun p q => if p < q then (w p).re * (w q).im else 0)]

private lemma sign_sum_bound_via_injection (hP : support_function_variation) {k m : ℕ} (ι : Fin k → Fin m) (v : Fin k → ℂ)
    (frame_derivative_formula : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, order_sign (ι i) (ι j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  set w : Fin m → ℂ := fun p => ∑ i with ι i = p, v i
  have hw : ∑ p, w p = 0 := by
    simp only [w]
    rw [Finset.sum_fiberwise]
    exact frame_derivative_formula
  have hnorm : ∑ p, ‖w p‖ ≤ ∑ i, ‖v i‖ :=
    calc ∑ p, ‖w p‖ ≤ ∑ p, ∑ i with ι i = p, ‖v i‖ :=
          Finset.sum_le_sum fun p _ => norm_sum_le _ _
      _ = ∑ i, ‖v i‖ := Finset.sum_fiberwise Finset.univ ι _
  have hasFDeriv_re_of_hasDerivAt : ∀ p, ∑ i with ι i = p, (v i).re = (w p).re := fun p => by
    simp only [w, Complex.re_sum]
  have hasFDeriv_im_of_hasDerivAt : ∀ p, ∑ i with ι i = p, (v i).im = (w p).im := fun p => by
    simp only [w, Complex.im_sum]
  have hsum : ∑ i, ∑ j, order_sign (ι i) (ι j) * (v i).re * (v j).im =
      ∑ q, ∑ p with p < q, (star (w p) * w q).im := by
    have h := double_sum_reindex_by_injection ι order_sign (fun i => (v i).re) (fun j => (v j).im)
    rw [h]
    simp_rw [hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt]
    exact sign_weighted_imaginary_sum w
  rw [hsum]
  calc _ ≤ (∑ p, ‖w p‖) ^ 2 := hP m w hw
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hnorm 2

private lemma sign_sum_bound_via_linear_order (hP : support_function_variation) {α : Type} [LinearOrder α] {k : ℕ} (y : Fin k → α)
    (v : Fin k → ℂ) (frame_derivative_formula : ∑ i, v i = 0) :
    2 * Real.pi * |∑ i, ∑ j, order_sign (y i) (y j) * (v i).re * (v j).im| ≤
      (∑ i, ‖v i‖) ^ 2 := by
  classical
  set S := Finset.univ.image y
  let φ := S.orderIsoOfFin rfl
  let ι : Fin k → Fin S.card := fun i => φ.symm ⟨y i, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  have hι : ∀ i j, order_sign (y i) (y j) = order_sign (ι i) (ι j) := by
    intro i j
    simp only [order_sign, ι, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  simp_rw [hι]
  exact sign_sum_bound_via_injection hP ι v frame_derivative_formula

section section_start_25

variable {T : Type} [LinearOrder T]

private def order_iso_zpow_apply (z : T ≃o T) (n : ℤ) (t : T) : T := (z.toEquiv ^ n) t

private lemma order_iso_zpow_zero (z : T ≃o T) (t : T) : order_iso_zpow_apply z 0 t = t := by
  simp [order_iso_zpow_apply]

private lemma order_iso_zpow_add (z : T ≃o T) (a b : ℤ) (t : T) :
    order_iso_zpow_apply z (a + b) t = order_iso_zpow_apply z a (order_iso_zpow_apply z b t) := by
  simp [order_iso_zpow_apply, zpow_add, Equiv.Perm.mul_apply]

private lemma order_iso_zpow_one (z : T ≃o T) (t : T) : order_iso_zpow_apply z 1 t = z t := by
  simp [order_iso_zpow_apply]

private lemma zpow_nat_eq_iterate (z : T ≃o T) (n : ℕ) (t : T) : order_iso_zpow_apply z n t = z^[n] t := by
  simp [order_iso_zpow_apply, zpow_natCast, Equiv.Perm.coe_pow]

private lemma zpow_le_iff_le_order_weight_and_properties (z : T ≃o T) (n : ℤ) (a b : T) :
    order_iso_zpow_apply z n a ≤ order_iso_zpow_apply z n b ↔ a ≤ b := by
  induction n using Int.induction_on with
  | zero => simp [order_iso_zpow_zero]
  | succ n ih =>
    rw [add_comm, order_iso_zpow_add, order_iso_zpow_add, order_iso_zpow_one, order_iso_zpow_one, z.le_iff_le, ih]
  | pred n ih =>
    have key : ∀ x, order_iso_zpow_apply z (-(n : ℤ)) x = order_iso_zpow_apply z 1 (order_iso_zpow_apply z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← order_iso_zpow_add]
      congr 1
      ring
    rw [← ih, key a, key b, order_iso_zpow_one, order_iso_zpow_one, z.le_iff_le]

private lemma zpow_lt_iff_lt_order_weight_and_properties (z : T ≃o T) (n : ℤ) (a b : T) :
    order_iso_zpow_apply z n a < order_iso_zpow_apply z n b ↔ a < b := by
  simp only [lt_iff_not_ge, zpow_le_iff_le_order_weight_and_properties]

private lemma commuting_map_commutes_zpow (z : T ≃o T) {g : T → T} (h_cond : ∀ t, g (z t) = z (g t)) (n : ℤ)
    (t : T) : g (order_iso_zpow_apply z n t) = order_iso_zpow_apply z n (g t) := by
  induction n using Int.induction_on generalizing t with
  | zero => simp [order_iso_zpow_zero]
  | succ n ih => rw [add_comm, order_iso_zpow_add, order_iso_zpow_add, order_iso_zpow_one, order_iso_zpow_one, h_cond, ih]
  | pred n ih =>
    have key : ∀ x, order_iso_zpow_apply z (-(n : ℤ)) x = z (order_iso_zpow_apply z (-(n : ℤ) - 1) x) := by
      intro x
      rw [← order_iso_zpow_one, ← order_iso_zpow_add]
      congr 1
      ring
    apply z.injective
    rw [← h_cond, ← key, ← key, ih]

variable (z : T ≃o T) (hz : ∀ s t, ∃ n : ℕ, t < z^[n] s)
include hz

private lemma lt_z_self (s : T) : s < z s := by
  by_contra h
  replace h := not_lt.mp h
  obtain ⟨n, hn⟩ := hz s s
  have : ∀ m : ℕ, z^[m] s ≤ s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (z.monotone ih).trans h
  exact (this n).not_gt hn

private lemma zpow_strict_mono (s : T) : StrictMono fun n : ℤ => order_iso_zpow_apply z n s := by
  refine strictMono_int_of_lt_succ fun n => ?_
  rw [add_comm, order_iso_zpow_add, order_iso_zpow_one]
  exact lt_z_self z hz _

private lemma exists_orbit_bracket (s t : T) :
    ∃ n : ℤ, order_iso_zpow_apply z n s ≤ t ∧ t < order_iso_zpow_apply z (n + 1) s := by
  obtain ⟨M, hM⟩ := hz s t
  obtain ⟨L, hL⟩ := hz t s
  rw [← zpow_nat_eq_iterate] at hM hL
  have ideal_restriction_norm_bound : order_iso_zpow_apply z (-(L : ℤ)) s ≤ t := by
    rw [← zpow_le_iff_le_order_weight_and_properties z L, ← order_iso_zpow_add, add_neg_cancel, order_iso_zpow_zero]
    exact hL.le
  have hbdd : ∀ n : ℤ, order_iso_zpow_apply z n s ≤ t → n ≤ M := fun n hn =>
    ((zpow_strict_mono z hz s).lt_iff_lt.1 (hn.trans_lt hM)).le
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd ⟨M, hbdd⟩ ⟨_, ideal_restriction_norm_bound⟩
  exact ⟨n, hn, lt_of_not_ge fun h => by have := hmax (n + 1) h; omega⟩

private def floor_index (s t : T) : ℤ := Classical.choose (exists_orbit_bracket z hz s t)

private lemma floor_index_spec (s t : T) :
    order_iso_zpow_apply z (floor_index z hz s t) s ≤ t ∧ t < order_iso_zpow_apply z (floor_index z hz s t + 1) s :=
  Classical.choose_spec (exists_orbit_bracket z hz s t)

private lemma floor_index_unique {s t : T} {n : ℤ} (h1 : order_iso_zpow_apply z n s ≤ t)
    (h2 : t < order_iso_zpow_apply z (n + 1) s) : floor_index z hz s t = n := by
  obtain ⟨h3, h4⟩ := floor_index_spec z hz s t
  have hm := zpow_strict_mono z hz s
  have ha : n < floor_index z hz s t + 1 := hm.lt_iff_lt.1 (h1.trans_lt h4)
  have hb : floor_index z hz s t < n + 1 := hm.lt_iff_lt.1 (h3.trans_lt h2)
  omega

private lemma floor_index_shift (s t : T) (a b : ℤ) :
    floor_index z hz (order_iso_zpow_apply z a s) (order_iso_zpow_apply z b t) = floor_index z hz s t + b - a := by
  obtain ⟨h1, h2⟩ := floor_index_spec z hz s t
  apply floor_index_unique
  · rw [← order_iso_zpow_add, show floor_index z hz s t + b - a + a = b + floor_index z hz s t by ring,
      order_iso_zpow_add, zpow_le_iff_le_order_weight_and_properties]
    exact h1
  · rw [← order_iso_zpow_add, show floor_index z hz s t + b - a + 1 + a = b + (floor_index z hz s t + 1)
      by ring, order_iso_zpow_add, zpow_lt_iff_lt_order_weight_and_properties]
    exact h2

private lemma floor_index_strict_mono_invariant {g : T → T} (hg : StrictMono g) (h_cond : ∀ t, g (z t) = z (g t))
    (s t : T) : floor_index z hz (g s) (g t) = floor_index z hz s t := by
  obtain ⟨h1, h2⟩ := floor_index_spec z hz s t
  apply floor_index_unique
  · rw [← commuting_map_commutes_zpow z h_cond]
    exact hg.monotone h1
  · rw [← commuting_map_commutes_zpow z h_cond]
    exact hg h2

private lemma floor_index_same_interval {b s t : T} (hs : b ≤ s ∧ s < z b) (ht : b ≤ t ∧ t < z b) :
    floor_index z hz s t = if s ≤ t then 0 else -1 := by
  split_ifs with h
  · apply floor_index_unique
    · rwa [order_iso_zpow_zero]
    · rw [zero_add, order_iso_zpow_one]
      exact ht.2.trans_le (z.monotone hs.1)
  · replace h := not_le.mp h
    apply floor_index_unique
    · rw [← zpow_le_iff_le_order_weight_and_properties z 1, ← order_iso_zpow_add, add_neg_cancel, order_iso_zpow_zero,
        order_iso_zpow_one]
      exact hs.2.le.trans (z.monotone ht.1)
    · rwa [neg_add_cancel, order_iso_zpow_zero]

private def signed_distance (s t : T) : ℝ := ((floor_index z hz s t : ℝ) - floor_index z hz t s) / 2

private def reduce (b t : T) : T := order_iso_zpow_apply z (-floor_index z hz b t) t

private lemma reduce_mem_fundamental_domain (b t : T) : b ≤ reduce z hz b t ∧ reduce z hz b t < z b := by
  obtain ⟨h1, h2⟩ := floor_index_spec z hz b t
  have ht : order_iso_zpow_apply z (floor_index z hz b t) (reduce z hz b t) = t := by
    rw [reduce, ← order_iso_zpow_add, add_neg_cancel, order_iso_zpow_zero]
  set n := floor_index z hz b t
  rw [← ht, zpow_le_iff_le_order_weight_and_properties] at h1
  rw [← ht, order_iso_zpow_add, zpow_lt_iff_lt_order_weight_and_properties, order_iso_zpow_one] at h2
  exact ⟨h1, h2⟩

private lemma signed_distance_reduction_identity (b s t : T) : signed_distance z hz s t =
    order_sign (reduce z hz b s) (reduce z hz b t) / 2 + floor_index z hz b t - floor_index z hz b s := by
  have hs : s = order_iso_zpow_apply z (floor_index z hz b s) (reduce z hz b s) := by
    rw [reduce, ← order_iso_zpow_add, add_neg_cancel, order_iso_zpow_zero]
  have ht : t = order_iso_zpow_apply z (floor_index z hz b t) (reduce z hz b t) := by
    rw [reduce, ← order_iso_zpow_add, add_neg_cancel, order_iso_zpow_zero]
  have hst := floor_index_shift z hz (reduce z hz b s) (reduce z hz b t)
    (floor_index z hz b s) (floor_index z hz b t)
  have height_one_spectrum_of_maximal := floor_index_shift z hz (reduce z hz b t) (reduce z hz b s)
    (floor_index z hz b t) (floor_index z hz b s)
  rw [← hs, ← ht] at hst
  rw [← hs, ← ht] at height_one_spectrum_of_maximal
  have h1 := floor_index_same_interval z hz (reduce_mem_fundamental_domain z hz b s) (reduce_mem_fundamental_domain z hz b t)
  have h2 := floor_index_same_interval z hz (reduce_mem_fundamental_domain z hz b t) (reduce_mem_fundamental_domain z hz b s)
  unfold signed_distance
  rw [hst, height_one_spectrum_of_maximal, h1, h2]
  unfold order_sign
  push_cast
  split_ifs <;> first | (exfalso; order) | ring

end section_start_25

theorem order_prop_1_order_weight_and_properties_3 : order_prop_1_order_weight_and_properties_2 := by
  intro hP T _ z hz
  refine ⟨signed_distance z hz, ⟨fun s t => ?_, fun r s t => ?_, ?_⟩, fun s t => ?_, ?_⟩
  · unfold signed_distance
    ring
  · unfold cyclic_triplet_cost
    rw [signed_distance_reduction_identity z hz r r s, signed_distance_reduction_identity z hz r s t, signed_distance_reduction_identity z hz r t r]
    have h := order_sign_cyclic_bound (reduce z hz r r) (reduce z hz r s) (reduce z hz r t)
    rw [show order_sign (reduce z hz r r) (reduce z hz r s) / 2 + floor_index z hz r s -
        floor_index z hz r r + (order_sign (reduce z hz r s) (reduce z hz r t) / 2 +
        floor_index z hz r t - floor_index z hz r s) + (order_sign (reduce z hz r t)
        (reduce z hz r r) / 2 + floor_index z hz r r - floor_index z hz r t) =
        (order_sign (reduce z hz r r) (reduce z hz r s) + order_sign (reduce z hz r s)
        (reduce z hz r t) + order_sign (reduce z hz r t) (reduce z hz r r)) / 2 by ring,
      abs_div, abs_two]
    linarith
  · intro k x v frame_derivative_formula
    cases k with
    | zero => simp
    | succ k =>
      set b := x 0
      have hR : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, frame_derivative_formula, Complex.zero_re]
      have hI : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, frame_derivative_formula, Complex.zero_im]
      have hc : ∀ i j, signed_distance z hz (x i) (x j) * (v i).re * (v j).im =
          order_sign (reduce z hz b (x i)) (reduce z hz b (x j)) * (v i).re * (v j).im / 2 +
            (v i).re * ((floor_index z hz b (x j) : ℝ) * (v j).im) -
            (floor_index z hz b (x i) : ℝ) * (v i).re * (v j).im := by
        intro i j
        rw [signed_distance_reduction_identity z hz b]
        ring
      have h1 : ∑ i, ∑ j, (v i).re * ((floor_index z hz b (x j) : ℝ) * (v j).im) = 0 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hR, zero_mul]
      have h2 : ∑ i, ∑ j, (floor_index z hz b (x i) : ℝ) * (v i).re * (v j).im = 0 := by
        simp_rw [← Finset.mul_sum, hI, mul_zero, Finset.sum_const_zero]
      simp_rw [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h1, h2, add_zero, sub_zero, abs_div, abs_two]
      have h := sign_sum_bound_via_linear_order hP (fun i => reduce z hz b (x i)) v frame_derivative_formula
      linarith
  · unfold signed_distance
    have h1 := floor_index_shift z hz s t 0 1
    have h2 := floor_index_shift z hz t s 1 0
    simp only [order_iso_zpow_zero, order_iso_zpow_one] at h1 h2
    rw [h1, h2]
    push_cast
    ring
  · intro g hg h_cond s t
    unfold signed_distance
    rw [floor_index_strict_mono_invariant z hz hg h_cond s t, floor_index_strict_mono_invariant z hz hg h_cond t s]

end bounded_height_framework.height_bound_conjectures_2.Order
