module

public import Proofs.padic_divisibility_algebra

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def bounded_padic_decomposition (F : valuation_class_entropy_decomposition_determinant_3 P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ ∑ j, Real.exp ((F.val (approx_of_leq_R (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : valuation_class_entropy_decomposition_determinant_3 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r s : ℝ}

theorem additive_function_distributes_over_sum {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    proj_second_component (∑ j, t j) T = ∑ j, proj_second_component (t j) T := by
  funext z; simp [proj_second_component, sum_mul]

namespace bounded_padic_decomposition

theorem rational_sum_bound_transfer {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ)
    (h : ∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (approx_of_leq_R (t j) y) - m j) / G) ≤ Real.exp (r / G)) :
    bounded_padic_decomposition F ℓ G y (∑ j, t j) r := by
  let e := Fintype.equivFin ι
  exact ⟨_, fun k => t (e.symm k), fun k => m (e.symm k), fun k => h _,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm,
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans_le hr⟩

theorem integrable_zero_2 (r : ℝ) : bounded_padic_decomposition F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp,
    by rw [Fin.sum_univ_zero]; exact (Real.exp_pos _).le⟩

theorem make_val_from_sign_int {m : ℤ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m S) : bounded_padic_decomposition F ℓ G y S (F.val (approx_of_leq_R S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem existence_of_bound_padic_decomposition_bound (S : (∀ v, X v) → ℚ) : ∃ r, bounded_padic_decomposition F ℓ G y S r := by
  obtain ⟨m, hm⟩ := integral_exists_level (ℓ := ℓ) S
  exact ⟨_, make_val_from_sign_int hm⟩

theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ}
    (h : ∀ i, bounded_padic_decomposition F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : bounded_padic_decomposition F ℓ G y (∑ i, x i) r := by
  choose J t m ht hx hw using h
  rw [sum_congr rfl fun i _ => hx i, ← Fintype.sum_sigma']
  exact rational_sum_bound_transfer _ _ (fun p => ht p.1 p.2)
    (by rw [Fintype.sum_sigma]; exact (sum_le_sum fun i _ => hw i).trans hr)

variable (h_min_spec : 0 < G)
include h_min_spec

theorem mono (h : bounded_padic_decomposition F ℓ G y S r) (hr : r ≤ s) : bounded_padic_decomposition F ℓ G y S s := by
  obtain ⟨J, t, m, ht, hS, hle⟩ := h
  exact ⟨J, t, m, ht, hS, hle.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr h_min_spec.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ)
    (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ m t → padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (approx_of_leq_R (L t) y) ≤ F.val (approx_of_leq_R t y) + c) (h : bounded_padic_decomposition F ℓ G y T r) :
    bounded_padic_decomposition F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (ht j), hL J t, ?_⟩
  calc _ ≤ ∑ j, Real.exp ((F.val (approx_of_leq_R (t j) y) - m j) / G) * Real.exp ((c - k) / G) :=
        sum_le_sum fun j _ => by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
          exact div_le_div_of_nonneg_right (by push_cast; linarith [hc (t j)]) h_min_spec.le
    _ ≤ _ := by
        rw [← sum_mul, add_div, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le

theorem has_integral_bound_dom (h : integer_factorizable S T) (hT : bounded_padic_decomposition F ℓ G y T r) : bounded_padic_decomposition F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  have := hT.map h_min_spec (factor_sum_product fun v a b => (A v a b : ℚ)) (fun J t => contraction_finset_sum _ _ _) (k := 0)
    (c := 0) (fun m t h => by rw [add_zero]; exact h.factor_sum_product A)
    fun t => by rw [add_zero]; exact F.lift_zmod_equidistribution_approximation (integer_factorizable.lift_zmod_equidistribution_approximation ⟨A, fun _ => rfl⟩) y
  rwa [Int.cast_zero, sub_zero, add_zero, ← funext hA] at this

theorem smul (c : ℚ) (h : bounded_padic_decomposition F ℓ G y S r) : bounded_padic_decomposition F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul]; exact integrable_zero_2 _
  have := h.map h_min_spec (fun t => c • t) (fun _ _ => smul_sum ..) (k := padicValRat ℓ c) (c := 0)
    (fun m t h => h.smul c) fun t => (F.smul hc t y).trans_le (le_add_of_nonneg_right le_rfl)
  rwa [zero_sub, ← sub_eq_add_neg] at this

protected theorem proj_second_component (hS : bounded_padic_decomposition F ℓ G y S r) (hT : bounded_padic_decomposition F ℓ G y T s) :
    bounded_padic_decomposition F ℓ G y (proj_second_component S T) (r + s) := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := hS
  rw [additive_function_distributes_over_sum]
  refine bounded_padic_decomposition.height_sum_le_bounded_arithmetic_instances_3 (fun j => hT.map h_min_spec (proj_second_component (t j))
    (fun _ u => funext fun z => by simp [proj_second_component, Finset.sum_apply, mul_sum]) (k := m j)
    (c := F.val (approx_of_leq_R (t j) y)) (fun m' u h => by rw [add_comm]; exact (ht j).proj_second_component h)
    fun u => (F.matrix_mul_span_mem _ _ y).trans_eq (add_comm _ _)) ?_
  simp only [add_div, Real.exp_add, ← mul_sum]
  exact (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans_eq (mul_comm _ _)

theorem constant_one_bounded_decomposition (h : ∀ x, S x = 1) : bounded_padic_decomposition F ℓ G y S 0 := by
  have h1 := make_val_from_sign_int (F := F) (ℓ := ℓ) (G := G) (y := y)
    (padic_valuation_bound_indexed_norm_entropy_fiber_3.integral_implies_divisibility_zero (fun _ => ⟨1, by simp [nat_poly_bound_growth_bound_predicates]⟩ : Integral (nat_poly_bound_growth_bound_predicates 0 S)))
  rw [F.pow, Nat.cast_zero, zero_mul, Int.cast_zero, sub_zero] at h1
  exact h1.has_integral_bound_dom h_min_spec (integer_factorizable.sub' (fun _ a _ => a) fun x => by simp [nat_poly_bound_growth_bound_predicates, h x])

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ}
    (h : ∀ i, bounded_padic_decomposition F ℓ G y (T i) (r i)) :
    bounded_padic_decomposition F ℓ G y (indexed_mul T) (∑ i, r i) := by
  have key (s : Finset ι) :
      bounded_padic_decomposition F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty]; exact constant_one_bounded_decomposition h_min_spec fun _ => prod_empty
    | @insert j s hj ih =>
      rw [sum_insert hj]
      exact ((h j).proj_second_component h_min_spec ih).has_integral_bound_dom h_min_spec (integer_factorizable.sub' (fun v a => (a j, a)) fun x => by
        rw [prod_insert hj]; rfl)
  exact key univ

protected theorem nat_poly_bound_growth_bound_predicates (h : bounded_padic_decomposition F ℓ G y S r) (n : ℕ) : bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n S) (n * r) := by
  have := bounded_padic_decomposition.indexed_mul h_min_spec (X := fun _ : Fin n => X) fun _ => h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

theorem pred_bound_padic_val_lower (h : bounded_padic_decomposition F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, ht, rfl, hr⟩ := h
  obtain ⟨j, hj⟩ := integral_sum_min_level_bound ht hx
  have h1 := (single_le_sum (fun i _ => (Real.exp_pos ((F.val (approx_of_leq_R (t i) y) - m i) / G)).le)
    (mem_univ j)).trans hr
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right h_min_spec] at h1
  have h2 := F.s_nonneg (approx_of_leq_R (t j) y)
  have h3 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith

end bounded_padic_decomposition

section score_function
variable (h_min_spec : 0 < G)
include h_min_spec

private theorem pred_bound_sum_exp_log {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hm : ∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_3 ℓ (m j) (t j)) (h0 : ∑ j, t j ≠ 0) :
    bounded_padic_decomposition F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (approx_of_leq_R (t j) y) - m j) / G))) := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ h_min_spec.ne',
    Real.exp_log (sum_pos (fun i _ => Real.exp_pos _) ⟨j, mem_univ j⟩)]

theorem bounded_padic_decomposition.pred_bound_implies_height_le (h : bounded_padic_decomposition F ℓ G y S r) (h0 : S ≠ 0) : minimal_log_sum_exp_bound F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, ht, hS, hr⟩ := h
  let e := Fintype.equivFin {j // t j ≠ 0}
  have key {M : Type} [AddCommMonoid M] (f : Fin J → M) :
      ∑ i, f (e.symm i) = ∑ j ∈ univ.filter (fun j => t j ≠ 0), f j :=
    (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans (sum_subtype _ (by simp) f).symm
  have hpos : 0 < ∑ i, Real.exp ((F.val (approx_of_leq_R (t (e.symm i)) y) - m (e.symm i)) / G) := by
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hS ▸ h0 : ∑ j, t j ≠ 0)
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨e ⟨j, hj⟩, mem_univ _⟩
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
    ⟨_, fun i => t (e.symm i), fun i => m (e.symm i), fun i => ⟨(e.symm i).2, ht _⟩, hS.trans ?_,
      rfl⟩ ?_
  · rintro _ ⟨J', t', m', ht', rfl, rfl⟩
    exact (pred_bound_sum_exp_log h_min_spec (fun j => (ht' j).2) h0).pred_bound_padic_val_lower h_min_spec hx
  · rw [key t, sum_filter_ne_zero]
  · rw [mul_comm G, ← le_div_iff₀ h_min_spec, Real.log_le_iff_le_exp hpos,
      key fun j => Real.exp ((F.val (approx_of_leq_R (t j) y) - m j) / G)]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans hr

theorem height_le_implies_pred_bound (h0 : S ≠ 0) (h : minimal_log_sum_exp_bound F ℓ G S y < r) : bounded_padic_decomposition F ℓ G y S r := by
  obtain ⟨m, hm⟩ := integral_exists_level (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m', ht, rfl, rfl⟩, ha⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m, fun _ => ⟨h0, hm⟩, by simp, rfl⟩) h
  exact (pred_bound_sum_exp_log h_min_spec (fun j => (ht j).2) h0).mono h_min_spec ha.le

end score_function
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
