module

public import Proofs.padic_divisibility_integral

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

def decomposition_existence_indexed_norm_entropy_fiber (F : valuation_class_entropy_decomposition_determinant_2 P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (mk_valuation_data_entropy_decomposition_determinant (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : valuation_class_entropy_decomposition_determinant_2 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem conv_additivity_left {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    add_params S (∑ j, t j) = ∑ j, add_params S (t j) := funext fun z => by simp [add_params, mul_sum]

theorem conv_additivity_right {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    add_params (∑ j, t j) T = ∑ j, add_params (t j) T := funext fun z => by simp [add_params, sum_mul]

namespace decomposition_existence_indexed_norm_entropy_fiber

theorem conv_sum_bound {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (mk_valuation_data_entropy_decomposition_determinant (t j) y) - m j) / G) ≤ Real.exp (r / G)) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (mk_valuation_data_entropy_decomposition_determinant (t j) y) - m j) / G)).trans_le hr⟩

theorem zero_2 (r : ℝ) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem mk_val_x {m : ℤ} (h : padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m S) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S (F.val (mk_valuation_data_entropy_decomposition_determinant S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem conv_exists_bound (S : (∀ v, X v) → ℚ) : ∃ r, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r :=
  let ⟨_, hm⟩ := divisibility_exists (ℓ := ℓ) S
  ⟨_, mk_val_x hm⟩

theorem derivation_finite_sum_bound {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine conv_sum_bound _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (h_min_spec : 0 < G)
include h_min_spec

theorem mono (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r) (hr : r ≤ s) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr h_min_spec.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ m t → padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m + k) (L t))
    (hc : ∀ t, F.val (mk_valuation_data_entropy_decomposition_determinant (L t) y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant t y) + c) (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y T r) :
    decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ h_min_spec.le
  push_cast
  linarith [hc (t j)]

theorem conv_dominate (h : integer_representable S T) (hT : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y T r) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = tensor_contraction (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map h_min_spec (tensor_contraction fun v a b => (A v a b : ℚ)) (fun _ => contraction_finset_sum _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.tensor_contraction A) fun t => by simpa using F.project_x ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using zero_2 r
  simpa [sub_eq_add_neg] using h.map h_min_spec (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem add_params (hS : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r) (hT : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y T s) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (add_params S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [conv_additivity_right]
  refine derivation_finite_sum_bound (w := fun j => s + (F.val (mk_valuation_data_entropy_decomposition_determinant (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map h_min_spec (add_params (t j)) (fun _ => conv_additivity_left _) (fun k u hu => add_comm (m j) k ▸ (hm j).add_params hu)
      fun u => (F.entropy_subadditive _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem conv_constant_one_bound (h : ∀ x, S x = 1) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S 0 := by
  have h1 : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_2 0 S) 0 := by
    simpa [F.pow] using mk_val_x (F := F) (G := G) (y := y)
      (padic_valuation_bound_indexed_norm_entropy_fiber_2.divisibility_zero_integral (ℓ := ℓ) (S := power_2 0 S) fun _ => ⟨1, by simp [power_2]⟩)
  exact h1.conv_dominate h_min_spec (integer_representable.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, power_2])

private theorem conv_finset_prod_bound {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (T i) (r i)) (s : Finset ι) :
    decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact conv_constant_one_bound h_min_spec fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).add_params h_min_spec ih).conv_dominate h_min_spec (integer_representable.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (T i) (r i)) :
    decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (indexed_mul T) (∑ i, r i) := conv_finset_prod_bound h_min_spec h univ

protected theorem power_2 (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r) (n : ℕ) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (power_2 n S) (n * r) := by
  simpa [eq_fin] using decomposition_existence_indexed_norm_entropy_fiber.indexed_mul h_min_spec (X := fun _ : Fin n => X) fun _ => h

theorem neg_padic_val_le_radius (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := divisibility_sum_valuation_bound hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (mk_valuation_data_entropy_decomposition_determinant (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right h_min_spec] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.nonneg_s (mk_valuation_data_entropy_decomposition_determinant (t j) y)]

end decomposition_existence_indexed_norm_entropy_fiber

section total_cost_group_permutation_cost_bounds
variable (h_min_spec : 0 < G)
include h_min_spec

private theorem sum_of_converging_series_converges {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, padic_valuation_bound_indexed_norm_entropy_fiber_2 ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    decomposition_existence_indexed_norm_entropy_fiber F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (mk_valuation_data_entropy_decomposition_determinant (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ h_min_spec.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem decomposition_existence_indexed_norm_entropy_fiber.le_radius (h : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r) (h0 : S ≠ 0) : sinf_log_sum_expression F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s : Finset (Fin J) := {j | t j ≠ 0} with hs
  let e : Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M : Type} [AddCommMonoid M] (f : Fin J → M) : ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x) : ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (sum_of_converging_series_converges h_min_spec (fun j => (hm' j).2) h0).neg_padic_val_le_radius h_min_spec hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (mk_valuation_data_entropy_decomposition_determinant (t j) y) - m j) / G), ← le_div_iff₀' h_min_spec,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem strict_bound_implies_convergence (h0 : S ≠ 0) (h : sinf_log_sum_expression F ℓ G S y < r) : decomposition_existence_indexed_norm_entropy_fiber F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := divisibility_exists (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (sum_of_converging_series_converges h_min_spec (fun j => (hm j).2) h0).mono h_min_spec hlt.le

end total_cost_group_permutation_cost_bounds
end entropy_decomposition_determinant.indexed_norm_entropy_fiber
