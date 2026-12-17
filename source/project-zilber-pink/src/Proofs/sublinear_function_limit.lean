module

public import Proofs.bounded_padic_decomposition
import Proofs.lagrange_basis_interpolation

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {F : valuation_class_entropy_decomposition_determinant_3 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P}
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r s a : ℝ} (h_min_spec : 0 < G)
include h_min_spec

set_option linter.unusedSectionVars false

private theorem bounded_on (h0 : S ≠ 0) :
    BddBelow {r | ∃ n : ℕ, 0 < n ∧ r = minimal_log_sum_exp_bound F ℓ G (nat_poly_bound_growth_bound_predicates n S) y / n} := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have := (height_le_implies_pred_bound h_min_spec (tensor_power_nonzero h0 n) hr).pred_bound_padic_val_lower h_min_spec (x := fun v _ => x v)
    (by simpa [nat_poly_bound_growth_bound_predicates] using pow_ne_zero n hx)
  simp [nat_poly_bound_growth_bound_predicates, padicValRat.pow] at this
  linarith

private theorem sublinear_is_subadditive (h0 : S ≠ 0) : Subadditive fun n => minimal_log_sum_exp_bound F ℓ G (nat_poly_bound_growth_bound_predicates n S) y := by
  intro m n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := fun k => height_le_implies_pred_bound h_min_spec (F := F) (ℓ := ℓ) (y := y) (tensor_power_nonzero h0 k)
    (lt_add_of_pos_right _ (half_pos hε))
  have := (((h m).proj_second_component h_min_spec (h n)).has_integral_bound_dom h_min_spec (add_apply_2 S m n).1).pred_bound_implies_height_le h_min_spec (tensor_power_nonzero h0 _)
  dsimp only
  linarith

private theorem sublinear_limit_convergence (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => minimal_log_sum_exp_bound F ℓ G (nat_poly_bound_growth_bound_predicates n S) y / n) atTop (𝓝 (definable_x F ℓ G S y)) := by
  have hs := sublinear_is_subadditive h_min_spec (F := F) (ℓ := ℓ) (y := y) h0
  obtain ⟨b, hb⟩ := bounded_on h_min_spec (F := F) (ℓ := ℓ) (y := y) h0
  rw [show definable_x F ℓ G S y = hs.lim by
    rw [Subadditive.lim]; unfold definable_x; congr 1; ext
    constructor <;> rintro ⟨n, hn, e⟩ <;> exact ⟨n, hn, e.symm⟩]
  refine hs.tendsto_lim ⟨min 0 b, ?_⟩
  rintro _ ⟨_ | n, rfl⟩
  · simp
  · exact (min_le_right _ _).trans (hb ⟨_, n.succ_pos, rfl⟩)

theorem sublinear_eventually_below_threshold (h0 : S ≠ 0) (h : definable_x F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n S) (n * a) := by
  filter_upwards [(sublinear_limit_convergence h_min_spec h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn quadratic_form_real_part_nonnegativity
  rw [div_lt_iff₀ (by exact_mod_cast quadratic_form_real_part_nonnegativity), mul_comm] at hn
  exact height_le_implies_pred_bound h_min_spec (tensor_power_nonzero h0 n) hn

theorem sublinear_exists_below_threshold (h0 : S ≠ 0) (h : definable_x F ℓ G S y < a) :
    ∃ n : ℕ, 0 < n ∧ bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n S) (n * a) :=
  ((eventually_gt_atTop 0).and (sublinear_eventually_below_threshold h_min_spec h0 h)).exists

theorem bounded_padic_decomposition.sublinear_lower_bound {n : ℕ} (h : bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n S) r) (h0 : S ≠ 0) :
    n * definable_x F ℓ G S y ≤ r := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [nat_poly_bound_growth_bound_predicates] using h.pred_bound_padic_val_lower h_min_spec (x := fun _ i => i.elim0) (by simp [nat_poly_bound_growth_bound_predicates])
  · have h1 : definable_x F ℓ G S y ≤ minimal_log_sum_exp_bound F ℓ G (nat_poly_bound_growth_bound_predicates n S) y / n := csInf_le (bounded_on h_min_spec h0) ⟨n, hn, rfl⟩
    have h2 := h.pred_bound_implies_height_le h_min_spec (tensor_power_nonzero h0 n)
    rw [le_div_iff₀ (by exact_mod_cast hn)] at h1
    linarith

theorem bounded_padic_decomposition.limit_height_le_a {n : ℕ} (h : bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    definable_x F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.sublinear_lower_bound h_min_spec h0) (by exact_mod_cast hn)

private theorem sublinear_uniform_shift (h : ∀ᶠ n : ℕ in atTop, bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose c hc using fun n : ℕ => bounded_padic_decomposition.existence_of_bound_padic_decomposition_bound (F := F) (ℓ := ℓ) (G := G) (y := y) (nat_poly_bound_growth_bound_predicates n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun i : Fin N => c i - i * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hc n).mono h_min_spec (by linarith [le_max_left K 0, (hK ⟨n, hn⟩ : c n - n * a ≤ K)])
  · exact (hN n hn).mono h_min_spec (by linarith [le_max_right K 0])

private theorem sublinear_sum_of_shifted_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ}
    {K : ι → ℝ} (h : ∀ i (n : ℕ), bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n (T i)) (n * a + K i)) {n : ℕ}
    (u : Fin n → ι) : bounded_padic_decomposition F ℓ G y (indexed_mul fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e i := (Fintype.equivFin {k // u k = i}).symm
  have hc : ∑ i, Fintype.card {k // u k = i} = n := by
    simpa using Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  have hK := bounded_padic_decomposition.indexed_mul h_min_spec fun i => h i (Fintype.card {k // u k = i})
  refine (hK.has_integral_bound_dom h_min_spec (integer_factorizable.sub' (fun v z i j => z (e i j).1) fun z => ?_)).mono h_min_spec ?_
  · simp only [indexed_mul, nat_poly_bound_growth_bound_predicates]
    refine (Fintype.prod_fiberwise u _).symm.trans (prod_congr rfl fun i _ => ?_)
    rw [← (e i).prod_comp]
    exact prod_congr rfl fun j _ => by rw [(e i j).2]
  · rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hc]

theorem sublinear_sum_asymptotic_bound {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ)
    (h : ∀ i, T i ≠ 0 → definable_x F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    definable_x F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp at h0
  have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : ∀ i, ∃ K : ℝ, ∀ n : ℕ, bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n (T i)) (n * (s + ε) + K) := fun i => by
    refine sublinear_uniform_shift h_min_spec ?_
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show nat_poly_bound_growth_bound_predicates n (T i) = 0 from funext fun z => by simp [nat_poly_bound_growth_bound_predicates, hi, hn.ne']]
      exact bounded_padic_decomposition.integrable_zero_2 _
    · exact sublinear_eventually_below_threshold h_min_spec hi (by linarith [h i hi])
  choose K hK using hK
  have hw : ∀ n : ℕ, bounded_padic_decomposition F ℓ G y (nat_poly_bound_growth_bound_predicates n (∑ i, T i))
      (n * (s + ε) + ∑ i, K i + n * (G * Real.log (Fintype.card ι))) := fun n => by
    rw [show nat_poly_bound_growth_bound_predicates n (∑ i, T i) = ∑ u : Fin n → ι, indexed_mul fun k => T (u k) from
      funext fun z => by simp [nat_poly_bound_growth_bound_predicates, indexed_mul, Fintype.prod_sum]]
    refine bounded_padic_decomposition.height_sum_le_bounded_arithmetic_instances_3 (fun u => sublinear_sum_of_shifted_bounds h_min_spec hK u) ?_
    rw [add_div _ (_ * _), mul_div_assoc, mul_div_cancel_left₀ _ h_min_spec.ne', Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hι]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (mul_comm _ _)
  exact lagrange_interp_polynomials.linear_inequality_cancel_lagrange_interp_polynomials (c := ∑ i, K i) fun n => by linarith [(hw n).sublinear_lower_bound h_min_spec h0]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
