module

public import Proofs.exponential_sum_inequalities
public import Proofs.weighted_entropy_bound

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.weighted_sum_splitting_2
open main_implication_framework

theorem sum_support_filter {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure ramification_data_hahn_series_order_ramification (P Z Ω : Type) [Fintype Ω] where
  O : growth_class_entropy_decomposition_determinant_2
  F : valuation_class_entropy_decomposition_determinant_2 P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.cell_lifting_data O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ramification_data_hahn_series_order_ramification
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ramification_data_hahn_series_order_ramification P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (mk_valuation_data_entropy_decomposition_determinant B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (step_mean D.F D.w D.σ (mk_valuation_data_entropy_decomposition_determinant T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem G_positivity : 0 < D.G := by linarith [D.F.g_nonneg_cone_color_count (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem phi_positivity (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem phi_multiplicativity {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (add_params B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem additive_pair_u_zero : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem u_eq_exp_of_nonzero {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (step_mean D.F D.w D.σ (mk_valuation_data_entropy_decomposition_determinant T id) / D.G) := by
  simp [u, h]

theorem u_nonneg_valuation_approximation_2_2 (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem u_monotone_valuation_approximation_2_2 {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : approximation_data_structure_inner_product_convergence S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.additive_pair_u_zero.trans_le (D.u_nonneg_valuation_approximation_2_2 T)
  rw [D.u_eq_exp_of_nonzero hS, D.u_eq_exp_of_nonzero (h.map_ne_zero_2 hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (valuation_class_entropy_decomposition_determinant_2.residue_map_abbrev _ h id) (D.nonneg ω)) D.G_positivity.le

theorem u_mul (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (add_params S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show add_params (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, additive_pair_u_zero, additive_pair_u_zero, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show add_params S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, additive_pair_u_zero, additive_pair_u_zero, mul_zero]
  rw [D.u_eq_exp_of_nonzero (mul_ne_zero_2 hS hT), D.u_eq_exp_of_nonzero hS, D.u_eq_exp_of_nonzero hT, weighted_entropy_sum_additive _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem F_eval_eq_val (x : valuation_data_entropy_decomposition_determinant_3 P) : step_mean D.F D.w D.σ (mk_valuation_data_entropy_decomposition_determinant x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem u_push_eq_phi_valuation_approximation_2_2 {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.u_eq_exp_of_nonzero (push_nonzero h _), weighted_entropy_sum_invariance D.F D.σ (mk_valuation_data_entropy_decomposition_determinant B Sum.inl), φ, ← D.F_eval_eq_val (mk_valuation_data_entropy_decomposition_determinant B id)]
  rfl

def integral_approximation_valuation_approximation_2 (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem integral_approximation_valuation_approximation_2.self (h : Integral T) : D.integral_approximation_valuation_approximation_2 T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem integral_approximation_valuation_approximation_2.mono (h : D.integral_approximation_valuation_approximation_2 T r) (hr : r ≤ r') : D.integral_approximation_valuation_approximation_2 T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem integral_approximation_valuation_approximation_2.nonneg_order_subring (h : D.integral_approximation_valuation_approximation_2 T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.u_nonneg_valuation_approximation_2_2 _).trans hu

theorem integral_approximation_valuation_approximation_2.to_function_integral (h : D.integral_approximation_valuation_approximation_2 T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem integral_approximation_valuation_approximation_2.add (h : D.integral_approximation_valuation_approximation_2 T r) (h' : D.integral_approximation_valuation_approximation_2 T' r') : D.integral_approximation_valuation_approximation_2 (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem integral_approximation_valuation_approximation_2.conv_dominate (h : D.integral_approximation_valuation_approximation_2 T r) (hW : integer_representable W T) : D.integral_approximation_valuation_approximation_2 W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, integer_representable (tensor_contraction (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (contraction_finset_sum ..), fun j => (hres j).to_function_integral (hS j),
    (sum_le_sum fun j _ => D.u_monotone_valuation_approximation_2_2 (hres j).residue_map_abbrev).trans hu⟩

protected theorem integral_approximation_valuation_approximation_2.add_params (h : D.integral_approximation_valuation_approximation_2 T r) (hW : Integral W) : D.integral_approximation_valuation_approximation_2 (add_params T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => add_params (S j) W, funext fun z => by simp [add_params, sum_mul], fun j => (hS j).add_params hW, ?_⟩
  simp only [u_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.u_nonneg_valuation_approximation_2_2 W)

variable [Nonempty P]

theorem integral_approximation_valuation_approximation_2.le {B : (∀ p, X p) → ℚ} (h : D.integral_approximation_valuation_approximation_2 T r) (hB : B ≠ 0) (hle : subexponential_approximation D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum_support_filter (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum_support_filter (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, additive_pair_u_zero])] at hu
  have hsum := exp_val_inequality D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.G_positivity
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.u_eq_exp_of_nonzero j.2]
  rfl

theorem integral_approximation_valuation_approximation_2.order_add_fibered_T {S S' : (∀ v, Y'' v) → ℚ} (h : D.integral_approximation_valuation_approximation_2 T r) (h' : D.integral_approximation_valuation_approximation_2 W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : subexponential_approximation D.O S T) (hS' : subexponential_approximation D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, subexponential_approximation D.O (S + S') U ∧ D.integral_approximation_valuation_approximation_2 U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.integral_approximation_valuation_approximation_2 (R true) r := h.conv_dominate (integer_representable.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.integral_approximation_valuation_approximation_2 (R false) r' := h'.conv_dominate (integer_representable.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : approximation_data_structure_inner_product_convergence T (R true) := approximation_data_structure_inner_product_convergence.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : approximation_data_structure_inner_product_convergence W (R false) := approximation_data_structure_inner_product_convergence.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := subexponential_approximation.divisible_sum (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.to_function_integral, r₂.map_ne_zero_2 hW⟩, h₁.to_function_integral, r₁.map_ne_zero_2 hT⟩)
    (Bool.forall_bool.2 ⟨hS'.subrelation_via_subordinate_and_dominates h₂.to_function_integral r₂, hS.subrelation_via_subordinate_and_dominates h₁.to_function_integral r₁⟩)
  obtain ⟨R', hR', hres⟩ := exists_decomposition_entropy_decomposition_determinant (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.conv_dominate (hres true)).add (h₂.conv_dominate (hres false))⟩

end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.weighted_sum_splitting_2
