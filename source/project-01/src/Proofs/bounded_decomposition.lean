module

public import Proofs.subrelation_dominates

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.subadditive_monotone_functional

open summation_exp_bounds

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def bounded_decomposition_fiber_card_integral_bound (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, bounded_approximation_entropy_decomposition_determinant H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace bounded_decomposition_fiber_card_integral_bound

theorem conv_sum_bound {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (left_kernel_of_one_minus_eps : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, bounded_approximation_entropy_decomposition_determinant H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : bounded_decomposition_fiber_card_integral_bound J H S T :=
  ⟨_, fun t => R ((Fintype.equivFin τ).symm t), left_kernel_of_one_minus_eps, hS.trans (Equiv.sum_comp _ R).symm, fun _ => hR _⟩

theorem mono (h : bounded_decomposition_fiber_card_integral_bound J H S T) (left_kernel_of_one_minus_eps : J ≤ J') (hH : H ≤ H') : bounded_decomposition_fiber_card_integral_bound J' H' S T :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn.trans left_kernel_of_one_minus_eps, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem bounded_approx_left_compose (h : bounded_decomposition_fiber_card_integral_bound J H S T) (h' : bounded_approximation_entropy_decomposition_determinant H' T U) : bounded_decomposition_fiber_card_integral_bound J (H * H') S U :=
  let ⟨n, R, hn, hS, hR⟩ := h
  ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ((hR t).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR t).1.lam_ge_1) h'.lam_ge_1)⟩⟩

theorem bounded_approx_right_compose (h : bounded_decomposition_fiber_card_integral_bound J H S T) (h' : integer_representable T U) : bounded_decomposition_fiber_card_integral_bound J H S U := by
  simpa using h.bounded_approx_left_compose (h'.approx_implies_bounded_approx le_rfl)

theorem sub_2 (h : bounded_decomposition_fiber_card_integral_bound J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    bounded_decomposition_fiber_card_integral_bound J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => ?_, fun t =>
    ⟨(integer_representable.sub' g fun _ => rfl).bounded_approx_left_compose (hR t).1, fun x => (hR t).2 _⟩⟩
  rw [hS, Finset.sum_apply, Finset.sum_apply]

protected theorem indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (X i v)]
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, bounded_decomposition_fiber_card_integral_bound (J i) (H i) (S i) (T i)) : bounded_decomposition_fiber_card_integral_bound (∏ i, J i) (∏ i, H i) (indexed_mul S) (indexed_mul T) := by
  choose n R hn hS hR using h
  refine conv_sum_bound (fun t : ∀ i, Fin (n i) => indexed_mul fun i => R i (t i)) ?_ (funext fun x => ?_) fun t =>
    ⟨bounded_approximation_entropy_decomposition_determinant.indexed_mul fun i => (hR i (t i)).1, fun x => ?_⟩
  · simpa [Fintype.card_pi] using prod_le_prod₀ (fun i _ => (n i).cast_nonneg) fun i _ => hn i
  · simp only [indexed_mul, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [indexed_mul, Rat.cast_prod, abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (hR i (t i)).2 _

protected theorem power_sum_product_bound (h : bounded_decomposition_fiber_card_integral_bound J H S T) (n : ℕ) : bounded_decomposition_fiber_card_integral_bound (J ^ n) (H ^ n) (power_sum_product_bound n S) (power_sum_product_bound n T) := by
  simpa [eq_fin] using bounded_decomposition_fiber_card_integral_bound.indexed_mul (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (J := fun _ => J)
    (H := fun _ => H) fun _ => h

protected theorem kronecker_2 {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : bounded_decomposition_fiber_card_integral_bound J H S T) (h' : bounded_decomposition_fiber_card_integral_bound J' H' S' T') :
    bounded_decomposition_fiber_card_integral_bound (J * J') (H * H') (kronecker_2 S S') (kronecker_2 T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine conv_sum_bound (fun t : Fin n × Fin n' => kronecker_2 (R t.1) (R' t.2)) ?_ (funext fun x => ?_) fun t =>
    ⟨(hR t.1).1.kronecker_2 (hR' t.2).1, fun x => ?_⟩
  · simpa using mul_le_mul hn hn' n'.cast_nonneg (n.cast_nonneg.trans hn)
  · simp only [kronecker_2, Finset.sum_apply, sum_mul_sum, Fintype.sum_prod_type]
  · simp only [kronecker_2, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR t.1).2 _) ((hR' t.2).2 _) (abs_nonneg _) (zero_le_one.trans (hR t.1).1.lam_ge_1)

variable [Nonempty V]

theorem integral_subrelation_of_dominates {A : Type} [Fintype A] [DecidableEq A] (h : approximation_data_structure_inner_product_convergence S (kronecker_2 (constant_on_finset_indicator (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ bounded_decomposition_fiber_card_integral_bound (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, hH, h⟩ := h.approx_has_bounded_height
  obtain ⟨R, hS, hR⟩ := h.exists_sum_over_fintype
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, parameter_q_positive ((q : ℚ)⁻¹ • R a) := sum_nonneg fun _ _ => sum_abs_nonneg_summation_exp_bounds _
  have one_le_h : 1 ≤ H := (Nat.one_le_cast.2 hq).trans hH
  refine ⟨H + ∑ a, parameter_q_positive ((q : ℚ)⁻¹ • R a), by linarith, conv_sum_bound (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_ fun a =>
    ⟨⟨q, hq, by linarith, ?_⟩, fun x => ?_⟩⟩
  · rw [← smul_sum, ← hS, inv_smul_smul₀ hq']
  · rw [smul_inv_smul₀ hq']
    exact hR a
  · have := single_le_sum (f := fun a => parameter_q_positive ((q : ℚ)⁻¹ • R a)) (fun _ _ => sum_abs_nonneg_summation_exp_bounds _) (mem_univ a)
    linarith [abs_le_sum_abs ((q : ℚ)⁻¹ • R a) x]

theorem list_get_default (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) : ∃ H, 1 ≤ H ∧ bounded_decomposition_fiber_card_integral_bound (Fintype.card (∀ v, X v)) H S T := by
  classical
  refine integral_subrelation_of_dominates ((approximation_data_structure_inner_product_convergence.mem_and_inv_mem_implies_reduction_nonzero S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have h1 : approximation_data_structure_inner_product_convergence (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := approximation_data_structure_inner_product_convergence.product_equiv_nonzero (fun _ _ => 1) hT
  exact approximation_data_structure_inner_product_convergence.trans (approximation_data_structure_inner_product_convergence.sub' (fun _ x => (x, ())) fun x => by simp [kronecker_2]) ((approximation_data_structure_inner_product_convergence.Le_refl _).kronecker_2 h1)

theorem bounded_decomposition_exponential_growth (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ Real.exp (η * m))
    (h : approximation_data_structure_inner_product_convergence (power_sum_product_bound m S) (kronecker_2 (constant_on_finset_indicator (A := Fin J) univ) (power_sum_product_bound m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n : ℕ, bounded_decomposition_fiber_card_integral_bound (K * Real.exp (η * n)) (H ^ n) (power_sum_product_bound n S) (power_sum_product_bound n T) := by
  obtain ⟨H₁, hH₁, h₁⟩ := integral_subrelation_of_dominates h
  obtain ⟨H₀, h_mem_ideal, h₀⟩ := list_get_default S hT
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨(c + 1) ^ m, H₀ * H₁, by positivity, one_le_mul_of_one_le_of_one_le h_mem_ideal hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := split_summation_decomposition l m r S
  have morphism_evaluation_at_points : integer_representable (kronecker_2 (power_sum_product_bound r T) (power_sum_product_bound l (power_sum_product_bound m T))) (power_sum_product_bound (l * m + r) T) :=
    ((tensor_symmetric_equiv _ _).1.trans ((submodule_power_mul T l m).2.kronecker_2 (integer_representable.Le_refl _))).trans (sum_le_exp_ge_two T _ _).2
  refine ((((h₀.power_sum_product_bound r).kronecker_2 (h₁.power_sum_product_bound l)).bounded_approx_right_compose morphism_evaluation_at_points).sub_2 (fun v x => (g₀ v x, g₁ v x)) hg).mono ?_ ?_
  · refine mul_le_mul ((pow_le_pow_left₀ hc (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr.le)) ?_
      (by positivity) (by positivity)
    rw [Fintype.card_fin]
    refine (pow_le_pow_left₀ J.cast_nonneg left_kernel_of_one_minus_eps l).trans ?_
    rw [← Real.exp_nat_mul, mul_left_comm]
    gcongr
    exact_mod_cast Nat.le_add_right _ _
  · rw [mul_pow]
    have : l ≤ l * m + r := (Nat.le_mul_of_pos_right l hm).trans (Nat.le_add_right _ _)
    gcongr
    omega

end bounded_decomposition_fiber_card_integral_bound

end entropy_decomposition_determinant.subadditive_monotone_functional
