module

public import Proofs.fiber_cardinality_weighted_sum

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem subadditivity_of_entropy_functional {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : (entropy_structure_instance F y).sup_valuation_ratio S ws + (entropy_structure_instance F y).sup_valuation_ratio T wt ≤
      (entropy_structure_instance F y).sup_valuation_ratio (kronecker_2 S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine log_bound_implies_inequality
    (C := F.g y * ∑ v, (Fintype.card (X v) : ℝ) + F.g y * ∑ v, (Fintype.card (Y v) : ℝ)) fun n => ?_
  obtain ⟨σ, hσ, h1⟩ := (entropy_structure_instance F y).exists_Top_element (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, h2⟩ := (entropy_structure_instance F y).exists_Top_element (fun _ a => a) wt hT n
  have h3 := (entropy_structure_instance F y).entropy_bound_via_multiset_construction (mul_ne_zero_2 hS hT) (fun v a => ws v a.1 + wt v a.2) (mul_ne_zero_2 hσ hτ)
    (fun v a => exact_fiber_cardinality a.1 (σ v) ∧ exact_fiber_cardinality a.2 (τ v)) (fun _ a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp only [kronecker_2, fiber_count_function_evaluation, power_sum_product_bound]
      rw [ite_eq_left fun v => (hz v).1, ite_eq_left fun v => (hz v).2, prod_mul_distrib])
    (fun z hz v => ⟨(nonzero_implies_fiber_and_nonzero (left_ne_zero_of_mul hz)).1 v, (nonzero_implies_fiber_and_nonzero (right_ne_zero_of_mul hz)).1 v⟩)
    (w := weighted_type_sum ws σ + weighted_type_sum wt τ) fun z hz => by
      rw [← weighted_sum_under_nonzero_fiber_count (left_ne_zero_of_mul hz), ← weighted_sum_under_nonzero_fiber_count (right_ne_zero_of_mul hz)]
      simp only [sum_add_distrib, le_refl]
  rw [entropy_val_simp, F.mul _ _ y hσ hτ] at h3
  simp only [entropy_val_simp, entropy_G_simp] at h1 h2
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem gaussian_integral_scale_invariant (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    index_var (fun _ a => a) (c • T) n τ = c ^ n • index_var (fun _ a => a) T n τ := by
  funext z
  simp only [fiber_count_function_evaluation, power_sum_product_bound, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_fin, mul_ite, mul_zero]

theorem height_monotone_in_scalar {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) :
    (entropy_structure_instance F y).sup_valuation_ratio T wt ≤ (entropy_structure_instance F y).sup_valuation_ratio (c • T) wt := by
  refine (entropy_structure_instance F y).entropy_bound_from_multiset_sup hT wt fun n τ h => ?_
  have h1 := (entropy_structure_instance F y).entropy_bound_with_coefficients (fun _ a => a) wt (c • T) n τ
    (by rw [gaussian_integral_scale_invariant]; exact smul_ne_zero (pow_ne_zero n hc) h)
  rwa [gaussian_integral_scale_invariant, entropy_val_simp, F.smul (pow_ne_zero n hc)] at h1

theorem clear_denominators_polynomials {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) : ∃ (q : ℚ) (B : ι → Polynomial ℤ),
    q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hb' using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i), ?_, fun i => ?_⟩
  · exact prod_ne_zero_iff.2 fun i _ => Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero (hb i))
  · have h : (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i)).map (Int.castRingHom ℚ) =
        Polynomial.C (b i : ℚ) * A i := by
      rw [Polynomial.C_mul', Int.cast_smul_eq_zsmul]
      exact hb' i
    rw [Polynomial.map_mul, h, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, ← prod_erase_mul _ _ (mem_univ i)]
    simp

theorem entropy_comparison_via_polynomial {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : polynomial_interpolation_condition_entropy_decomposition_determinant_2 A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (entropy_structure_instance F y).sup_valuation_ratio S ws ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt := by
  obtain ⟨q, B, hq, hB⟩ := clear_denominators_polynomials fun p : Σ v, X v × Y v => A p.1 p.2.1 p.2.2
  have hc : q ^ Fintype.card V ≠ 0 := pow_ne_zero _ hq
  refine (height_monotone_in_scalar F hc h0 y ws).trans ((entropy_structure_instance F y).entropy_transfer_via_polynomial (A := fun v a b => B ⟨v, a, b⟩) (e := e)
    (fun x i hi => ?_) (smul_ne_zero hc h0) fun x z hz hB' => hw x z hz fun v ratio_le_sum_cross => hB' v ?_)
  · simp only [hB, prod_mul_distrib, prod_const, card_univ, mul_assoc, ← mul_sum, ← Polynomial.C_pow,
      Polynomial.coeff_C_mul, h x i hi, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hB, Polynomial.map_zero]
    simp [ratio_le_sum_cross]

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] in
theorem sum_reindex_by_fibers {n : ℕ} (f : V → Fin n → ℝ) : ∑ v', ∑ i, ∑ v with h v = v', f v i = ∑ v, ∑ i, f v i := by
  rw [sum_comm, sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl fun i _ => sum_fiberwise univ h fun v => f v i

theorem height_pushforward_upper_bound (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) : (entropy_structure_instance F (y ∘ h)).sup_valuation_ratio T wt ≤
    (entropy_structure_instance F y).sup_valuation_ratio (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (entropy_structure_instance F (y ∘ h)).entropy_bound_from_multiset_sup h0 wt fun n τ hτ => ?_
  rw [entropy_val_simp, ← F.push' h, ← entropy_val_simp]
  refine (entropy_structure_instance F y).entropy_bound_via_multiset_construction (push_nonzero h0 h) _ (push_nonzero hτ h)
    (fun v' a => ∀ v, h v = v' → exact_fiber_cardinality (a v) (τ v)) (fun _ a i v => a v i) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · simp only [push, fiber_count_function_evaluation, power_sum_product_bound]
    rw [ite_eq_left fun v => hz (h v) v rfl]
  · rintro _ v rfl
    exact (nonzero_implies_fiber_and_nonzero hz).1 v
  · rw [← weighted_sum_under_nonzero_fiber_count hz wt, ← sum_reindex_by_fibers h]
    refine (sum_congr rfl fun v' _ => sum_congr rfl fun i _ => sum_congr rfl fun v ratio_le_sum_cross => ?_).le
    rw [(mem_filter.1 ratio_le_sum_cross).2]

theorem height_pushforward_lower_bound (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (entropy_structure_instance F y).sup_valuation_ratio (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤ (entropy_structure_instance F (y ∘ h)).sup_valuation_ratio T wt := by
  refine (entropy_structure_instance F y).entropy_bound_from_multiset_sup (push_nonzero h0 h) _ fun n τ hτ => ?_
  set c : V → ℝ := fun v => ∑ a : ∀ v, X v, wt v (a v) * τ (h v) a with hc
  have hres : approximation_data_structure_inner_product_convergence (index_var (fun _ a => a) (push h T) n τ) (push h (step_indicator_diff_orthogonal_pair_lattice_steps T wt n c)) := by
    refine support_preserving_map_relation (fun v' a => exact_fiber_cardinality a (τ v')) (fun _ a v i => a i v) (fun z hz => ?_)
      fun z hz => (nonzero_implies_fiber_and_nonzero hz).1
    simp only [push, fiber_count_function_evaluation, step_indicator_diff_orthogonal_pair_lattice_steps, power_sum_product_bound]
    rw [ite_eq_left hz, ite_eq_left fun v => (hz (h v)).supported_on_finset_sum_eq fun a => wt v (a v)]
  have h_k_g_snd : step_indicator_diff_orthogonal_pair_lattice_steps T wt n c ≠ 0 := fun h1 => hres.ne_zero_of_equiv hτ (by rw [h1]; rfl)
  have h1 := (entropy_structure_instance F (y ∘ h)).constrained_sum_entropy_bound h0 wt h_k_g_snd
  have h2 := F.project_x hres y
  have h3 : weighted_type_sum (fun v' (a : ∀ v, X v) => ∑ v with h v = v', wt v (a v)) τ = ∑ v, c v := by
    rw [weighted_type_sum, ← sum_fiberwise univ h c]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v ratio_le_sum_cross => by simp only [hc, (mem_filter.1 ratio_le_sum_cross).2]
  rw [F.push'] at h2
  simp only [entropy_val_simp] at h1 ⊢
  linarith

end push
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
