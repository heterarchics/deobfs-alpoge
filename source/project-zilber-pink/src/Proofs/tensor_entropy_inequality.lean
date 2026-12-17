module

public import Proofs.fiber_entropy_decomposition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] (F : valuation_class_entropy_decomposition_determinant_3 P)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
private theorem tensor_nonzero {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    proj_second_component S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem tensor_subadditivity {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0)
    (hT : T ≠ 0) (ws : ∀ v, X v → ℝ) (wt : ∀ v, Y v → ℝ) :
    (entropy_structure_instance F y).sup_valuation_ratio S ws + (entropy_structure_instance F y).sup_valuation_ratio T wt ≤
      (entropy_structure_instance F y).sup_valuation_ratio (proj_second_component S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine asymptotic_linear_inequality_slice_fiber_entropy_decomposition (C := (entropy_structure_instance F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (entropy_structure_instance F y).exists_common_top_time (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (entropy_structure_instance F y).exists_common_top_time (fun _ a => a) wt hT n
  have key := (entropy_structure_instance F y).multi_arg_phi_bound (tensor_nonzero hS hT) (fun v a => ws v a.1 + wt v a.2)
    (tensor_nonzero hσ hτ) (fun v a => exact_fiber_type a.1 (σ v) ∧ exact_fiber_type a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [proj_second_component, weighted_count_conditional, hz, nat_poly_bound_growth_bound_predicates, prod_mul_distrib])
    (fun z hz v => ⟨(nonzero_count_implies_fibers_and_nonzero_terms (mul_ne_zero_iff.1 hz).1).1 v,
      (nonzero_count_implies_fibers_and_nonzero_terms (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := weighted_sum_indexed_norm_entropy_fiber ws σ + weighted_sum_indexed_norm_entropy_fiber wt τ) fun z hz => by
      rw [← double_sum_equals_weighted_fiber_sum (mul_ne_zero_iff.1 hz).1 ws, ← double_sum_equals_weighted_fiber_sum (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [entropy_val_simp, F.mul _ _ y hσ hτ] at key hs ht
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem scalar_mult_homogeneity (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    index_var (fun _ a => a) (c • T) n τ = c ^ n • index_var (fun _ a => a) T n τ := by
  ext
  simp [index_var, nat_poly_bound_growth_bound_predicates, prod_mul_distrib]

theorem scalar_mult_monotonicity {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (entropy_structure_instance F y).sup_valuation_ratio T wt ≤ (entropy_structure_instance F y).sup_valuation_ratio (c • T) wt := by
  refine (entropy_structure_instance F y).phi_upper_bound_from_pointwise hT wt fun n τ hp => ?_
  have h := (entropy_structure_instance F y).height_bound_via_weighted_sum (fun _ a => a) wt (c • T) n τ
    (by rw [scalar_mult_homogeneity]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simp only [entropy_val_simp, scalar_mult_homogeneity, F.smul (pow_ne_zero _ hc)] at h ⊢
  exact h

theorem exists_common_denominator_polynomials {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

theorem entropy_comparison_via_polynomial {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : polynomial_interpolation_condition_entropy_decomposition_determinant_3 A e S T) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (entropy_structure_instance F y).sup_valuation_ratio S ws ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt := by
  obtain ⟨q, B, hq, hB⟩ := exists_common_denominator_polynomials fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (scalar_mult_monotonicity F hq' h0 y ws).trans <| (entropy_structure_instance F y).entropy_le_of_polynomial_matrix_domination (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v boolean_component_weight => hA v ?_
  · simp only [polynomial_map_condition_indexed_norm_entropy_fiber_3, polynomial_interpolation_condition_entropy_decomposition_determinant_3] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, boolean_component_weight])

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq V'] [Fintype V] [Fintype V'] in
private theorem push_preserves_nonzero_weight_system_pairing (h0 : T ≠ 0) : push h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩

theorem entropy_bound_under_push_one_way (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (entropy_structure_instance F (y ∘ h)).sup_valuation_ratio T wt ≤
      (entropy_structure_instance F y).sup_valuation_ratio (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (entropy_structure_instance F (y ∘ h)).phi_upper_bound_from_pointwise h0 wt fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have key := (entropy_structure_instance F y).multi_arg_phi_bound (push_preserves_nonzero_weight_system_pairing h h0)
    (fun v' a => ∑ v with h v = v', wt v (a v)) (R := push h (index_var (fun _ a => a) T n τ))
    (Function.ne_iff.2 ⟨fun _ v => x v, hx⟩)
    (fun v' a => ∀ v, h v = v' → exact_fiber_type (a v) (τ v)) (fun _ a i v => a v i)
    (fun z hz => by simp [push, weighted_count_conditional, fun v => hz (h v) v rfl]; rfl)
    (fun z hz v' v boolean_component_weight => by subst boolean_component_weight; exact (nonzero_count_implies_fibers_and_nonzero_terms (z := fun v => z (h v) v) hz).1 v)
    (w := weighted_sum_indexed_norm_entropy_fiber wt τ) fun z hz => by
      rw [← double_sum_equals_weighted_fiber_sum (z := fun v => z (h v) v) hz wt,
        ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
      refine (sum_congr rfl fun v' _ => ?_).le
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
  simp only [entropy_val_simp, F.push'] at key ⊢
  exact key

theorem entropy_bound_under_push_other_way (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (entropy_structure_instance F y).sup_valuation_ratio (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤
      (entropy_structure_instance F (y ∘ h)).sup_valuation_ratio T wt := by
  refine (entropy_structure_instance F y).phi_upper_bound_from_pointwise (push_preserves_nonzero_weight_system_pairing h h0) _ fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have h1 : ∀ x, (∀ v', exact_fiber_type (x v') (τ v')) → index_var (fun _ a => a) (push h T) n τ x =
      push h (predicate_monotone_in_radius_v2 T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
    intro x hx
    simp [weighted_count_conditional, hx, push, predicate_monotone_in_radius_v2, fun v => (hx (h v)).sum_over_enumeration fun a => wt v (a v)]
    rfl
  have hc := (entropy_structure_instance F (y ∘ h)).coefficient_phi_bound h0 wt
    (Function.ne_iff.2 ⟨_, (h1 x fun v' => (nonzero_count_implies_fibers_and_nonzero_terms hx).1 v') ▸ hx⟩)
  have hres := F.lift_zmod_equidistribution_approximation (multilinear_map_equivalence (fun v' a => exact_fiber_type a (τ v')) (fun _ a v i => a i v) h1
    fun x hx => (nonzero_count_implies_fibers_and_nonzero_terms hx).1) y
  have e : weighted_sum_indexed_norm_entropy_fiber (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
      ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
    rw [weighted_sum_indexed_norm_entropy_fiber, ← sum_fiberwise univ h]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v boolean_component_weight => by rw [(mem_filter.1 boolean_component_weight).2]
  simp only [entropy_val_simp, F.push'] at hc hres ⊢
  linarith

end push
end entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
