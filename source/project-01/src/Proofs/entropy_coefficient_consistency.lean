module

public import Proofs.fiber_cardinality_weighted_sum
public import Proofs.norm_entropy_fiber_2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem coefficient_consistency_implies_property (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    approximation_data_structure_inner_product_convergence T (conditional_rational_weight_indexed_norm_entropy_fiber S q c T) := by
  obtain ⟨u₀, h_u0_le_u⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ h_u0_le_u).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ h_u0_le_u).symm
  have h' : approximation_data_structure_inner_product_convergence T (valuation_comap_exists_bound q G) := h ▸ approximation_data_structure_inner_product_convergence.weighted_sum_eq q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem multi_index_commutation (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : power_sum_product_bound n (conditional_rational_weight_indexed_norm_entropy_fiber S q c T) z =
    conditional_rational_weight_indexed_norm_entropy_fiber S q (fun v a i => c v (a i)) (power_sum_product_bound n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [conditional_rational_weight_indexed_norm_entropy_fiber, power_sum_product_bound, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem coefficient_equality_from_nonvanishing (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : power_sum_product_bound n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v ratio_le_sum_cross => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v ratio_le_sum_cross

variable (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem entropy_coloring_bound (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (entropy_structure_instance F y).sup_valuation_ratio (conditional_rational_weight_indexed_norm_entropy_fiber S q c T) (fun v a => wt v a.1) ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine valuation_structure_indexed_norm_entropy_fiber.entropy_bound_from_multiset_sup _ ((coefficient_consistency_implies_property hS hc q).ne_zero_of_equiv h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : approximation_data_structure_inner_product_convergence (index_var (fun _ a => a) (conditional_rational_weight_indexed_norm_entropy_fiber S q c T) n τ)
      (conditional_rational_weight_indexed_norm_entropy_fiber S q (fun v a i => c v (a i)) (step_indicator_diff_orthogonal_pair_lattice_steps T wt n b)) := by
    refine support_preserving_map_relation (fun v a => exact_fiber_cardinality a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (nonzero_implies_fiber_and_nonzero hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).supported_on_finset_sum_eq fun a => wt v a.1
    rw [fiber_count_function_evaluation, ite_eq_left hz, multi_index_commutation]
    simp only [conditional_rational_weight_indexed_norm_entropy_fiber, step_indicator_diff_orthogonal_pair_lattice_steps, hz', implies_true, ite_true]
  have h_k_g_snd : step_indicator_diff_orthogonal_pair_lattice_steps T wt n b ≠ 0 := fun h1 => hres.ne_zero_of_equiv hτ (by
    funext z
    simp only [h1, conditional_rational_weight_indexed_norm_entropy_fiber, Pi.zero_apply, ite_self])
  have h1 := (entropy_structure_instance F y).constrained_sum_entropy_bound h0 wt h_k_g_snd
  have h2 := (F.project_x hres y).trans (F.valuation_bound_indicator_vs_T (step_indicator_diff_orthogonal_pair_lattice_steps T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => coefficient_equality_from_nonvanishing hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : weighted_type_sum (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [entropy_val_simp] at h1 ⊢
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
