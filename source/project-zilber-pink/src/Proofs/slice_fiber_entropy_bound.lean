module

public import Proofs.fiber_entropy_decomposition
public import Proofs.consistent_labeling_weight

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem of_slice_fiber_entropy_decomposition (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    approximation_data_structure_inner_product_convergence T (conditional_labeling_weight S q c T) := by
  obtain ⟨u₀, h_u0_le_u⟩ := hS
  obtain ⟨A, hA⟩ := approximation_data_structure_inner_product_convergence.weighted_sum_eq q (fun _ _ => (1 : ℚ)) fun m x =>
    if ∀ u ∈ S, c u (x u) = m then T x else 0
  refine ⟨A, fun x => Eq.trans ?_ (hA x)⟩
  dsimp only
  rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => by
    rw [ite_eq_right fun h => hm (h u₀ h_u0_le_u).symm, mul_zero]) (by simp), one_mul]
  by_cases h0 : T x = 0
  · simp [h0]
  · exact (ite_eq_left fun u hu => hc x h0 u hu u₀ h_u0_le_u).symm

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem commutes_with_slice_fiber_entropy_decomposition (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : nat_poly_bound_growth_bound_predicates n (conditional_labeling_weight S q c T) z =
    conditional_labeling_weight S q (fun v a i => c v (a i)) (nat_poly_bound_growth_bound_predicates n T)
      fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [nat_poly_bound_growth_bound_predicates, conditional_labeling_weight, Fintype.prod_ite_zero, funext_iff]
  congr 1
  exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩

variable (F : valuation_class_entropy_decomposition_determinant_3 P)

theorem bound_with_log_card (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (entropy_structure_instance F y).sup_valuation_ratio (conditional_labeling_weight S q c T) (fun v a => wt v a.1) ≤ (entropy_structure_instance F y).sup_valuation_ratio T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  obtain ⟨u₀, h_u0_le_u⟩ := hS
  have kernel_nonzero : conditional_labeling_weight S q c T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine Function.ne_iff.2 ⟨fun v => (x v, c u₀ (x u₀)), ?_⟩
    simpa [conditional_labeling_weight] using And.intro (fun u hu => hc x hx u hu u₀ h_u0_le_u) hx
  refine height_function_structure_indexed_norm_entropy_fiber.phi_upper_bound_from_pointwise _ kernel_nonzero _ fun n τ hP => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l.1 * τ v l
  let c' : ∀ v, (Fin n → X v) → Fin n → M := fun v a i => c v (a i)
  have key : ∀ z, (∀ v, exact_fiber_type (z v) (τ v)) → index_var (fun _ a => a) (conditional_labeling_weight S q c T) n τ z =
      conditional_labeling_weight S q c' (predicate_monotone_in_radius_v2 T wt n b) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
    intro z hz
    have h_k_g_snd : predicate_monotone_in_radius_v2 T wt n b (fun v i => (z v i).1) = nat_poly_bound_growth_bound_predicates n T (fun v i => (z v i).1) :=
      ite_eq_left fun v => (hz v).sum_over_enumeration fun l => wt v l.1
    rw [weighted_count_conditional, ite_eq_left hz, commutes_with_slice_fiber_entropy_decomposition]
    simp only [conditional_labeling_weight, h_k_g_snd, c']
  have hres : approximation_data_structure_inner_product_convergence (index_var (fun _ a => a) (conditional_labeling_weight S q c T) n τ) (conditional_labeling_weight S q c' (predicate_monotone_in_radius_v2 T wt n b)) :=
    multilinear_map_equivalence (fun v a => exact_fiber_type a (τ v)) (fun v a => (fun i => (a i).1, fun i => (a i).2))
      key fun z h => (nonzero_count_implies_fibers_and_nonzero_terms h).1
  have h_diff_ne_zero_3 : predicate_monotone_in_radius_v2 T wt n b ≠ 0 := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hP
    intro h
    rw [key z (nonzero_count_implies_fibers_and_nonzero_terms hz).1] at hz
    simp [conditional_labeling_weight, h] at hz
  have hc' : ∀ x, predicate_monotone_in_radius_v2 T wt n b x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c' u (x u) = c' v (x v) := by
    intro x hx u hu v boolean_component_weight
    have : nat_poly_bound_growth_bound_predicates n T x ≠ 0 := fun h => hx (by simp [predicate_monotone_in_radius_v2, h])
    funext i
    exact hc _ (prod_ne_zero_iff.1 this i (mem_univ _)) u hu v boolean_component_weight
  have h2 := F.coloring_entropy_bound_general (predicate_monotone_in_radius_v2 T wt n b) y S ⟨u₀, h_u0_le_u⟩ c' hc' q
  change F.val (approx_of_leq_R (conditional_labeling_weight S q c' (predicate_monotone_in_radius_v2 T wt n b)) y) ≤ _ at h2
  have h3 := height_function_structure_indexed_norm_entropy_fiber.coefficient_phi_bound (entropy_structure_instance F y) h0 wt h_diff_ne_zero_3
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  change F.val (approx_of_leq_R _ y) + ∑ v, b v ≤ _
  change F.val (approx_of_leq_R _ y) + ∑ v, b v ≤ _ at h3
  linarith [F.lift_zmod_equidistribution_approximation hres y]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.slice_fiber_entropy_decomposition
