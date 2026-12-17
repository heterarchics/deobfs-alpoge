module

public import Proofs.convex_hull_entropy_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.tensor_power_convex_hull_bound
variable {B Z W V A Z' W' : Type} {X X' : V → Type}

theorem tensor_power_nonzero {T : compatible_family_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.nat_poly_bound_growth_bound_predicates n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

theorem mul_ne_zero_2 {S : compatible_family_truncated_gauge_approximation B Z W V X} {T : compatible_family_truncated_gauge_approximation B Z' W' V X'} (hS : S ≠ 0) (hT : T ≠ 0) : S.proj_second_component T ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hS
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 hT
  obtain ⟨w', hw'⟩ := Function.ne_iff.1 hz'
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hw'
  exact fun h => mul_ne_zero hx hx'
    (congrFun₃ h (fun b => (z b, z' b)) (fun b => (w b, w' b)) fun v => (x v, x' v))

variable [Fintype B] [DecidableEq B] [Fintype Z]

theorem binary_coefficient_nonzero_decomposition {T : compatible_family_truncated_gauge_approximation B Z W V X} (h0 : T ≠ 0) :
    ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ T.loc_product_form_transfer u θ ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  refine ⟨fun b _ => w b, fun b z' => if z' = z b then 1 else 0, fun b z' => ?_, fun h => hw ?_⟩
  · by_cases e : z' = z b <;> simp [e]
  · funext x
    simpa [compatible_family_truncated_gauge_approximation.loc_product_form_transfer, Fintype.prod_boole, ← funext_iff] using congrFun h x

def butterfly_exchange_law (X : V → Type) (Z W A : Type) (n : ℕ) : ∀ p, (Fin n → sum_type_family X (fun _ : A => Z × W) p) →
    sum_type_family (fun v => Fin n → X v) (fun _ : A => (Fin n → Z) × (Fin n → W)) p
  | .inl _, x => x
  | .inr _, x => (fun i => (x i).1, fun i => (x i).2)

variable [Fintype W]

theorem restrict_commutes_with_power (T : compatible_family_truncated_gauge_approximation B Z W V X) (node : A → B) (n : ℕ) (x : ∀ p, Fin n → sum_type_family X (fun _ : A => Z × W) p) :
    nat_poly_bound_growth_bound_predicates n (T.weighted_sum_marginalize node) x = (T.nat_poly_bound_growth_bound_predicates n).weighted_sum_marginalize node fun p => butterfly_exchange_law X Z W A n p (x p) := by
  classical
  simp only [nat_poly_bound_growth_bound_predicates, compatible_family_truncated_gauge_approximation.weighted_sum_marginalize]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun w => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h a => ?_, fun h i a => ?_⟩
  · exact Prod.ext (funext fun i => congrArg Prod.fst (h i a)) (funext fun i => congrArg Prod.snd (h i a))
  · exact Prod.ext (congrFun (congrArg Prod.fst (h a)) i) (congrFun (congrArg Prod.snd (h a)) i)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem flat_function_monotone_under_restriction (F : Flat) (T : compatible_family_truncated_gauge_approximation B Z W V X) (node : A → B) (n : ℕ) (y : V ⊕ A → grid_pair) :
    n * F.val (approx_of_leq_R (T.weighted_sum_marginalize node) y) ≤ F.val (approx_of_leq_R ((T.nat_poly_bound_growth_bound_predicates n).weighted_sum_marginalize node) y) :=
  F.pow (T.weighted_sum_marginalize node) y n ▸ F.lift_zmod_equidistribution_approximation (approximation_data_structure_inner_product_convergence.sub' (butterfly_exchange_law X Z W A n) (restrict_commutes_with_power T node n)) y

section LT_no_split_negative_pair
variable {D : mesh_data B} {ε γ₀ : ℝ}

omit [Fintype B] [DecidableEq B] in
theorem fiber_finite_tensor_power_convex_hull_bound (D : mesh_data B) (b : B) : (D.node_image b).Finite := (Set.toFinite _).image _

omit [Fintype B] [DecidableEq B] in
theorem weighted_fiber_finite (D : mesh_data B) (t : D.J → ℝ) (b : B) : (D.modified_node_set t b).Finite :=
  ((Set.toFinite _).image _).union ((Set.toFinite _).image _)

omit [Fintype B] in
theorem left_predicate_nonempty (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (b : B) : (D.node_image b).Nonempty :=
  let ⟨a, ha⟩ := hD.surj_onto_image b
  ⟨_, a, ha, rfl⟩

omit [Fintype B] in
theorem weighted_fiber_nonempty (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) (hγ : 0 < γ₀) (t : D.J → ℝ) (b : B) : (D.modified_node_set t b).Nonempty := by
  obtain ⟨a, ha⟩ := hD.surj_onto_image b
  rcases hc : D.mesh_data_map a with _ | i
  · exact ⟨_, .inl ⟨a, ⟨ha, hc⟩, rfl⟩⟩
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.h_cell_weight i)).ne'
  refine ⟨_, .inr ⟨j, ?_, rfl⟩⟩
  exact (hD.node_eq_index _ _ (hD.mesh_consistency j)).trans <| (mem_filter.1 hj).2 ▸ (hD.node_eq_index a i hc).symm.trans ha

omit [Fintype B] in
theorem weighted_fiber_in_convex_hull (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) {t : D.J → ℝ} (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) (b : B) :
    D.modified_node_set t b ⊆ convexHull ℝ (D.node_image b) := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ ⟨a, ha.1, rfl⟩
  · have hk : D.pos (D.a1_2 j) ∈ D.node_image (D.edge_node j) := ⟨_, rfl, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ hk) (hD.weight_in_R j) (ht j)

omit [Fintype B] [DecidableEq B] in
theorem convex_hull_preserves_covering {R : Set grid_pair} {K S : B → Set grid_pair} (hK : admissible_family_condition R K) (hfin : ∀ b, (S b).Finite)
    (kernel_nonzero : ∀ b, (S b).Nonempty) (hS : ∀ b, S b ⊆ K b) :
    admissible_family_condition R (fun b => convexHull ℝ (S b)) ∧ ∀ b, convexHull ℝ (S b) ⊆ K b :=
  have hsub := fun b => convexHull_min (hS b) (hK b).2.2.1
  ⟨fun b => ⟨(kernel_nonzero b).convexHull, (hfin b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
    (hsub b).trans (hK b).2.2.2⟩, hsub⟩

omit [Fintype B] [DecidableEq V] in
theorem flat_measure_monotone_under_projection (hD : D.good_function_structure_probabilistic_independence_bounds ε γ₀) {y : V → grid_pair} (hR : ∀ b, D.node_image b ⊆ convex_hull_of_map y) :
    Flat.eval_subst_valuation (D.mesh_data_sum_elimination y) ≤ Flat.eval_subst_valuation y := by
  refine convex_hull_monotone_indexed_norm_entropy_fiber_3 _ _ ?_
  rintro (v | a | j | j)
  · exact (mem_convex_hull_of_map y v).2
  · exact hR _ ⟨a, rfl, rfl⟩
  · exact hR _ ⟨D.a1_2 j, rfl, rfl⟩
  · exact convexHull_min (hR _) (convex_convexHull ℝ _) (hD.weight_in_R j)

end LT_no_split_negative_pair

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.tensor_power_convex_hull_bound
