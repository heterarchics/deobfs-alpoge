module

public import Proofs.recursive_multilinear_eval
import Proofs.loc_decomposable_kernel

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → grid_pair)

private theorem eval_eq_sum_2 (q : V → Fin m) (v : V) :
    weighted_sum_with_offset y (extend_coloring_at_vertex q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h : ∀ u, ((extend_coloring_at_vertex q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    intro u
    by_cases hu : u = v <;> simp [extend_coloring_at_vertex, hu, add_smul]
  simp [weighted_sum_with_offset, h, sum_sub_distrib]

private def product_of_G (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem flat_val_product_le_sum (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (approx_of_leq_R (product_of_G G) (weighted_sum_with_offset y)) ≤ ∑ t, F.val (approx_of_leq_R (G t) y) := by
  have hr : approximation_data_structure_inner_product_convergence (product_of_G G)
      (indexed_mul fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    approximation_data_structure_inner_product_convergence.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.lift_zmod_equidistribution_approximation hr _).trans ?_
  rw [F.tovaluation_class_entropy_decomposition_determinant_3.indexed_mul _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.factor_bound_entropy (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.flat_val_translation_invariant (approx_of_leq_R (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [weighted_sum_with_offset, add_comm]

open Classical in
private def kernel (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : independent_pair_structure V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (extend_coloring_at_vertex q v, v) = r q a v then 1 else 0

private theorem kernel_is_loc :
    weight_system_pairing.Loc (fun s : independent_pair_structure V m => weighted_sum_with_offset y s.1) (weighted_sum_with_offset y) (kernel r θ) := by
  classical
  refine (weight_system_pairing.Loc.mul (weight_system_pairing.Loc.height_prod_le univ fun s _ =>
    weight_system_pairing.kernel_well_defined_on_fibers_weight_system_pairing.unit_avoidance_subset (p := weighted_sum_with_offset y s.1) ?_) (weight_system_pairing.Loc.height_prod_le univ fun q _ =>
    weight_system_pairing.kernel_well_defined_on_fibers_weight_system_pairing.unit_avoidance_subset (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    have e : ∀ v, b (extend_coloring_at_vertex q v, v) = b' (extend_coloring_at_vertex q v, v) := fun v => hb _ (eval_eq_sum_2 y q v)
    simp only [e]

private theorem characterization_truncated_pattern_sum_bounds (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => recursive_evaluation r z x s.1 s.2) ↔
      (∀ s : independent_pair_structure V m, w s.1 = x s) ∧ ∀ q v, w (extend_coloring_at_vertex q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨recursive_eval_consistent r z x, fun q v => recursive_eval_base_case r z x q v⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases h : ∃ q, extend_coloring_at_vertex q v = t
    · obtain ⟨q, rfl⟩ := h
      rw [h2, recursive_eval_base_case]
    · exact (h1 ⟨(t, v), h⟩).trans (recursive_eval_consistent r z x ⟨(t, v), h⟩).symm

private theorem eq_kernel (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    extended_siegel_domain r θ G = weight_system_pairing.kernel_apply_x (kernel r θ) (product_of_G G) := by
  classical
  funext x
  have hk : ∀ w, kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => recursive_evaluation r z x s.1 s.2) then 1 else 0 := by
    intro w
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, characterization_truncated_pattern_sum_bounds]
    split_ifs <;> simp_all
  simp only [weight_system_pairing.kernel_apply_x, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [extended_siegel_domain, product_of_G]

theorem flat_val_le_sum (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    (h : extended_siegel_domain r θ G ≠ 0) :
    F.val (approx_of_leq_R (extended_siegel_domain r θ G) fun s => weighted_sum_with_offset y s.1) ≤ ∑ t, F.val (approx_of_leq_R (G t) y) := by
  rw [eq_kernel]
  exact (weight_system_pairing.loc_norm_inequality F.tovaluation_class_entropy_decomposition_determinant_3 (kernel_is_loc r θ y) _).trans
    (flat_val_product_le_sum y F G (nonvanishing_component_truncated_pattern_sum_bounds r θ h))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
