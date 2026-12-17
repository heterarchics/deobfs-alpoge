module

public import Proofs.weighted_coloring_extension
import Proofs.loc_decomposable_kernels

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → euclidean_plane)

private theorem weighted_sum_identity_indexed_norm_entropy_fiber (q : V → Fin m) (v : V) :
    weighted_sum_with_vertex y (extend_coloring_at_vertex q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((extend_coloring_at_vertex q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold extend_coloring_at_vertex
    split_ifs <;> simp [add_smul]
  simp [weighted_sum_with_vertex, h, sum_add_distrib]

private def product_over_fibers (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem flat_function_inequality (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (product_over_fibers G) (weighted_sum_with_vertex y)) ≤ ∑ t, F.val (mk_valuation_data_entropy_decomposition_determinant (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.project_x (T := indexed_mul B) (approximation_data_structure_inner_product_convergence.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.indexed_mul B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.entropy_factor_bound (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.flat_val_invariant_under_constant_shift (mk_valuation_data_entropy_decomposition_determinant (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (mk_valuation_data_entropy_decomposition_determinant (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : independent_pair_structure V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : independent_pair_structure V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (extend_coloring_at_vertex q v, v) = r q a v then 1 else 0

private theorem kernel_is_localization_element : weight_system_pairing.Loc (fun s : independent_pair_structure V m => weighted_sum_with_vertex y s.1) (weighted_sum_with_vertex y) (kernel r θ) := by
  classical
  unfold kernel
  refine weight_system_pairing.Loc.mul (weight_system_pairing.Loc.finset_prod_x _ fun s _ => weight_system_pairing.kernel_well_defined_on_fiber.implies_loc (p := weighted_sum_with_vertex y s.1) fun x x' w w' hx hw => ?_)
    (weight_system_pairing.Loc.finset_prod_x _ fun q _ => weight_system_pairing.kernel_well_defined_on_fiber.implies_loc (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (extend_coloring_at_vertex q v, v) (weighted_sum_identity_indexed_norm_entropy_fiber y q v)]

private theorem kernel_factorization_iff (z : (V → Fin m) → A) (x : ∀ s : independent_pair_structure V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => extend_index_map r z x s.1 s.2) ↔
      (∀ s : independent_pair_structure V m, w s.1 = x s) ∧ ∀ q v, w (extend_coloring_at_vertex q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨retraction_recovers_x r z x, extend_index_consistency r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, extend_index_consistency]
    · exact (h1 ⟨(t, v), ht⟩).trans (retraction_recovers_x r z x ⟨(t, v), ht⟩).symm

private theorem sum_equals_localization_eval (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    weighted_sum_over_extensions r θ G = weight_system_pairing.kernel_apply_x (kernel r θ) (product_over_fibers G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => extend_index_map r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [kernel_factorization_iff, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [weight_system_pairing.kernel_apply_x, hK, sum_mul]
  rw [sum_comm]
  simp [weighted_sum_over_extensions, product_over_fibers]

theorem flat_val_bound (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : weighted_sum_over_extensions r θ G ≠ 0) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (weighted_sum_over_extensions r θ G) fun s => weighted_sum_with_vertex y s.1) ≤ ∑ t, F.val (mk_valuation_data_entropy_decomposition_determinant (G t) y) := by
  refine le_trans ?_ (flat_function_inequality y F G (nonvanishing_implies_nonvanishing_G r θ h))
  rw [sum_equals_localization_eval]
  exact weight_system_pairing.loc_val_bound F.tovaluation_class_entropy_decomposition_determinant_2 (kernel_is_localization_element r θ y) _

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.truncated_pattern_sum_bounds
