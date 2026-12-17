module

public import Proofs.flat_entropy_decomposition
public import Proofs.fiber_marginal_submodular
import Proofs.fiber_bundle_entropy_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
set_option linter.unusedSectionVars false
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)]
  [∀ v, Fintype (Wo v)]

def extend_coloring_at_vertex {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev independent_pair_structure (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, extend_coloring_at_vertex q s.2 = s.1}

def weighted_sum_with_offset (y : V → grid_pair) {m : ℕ} (s : (V → Fin (m + 1)) × V) : grid_pair :=
  ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def product_lift_construction (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (m R : ℕ) :
    compatible_family_truncated_gauge_approximation (V → Fin m) ((∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) (∀ v, Wo v) (independent_pair_structure V m)
      fun s => is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t then ((z h.choose).1 v, w h.choose v)
    else x ⟨(t, v), h⟩

theorem coloring_evaluation_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => extend_coloring_at_vertex q v :=
  fun q q' h => funext fun u => by
    have := congrFun h u
    by_cases hu : u = v <;> simpa [extend_coloring_at_vertex, hu] using this

instance [Nonempty V] (m : ℕ) : Nonempty (independent_pair_structure V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [extend_coloring_at_vertex, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem cardinality_bound_colorings (m : ℕ) :
    Fintype.card (independent_pair_structure V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  choose u hu using fun s : independent_pair_structure V m => show ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 by
    by_contra h
    push_neg at h
    choose q hq using fun u =>
      show ∃ j : Fin m, (if u = s.1.2 then j.castSucc else j.succ) = s.1.1 u by
      have := h u
      split_ifs at this ⊢ <;> simpa [Fin.exists_castSucc_eq, Fin.exists_succ_eq]
    exact s.2 ⟨q, funext hq⟩
  have := Fintype.card_le_of_injective (fun p : independent_pair_structure V m × Fin (m + 1) =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)) fun ⟨s, j⟩ ⟨s', j'⟩ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨boolean_component_weight, hus⟩, ht⟩ := h
    rw [hus] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) boolean_component_weight))
      (by simpa using congrFun ht (u s'))
    by_cases hw : w = u s'
    · have h1 := hu s
      rw [hus, boolean_component_weight] at h1
      rw [hw, h1, hu]
    · simpa [hw] using congrFun ht w
  simpa [sq] using this

theorem norm_bound_weighted_sum (y : V → grid_pair) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖weighted_sum_with_offset y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  rw [weighted_sum_with_offset, add_mul, one_mul, mul_sum]
  refine norm_add_le_of_le (norm_sum_le_of_le _ fun u _ => ?_)
    (single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ _))
  rw [norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)

section h_section_2
open fiber_bundle_entropy_inequality
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def coloring_node_dispatch (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × fiber_bundle node) :
    independent_pair_structure V m ⊕ A :=
  if h : ∃ q : V → Fin m, extend_coloring_at_vertex q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem node_eval_inr_right (q : V → Fin m) (v : V) (a : fiber_bundle node) :
    coloring_node_dispatch node (extend_coloring_at_vertex q v) (v, a) = .inr (a q) := by
  have h : ∃ q', extend_coloring_at_vertex q' v = extend_coloring_at_vertex q v := ⟨q, rfl⟩
  simp only [coloring_node_dispatch, dif_pos h]
  exact congrArg (fun b => Sum.inr (a b).1) (coloring_evaluation_injective v h.choose_spec)

open Classical in
private theorem section_conditional {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B]
    [Fintype Z] [Fintype W] (S : compatible_family_truncated_gauge_approximation B Z W P X) {node : A → B} (a₀ : fiber_bundle node)
    (x : ∀ p, sum_type_family X (fun _ : A => Z × W) p) :
    S.weighted_sum_marginalize node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v)
    else 0 := by
  rw [compatible_family_truncated_gauge_approximation.weighted_sum_marginalize, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single ((fun b => (x (.inr (a₀ b))).1), fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext
      ⟨fun h b a ha => by subst ha; simpa using h a, fun h a => by simpa using h _ a rfl⟩
  · rintro ⟨z, w⟩ kernel_nonzero
    refine if_neg fun h => kernel_nonzero ?_
    simp only [h, (a₀ _).2]

private theorem entropy_decomposition_via_opaque_operations (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (R : ℕ)
    (hn : Function.Surjective node) :
    approximation_data_structure_inner_product_convergence (proj_second_component (indexed_mul (X := fun _ _ => ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) fun t => composed_evaluation (coloring_node_dispatch node t) T)
      (indexed_mul (X := fun _ _ => Fin R) fun q => of_finset_x (({a | node a = q} : Finset A).map .inr)))
      ((product_lift_construction T m R).weighted_sum_marginalize node) := by
  obtain ⟨a₀⟩ := surjective_implies_nonempty_fiber_bundle hn
  have ha₀ b : node (a₀ b : A) = b := (a₀ b).2
  refine approximation_data_structure_inner_product_convergence.sub' (fun
    | .inl s => fun x => x.1 s.1.1 s.1.2
    | .inr a => fun x => ((fun v => (x.1 (extend_coloring_at_vertex (node a) v) v).1, x.2 (node a)),
        fun v => (x.1 (extend_coloring_at_vertex (node a) v) v).2)) fun x => ?_
  rw [section_conditional _ a₀]
  simp only [proj_second_component, indexed_mul]
  split_ifs with hP
  · refine Eq.trans ?_ (mul_one _)
    congr 1
    · simp only [product_lift_construction]
      refine prod_congr rfl fun t _ => ?_
      rw [composed_evaluation, constant_slice_evaluation T a₀, if_pos]
      · congr 1
        funext v
        by_cases h : ∃ q, extend_coloring_at_vertex q v = t
        · rw [coloring_node_dispatch, dif_pos h, dif_pos h]
          simp [ha₀, h.choose_spec]
        · rw [coloring_node_dispatch, dif_neg h, dif_neg h]
      · intro v a
        by_cases h : ∃ q, extend_coloring_at_vertex q v = t
        · obtain ⟨q, rfl⟩ := h
          have := hP q (a q) (a q).2
          simp only [Prod.mk.injEq, funext_iff, node_eval_inr_right, (a q).2, ha₀] at this ⊢
          exact Prod.ext (this.1.1 v) (this.2 v)
        · simp [coloring_node_dispatch, dif_neg h]
    · refine prod_eq_one fun q _ => ?_
      rw [of_finset_x, if_pos]
      simp only [Finset.mem_map, Finset.mem_filter, mem_univ, true_and,
        Function.Embedding.inr_apply]
      rintro _ ⟨a, rfl, rfl⟩ _ ⟨a', ha', rfl⟩
      have h1 := hP _ a rfl
      have h2 := hP _ a' ha'
      simp only [Prod.mk.injEq, ha₀, ha'] at h1 h2
      rw [h1.1.2, h2.1.2]
  ·
    push_neg at hP
    obtain ⟨_, a, rfl, kernel_nonzero⟩ := hP
    by_cases boolean_component_weight : ∀ v, (x (.inr a)).1 (extend_coloring_at_vertex (node a) v) v =
      (x (.inr (a₀ (node a)))).1 (extend_coloring_at_vertex (node a) v) v
    · refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (node a)) ?_)
      rw [of_finset_x, if_neg]
      intro h
      have hl := h (.inr a) (by simp) (.inr (a₀ (node a))) (by simp [ha₀])
      exact kernel_nonzero (by simp [ha₀, boolean_component_weight, hl])
    · push_neg at boolean_component_weight
      obtain ⟨v, boolean_component_weight⟩ := boolean_component_weight
      refine mul_eq_zero_of_left (prod_eq_zero (mem_univ (extend_coloring_at_vertex (node a) v)) ?_) _
      rw [composed_evaluation, constant_slice_evaluation T a₀, if_neg]
      intro h
      exact boolean_component_weight (by simpa [node_eval_inr_right] using h v (Function.update a₀ (node a) ⟨a, rfl⟩))

private theorem flat_gauge_inequality_with_log (G : Flat) {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ)
    [Nonempty (Fin R)] (hn : Function.Surjective node) (y : independent_pair_structure V m → grid_pair) (pos : A → grid_pair) :
    ∑ t, G.val (approx_of_leq_R (fiber_marginal_sum T (fiber_bundle node)) (Sum.elim y pos ∘ coloring_node_dispatch node t)) +
      (∑ q, mean_width (node_preimage_positions node pos q)) * Real.log R ≤
        G.val (approx_of_leq_R ((product_lift_construction T m R).weighted_sum_marginalize node) (Sum.elim y pos)) := by
  haveI := surjective_implies_nonempty_fiber_bundle hn
  have h1 t : composed_evaluation (coloring_node_dispatch node t) T ≠ 0 := composed_evaluation_nonzero _ h0
  have h2 q :
      of_finset_x (V := independent_pair_structure V m ⊕ A) (A := Fin R) (({a | node a = q} : Finset A).map .inr) ≠ 0 :=
    basis_element_nonzero_entropy_decomposition_determinant _
  refine le_trans ?_
    (G.mono _ _ _ (entropy_decomposition_via_opaque_operations T R hn) (mul_ne_zero_2 (tensor_product_nonzero_entropy_decomposition_determinant h1) (tensor_product_nonzero_entropy_decomposition_determinant h2)))
  rw [G.mul _ _ _ (tensor_product_nonzero_entropy_decomposition_determinant h1) (tensor_product_nonzero_entropy_decomposition_determinant h2), G.indexed_mul _ h1, G.indexed_mul _ h2, sum_mul]
  exact add_le_add (sum_le_sum fun t _ => entropy_inequality_composition_bound G.tovaluation_class_entropy_decomposition_determinant_3 _ T _)
    (sum_congr rfl fun q _ => by rw [flat_entropy_fiber_formula G hn, Fintype.card_fin]).le

private theorem sum_elim_difference_identity (y : V → grid_pair) (pos : A → grid_pair) (p : V × fiber_bundle node) :
    ∑ t, (Sum.elim (fun s : independent_pair_structure V m => weighted_sum_with_offset y s.1) pos (coloring_node_dispatch node t p) -
      weighted_sum_with_offset y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  obtain ⟨v, a⟩ := p
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (coloring_evaluation_injective v) _ _ (fun t ht => ?_) fun q => ?_).symm
  · simp [coloring_node_dispatch, fun q => mt (⟨q, ·⟩) ht]
  have e u : ((extend_coloring_at_vertex q v u : ℕ) : ℝ) • y u =
      ((q u : ℕ) + 1 : ℝ) • y u - if u = v then y u else 0 := by
    by_cases hu : u = v <;> simp [extend_coloring_at_vertex, hu, add_smul]
  simp [node_eval_inr_right, weighted_sum_with_offset, e, sum_sub_distrib]

private theorem flat_lower_bound_with_pos (G : Flat) {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (y : V → grid_pair) {c : ℝ}
    (h_log_height_bound_2 : flat_submodular_inequality G T y c) (hn : Function.Surjective node) (pos : A → grid_pair) :
    (m + 1) ^ Fintype.card V * G.val (approx_of_leq_R T y) + (∑ q, mean_width (node_preimage_positions node pos q)) * c ≤ ∑ t,
      G.val (approx_of_leq_R (fiber_marginal_sum T (fiber_bundle node))
        (Sum.elim (fun s => weighted_sum_with_offset y s.1) pos ∘ coloring_node_dispatch node t)) := by
  haveI := surjective_implies_nonempty_fiber_bundle hn
  set N : ℝ := (m + 1) ^ Fintype.card V with h_det_nonzero
  have hN : 0 < N := by positivity
  set P : grid_pair := ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u with hP
  have h1 := h_log_height_bound_2 (fiber_bundle node) fun a => N⁻¹ • (∑ q, pos (a q) - P)
  have hk : Flat.eval_subst_valuation (fun a : fiber_bundle node => N⁻¹ • (∑ q, pos (a q) - P)) =
      N⁻¹ * ∑ q, mean_width (node_preimage_positions node pos q) := by
    simp_rw [smul_sub, sub_eq_add_neg]
    rw [translation_invariant_indexed_norm_entropy_fiber, smul_indexed_norm_entropy_fiber _ (inv_nonneg.2 hN.le), fiber_sum_decomposition_fiber_bundle_entropy_inequality hn]
  have hc : (Fintype.card (V → Fin (m + 1)) : ℝ) = N := by simp [h_det_nonzero]
  have h2 := jensen_inequality_entropy G (fiber_marginal_sum T (fiber_bundle node))
    (fun t => Sum.elim (fun s : independent_pair_structure V m => weighted_sum_with_offset y s.1) pos ∘ coloring_node_dispatch node t)
    (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + N⁻¹ • (∑ q, pos (p.2 q) - P))
    fun p => by
      have e := sum_elim_difference_identity y pos p
      simp only [Function.comp, weighted_sum_with_offset, sub_add_eq_sub_sub, sum_sub_distrib, sum_const,
        card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hc] at e ⊢
      rw [smul_add, smul_smul, mul_inv_cancel₀ hN.ne', one_smul, hP, ← e]
      abel
  rw [hk] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hN.le
  rw [mul_add, mul_left_comm, mul_inv_cancel_left₀ hN.ne'] at h3
  rw [hc] at h2
  linarith

end h_section_2

theorem existence_of_nonzero_evaluation (G : Flat) [Nonempty V] {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → grid_pair)
    {c : ℝ} (h_log_height_bound_2 : flat_submodular_inequality G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (approx_of_leq_R T y) - ε) ≤
        G.val (approx_of_leq_R (((product_lift_construction T m R).nat_poly_bound_growth_bound_predicates ν).loc_product_form_transfer u θ) fun s => weighted_sum_with_offset y s.1) := by
  haveI : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have k_nonneg : product_lift_construction T m R ≠ 0 := fun h => hx₀ <| by
    obtain ⟨t, -, ht⟩ := prod_eq_zero_iff.1 (congrFun (congrFun (congrFun h
      fun _ => (fun v => (x₀ v).1, ⟨0, hR⟩)) fun _ v => (x₀ v).2) fun s => x₀ s.1.2)
    convert ht using 2
    funext v
    split_ifs <;> rfl
  refine lift_concat G k_nonneg _ _ (fun A _ _ node pos hn => ?_) hε
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
    Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x₀ v).2⟩).ne']
  have h_moment_condition : 0 ≤ ∑ b, mean_width (node_preimage_positions node pos b) :=
    sum_nonneg fun b _ => nonneg_indexed_norm_entropy_fiber_3 ((Set.toFinite {a | node a = b}).image pos).isBounded
  linarith [flat_lower_bound_with_pos G y h_log_height_bound_2 hn pos, flat_gauge_inequality_with_log G h0 R hn (fun s => weighted_sum_with_offset y s.1) pos,
    mul_le_mul_of_nonneg_left hc h_moment_condition]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
