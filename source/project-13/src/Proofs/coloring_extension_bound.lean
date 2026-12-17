module

public import Proofs.flat_function_nonvanishing
public import Proofs.averaging_flat_weight
import Proofs.lifted_weighted_sum

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
set_option linter.unusedSectionVars false
variable {V : Type} {is_integer_matrix_integer_matrix_properties Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (is_integer_matrix_integer_matrix_properties v)] [∀ v, Fintype (Wo v)]

def extend_coloring_at_vertex {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev independent_pair_structure (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, extend_coloring_at_vertex q s.2 = s.1}

def weighted_sum_with_vertex (y : V → euclidean_plane) {m : ℕ} (s : (V → Fin (m + 1)) × V) : euclidean_plane := ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def product_decomposition_multilinear_map (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (m R : ℕ) :
    good_tuple_structure_truncated_gauge_approximation (V → Fin m) ((∀ v, is_integer_matrix_integer_matrix_properties v) × Fin R) (∀ v, Wo v) (independent_pair_structure V m) fun s => is_integer_matrix_integer_matrix_properties s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩

theorem extend_coloring_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => extend_coloring_at_vertex q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv : u = v <;> simpa [extend_coloring_at_vertex, huv] using hu

private theorem surjectivity_away_from_last {m : ℕ} {t : V → Fin (m + 1)} {v : V}
    (h : ∀ u, t u ≠ if u = v then Fin.last m else 0) : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t := by
  have hq : ∀ u, ∃ i : Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩

instance [Nonempty V] (m : ℕ) : Nonempty (independent_pair_structure V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [extend_coloring_at_vertex, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem card_nonrepresentable_bound (m : ℕ) :
    Fintype.card (independent_pair_structure V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  have hu : ∀ s : independent_pair_structure V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (surjectivity_away_from_last (not_exists.1 h))
  choose u hu using hu
  let f : independent_pair_structure V m × Fin (m + 1) → (V × V) × (V → Fin (m + 1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨boolean_component_weight, h_u_le_pow13⟩, ht⟩ := h
    rw [← h_u_le_pow13] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) boolean_component_weight)) (by simpa using congrFun ht (u s))
    by_cases hw : w = u s
    · rw [hw, hu s, boolean_component_weight, h_u_le_pow13, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf

theorem norm_weighted_sum_bound (y : V → euclidean_plane) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖weighted_sum_with_vertex y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  have h1 : ‖∑ u, ((s.1 u : ℕ) : ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)

section h_section
open fiber_bundle_entropy_inequality
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def classify_coloring_via_node (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × fiber_bundle node) : independent_pair_structure V m ⊕ A :=
  if h : ∃ q : V → Fin m, extend_coloring_at_vertex q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem classify_representable_is_right (q : V → Fin m) (v : V) (a : fiber_bundle node) :
    classify_coloring_via_node node (extend_coloring_at_vertex q v) (v, a) = .inr (a q) := by
  have h : ∃ q' : V → Fin m, extend_coloring_at_vertex q' v = extend_coloring_at_vertex q v := ⟨q, rfl⟩
  rw [classify_coloring_via_node, dite_eq_left h, extend_coloring_injective v h.choose_spec]

private theorem classify_nonrepresentable_is_left (s : independent_pair_structure V m) (a : fiber_bundle node) : classify_coloring_via_node node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2

open Classical in
private theorem evaluate_via_node_consistency {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S : good_tuple_structure_truncated_gauge_approximation B Z W P X) {node : A → B} (a₀ : fiber_bundle node) (x : ∀ p, sum_type_family X (fun _ : A => Z × W) p) :
    S.weighted_sum_marginalize node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [good_tuple_structure_truncated_gauge_approximation.weighted_sum_marginalize, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro indicator_pair_gaussian_flat_zeta_2 hzw
    refine ite_eq_right fun h => hzw ?_
    have hb : ∀ b, x (.inr (a₀ b)) = (indicator_pair_gaussian_flat_zeta_2.1 b, indicator_pair_gaussian_flat_zeta_2.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]

private theorem product_identity_via_node (T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ) (R : ℕ) (hn : Function.Surjective node) :
    approximation_data_structure_inner_product_convergence (add_params (indexed_mul (X := fun _ _ => ∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) fun t => lifted_weighted_sum (classify_coloring_via_node node t) T)
      (indexed_mul (X := fun _ _ => Fin R) fun q => constant_on_finset_indicator (({a | node a = q} : Finset A).map .inr)))
      ((product_decomposition_multilinear_map T m R).weighted_sum_marginalize node) := by
  classical
  obtain ⟨a₀⟩ := fiber_bundle_nonempty_of_surjective hn
  refine approximation_data_structure_inner_product_convergence.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (extend_coloring_at_vertex (node a) v) v).1, x.2 (node a)), fun v => (x.1 (extend_coloring_at_vertex (node a) v) v).2))
    fun z => ?_
  simp only [evaluate_via_node_consistency _ a₀, add_params, indexed_mul, lifted_weighted_sum, weighted_sum_constant_fiber T a₀, constant_on_finset_indicator, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have h_witness_3 : ∀ v, (z (.inr a)).1 (extend_coloring_at_vertex q v) v = (z (.inr (a₀ q))).1 (extend_coloring_at_vertex q v) v := fun v => by
      simpa only [classify_representable_is_right, Function.update_self] using h.1 (extend_coloring_at_vertex q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, h_witness_3, h.2 q a ha _ (a₀ q).2]
  · by_cases ht : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [classify_representable_is_right, classify_representable_is_right]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [classify_nonrepresentable_is_left ⟨(t, v), ht⟩, classify_nonrepresentable_is_left ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht : ∃ q : V → Fin m, extend_coloring_at_vertex q v = t
    · simp only [classify_coloring_via_node, dite_eq_left ht, ht.choose_spec]
    · simp only [classify_coloring_via_node, dite_eq_right ht]

private theorem main_inequality_flat (G : Flat) {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ) [Nonempty (Fin R)]
    (hn : Function.Surjective node) (y : independent_pair_structure V m → euclidean_plane) (pos : A → euclidean_plane) :
    ∑ t, G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T (fiber_bundle node)) (Sum.elim y pos ∘ classify_coloring_via_node node t)) +
      (∑ q, mean_width (node_preimage_positions node pos q)) * Real.log R ≤ G.val (mk_valuation_data_entropy_decomposition_determinant ((product_decomposition_multilinear_map T m R).weighted_sum_marginalize node) (Sum.elim y pos)) := by
  have := fiber_bundle_nonempty_of_surjective hn
  refine le_trans ?_ (G.project_x (product_identity_via_node T R hn) _)
  rw [G.mul _ _ _ (tensor_product_nonzero_entropy_decomposition_determinant fun t => lifted_weighted_sum_nonzero _ h0) (tensor_product_nonzero_entropy_decomposition_determinant fun q => basis_element_nonzero_entropy_decomposition_determinant _),
    G.indexed_mul _ fun t => lifted_weighted_sum_nonzero _ h0, G.indexed_mul _ fun q => basis_element_nonzero_entropy_decomposition_determinant _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => valuation_inequality_lifted _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [flat_val_fiber_log_card G hn, Fintype.card_fin]

private theorem weighted_sum_identity_indexed_norm_entropy_fiber (y : V → euclidean_plane) (q : V → Fin m) (v : V) :
    weighted_sum_with_vertex y (extend_coloring_at_vertex q v, v) = ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [weighted_sum_with_vertex, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [extend_coloring_at_vertex, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]

private theorem telescoping_sum_decomposition_indexed_norm_entropy_fiber (y : V → euclidean_plane) (pos : A → euclidean_plane) (p : V × fiber_bundle node) :
    ∑ t, (Sum.elim (fun s : independent_pair_structure V m => weighted_sum_with_vertex y s.1) pos (classify_coloring_via_node node t p) - weighted_sum_with_vertex y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (extend_coloring_injective p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [classify_nonrepresentable_is_left ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [classify_representable_is_right, weighted_sum_identity_indexed_norm_entropy_fiber, Sum.elim_inr]

private theorem flat_bound_inequality (G : Flat) {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (y : V → euclidean_plane) {c : ℝ} (h_log_height_bound_2 : flat_submodular_inequality G T y c)
    (hn : Function.Surjective node) (pos : A → euclidean_plane) :
    (m + 1) ^ Fintype.card V * G.val (mk_valuation_data_entropy_decomposition_determinant T y) + (∑ q, mean_width (node_preimage_positions node pos q)) * c ≤ ∑ t,
      G.val (mk_valuation_data_entropy_decomposition_determinant (fiber_marginal_sum T (fiber_bundle node)) (Sum.elim (fun s => weighted_sum_with_vertex y s.1) pos ∘ classify_coloring_via_node node t)) := by
  have := fiber_bundle_nonempty_of_surjective hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card (V → Fin (m + 1)) : ℝ) = N := ⟨_, rfl⟩
  have valuation_bound_submodule_2 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k : fiber_bundle node → euclidean_plane := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u)
  have hk : N * Flat.eval_subst_valuation k = ∑ q, mean_width (node_preimage_positions node pos q) := by
    rw [length_scaling _ (inv_pos.2 valuation_bound_submodule_2).le, length_translation_invariant, surjective_node_sum_swap hn, mul_inv_cancel_left₀ valuation_bound_submodule_2.ne']
  refine le_trans ?_ (flat_val_jensen_inequality G _ _ (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + k p.2) fun p => ?_)
  · rw [← hk, hN, show (m + 1 : ℝ) ^ Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (h_log_height_bound_2 _ k) valuation_bound_submodule_2.le]
  · rw [hN, smul_add, smul_inv_smul₀ valuation_bound_submodule_2.ne', ← sub_eq_add_neg, ← telescoping_sum_decomposition_indexed_norm_entropy_fiber, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [weighted_sum_with_vertex, Function.comp_apply]; abel

end h_section

theorem existence_of_nonvanishing_evaluation (G : Flat) [Nonempty V] {T : (∀ v, is_integer_matrix_integer_matrix_properties v × Wo v) → ℚ} (h0 : T ≠ 0) (y : V → euclidean_plane) {c : ℝ}
    (h_log_height_bound_2 : flat_submodular_inequality G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((product_decomposition_multilinear_map T m R).power_2 ν).weighted_sum_eval_weighted_sum_operations u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (mk_valuation_data_entropy_decomposition_determinant T y) - ε) ≤
        G.val (mk_valuation_data_entropy_decomposition_determinant (((product_decomposition_multilinear_map T m R).power_2 ν).weighted_sum_eval_weighted_sum_operations u θ) fun s => weighted_sum_with_vertex y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR' : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have kernel_nonzero : product_decomposition_multilinear_map T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [product_decomposition_multilinear_map] using hx
  refine piSum_of_families G kernel_nonzero _ _ (fun A _ _ node pos hn => ?_) hε
  have nonvanishing_log_representation : Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have h_node_preimage : 0 ≤ ∑ q, mean_width (node_preimage_positions node pos q) :=
    sum_nonneg fun q _ => diameter_nonneg_indexed_norm_entropy_fiber ((Set.toFinite _).image _).isBounded
  have height_bound_2 := mul_le_mul_of_nonneg_left hc h_node_preimage
  have H_product_rule := main_inequality_flat G h0 R hn (fun s => weighted_sum_with_vertex y s.1) pos
  have h_flat_bound := flat_bound_inequality G y h_log_height_bound_2 hn pos
  rw [nonvanishing_log_representation]
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
