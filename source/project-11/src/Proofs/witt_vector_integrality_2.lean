import Proofs.truncation_linear_map
import Proofs.witt_vector_ghost_bounds
import Proofs.restricted_support_filtration
import Proofs.witt_vector_teichmuller_2
import Proofs.witt_weighted_homogeneous
import Proofs.witt_vector_valuation_rename

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem ball_monotone_inclusion {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem alg_hom_maps_support_into_submodule {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem mul_p_pow_m_eq_p_pow {L : Type} (v : tree_node_tree_pullback_submodule fun _ : L => m + 1) :
    monomial_weight p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [monomial_weight]
  field_simp
  ring

private theorem eq_p_pow_div {L : Type} (v : tree_node_tree_pullback_submodule fun _ : L => m + 1) :
    monomial_weight p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (mul_p_pow_m_eq_p_pow v)

omit [Fact p.Prime] in
private theorem constant_scalar_pullout {L : Type} {dep : L → ℕ} (c : ℝ) (a : grid_index_type dep) :
    field_extension_degree p (fun _ => c) a = c * field_extension_degree p 1 a := by
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem frobenius_twist_weight_scaling (a : grid_index_type fun _ : variable_index_type_bounds_group ι φ s => m + 1) :
    field_extension_degree p (vertex_weight_fn (m + 1) k τ) a * (p : ℝ) ^ m = weighted_degree_on_finsupp p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [field_extension_degree, weighted_degree_on_finsupp]
  | add a b ha hb => rw [weighted_sum_additive_in_finsupp, add_mul, ha, hb, weighted_degree_on_finsupp, weighted_degree_on_finsupp,
      weighted_degree_on_finsupp, map_add, Nat.cast_add]
  | single v c =>
    have e : vertex_weight_fn (m + 1) k τ v.1.1 = nat_eval_on_sum_type (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [vertex_weight_fn, nat_eval_on_sum_type]
    rw [witt_filtration_valuation_bound.witt_vector_single_valuation, weighted_degree_on_finsupp, Finsupp.weight_single, mul_assoc, mul_assoc,
      mul_p_pow_m_eq_p_pow, e, smul_eq_mul]
    push_cast
    rfl

private theorem integrality_equiv_scaled_bound {N : ℕ} {F : computable_with_exp_bound K fun _ : variable_index_type_bounds_group ι φ s => m + 1} :
    F ∈ weighted_degree_subgroup p K (m + 1) k τ N ↔ F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (vertex_weight_fn (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change weighted_degree_on_finsupp p (m + 1) k τ a ≤ N ↔ field_extension_degree p _ a ≤ _
  rw [le_div_iff₀ hp, frobenius_twist_weight_scaling, Nat.cast_le]

omit [Fact p.Prime] in
private theorem verschiee_preserves_integrality {N : ℕ} {T : computable_with_exp_bound K fun _ : variable_index_type_bounds_group ι φ s => m + 1}
    (h : T ∈ exact_support_submodule p K (m + 1) k τ N) :
    alg_hom_option_elim K (m + 1) m.succ_pos T ∈ weighted_degree_subgroup p K (m + 1) k τ N := by
  classical
  have key := (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K fun v : tree_node_tree_pullback_submodule (fun _ : variable_index_type_bounds_group ι φ s => m + 1) =>
      ((nat_eval_on_sum_type (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).aeval_in_filtered_ring_exact_weight (valuation_weight_filtration.constant_in_weight_filtration_zero _)
    (fun v => ((nat_eval_on_sum_type (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => alg_hom_option_elim K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [alg_hom_option_elim, aeval_X]
      split_ifs
      · exact valuation_weight_filtration.weight_filtration_monotone _ (Int.natCast_nonneg _) (valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant.one _)
      · exact valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration _ v)
    fun a ha => by rw [valuation_weight_filtration.weight_as_integer_sum]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => alg_hom_option_elim K (m + 1) m.succ_pos (X v)) T =
      alg_hom_option_elim K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := valuation_weight_filtration.weight_filtration_mem_iff.1 (e ▸ key) a ha
  rw [valuation_weight_filtration.weight_as_integer_sum] at this
  exact Int.ofNat_le.1 this

private theorem upper_bound_bounds_group (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    ceiling_weighted_value n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [ceiling_weighted_value, Nat.ceil_le, scaling_factor_bounds_group]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem weighted_degree_bound_bounds_group_4 {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : max_weight w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def sum_inl_inr_indicator (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def witt_frobenius_product (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    witt_vector_family p κ (computable_with_exp_bound K fun _ : κ ⊕ κ => m + 1) :=
  fun i => teichm_ller_lift p _ K (.inl i) * teichm_ller_lift p _ K (.inr i)

private theorem frobenius_coeff_weighted_homogeneity (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * monomial_weight p v)
      ((witt_frobenius_product p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : tree_node_tree_pullback_submodule fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [teichm_ller_lift, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [witt_frobenius_product, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => multivariate_polynomial_homogeneous.witt_mul_support_weight_sum_multivariate_polynomial_homogeneous p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : tree_node_tree_pullback_submodule (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * monomial_weight p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (teichm_ller_lift p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : tree_node_tree_pullback_submodule (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * monomial_weight p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (eq_p_pow_div (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : tree_node_tree_pullback_submodule fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem monomial_eval_weighted_homogeneity (ω : κ ⊕ κ → ℝ)
    (a : grid_index_type fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * monomial_weight p v)
      (ev K _ (witt_frobenius_product p K m κ) (monomial a 1))
      (field_extension_degree p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, ev_witt_X_is_coeff]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (frobenius_coeff_weighted_homogeneity (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum, eq_p_pow_div]

private theorem mixed_witt_evaluation_decomposition {b : witt_vector_family p κ (computable_with_exp_bound K fun _ : variable_index_type_bounds_group ι φ s => m + 1)}
    {r : witt_vector_family p (auxiliary_index_type_bounds_group κ φ s) (computable_with_exp_bound K fun _ : variable_index_type_bounds_group ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ weighted_degree_subgroup p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : grid_index_type (fun _ : variable_index_type_bounds_group ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = zero_marker ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ exact_support_submodule p K (m + 1) k τ (e i * p ^ j))
    (a : grid_index_type fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : computable_with_exp_bound K fun _ : variable_index_type_bounds_group ι φ s => m + 1)
      (a' : grid_index_type fun _ : auxiliary_index_type_bounds_group κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (alg_hom_option_elim K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        alg_hom_option_elim K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ exact_support_submodule p K (m + 1) k τ N ∧
      field_extension_degree p 1 a' = field_extension_degree p (sum_inl_inr_indicator κ) a ∧ (N : ℝ) ≤ c * field_extension_degree p 1 a * (p : ℝ) ^ m ∧
      β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (vertex_weight_fn (m + 1) k τ) (m * field_extension_degree p 1 a) ∧
      β ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (m * field_extension_degree p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : variable_index_type_bounds_group ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : computable_with_exp_bound K fun _ : variable_index_type_bounds_group ι φ s => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K ω x := fun ω x hx => by
    have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Q := (0 : computable_with_exp_bound K fun _ : variable_index_type_bounds_group ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact ball_monotone_inclusion hx h
  have one' : ev K (fun _ : auxiliary_index_type_bounds_group κ φ s => m + 1) r (monomial 0 1) ∈
      exact_support_submodule p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : grid_index_type fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [field_extension_degree], by simp [field_extension_degree], one _ (by simp [field_extension_degree]),
      one _ (by simp [field_extension_degree])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := hx
    obtain ⟨N', β', a'', f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, pair_five_eq_ex, G_property_6⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := support_mul_decomposition hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 boolean_component_weight))
    · rw [weighted_sum_additive_in_finsupp, weighted_sum_additive_in_finsupp, eval_rename_sum_inr_eq_aeval_map, parametric_hypotheses_imply_cardinality_bound]
    · rw [weighted_sum_additive_in_finsupp, Nat.cast_add]
      linarith
    · rw [weighted_sum_additive_in_finsupp, mul_add]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 bounded_height_and_index_main_implication pair_five_eq_ex
    · rw [weighted_sum_additive_in_finsupp, mul_add]
      exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 nonzero_weight_existence_main_implication_chains_2 G_property_6
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := mul_p_pow_m_eq_p_pow (p := p) v
    have h0 := (weight_positive_graded_ideal_witt_constructions (p := p) v).le
    simp only [witt_filtration_valuation_bound.witt_vector_single_valuation v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : computable_with_exp_bound K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_witt_X_is_coeff]
    generalize boolean_component_weight : monomial_weight p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := integrality_equiv_scaled_bound.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [field_extension_degree, sum_inl_inr_indicator],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_closed_sublevel_iff.2 fun z hz => le_trans (le_of_eq ?_) (mem_closed_sublevel_iff.1 h1 z hz)⟩
      simp only [field_extension_degree, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : tree_node_tree_pullback_submodule fun _ : auxiliary_index_type_bounds_group κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have embed_torsion : ev K (fun _ : auxiliary_index_type_bounds_group κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : computable_with_exp_bound K fun _ : auxiliary_index_type_bounds_group κ φ s => m + 1) =
          X w from rfl, ev_witt_X_is_coeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [embed_torsion, mul_one]; rfl, embed_torsion ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [witt_filtration_valuation_bound.witt_vector_single_valuation, ← boolean_component_weight]
        simp [sum_inl_inr_indicator, monomial_weight, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem product_integrality_and_norm_bound (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n}
    (hc : c ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (aeval_witt_polynomial_map p n ρ)) {A : computable_with_exp_bound
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ι => n}
    (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) :
    alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (vertex_weight_fn n k τ) (teichmuller_scaling_factor n k) ∧
      shift_monomial_support_scaled p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k hn τ (teichmuller_scaling_factor n k)
          (alg_hom_evaluation_map (s := s) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k τ (c * A)) ∈
        bounded_height_framework.evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (large_threshold_bounds_group k) (combined_aeval_map (s := s) p n k τ ρ u) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (2 * (teichmuller_scaling_factor n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => upper_bound_bounds_group (m + 1) k τ l (hτ l).2
  have h_weight_membership_3 : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (fun l => (ceiling_weighted_value (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := mem_closed_sublevel_iff.2 fun a ha =>
    (weighted_sum_monotone_in_weights (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [constant_scalar_pullout]
      exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, da_exists⟩ := image_weighted_subspace_pair (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := h_weight_membership_3)
  have fac := mixed_witt_evaluation_decomposition (r := combined_aeval_map (s := s) p (m + 1) k τ ρ u)
    (b := fun i => witt_vector_binomial_series p _ (m + 1) (max_weight (ceiling_weighted_value (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (weighted_degree_bound_bounds_group_4 _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => coeff_in_filtration_bounds_group _ (m + 1) k τ _ hj)
    (fun i j hj => coeff_j_in_target_set (m + 1) k τ ρ u i hj)
  have lemma_nat_inequality : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      teichmuller_scaling_factor (m + 1) k := by
    have power_2 : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := power_2 4 (by norm_num)
    have h3 := power_2 3 (by norm_num)
    have h4 := power_2 1 (by norm_num)
    rw [teichmuller_scaling_factor, scaling_factor_bounds_group]
    nlinarith
  have lam_ge_100 : k ≤ large_threshold_bounds_group k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [large_threshold_bounds_group]
    omega
  have h_fun := fun i j (hj : j < m + 1) =>
    witt_map_coefficient_formula (s := s) (φ := φ) (p := p) k τ ρ i hj
  have h_indexed_fun := fun i j (hj : j < m + 1) =>
    frobenius_on_coefficient_of_construction (s := s) (p := p) k τ ρ hn u i hj
  generalize alg_hom_evaluation_map (s := s) (φ := φ) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k τ = Φ at dA da_exists h_fun ⊢
  generalize hz : (Sum.elim (fun i => witt_vector_binomial_series (ι := ι) (φ := φ) (s := s) p
    (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (max_weight (ceiling_weighted_value (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (alg_hom_option_elim (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) m.succ_pos).toRingHom
        (combined_aeval_map (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => m + 1) (aeval_witt_polynomial_map p (m + 1) ρ)) =
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ z).comp (ev _ _ (witt_frobenius_product p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev_map_commute, ev_map_commute]
    refine DFunLike.congr_fun (ev_witt_truncation_invariant fun i => ?_) Q
    have t := fun y => truncate_map_ev_teichmuller (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => h_fun i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (witt_indexed_family p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1)) (homogenize_from_univariate (s := s)
          (ceiling_weighted_value (m + 1) k τ) (max_weight (ceiling_weighted_value (m + 1) k τ) (ρ i)) (ρ i))) :=
      valuation_weight_filtration.witt_truncate_eq_iff.2 fun j hj => by rw [← hz]; exact h_indexed_fun i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [witt_vector_family.map, witt_frobenius_product] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      fun _ : variable_index_type_bounds_group ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn (m + 1) k τ) (teichmuller_scaling_factor (m + 1) k) ∧
        shift_monomial_support_scaled p _ (m + 1) k hn τ (teichmuller_scaling_factor (m + 1) k) (X * Φ A) ∈
          bounded_height_framework.evaluation_submodule_bounded_height_framework p _ (m + 1) (large_threshold_bounds_group k) (combined_aeval_map (s := s) p (m + 1) k τ ρ u) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (teichmuller_scaling_factor (m + 1) k : ℝ)) :=
    ⟨(weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn (m + 1) k τ) (teichmuller_scaling_factor (m + 1) k) ⊓
      (bounded_height_framework.evaluation_submodule_bounded_height_framework p _ (m + 1) (large_threshold_bounds_group k) (combined_aeval_map (s := s) p (m + 1) k τ ρ u) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (teichmuller_scaling_factor (m + 1) k : ℝ))).comap
      ({ toFun := shift_monomial_support_scaled p _ (m + 1) k hn τ (teichmuller_scaling_factor (m + 1) k)
         map_add' := truncation_additive _
         map_smul' := truncation_smul_bounds_group _ } : _ →ₗ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← morphism_evaluation_at_points, ← AlgHom.comp_apply, e]
  refine alg_hom_maps_support_into_submodule _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine alg_hom_maps_support_into_submodule _ fun b hb => ?_
  have lo : field_extension_degree p (sum_inl_inr_indicator κ) b = field_extension_degree p 1 a :=
    (monomial_eval_weighted_homogeneity _ a (mem_support_iff.1 hb)).trans
      (by simp [sum_inl_inr_indicator, constant_scalar_pullout])
  have hi : field_extension_degree p 1 b = 2 * field_extension_degree p 1 a :=
    (monomial_eval_weighted_homogeneity 1 a (mem_support_iff.1 hb)).trans
      (by rw [← constant_scalar_pullout]; norm_num)
  have imaginary_part_inequality := mem_closed_superlevel_iff.1 hB.1 a ha
  have hak := mem_closed_sublevel_iff.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine bounded_rational_projection_from_linear_map.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have shift_two : (m : ℝ) * field_extension_degree p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have param_constraints := (Nat.cast_le (α := ℝ)).2 lemma_nat_inequality
  have q_bracket_bound : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have pm_identity : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 param_constraints dA da_exists
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * teichmuller_scaling_factor (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ teichmuller_scaling_factor (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have degree_triple : (N' : ℝ) / (p : ℝ) ^ m = teichmuller_scaling_factor (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have period_matrix_col0 := verschiee_preserves_integrality e2
  have between_points_inequality : β * Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (vertex_weight_fn (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    ball_monotone_inclusion (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 bounded_height_and_index_main_implication dA)
  rw [morphism_evaluation_at_points, e1, mul_assoc]
  refine ⟨ball_monotone_inclusion (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (integrality_equiv_scaled_bound.1 period_matrix_col0) between_points_inequality), ?_⟩
  rw [shift_monomial_support_scaled, Nat.add_sub_cancel, hN', truncation_mul_bounds_group period_matrix_col0 (integrality_equiv_scaled_bound.2 between_points_inequality),
    left_inverse_on_set e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_closed_superlevel_iff.2 fun x hx => ?_, mem_closed_sublevel_iff.2 fun x hx => ?_⟩,
    rfl⟩ (ball_monotone_inclusion ?_ (mem_bound_shifted (mul_mem_valuation_set_graded_ideal_witt_constructions_2 nonzero_weight_existence_main_implication_chains_2 da_exists)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), eval_rename_sum_inr_eq_aeval_map, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), eval_rename_sum_inr_eq_aeval_map, lo]
    exact hak.trans (by exact_mod_cast lam_ge_100)
  · rw [Nat.add_sub_cancel]
    linarith

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
