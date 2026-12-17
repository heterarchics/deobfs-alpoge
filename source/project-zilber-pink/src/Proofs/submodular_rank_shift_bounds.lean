module

public import Proofs.matrix_read_monotonicity
public import Proofs.nonempty_solution_fiber

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_4.Sub

theorem submodular_rel_inequality (M : distance_structure_entropy_decomposition_determinant.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_right_eq_submodule_relation_properties X K, show X ⊔ K = X ⊔ (Z ⊔ K) from le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.rel_sup_right_eq_submodule_relation_properties, M.rel_sup_right_eq_submodule_relation_properties]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.rel_triangle_ineq _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.rel_sup_right_eq_submodule_relation_properties, ← M.rel_sup_right_eq_submodule_relation_properties (X ⊔ Y), ← M.rel_sup_right_eq_submodule_relation_properties X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr; exact M.rel_antitone_right_submodule_relation_properties _ (sup_le hY le_sup_right)

theorem exp_cancellation_inequality_submodule_rank_relation_3 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  nlinarith [h v cons_le_sum_pairs, le_abs_self c]

variable {C R C' R' : Type}

def product_rank_multiplicativity (r₁ : finite_generation_bound C R) (r₂ : finite_generation_bound C' R') (r : finite_generation_bound (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

def column_shift_rank_identity (r : finite_generation_bound C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (tag_of 0 fun _ => r₀) (Sum.elim (tag_of c a) (tag_of 0 fun _ : μ => c₀))
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v + Fintype.card μ

def row_shift_rank_identity (r : finite_generation_bound C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (tag_of (-c) b) (tag_of 0 fun _ : μ => r₀)) (tag_of 0 fun _ => c₀)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (tag_of 0 b) (tag_of 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : finite_generation_bound C R} {r₂ : finite_generation_bound C' R'} {r : finite_generation_bound (C × C') (R × R')}

theorem product_rank_multiplicativity.tag_of (h : product_rank_multiplicativity r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (tag_of 0 fun k : κ × κ' => (b k.1, b' k.2)) (tag_of 0 fun i : ι × ι' => (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (tag_of 0 b) (tag_of 0 a) m * r₂.N (tag_of 0 b') (tag_of 0 a') m' := by
  have e := h (submodule_rank_relation.tag_of 0 b) (submodule_rank_relation.tag_of 0 a) m (submodule_rank_relation.tag_of 0 b')
    (submodule_rank_relation.tag_of 0 a') m'
  simp only [Tag.mul, submodule_rank_relation.tag_of, add_zero] at e
  exact_mod_cast e

theorem rank_column_exp_scaling {r : finite_generation_bound C R} (hs : r.good_shift_structure) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (tag_of c a) m : ℝ) = Real.exp c * r.N b (tag_of 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [tag_of, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {c_prime : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : relation_data_indexed_norm_entropy_fiber r)

omit [DecidableEq μ] in
theorem tensor_rank_upper_bound (hb' : ∀ u j, r.column_monotone_in_tag (u, a' j) (u, c_prime)) (h : ℝ) (k₀ : Tag (R × R')) :
    growth_from_cols (v ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (a i.1, a' i.2)) ≤
      growth_from_cols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ tag_of h fun i => (a i.1, c_prime)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine column_span_le_of_column_decomposition _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m => by simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by by_contra kernel_nonzero; simp [kernel_nonzero] at hj
    exact U_pair_le_sup_K ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem tensor_weight_bound_with_constant (hb : ∀ i u', r.column_monotone_in_tag (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    growth_from_cols (v ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (a i.1, a' i.2)) ≤
      growth_from_cols ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine column_span_le_of_column_decomposition _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.2 = i₂ then v j.1 i₁ else 0,
    fun m => by
      simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by by_contra kernel_nonzero; simp [kernel_nonzero] at hj
    exact U_pair_le_sup_K ρ (hb _ _) h k₀

def mixed_index_map (c₀ : C) (c_prime : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, c_prime)) fun i => (c₀, a' i.2)

theorem tensor_weight_split_as_sup (h : ℝ) :
    growth_from_cols (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ tag_of h (mixed_index_map c₀ c_prime a a' μ μ')) =
      growth_from_cols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ tag_of h fun i => (a i.1, c_prime)) ⊔
        growth_from_cols ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (c₀, a' i.2)) := by
  rw [← span_fromCols_sup]
  congr 1
  funext x
  cases x <;> rfl

theorem tensor_product_weight_upper_bound (h : ℝ) :
    growth_from_cols (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (tag_of h a) (tag_of 0 fun _ : μ => c₀) i.1).mul
          (Sum.elim (tag_of h a') (tag_of 0 fun _ : μ' => c_prime) i.2)) ≤
      (growth_from_cols (v ⊗ₖ v') (ρ.U ∘ tag_of (h + h) fun i => (a i.1, a' i.2)) ⊔
        growth_from_cols (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ tag_of h (mixed_index_map c₀ c_prime a a' μ μ'))) ⊔
        growth_from_cols ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ tag_of 0 fun _ => (c₀, c_prime)) := by
  refine sup_norm_le_if_columns_bounded ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_; convert column_valuation_bounded_by_matrix_norm _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert column_valuation_bounded_by_matrix_norm _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert column_valuation_bounded_by_matrix_norm _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_); convert column_valuation_bounded_by_matrix_norm _ _ (i, j) using 2
  all_goals try funext m
  all_goals simp [Tag.mul, tag_of, mixed_index_map, Matrix.kroneckerMap_apply]

variable {v v'}
theorem norm_of_tensor_product_formula (hs : r.good_shift_structure) (hm : product_rank_multiplicativity r₁ r₂ r) (hp : column_shift_rank_identity r₁ c₀ r₀ a v)
    (hp' : column_shift_rank_identity r₂ c_prime r₀' a' v')
    (hu : (r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 fun _ => c_prime) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.column_monotone_in_tag (a i, u') (c₀, u')) (hb' : ∀ u j, r.column_monotone_in_tag (u, a' j) (u, c_prime)) :
    (r.N (tag_of 0 fun _ => (r₀, r₀')) (tag_of 0 (mixed_index_map c₀ c_prime a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 a') v' -
        r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v * r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 a') v' := by
  obtain ⟨ρ⟩ := matrix_norm_structure_indexed_norm_entropy_fiber.nonempty_solution_set_indexed_norm_entropy_fiber r
  have hk : (tag_of 0 fun _ : μ × μ' => (r₀, r₀')) = fun _ => (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.tag_of (fun _ => r₀) a v (fun _ => r₀') a' v'
  have hD : ∀ c, (r.N (tag_of 0 fun _ => (r₀, r₀')) (tag_of c fun i => (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      Real.exp c *
        (r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v * r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 a') v') :=
    fun c => by rw [rank_column_exp_scaling hs, hP]
  have hA := hm.tag_of (fun _ => r₀) a v (fun _ => r₀') (fun _ => c_prime) (1 : Matrix μ' μ' ℚ)
  have hB := hm.tag_of (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') a' v'
  have hM := hm.tag_of (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') (fun _ => c_prime)
    (1 : Matrix μ' μ' ℚ)
  have left_kernel_of_one_minus_eps := rank_column_exp_scaling hs (tag_of 0 fun _ => (r₀, r₀')) (mixed_index_map c₀ c_prime a a' μ μ')
    (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
  have h1 := submodular_rel_inequality ρ.M.todistance_structure_entropy_decomposition_determinant (tensor_rank_upper_bound v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (tensor_weight_bound_with_constant v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← tensor_weight_split_as_sup] at h1
  simp only [rel_equals_N_submodule_rank_relation_3, ← hk] at h1
  norm_cast at h1
  have h_coeff_eq_15 := NNReal.coe_le_coe.mpr h1
  push_cast at h_coeff_eq_15
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by rw [hP, hA, hB] at h_coeff_eq_15; linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) => exp_cancellation_inequality_submodule_rank_relation_3 (x := x) (y := y) h) _ _
      fun c hc => ?_)
  have hle : ∀ i : ι × ι',
      tag_of c (fun i => (a i.1, a' i.2)) i ≤ tag_of (c + c) (fun i => (a i.1, a' i.2)) i :=
    fun i => ⟨rfl, show c ≤ c + c by linarith⟩
  have h_subset_5 : growth_from_cols (v ⊗ₖ v') (ρ.U ∘ tag_of c fun i => (a i.1, a' i.2)) ≤
      growth_from_cols (v ⊗ₖ v') (ρ.U ∘ tag_of (c + c) fun i => (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (sup_norm_le_if_columns_bounded fun i =>
      (image_monotone_subset _ (ρ.monotone_map_2 (hle i))).trans
        (column_valuation_bounded_by_matrix_norm (v ⊗ₖ v') (ρ.U ∘ tag_of (c + c) fun i => (a i.1, a' i.2)) i))
  have morphism_eq_z := (tensor_rank_upper_bound v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (tensor_weight_split_as_sup (c₀ := c₀) (c_prime := c_prime) (a := a) (a' := a') v v' ρ c).ge) _)
  have h3 := (ρ.M.rel_mono_left_modular_lattice_metric_3 (tensor_product_weight_upper_bound (c₀ := c₀) (c_prime := c_prime) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (submodular_rel_inequality ρ.M.todistance_structure_entropy_decomposition_determinant (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 => (add_le_add h3 le_rfl).trans (by rw [add_right_comm]; exact add_le_add h2 le_rfl)
  have h4 := comb h3 (submodular_rel_inequality ρ.M.todistance_structure_entropy_decomposition_determinant h_subset_5 morphism_eq_z)
  simp only [rel_equals_N_submodule_rank_relation_3, ← hk] at h4
  norm_cast at h4
  have h_a4_ne_zero := NNReal.coe_le_coe.mpr h4
  push_cast at h_a4_ne_zero
  have e := hm (tag_of 0 fun _ : μ => r₀) (Sum.elim (tag_of c a) (tag_of 0 fun _ : μ => c₀))
    (Matrix.fromCols v 1) (tag_of 0 fun _ : μ' => r₀') (Sum.elim (tag_of c a') (tag_of 0 fun _ : μ' => c_prime))
    (Matrix.fromCols v' 1)
  rw [show (fun k : μ × μ' => (tag_of 0 (fun _ => r₀) k.1).mul (tag_of 0 (fun _ => r₀') k.2)) =
    tag_of 0 fun _ => (r₀, r₀') by funext; simp [Tag.mul, tag_of]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, left_kernel_of_one_minus_eps, hM, Real.exp_add] at h_a4_ne_zero
  nlinarith [h_a4_ne_zero]
end join

omit [Fintype ι] in
theorem tag_shift_negation (h : ℝ) (a : ι → C) : Tag.neg_2 ∘ tag_of h a = tag_of (-h) a := rfl

theorem norm_transpose_symmetry (r : finite_generation_bound C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.swap_parity_below_bound.N (tag_of 0 b) (tag_of 0 a) m = r.N (tag_of 0 a) (tag_of 0 b) m.transpose := by
  rw [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, tag_shift_negation, tag_shift_negation, neg_zero]

theorem product_rank_multiplicativity.swap_parity_below_bound (h : product_rank_multiplicativity r₁ r₂ r) : product_rank_multiplicativity r₁.swap_parity_below_bound r₂.swap_parity_below_bound r.swap_parity_below_bound := by
  unfold product_rank_multiplicativity
  intros
  simp only [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, ← Matrix.kroneckerMap_transpose]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.neg_2, Tag.mul, add_comm]

theorem row_shift_rank_identity.swap_parity_below_bound {r : finite_generation_bound C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : row_shift_rank_identity r c₀ r₀ b v) : column_shift_rank_identity r.swap_parity_below_bound r₀ c₀ b v.transpose := by
  intro c hc
  simpa [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec, Matrix.transpose_fromCols, Sum.comp_elim, tag_shift_negation] using h c hc

theorem bounded_implies_weighted_bounded {r : finite_generation_bound C R} {τ t₀ : R} (h : r.row_monotone_in_tag τ t₀) : r.swap_parity_below_bound.column_monotone_in_tag τ t₀ := by
  intro ι κ _ _ b a m t
  simp only [matrix_norm_structure_indexed_norm_entropy_fiber.rmk_dual_spec]
  convert h (Tag.neg_2 ∘ a) (Tag.neg_2 ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

theorem norm_of_tensor_product_rows_formula {c₀ : C} {r₀ : R} {c_prime : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.good_shift_structure) (hm : product_rank_multiplicativity r₁ r₂ r)
    (hp : row_shift_rank_identity r₁ c₀ r₀ b p) (hp' : row_shift_rank_identity r₂ c_prime r₀' b' p')
    (hu : (r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 fun _ => c_prime) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.row_monotone_in_tag (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.row_monotone_in_tag (τ, b' k) (τ, r₀')) :
    (r.N (tag_of 0 (mixed_index_map r₀ r₀' b b' μ μ')) (tag_of 0 fun _ => (c₀, c_prime))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (tag_of 0 b) (tag_of 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (tag_of 0 b') (tag_of 0 fun _ => c_prime) p' -
        r₁.N (tag_of 0 b) (tag_of 0 fun _ => c₀) p * r₂.N (tag_of 0 b') (tag_of 0 fun _ => c_prime) p' := by
  have e := norm_of_tensor_product_formula (v := p.transpose) (v' := p'.transpose) hs.swap_parity_below_bound hm.swap_parity_below_bound hp.swap_parity_below_bound hp'.swap_parity_below_bound
    (by rw [norm_transpose_symmetry, Matrix.transpose_one, hu]) (by rw [norm_transpose_symmetry, Matrix.transpose_one, hu'])
    (bounded_implies_weighted_bounded <| hb · ·) (bounded_implies_weighted_bounded <| hb' · ·)
  simpa [norm_transpose_symmetry, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using e

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
