module

public import Proofs.read_join_decomposition
public import Proofs.norm_entropy_fiber_nonempty

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_2.Sub

theorem rel_submodular_inequality_submodule_rank_relation (M : distance_structure_entropy_decomposition_determinant.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.rel_sup_right Y K, ← M.rel_sup_right (X ⊔ K)]
    refine (M.rel_mono_left_modular_lattice_metric_2 (sup_le_sup le_sup_left le_sup_left) K).trans (M.rel_triangle_inequality_modular_lattice_metric_3 _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_right X K, ← M.rel_sup_right Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.rel_antimono_right _ (sup_le hY le_sup_right)) _)) _

theorem exp_cancellation_inequality_submodule_rank_relation_2 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def multiplicative_on_kronecker_product (r₁ : finite_gen_and_algebraic_trivial C R) (r₂ : finite_gen_and_algebraic_trivial C' R') (r : finite_gen_and_algebraic_trivial (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def column_exponential_shift_identity (r : finite_gen_and_algebraic_trivial C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (tag_of 0 fun _ => r₀) (Sum.elim (tag_of c a) (tag_of 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v + Fintype.card μ

def row_exponential_shift_identity (r : finite_gen_and_algebraic_trivial C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (tag_of (-c) b) (tag_of 0 fun _ : μ => r₀)) (tag_of 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (tag_of 0 b) (tag_of 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : finite_gen_and_algebraic_trivial C R} {r₂ : finite_gen_and_algebraic_trivial C' R'} {r : finite_gen_and_algebraic_trivial (C × C') (R × R')}

theorem multiplicative_on_kronecker_product.tag_of (h : multiplicative_on_kronecker_product r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (tag_of 0 fun k : κ × κ' => (b k.1, b' k.2)) (tag_of 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (tag_of 0 b) (tag_of 0 a) m * r₂.N (tag_of 0 b') (tag_of 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [submodule_rank_relation.tag_of, Tag.mul, add_zero]
  rfl

theorem rank_column_tag_scaling {r : finite_gen_and_algebraic_trivial C R} (hs : r.good_shift_structure) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (tag_of c a) m : ℝ) = Real.exp c * r.N b (tag_of 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [tag_of, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {c_prime : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : relation_data_indexed_norm_entropy_fiber r)

omit [DecidableEq μ] in
theorem tensor_product_upper_bound_row (hb' : ∀ u j, r.rmk_monotone_in_element (u, a' j) (u, c_prime)) (h : ℝ) (k₀ : Tag (R × R')) :
    sup_map_matrix (v ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (a i.1, a' i.2)) ≤
      sup_map_matrix (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ tag_of h fun i => (a i.1, c_prime)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_image_le_of_column_decomposition _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, tag_of, e] using u_bound_by_c0_or_k0 ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem tensor_product_upper_bound_col (hb : ∀ i u', r.rmk_monotone_in_element (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    sup_map_matrix (v ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (a i.1, a' i.2)) ≤
      sup_map_matrix ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_image_le_of_column_decomposition _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, tag_of, e] using u_bound_by_c0_or_k0 ρ (hb i.1 (a' i.2)) h k₀

def product_index_map (c₀ : C) (c_prime : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, c_prime)) fun i => (c₀, a' i.2)

theorem tensor_rank_decomposition_identity (h : ℝ) :
    sup_map_matrix (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ tag_of h (product_index_map c₀ c_prime a a' μ μ')) =
      sup_map_matrix (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ tag_of h fun i => (a i.1, c_prime)) ⊔
        sup_map_matrix ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ tag_of h fun i => (c₀, a' i.2)) := by
  rw [← fromCols_sup]
  congr 1
  funext i
  cases i <;> rfl

theorem tensor_rank_triple_bound (h : ℝ) :
    sup_map_matrix (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (tag_of h a) (tag_of 0 fun _ : μ => c₀) i.1).mul (Sum.elim (tag_of h a') (tag_of 0 fun _ : μ' => c_prime) i.2)) ≤
      (sup_map_matrix (v ⊗ₖ v') (ρ.U ∘ tag_of (h + h) fun i => (a i.1, a' i.2)) ⊔
        sup_map_matrix (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ tag_of h (product_index_map c₀ c_prime a a' μ μ'))) ⊔
        sup_map_matrix ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ tag_of 0 fun _ => (c₀, c_prime)) := by
  rw [tensor_rank_decomposition_identity]
  refine matrix_image_le_of_pointwise_le ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, tag_of, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (column_valuation_le_matrix_valuation _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (column_valuation_le_matrix_valuation _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (column_valuation_le_matrix_valuation _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (column_valuation_le_matrix_valuation _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem tensor_rank_product_formula (hs : r.good_shift_structure) (hm : multiplicative_on_kronecker_product r₁ r₂ r) (hp : column_exponential_shift_identity r₁ c₀ r₀ a v) (hp' : column_exponential_shift_identity r₂ c_prime r₀' a' v')
    (hu : (r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 fun _ => c_prime) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.rmk_monotone_in_element (a i, u') (c₀, u')) (hb' : ∀ u j, r.rmk_monotone_in_element (u, a' j) (u, c_prime)) :
    (r.N (tag_of 0 fun _ => (r₀, r₀')) (tag_of 0 (product_index_map c₀ c_prime a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 a') v' -
        r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v * r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 a') v' := by
  obtain ⟨ρ⟩ := r.nonempty_indexed_norm_entropy_fiber
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (sup_map_matrix q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (tag_of 0 fun _ => (r₀, r₀')) t q :=
    fun t q => rel_equals_N_submodule_rank_relation_2 ρ t _ q
  have hD := hm.tag_of (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.tag_of (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => c_prime) 1
  have hB := hm.tag_of (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.tag_of (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => c_prime) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := rel_submodular_inequality_submodule_rank_relation ρ.M.todistance_structure_entropy_decomposition_determinant (tensor_product_upper_bound_row v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (tensor_product_upper_bound_col v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← tensor_rank_decomposition_identity, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine exp_cancellation_inequality_submodule_rank_relation_2 (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 a) v) *
        (Fintype.card μ' - r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 a') v')) fun c hc => ?_
    have h₁ : sup_map_matrix (v ⊗ₖ v') (ρ.U ∘ tag_of c fun i => (a i.1, a' i.2)) ≤
        sup_map_matrix (v ⊗ₖ v') (ρ.U ∘ tag_of (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => sub_map_mono _ (ρ.monotone_map_x ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (tensor_product_upper_bound_row (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (tensor_rank_decomposition_identity (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := rel_submodular_inequality_submodule_rank_relation ρ.M.todistance_structure_entropy_decomposition_determinant h₁ h₂
    have h₄ := (ρ.M.rel_mono_left_modular_lattice_metric_2 (tensor_rank_triple_bound (c₀ := c₀) (c_prime := c_prime) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (rel_submodular_inequality_submodule_rank_relation ρ.M.todistance_structure_entropy_decomposition_determinant bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (tag_of 0 fun _ : μ => r₀) (Sum.elim (tag_of c a) (tag_of 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (tag_of 0 fun _ : μ' => r₀') (Sum.elim (tag_of c a') (tag_of 0 fun _ : μ' => c_prime)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (tag_of 0 (fun _ => r₀) k.1).mul (tag_of 0 (fun _ => r₀') k.2)) =
        tag_of 0 fun _ => (r₀, r₀') := by funext k; simp [tag_of, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, rank_column_tag_scaling hs _ _ _ c, rank_column_tag_scaling hs _ _ _ (c + c), rank_column_tag_scaling hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem tag_shift_negation (h : ℝ) (a : ι → C) : Tag.int_neg_primrec ∘ tag_of h a = tag_of (-h) a := rfl

theorem rank_transpose_symmetry (r : finite_gen_and_algebraic_trivial C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.swap_2.N (tag_of 0 b) (tag_of 0 a) m = r.N (tag_of 0 a) (tag_of 0 b) m.transpose := by
  rw [r.rmk_dual_spec, tag_shift_negation, tag_shift_negation, neg_zero]

theorem multiplicative_on_kronecker_product.swap_2 (h : multiplicative_on_kronecker_product r₁ r₂ r) : multiplicative_on_kronecker_product r₁.swap_2 r₂.swap_2 r.swap_2 := fun b a m b' a' m' => by
  rw [r.rmk_dual_spec, r₁.rmk_dual_spec, r₂.rmk_dual_spec, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.int_neg_primrec, Tag.mul, add_comm]

theorem row_exponential_shift_identity.swap_2 {r : finite_gen_and_algebraic_trivial C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : row_exponential_shift_identity r c₀ r₀ b v) :
    column_exponential_shift_identity r.swap_2 r₀ c₀ b v.transpose := fun c hc => by
  rw [rank_transpose_symmetry, r.rmk_dual_spec, Sum.comp_elim, tag_shift_negation, tag_shift_negation, tag_shift_negation, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem projection_preserves_submodule_rank_relation {r : finite_gen_and_algebraic_trivial C R} {τ t₀ : R} (h : r.monotone_in_tau τ t₀) : r.swap_2.rmk_monotone_in_element τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.int_neg_primrec ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.int_neg_primrec ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.rmk_dual_spec, r.rmk_dual_spec, e, e]
  exact h _ _ _ _

theorem norm_product_formula_submodule_rank_relation {c₀ : C} {r₀ : R} {c_prime : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.good_shift_structure) (hm : multiplicative_on_kronecker_product r₁ r₂ r) (hp : row_exponential_shift_identity r₁ c₀ r₀ b p)
    (hp' : row_exponential_shift_identity r₂ c_prime r₀' b' p')
    (hu : (r₁.N (tag_of 0 fun _ => r₀) (tag_of 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (tag_of 0 fun _ => r₀') (tag_of 0 fun _ => c_prime) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.monotone_in_tau (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.monotone_in_tau (τ, b' k) (τ, r₀')) :
    (r.N (tag_of 0 (product_index_map r₀ r₀' b b' μ μ')) (tag_of 0 fun _ => (c₀, c_prime))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (tag_of 0 b) (tag_of 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (tag_of 0 b') (tag_of 0 fun _ => c_prime) p' -
        r₁.N (tag_of 0 b) (tag_of 0 fun _ => c₀) p * r₂.N (tag_of 0 b') (tag_of 0 fun _ => c_prime) p' := by
  have h := tensor_rank_product_formula hs.swap_2 hm.swap_2 hp.swap_2 hp'.swap_2 (by rw [rank_transpose_symmetry, Matrix.transpose_one, hu])
    (by rw [rank_transpose_symmetry, Matrix.transpose_one, hu']) (fun k τ' => projection_preserves_submodule_rank_relation (hb k τ')) fun τ k => projection_preserves_submodule_rank_relation (hb' τ k)
  simpa only [rank_transpose_symmetry, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
