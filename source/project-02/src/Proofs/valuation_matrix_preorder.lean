module

public import Proofs.rank_norm_inequality

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order

structure valuation_matrix_data (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure valuation_matrix_data.valuation_matrix_data_le (τ τ' : valuation_matrix_data C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem upper_triangular_product_valuation_matrix_order_2 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem identity_upper_triangular_valuation_matrix_order_2 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem valuation_matrix_data.valuation_matrix_data_le_refl (τ : valuation_matrix_data C R) : ∃ f g, τ.valuation_matrix_data_le τ f g := by
  classical
  exact ⟨1, 1, identity_upper_triangular_valuation_matrix_order_2, identity_upper_triangular_valuation_matrix_order_2, vecMul_one _, by simp⟩

theorem valuation_matrix_data.valuation_matrix_data_le_trans (τ τ' τ'' : valuation_matrix_data C R) (h : ∃ f g, τ.valuation_matrix_data_le τ' f g) (h' : ∃ f g, τ'.valuation_matrix_data_le τ'' f g) :
    ∃ f g, τ.valuation_matrix_data_le τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, upper_triangular_product_valuation_matrix_order_2 h'.col h.col, upper_triangular_product_valuation_matrix_order_2 h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (valuation_matrix_data C R) where
  le τ τ' := ∃ f g, τ.valuation_matrix_data_le τ' f g
  le_refl := valuation_matrix_data.valuation_matrix_data_le_refl
  le_trans := valuation_matrix_data.valuation_matrix_data_le_trans

theorem valuation_matrix_data.valuation_matrix_data_le_top (τ : valuation_matrix_data C R) : ∃ f g, τ.valuation_matrix_data_le ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (valuation_matrix_data C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := valuation_matrix_data.valuation_matrix_data_le_top

variable (r : norm_structure_indexed_norm_entropy_fiber C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def congruence_bound (τ : ι → valuation_matrix_data C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def preimage_2 (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def lift_to_extended_index (τ : ι → valuation_matrix_data C R) : ℝ≥0 := r.N Prod.snd Prod.snd (congruence_bound τ)
def int_valuation (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (congruence_bound τ) (preimage_2 τ t))

theorem block_diagonal_norm_le_combined (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : lift_to_extended_index r τ ≤ int_valuation r τ t := norm_monotone_in_rows r _ _ _ _ _

theorem valuation_zero_matrix_le (τ : ι → valuation_matrix_data C R) : int_valuation r τ (0 : Matrix κ ι ℚ) ≤ lift_to_extended_index r τ := by
  classical
  refine entropy_subadditive r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [preimage_2]

theorem valuation_product_le_right (τ : ι → valuation_matrix_data C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : int_valuation r τ (s * t) ≤ int_valuation r τ t := by
  classical
  refine entropy_subadditive r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [preimage_2, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem valuation_product_subadditivity (σ : κ → valuation_matrix_data C R) (τ : ι → valuation_matrix_data C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : int_valuation r τ (s * t) + lift_to_extended_index r σ ≤ lift_to_extended_index r τ + int_valuation r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).valuation_matrix_data_le (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : preimage_2 σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = preimage_2 τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [preimage_2, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold int_valuation lift_to_extended_index
  rw [← hout]
  refine norm_from_rows_subtraction_inequality r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [congruence_bound, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [congruence_bound, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem valuation_sum_elim_block_decomposition (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    congruence_bound (Sum.elim τ τ') x y =
      fromBlocks (congruence_bound τ) 0 0 (congruence_bound τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [congruence_bound, h]
  · simp [congruence_bound]
  · simp [congruence_bound]
  · by_cases h : k = i <;> simp [congruence_bound, h]

theorem valuation_sum_elim_additive (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) : lift_to_extended_index r (Sum.elim τ τ') = lift_to_extended_index r τ + lift_to_extended_index r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine reindexing_equality_f r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact valuation_sum_elim_block_decomposition τ τ'

theorem valuation_sum_elim_block_formula (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : int_valuation r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (congruence_bound τ) (preimage_2 τ t)) (fromRows 0 (preimage_2 τ' w)) 0 (fromRows (congruence_bound τ') (preimage_2 τ' t'))) := by
  refine reindexing_equality_f r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [valuation_sum_elim_block_decomposition, preimage_2]

theorem valuation_sum_elim_block_diagonal (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : int_valuation r (Sum.elim τ τ') (fromBlocks t 0 0 t') = int_valuation r τ t + int_valuation r τ' t' ∧
      int_valuation r τ t + int_valuation r τ' t' ≤ int_valuation r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (preimage_2 τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [preimage_2]
  rw [valuation_sum_elim_block_formula, valuation_sum_elim_block_formula, h0]
  exact r.block _ _ _ _ _ _ _

def edge_length (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : ℝ≥0 := int_valuation r τ t - lift_to_extended_index r τ

theorem valuation_deficit_coe_real (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : (edge_length r τ t : ℝ) = int_valuation r τ t - lift_to_extended_index r τ :=
  NNReal.coe_sub (block_diagonal_norm_le_combined r τ t)

theorem valuation_deficit_zero_matrix (τ : ι → valuation_matrix_data C R) : edge_length r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (valuation_zero_matrix_le r τ)

theorem ceil_div_offset_exact_multiple (σ : κ → valuation_matrix_data C R) (τ : ι → valuation_matrix_data C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : edge_length r τ (s * t) ≤ edge_length r σ s ∧ edge_length r τ (s * t) ≤ edge_length r τ t := by
  refine ⟨?_, tsub_le_tsub_right (valuation_product_le_right r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (valuation_product_subadditivity r σ τ s t h)
  rw [← NNReal.coe_le_coe, valuation_deficit_coe_real, valuation_deficit_coe_real]
  push_cast at this
  linarith

theorem valuation_deficit_sum_elim_block (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : edge_length r (Sum.elim τ τ') (fromBlocks t 0 0 t') = edge_length r τ t + edge_length r τ' t' ∧
      edge_length r τ t + edge_length r τ' t' ≤ edge_length r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := valuation_sum_elim_block_diagonal r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, valuation_deficit_coe_real, valuation_sum_elim_additive, h₁] at h₃ ⊢
  constructor <;> linarith

def valuation_instance_valuation_matrix_order : rank_function_structure_entropy_decomposition_determinant_3 ℚ (valuation_matrix_data C R) where
  rk _ τ t := edge_length r τ t
  matroid_rank_zero_iff_all_algebraic _ τ := valuation_deficit_zero_matrix r τ
  degree_identity_under_map _ σ τ s t _ h := ceil_div_offset_exact_multiple r σ τ s t h
  rank_function _ _ τ τ' t t' w _ _ _ := valuation_deficit_sum_elim_block r τ τ' t t' w

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
