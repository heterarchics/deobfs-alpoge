module

public import Proofs.norm_monotone_matrix_factorization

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

theorem upper_triangular_product_valuation_matrix_order_3 {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c')
    (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c') (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht j c (right_ne_zero_of_mul hj)).trans (hs c' j (left_ne_zero_of_mul hj))

omit [Fintype C] in
theorem identity_upper_triangular_valuation_matrix_order_3 [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by_contra fun e => h (one_apply_ne e)
  exact le_rfl

theorem valuation_matrix_data.valuation_matrix_data_le_refl (τ : valuation_matrix_data C R) : ∃ f g, τ.valuation_matrix_data_le τ f g := by
  classical
  exact ⟨1, 1, identity_upper_triangular_valuation_matrix_order_3, identity_upper_triangular_valuation_matrix_order_3, vecMul_one _, by simp⟩

theorem valuation_matrix_data.relation_transitivity_valuation_matrix_order (τ τ' τ'' : valuation_matrix_data C R) (h : ∃ f g, τ.valuation_matrix_data_le τ' f g)
    (h' : ∃ f g, τ'.valuation_matrix_data_le τ'' f g) : ∃ f g, τ.valuation_matrix_data_le τ'' f g := by
  obtain ⟨f, g, a⟩ := h
  obtain ⟨f', g', b⟩ := h'
  refine ⟨f' * f, g' * g, upper_triangular_product_valuation_matrix_order_3 b.col a.col, upper_triangular_product_valuation_matrix_order_3 b.row a.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, b.out, a.out]
  · rw [← Matrix.mul_assoc, b.con, Matrix.mul_assoc, a.con, Matrix.mul_assoc]

instance : Preorder (valuation_matrix_data C R) where
  le τ τ' := ∃ f g, τ.valuation_matrix_data_le τ' f g
  le_refl := valuation_matrix_data.valuation_matrix_data_le_refl
  le_trans := valuation_matrix_data.relation_transitivity_valuation_matrix_order

theorem valuation_matrix_data.relation_reflexivity_valuation_matrix_order (τ : valuation_matrix_data C R) : ∃ f g, τ.valuation_matrix_data_le ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, fun _ _ h => (h rfl).elim,
    by ext; simp [vecMul_diagonal], by simp⟩
  obtain rfl : c' = c := by_contra fun e => h (diagonal_apply_ne _ e)
  exact le_rfl

instance : OrderTop (valuation_matrix_data C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := valuation_matrix_data.relation_reflexivity_valuation_matrix_order

variable (r : matrix_norm_structure_indexed_norm_entropy_fiber C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ]

open Classical in
def derivation_image (τ : ι → valuation_matrix_data C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def bound_witness (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def lift_to_extended_index (τ : ι → valuation_matrix_data C R) : ℝ≥0 := r.N Prod.snd Prod.snd (derivation_image τ)
def int_valuation (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (derivation_image τ) (bound_witness τ t))

theorem rank_le_matrix_transform (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : lift_to_extended_index r τ ≤ int_valuation r τ t :=
  norm_monotone_in_rows r _ _ _ _ _

theorem zero_matrix_rank_bound (τ : ι → valuation_matrix_data C R) : int_valuation r τ (0 : Matrix κ ι ℚ) ≤ lift_to_extended_index r τ := by
  classical
  have e : fromRows (derivation_image τ) (bound_witness τ (0 : Matrix κ ι ℚ)) =
      fromRows (1 : Matrix (ι × R) (ι × R) ℚ) (0 : Matrix (κ × R) _ ℚ) * derivation_image τ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]; congr 1; ext; simp [bound_witness]
  rw [int_valuation, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> simp_all [one_apply]

theorem valuation_of_product_le_right (τ : ι → valuation_matrix_data C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    int_valuation r τ (s * t) ≤ int_valuation r τ t := by
  classical
  let S : Matrix (μ × R) (κ × R) ℚ := of fun x y => if x.2 = y.2 then s x.1 y.1 else 0
  have e : fromRows (derivation_image τ) (bound_witness τ (s * t)) =
      fromBlocks (1 : Matrix (ι × R) (ι × R) ℚ) 0 0 S * fromRows (derivation_image τ) (bound_witness τ t) := by
    ext (⟨m, x⟩ | ⟨m, x⟩) ⟨i, c⟩ <;>
      simp [S, bound_witness, mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul,
        mul_assoc, one_apply]
  rw [int_valuation, e]
  refine r.row _ _ _ _ _ fun k' k h => ?_
  rcases k' with k' | k' <;> rcases k with k | k <;> simp_all [S, one_apply]

theorem valuation_product_bound_valuation_matrix_order (σ : κ → valuation_matrix_data C R) (τ : ι → valuation_matrix_data C R) (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    int_valuation r τ (s * t) + lift_to_extended_index r σ ≤ lift_to_extended_index r τ + int_valuation r σ s := by
  have : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).valuation_matrix_data_le (σ k) f g := fun k i =>
    if h0 : t k i = 0 then ⟨0, 0, (absurd h0 ·)⟩ else let ⟨f, g, a⟩ := h k i h0; ⟨f, g, fun _ => a⟩
  choose f g a using this
  let F : Matrix (κ × C) (ι × C) ℚ := of fun y z => t y.1 z.1 * f y.1 z.1 y.2 z.2
  let G : Matrix (κ × R) (ι × R) ℚ := of fun y z => t y.1 z.1 * g y.1 z.1 y.2 z.2
  have hout : bound_witness σ s * F = bound_witness τ (s * t) := by
    ext ⟨m, x⟩ ⟨i, c⟩
    simp only [bound_witness, F, mul_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h0 : t k i = 0
    · simp [h0]
    · simp only [← (a k i h0).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hcon : derivation_image σ * F = G * derivation_image τ := by
    ext ⟨k, x⟩ ⟨i, c⟩
    simp [derivation_image, F, G, mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite]
    rw [Fintype.sum_eq_single k fun _ e => by simp [Ne.symm e],
      Fintype.sum_eq_single i fun _ e => by simp [e]]
    by_cases h0 : t k i = 0
    · simp [h0]
    · have := congrFun (congrFun (a k i h0).con x) c
      simp only [mul_apply] at this
      simp only [↓reduceIte, mul_left_comm _ (t k i), mul_assoc, ← Finset.mul_sum, this]
  rw [int_valuation, int_valuation, lift_to_extended_index, lift_to_extended_index, ← hout]
  refine norm_subadditivity_under_commutation r Prod.snd (bound_witness σ s) F G (fun y z hz => ?_) (fun y z hz => ?_) hcon
  · exact (a _ _ (left_ne_zero_of_mul hz)).col _ _ (right_ne_zero_of_mul hz)
  · exact (a _ _ (left_ne_zero_of_mul hz)).row _ _ (right_ne_zero_of_mul hz)

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem valuation_sum_elim_decomposition (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    derivation_image (Sum.elim τ τ') x y =
      fromBlocks (derivation_image τ) 0 0 (derivation_image τ') (Equiv.sumProdDistrib _ _ _ x)
        (Equiv.sumProdDistrib _ _ _ y) := by
  rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [derivation_image] <;>
    split_ifs <;> simp_all

theorem sum_elim_additive (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) :
    lift_to_extended_index r (Sum.elim τ τ') = lift_to_extended_index r τ + lift_to_extended_index r τ' := by
  refine (equality_under_bijection r (b := Sum.elim Prod.snd Prod.snd) (a := Sum.elim Prod.snd Prod.snd)
    (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ (valuation_sum_elim_decomposition τ τ')).trans
    (r.block _ _ _ _ _ _ 0).1 <;> rintro ⟨_ | _, _⟩ <;> rfl

theorem valuation_fromBlocks_expansion (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) : int_valuation r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd))
        (Sum.elim Prod.snd Prod.snd) (fromBlocks (fromRows (derivation_image τ) (bound_witness τ t))
          (fromRows 0 (bound_witness τ' w)) 0 (fromRows (derivation_image τ') (bound_witness τ' t'))) := by
  refine equality_under_bijection r (((Equiv.sumProdDistrib _ _ _).sumCongr
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _))
    (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) <;> rfl
  · rintro ⟨_ | _, _⟩ <;> rfl
  · rintro (⟨_ | _, _⟩ | ⟨_ | _, _⟩) ⟨_ | _, _⟩ <;> simp [derivation_image, bound_witness] <;> split_ifs <;> simp_all

theorem valuation_block_diagonal_eq_and_bound (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    int_valuation r (Sum.elim τ τ') (fromBlocks t 0 0 t') = int_valuation r τ t + int_valuation r τ' t' ∧
      int_valuation r τ t + int_valuation r τ' t' ≤ int_valuation r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : fromRows (0 : Matrix (ι × R) (ι' × C) ℚ) (bound_witness τ' (0 : Matrix κ ι' ℚ)) = 0 := by
    ext (_ | _) _ <;> simp [bound_witness]
  rw [valuation_fromBlocks_expansion, valuation_fromBlocks_expansion, h0]
  exact r.block _ _ _ _ _ _ _

def level_bound (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) : ℝ≥0 := int_valuation r τ t - lift_to_extended_index r τ

theorem eq_valuation_minus (τ : ι → valuation_matrix_data C R) (t : Matrix κ ι ℚ) :
    (level_bound r τ t : ℝ) = int_valuation r τ t - lift_to_extended_index r τ :=
  NNReal.coe_sub (rank_le_matrix_transform r τ t)

theorem zero_matrix_valuation_matrix_order (τ : ι → valuation_matrix_data C R) : level_bound r τ (0 : Matrix κ ι ℚ) = 0 :=
  tsub_eq_zero_of_le (zero_matrix_rank_bound r τ)

theorem product_inequalities (σ : κ → valuation_matrix_data C R) (τ : ι → valuation_matrix_data C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) :
    level_bound r τ (s * t) ≤ level_bound r σ s ∧ level_bound r τ (s * t) ≤ level_bound r τ t := by
  have h1 := NNReal.coe_le_coe.2 (valuation_product_bound_valuation_matrix_order r σ τ s t h)
  have h2 := NNReal.coe_le_coe.2 (valuation_of_product_le_right r τ s t)
  push_cast at h1
  refine ⟨NNReal.coe_le_coe.1 ?_, NNReal.coe_le_coe.1 ?_⟩ <;> rw [eq_valuation_minus, eq_valuation_minus] <;> linarith

theorem block_diagonal_eq_and_bound (τ : ι → valuation_matrix_data C R) (τ' : ι' → valuation_matrix_data C R) (t : Matrix κ ι ℚ)
    (t' : Matrix κ' ι' ℚ) (w : Matrix κ ι' ℚ) :
    level_bound r (Sum.elim τ τ') (fromBlocks t 0 0 t') = level_bound r τ t + level_bound r τ' t' ∧
      level_bound r τ t + level_bound r τ' t' ≤ level_bound r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h1, h2⟩ := valuation_block_diagonal_eq_and_bound r τ τ' t t' w
  have hb := congrArg ((↑) : ℝ≥0 → ℝ) (sum_elim_additive r τ τ')
  have h_coeff_eq_15 := congrArg ((↑) : ℝ≥0 → ℝ) h1
  have h2' := NNReal.coe_le_coe.2 h2
  push_cast at hb h_coeff_eq_15 h2'
  refine ⟨NNReal.coe_injective ?_, NNReal.coe_le_coe.1 ?_⟩ <;>
    simp only [NNReal.coe_add, eq_valuation_minus] <;> linarith

def valuation_instance_valuation_matrix_order : matrix_rank_structure ℚ (valuation_matrix_data C R) where
  rk _ τ t := level_bound r τ t
  matroid_rank_zero_iff_all_algebraic _ τ := zero_matrix_valuation_matrix_order r τ
  product_submodule_rank_bound _ σ τ s t _ h := product_inequalities r σ τ s t h
  rank_function _ _ τ τ' t t' w _ _ _ := block_diagonal_eq_and_bound r τ τ' t t' w

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.valuation_matrix_order
