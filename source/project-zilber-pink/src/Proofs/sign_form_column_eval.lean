import Proofs.cartan_matrix_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : integer_vector r} {s : Finset (integer_vector r)} {col I : Finset (Fin r)} {i : Fin r}

theorem sum_cubic_bound {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]
theorem shift_two (a : ℤ) : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
variable (A col) in
def sign_form (v u : integer_vector r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i
theorem sign_form_sq_eq_one : sign_form A col v u * sign_form A col v u = 1 := shift_two _
theorem col_eval_mul : reindexed_product_function A ϖ col (u + v) m = reindexed_product_function A ϖ col u m * reindexed_product_function A ϖ col v m := by
  simp only [reindexed_product_function, Pi.add_apply, add_mul, sum_add_distrib, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
theorem triangular_group_structure.neg_2 (h : triangular_group_structure A I v) : triangular_group_structure A I (-v) := ⟨by simpa [mulVec_neg] using h.1, fun i a => by simp [h.2 i a]⟩
theorem triangular_group_structure.mono {I' : Finset (Fin r)} (h : triangular_group_structure A I v) (l : I ⊆ I') : triangular_group_structure A I' v := ⟨h.1, fun i a => h.2 i fun b => a (l b)⟩
theorem triangular_group_structure.ex (h : triangular_group_structure A I v) : ∃ i ∈ I, 0 < v i * (A *ᵥ v) i := by
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (A *ᵥ v) i)
    (by rw [sum_const_zero]; exact two_pos.trans_eq h.1.symm)
  exact ⟨i, by_contra fun n => by simp [h.2 i n] at p, p⟩
theorem triangular_group_structure.col_defect_vanishes (h : triangular_group_structure A I v) : col_defect_vanishes I v = 0 := sum_eq_zero fun i a => h.2 i (mem_compl.1 a)
theorem col_defect_additive : col_defect_vanishes I (u + v) = col_defect_vanishes I u + col_defect_vanishes I v := sum_add_distrib
theorem col_elem_in_span (h : triangular_group_structure A I v) : def_height_bounds_and_constructions_4 A ϖ s col v ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I := Submodule.subset_span (.inl ⟨v, h, rfl⟩)
variable (A ϖ s) in
def col_dual_map (v : integer_vector r) : algebraic_structure_data_centralizer_adjoin_approximation s := digit_weighted_with_piecewise_gamma fun p => v ⬝ᵥ wt A ϖ p
theorem col_dual_map_single : col_dual_map A ϖ s (Pi.single i 1) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by simp [col_dual_map, digit_weighted_with_piecewise_gamma]
theorem col_dual_map_support (h : ∀ i ∉ I, v i = 0) : col_dual_map A ϖ s v ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I := by
  rw [show col_dual_map A ϖ s v = ∑ i, (v i : ℂ) • diagonal fun p : s => (wt A ϖ p i : ℂ) from Matrix.ext fun p q => by
    by_cases e : p = q <;> simp [col_dual_map, digit_weighted_with_piecewise_gamma, e, dotProduct, Matrix.sum_apply]]
  refine sum_mem fun i _ => ?_
  by_cases a : i ∈ I
  exacts [Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, a, rfl⟩)), by simp [h i a]]
theorem col_span_le_submodule {P : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation s)} (a : ∀ v, triangular_group_structure A I v → def_height_bounds_and_constructions_4 A ϖ s col v ∈ P) (b : ∀ i ∈ I, col_dual_map A ϖ s (Pi.single i 1) ∈ P) :
    factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I ≤ P := Submodule.span_le.2 (by
  rintro _ (⟨v, h, rfl⟩ | ⟨i, h, rfl⟩)
  exacts [a v h, Set.mem_of_eq_of_mem col_dual_map_single.symm (b i h)])
theorem col_diag_commute {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d' q) :
    diagonal d * def_height_bounds_and_constructions_4 A ϖ s col v = def_height_bounds_and_constructions_4 A ϖ s col v * diagonal d' := Matrix.ext fun p q => by
  simp only [diagonal_mul, mul_diagonal, def_height_bounds_and_constructions_4, of_apply]
  split_ifs with e
  exacts [h p q e ▸ mul_comm _ _, by simp]
theorem col_diag_commutator {d : s → ℤ} {c : ℤ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d q + c) :
    digit_weighted_with_piecewise_gamma d * def_height_bounds_and_constructions_4 A ϖ s col v - def_height_bounds_and_constructions_4 A ϖ s col v * digit_weighted_with_piecewise_gamma d = (c : ℂ) • def_height_bounds_and_constructions_4 A ϖ s col v := by
  rw [digit_weighted_with_piecewise_gamma, col_diag_commute (d' := fun q => d q + c) fun p q e => by rw [h p q e, Int.cast_add], ← mul_sub, diagonal_sub]
  simp [← smul_eq_mul_diagonal]

namespace cartan_positive_definite_data
variable (w : cartan_positive_definite_data A ϖ s col)
include w
theorem vec_mul_matrix_col_expansion (v : integer_vector r) : v ᵥ* A = A *ᵥ v := by rw [← mulVec_transpose, w.sym]
theorem col_dot_symm (u v : integer_vector r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, w.vec_mul_matrix_col_expansion, dotProduct_comm]
theorem weight_shift_formula_graded_module_commutators (m v : integer_vector r) : wt A ϖ (m + v) = wt A ϖ m - A *ᵥ v := by rw [wt, wt, add_vecMul, w.vec_mul_matrix_col_expansion v, sub_sub]
theorem derivation_as_end (v : integer_vector r) (i : Fin r) (c : ℤ) : v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i := by rw [w.col_dot_symm, single_dotProduct]
theorem mulVec_single_diag (i : Fin r) (c : ℤ) : (A *ᵥ Pi.single i c) i = 2 * c := by simp [w.two]
theorem e_is_idempotent (u v : integer_vector r) : (u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w.col_dot_symm v u]; ring
theorem add_single_preserves_property (a : i ∈ I) {c : ℤ} (h : ∀ i ∉ I, v i = 0) (n : v ⬝ᵥ A *ᵥ v + 2 * (c * (A *ᵥ v) i) + c * (2 * c) = 2) :
    triangular_group_structure A I (v + Pi.single i c) := ⟨by rwa [w.e_is_idempotent, w.derivation_as_end, w.derivation_as_end, w.mulVec_single_diag], fun j b => by simp [h j b, ne_of_mem_of_not_mem a b]⟩
theorem basis_vector_is_reduced (a : i ∈ I) : triangular_group_structure A I (Pi.single i 1) := by simpa using w.add_single_preserves_property (v := 0) (c := 1) a (by simp) (by simp)
theorem lift_equiv {P : integer_vector r → Prop} (z : P 0) (h : ∀ m ∈ s, ∀ i, wt A ϖ m i = 1 → P m → P (m + Pi.single i 1)) : ∀ m ∈ s, P m := by
  classical
  by_contra! n
  obtain ⟨m, a, b⟩ := exists_min_image {m ∈ s | ¬ P m} (fun m => ∑ i, m i) (n.imp fun m => mem_filter.2)
  obtain ⟨a, c⟩ := mem_filter.1 a
  obtain ⟨i, e⟩ := w.bounded_of_succ m a fun e => c (e ▸ z)
  have k := e ▸ w.zeta_norm_bounds m a i
  have := b _ (mem_filter.2 ⟨k, fun q => c (by
    simpa [add_assoc, ← Pi.single_add] using h _ k i (by rw [w.weight_shift_formula_graded_module_commutators, Pi.sub_apply, w.mulVec_single_diag, e]; rfl) q)⟩)
  simp [sum_add_distrib] at this
theorem weight_dot_eq_quadratic (a : m ∈ s) (b : m + v ∈ s) : 2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v := by
  have k := w.lift_equiv (P := fun m => 2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m) (by simp) fun m _ i e q => by
    rw [wt, w.vec_mul_matrix_col_expansion, Pi.sub_apply] at e
    rw [w.e_is_idempotent, w.derivation_as_end, w.derivation_as_end, w.mulVec_single_diag, add_dotProduct, single_dotProduct]
    omega
  have := k _ b
  rw [w.e_is_idempotent, add_dotProduct, w.col_dot_symm m v] at this
  rw [wt, w.vec_mul_matrix_col_expansion, dotProduct_sub]
  linarith [k _ a]
theorem induction_2 {P : integer_vector r → Prop} (z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → P (Pi.single i c)) (h : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 →
    ∀ v, triangular_group_structure A I v → c * (A *ᵥ v) i = -1 → P v → P (v + Pi.single i c)) (a : triangular_group_structure A I v) : P v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, b, p⟩ := a.ex
  obtain ⟨c, c1, c2, abs_le_one_cases⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ 0 < c * (A *ᵥ v) i ∧ (v i + -c).natAbs < (v i).natAbs := by
    rcases mul_pos_iff.1 p with p | p
    exacts [⟨1, .inl rfl, by omega, by omega⟩, ⟨-1, .inr rfl, by omega, by omega⟩]
  have k : v = v + Pi.single i (-c) + Pi.single i c := by simp [add_assoc, ← Pi.single_add]
  rw [k]
  by_cases q : v + Pi.single i (-c) = 0
  · rw [q, zero_add]; exact z i b c c1
  have := w.pos _ q
  rw [w.e_is_idempotent, w.derivation_as_end, w.derivation_as_end, w.mulVec_single_diag, a.1] at this
  have t := w.add_single_preserves_property (c := -c) b a.2 (by rw [a.1]; rcases c1 with rfl | rfl <;> omega)
  refine h i b c c1 _ t ?_ (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, by simpa using abs_le_one_cases⟩) t rfl)
  · rw [mulVec_add, Pi.add_apply, w.mulVec_single_diag]
    rcases c1 with rfl | rfl <;> omega
  · by_cases q : j = i
    exacts [by simpa [q] using abs_le_one_cases.le, by simp [q]]
theorem le_R_implies_le_E (h : triangular_group_structure A I v) : ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s) := by
  have z : ∀ i c, c = 1 ∨ c = -1 → ∀ m ∈ s, c * wt A ϖ m i ≤ 1 ∧ (c * wt A ϖ m i = 1 → m + Pi.single i c ∈ s) := fun i c a m b => by
    have := abs_le.1 (w.extract_witness_from_existential_bounded_field_degree_framework m b i)
    exact ⟨by rcases a with rfl | rfl <;> omega, fun e => (by rcases a with rfl | rfl <;> omega : wt A ϖ m i = c) ▸ w.zeta_norm_bounds m b i⟩
  refine w.induction_2 (P := fun v => ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s))
    (fun i _ c a => by simpa only [single_dotProduct] using z i c a) (fun i _ c a v _ e ih m b => ?_) h
  rw [add_dotProduct, single_dotProduct]
  have k := ih m b
  rcases (z i c a m b).1.eq_or_lt with q | q
  · have := ih _ ((z i c a m b).2 q)
    rw [w.weight_shift_formula_graded_module_commutators, dotProduct_sub, w.derivation_as_end, add_right_comm, add_assoc] at this
    exact ⟨by omega, fun t => this.2 (by omega)⟩
  · exact ⟨by omega, fun t => add_assoc m _ _ ▸ (z i c a _ (k.2 (by omega))).2 (by rw [w.weight_shift_formula_graded_module_commutators, Pi.sub_apply, mul_sub]; omega)⟩
theorem up (h : triangular_group_structure A I v) (a : m ∈ s) : (m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1) ∧ -1 ≤ v ⬝ᵥ wt A ϖ m ∧ v ⬝ᵥ wt A ϖ m ≤ 1 :=
  ⟨⟨fun b => by have := w.weight_dot_eq_quadratic a b; rw [h.1] at this; omega, (w.le_R_implies_le_E h m a).2⟩,
    by have := (w.le_R_implies_le_E h.neg_2 m a).1; rw [neg_dotProduct] at this; omega, (w.le_R_implies_le_E h m a).1⟩
theorem col_mulVec_multiplicative : reindexed_product_function A ϖ col v (m + u) = reindexed_product_function A ϖ col v m * sign_form A col v u := by
  rw [reindexed_product_function, reindexed_product_function, sign_form, ← zpow_add₀ (by norm_num)]
  exact sum_cubic_bound ⟨-∑ i ∈ col, v i * (A *ᵥ u) i, by simp only [w.weight_shift_formula_graded_module_commutators, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring⟩
theorem antisymmetry_graded_module_commutators : sign_form A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * sign_form A col v u := by
  rw [sign_form, sign_form, ← zpow_add₀ (by norm_num)]
  refine sum_cubic_bound ((congrArg Even (?_ : _ = ∑ i, ∑ j, u i * (A i j * v j) * ((if i ∈ col then 1 else 0) -
    (1 + if j ∈ col then 1 else 0)))).mpr (even_sum _ fun i _ => even_sum _ fun j _ => ?_))
  · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_one, mul_zero, mulVec, dotProduct, mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    congr 2
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← congrFun₂ w.sym j i, transpose_apply]; ring)
  by_cases e : i = j
  · rw [e, w.two]
    exact ((even_two.mul_right _).mul_left _).mul_right _
  by_cases z : A i j = 0
  · simp [z]
  · refine Even.mul_left ?_ _
    simp only [w.col i j e z]
    by_cases q : j ∈ col <;> simp [q]
theorem shifted_basis_vector (p q : s) : (def_height_bounds_and_constructions_4 A ϖ s col u * def_height_bounds_and_constructions_4 A ϖ s col v) p q =
    if p.1 + u ∈ s then sign_form A col v u * def_height_bounds_and_constructions_4 A ϖ s col (u + v) p q else 0 := by
  rw [mul_apply]
  split_ifs with a
  · rw [sum_eq_single ⟨_, a⟩ (fun k _ n => by simp [def_height_bounds_and_constructions_4, mt Subtype.ext n]) (by simp)]
    simp only [def_height_bounds_and_constructions_4, of_apply, if_true, add_assoc, w.col_mulVec_multiplicative, col_eval_mul]
    split_ifs <;> ring
  · exact sum_eq_zero fun k _ => by simp [def_height_bounds_and_constructions_4, ne_of_mem_of_not_mem k.2 a]
theorem commutator_x (a : triangular_group_structure A I u) (b : triangular_group_structure A I v) (c : -1 ≤ u ⬝ᵥ A *ᵥ v) : def_height_bounds_and_constructions_4 A ϖ s col u * def_height_bounds_and_constructions_4 A ϖ s col v - def_height_bounds_and_constructions_4 A ϖ s col v * def_height_bounds_and_constructions_4 A ϖ s col u =
    (if u ⬝ᵥ A *ᵥ v = -1 then sign_form A col v u else 0) • def_height_bounds_and_constructions_4 A ϖ s col (u + v) := Matrix.ext fun p q => by
  by_cases e : q.1 = p.1 + (u + v)
  · have := w.weight_dot_eq_quadratic p.2 (e ▸ q.2)
    obtain ⟨a1, a2, a3⟩ := w.up a p.2
    obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := w.up b p.2
    rw [w.e_is_idempotent, a.1, b.1, add_dotProduct] at this
    simp only [Matrix.sub_apply, w.shifted_basis_vector, a1, bound_iterated, add_comm v u, w.antisymmetry_graded_module_commutators (u := u) (v := v), Matrix.smul_apply, smul_eq_mul]
    obtain h | h : u ⬝ᵥ A *ᵥ v = -1 ∨ u ⬝ᵥ A *ᵥ v = 0 := by omega
    all_goals simp only [h]; split_ifs <;> first | omega | contradiction | simp
  · simp only [Matrix.sub_apply, w.shifted_basis_vector, add_comm v u]
    simp [def_height_bounds_and_constructions_4, e]
theorem transfer_data_e7_padic_matrix_and_dense_action : (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ = sign_form A col (-v) v • def_height_bounds_and_constructions_4 A ϖ s col (-v) := Matrix.ext fun p q => by
  simp only [def_height_bounds_and_constructions_4, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_add_neg_iff_add_eq, eq_comm (a := p.1)]
  split_ifs with e
  · rw [← e, w.col_mulVec_multiplicative, mul_left_comm, sign_form_sq_eq_one, mul_one]
    exact sum_cubic_bound ⟨_, by simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, sub_neg_eq_add]; rfl⟩
  · simp
theorem col_product_relations (h : triangular_group_structure A I v) : def_height_bounds_and_constructions_4 A ϖ s col v * (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ = linear_map_lift {p | v ⬝ᵥ wt A ϖ p.1 = 1} ∧
    (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ * def_height_bounds_and_constructions_4 A ϖ s col v = linear_map_lift {p | v ⬝ᵥ wt A ϖ p.1 = -1} ∧ def_height_bounds_and_constructions_4 A ϖ s col v * def_height_bounds_and_constructions_4 A ϖ s col v = 0 := by
  have z : def_height_bounds_and_constructions_4 A ϖ s col 0 = 1 := Matrix.ext fun p q => by simp [def_height_bounds_and_constructions_4, reindexed_product_function, one_apply, eq_comm]
  have k : sign_form A col v (-v) = sign_form A col (-v) v := by simp [sign_form, mulVec_neg]
  refine ⟨Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases e : p = q <;> simp [w.transfer_data_e7_padic_matrix_and_dense_action, w.shifted_basis_vector, z, (w.up h q.2).1, linear_map_lift, e, sign_form_sq_eq_one]
  · by_cases e : p = q <;> simp [w.transfer_data_e7_padic_matrix_and_dense_action, w.shifted_basis_vector, z, (w.up h.neg_2 q.2).1, linear_map_lift, e, sign_form_sq_eq_one, k, neg_eq_iff_eq_neg]
  · have : q.1 ≠ p.1 + (v + v) := fun e => by
      have := w.weight_dot_eq_quadratic p.2 (e ▸ q.2)
      rw [w.e_is_idempotent, h.1, add_dotProduct] at this
      have := (w.up h p.2).2.2
      omega
    rw [w.shifted_basis_vector]
    simp [def_height_bounds_and_constructions_4, this]
theorem col_vector_norm_identity (h : triangular_group_structure A I v) : def_height_bounds_and_constructions_4 A ϖ s col v * (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ - (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ * def_height_bounds_and_constructions_4 A ϖ s col v = col_dual_map A ϖ s v := by
  rw [(w.col_product_relations h).1, (w.col_product_relations h).2.1, linear_map_lift, linear_map_lift, diagonal_sub]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨-, a, b⟩ := w.up h p.2
  simp only [mem_filter, mem_univ, true_and]
  generalize v ⬝ᵥ wt A ϖ p.1 = x at a b
  interval_cases x <;> simp
theorem evaluation_structure_derivation_wronskian_galois_invariance : col_dual_map A ϖ s u * def_height_bounds_and_constructions_4 A ϖ s col v - def_height_bounds_and_constructions_4 A ϖ s col v * col_dual_map A ϖ s u = ((u ⬝ᵥ A *ᵥ v : ℤ) : ℂ) • def_height_bounds_and_constructions_4 A ϖ s col v :=
  col_diag_commutator fun p q e => by rw [e, w.weight_shift_formula_graded_module_commutators, dotProduct_sub, sub_add_cancel]
theorem transpose_col_vector_membership (h : triangular_group_structure A I v) : (def_height_bounds_and_constructions_4 A ϖ s col v)ᵀ ∈ factorial_power_bound_inductive_growth_and_conjugacy_bounds A ϖ s col I := w.transfer_data_e7_padic_matrix_and_dense_action ▸ Submodule.smul_mem _ _ (col_elem_in_span h.neg_2)
theorem col_vector_single_entry (p q : s) : def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) p q = if q.1 = p.1 + Pi.single i 1 then 1 else 0 := by
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  have := (w.up (w.basis_vector_is_reduced (mem_univ i)) p.2).1.1 (e ▸ q.2)
  rw [single_dotProduct, one_mul] at this
  rw [reindexed_product_function, sum_eq_zero fun j _ => by by_cases q : j = i <;> simp [q, this], zpow_zero]
theorem exists_weight_one (i : Fin r) : ∃ m ∈ s, wt A ϖ m i = 1 := by
  classical
  have := (w.con.2 {i | ∃ m ∈ s, wt A ϖ m i ≠ 0} (subset_univ _) ((Function.ne_iff.1 w.z.2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, 0, w.z.1, by simpa [wt] using h⟩) fun i a j _ z => by
      obtain ⟨m, b, c⟩ := (mem_filter.1 a).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun n => ?_⟩
      push Not at n
      have := n _ (w.zeta_norm_bounds m b i)
      simp [w.weight_shift_formula_graded_module_commutators, n m b, c, ← congrFun₂ w.sym j i, z] at this).ge (mem_univ i)
  obtain ⟨m, a, b⟩ := (mem_filter.1 this).2
  have := abs_le.1 (w.extract_witness_from_existential_bounded_field_degree_framework m a i)
  by_cases e : wt A ϖ m i = 1
  exacts [⟨m, a, e⟩, ⟨_, w.zeta_norm_bounds m a i, by rw [w.weight_shift_formula_graded_module_commutators, Pi.sub_apply, w.mulVec_single_diag]; omega⟩]
theorem col_vector_single_nonzero (i : Fin r) : def_height_bounds_and_constructions_4 A ϖ s col (Pi.single i 1) ≠ 0 := fun z => by
  obtain ⟨m, a, e⟩ := w.exists_weight_one i
  exact one_ne_zero (((w.col_vector_single_entry _ _).trans (if_pos rfl)).symm.trans (congrFun₂ z ⟨m, a⟩ ⟨_, e ▸ w.zeta_norm_bounds m a i⟩))
end cartan_positive_definite_data

end almost_complex_lattice_automorphic.matrix_factorization_inductive
