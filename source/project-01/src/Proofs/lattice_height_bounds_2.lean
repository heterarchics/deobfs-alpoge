import Proofs.abelian_variety_heights
import Proofs.tower_factorial_poly_bound
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace theta_abelian_variety_heights.P.cell_lifting_data
variable {ι κ D : Type} [Fintype ι] [Fintype κ] [AddCommGroup D] {k : irreducible_bounded_degree} {R : ℕ} {ξ : D → ι → Q}

theorem sub_2 (hk : tensor_extension_with_matrix_compatibility) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem row_at_label (hk : tensor_extension_with_matrix_compatibility) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (one_2 (G i)) ≤ B) : ht (one_2 fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (one_2 fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (sub_2 hk (x := product_powers 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [one_2, product_powers])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (sub_2 hk (x := one_2 (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [one_2, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [one_2, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

omit [Fintype ι] in
theorem scalar_compat (e : ℕ) (c : Q) (x : ι → Q) : product_powers e (c • x) = c ^ e • product_powers e x := funext fun w => by simp [product_powers, Finset.prod_mul_distrib]

theorem implies_4 (t : complex_analytic_structure k R ξ) (s : Q ≃ₐ[k] Q) (a b : D) : ∃ a' b', (∀ i, s (ξ a i) = ξ a' i) ∧ (∀ i, s (ξ b i) = ξ b' i) ∧ (∀ i, s (ξ (a + b) i) = ξ (a' + b') i) ∧
    (∀ i, s (ξ (a - b) i) = ξ (a' - b') i) ∧ ∀ i, s (ξ 0 i) = ξ 0 i := by
  obtain ⟨U, h⟩ := t.implies_4 s a b
  exact ⟨U a, U b, fun i => by simpa using congrFun (h 1 0) i, fun i => by simpa using congrFun (h 0 1) i, fun i => by simpa using congrFun (h 1 1) i,
    fun i => by simpa [sub_eq_add_neg] using congrFun (h 1 (-1)) i, fun i => by simpa using congrFun (h 0 0) i⟩

theorem zero_2 (t : complex_analytic_structure k R ξ) : closure_under_ops_analytic_closure_operations k (ξ 0) := fun i => by
  obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (ξ 0 i)).2 fun s => (implies_4 t s 0 0).elim fun _ h => h.elim fun _ h => h.2.2.2.2 i
  exact e ▸ c.2

theorem existence_of_lattice_with_height_bound (hk : tensor_extension_with_matrix_compatibility) (lin : matrix_extension_degree_bound) (t : complex_analytic_structure k R ξ) {o : ι} (z : ξ 0 o ≠ 0) : ∃ L : arithmetic_geometry_heights ι, (∀ i, closure_under_ops_analytic_closure_operations k (L i)) ∧ compatible_shift_sequences ξ ((ξ 0 o * ξ 0 o)⁻¹ • L) ∧
    ∀ H, poly_ring_galois_valuation_descent ξ H → ∀ i, ht (one_2 (L i)) ≤ (card ι ^ 4 + 1 : ℕ) * (4 * H + (card ι ^ 4 + 1 : ℕ)) := by
  obtain ⟨L₀, e₀⟩ := t.exact
  have : ∀ i : ι × ι, ∃ l : (Fin 2 → ι) × (Fin 2 → ι) → Q, closure_under_ops_analytic_closure_operations k l ∧ (∀ a b, l ⬝ᵥ to_function (product_powers 2 (ξ a)) (product_powers 2 (ξ b)) = ξ 0 o * ξ 0 o * to_function (ξ (a + b)) (ξ (a - b)) i) ∧
      ∀ H, poly_ring_galois_valuation_descent ξ H → ht (one_2 l) ≤ (card ι ^ 4 + 1 : ℕ) * (4 * H + (card ι ^ 4 + 1 : ℕ)) := fun i => by
    obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := lin (D × D) (Option _) k (fun p w => w.elim (-(ξ 0 o * ξ 0 o * to_function (ξ (p.1 + p.2)) (ξ (p.1 - p.2)) i)) (to_function (product_powers 2 (ξ p.1)) (product_powers 2 (ξ p.2)))) fun s p => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := implies_4 t s p.1 p.2
      exact ⟨(a, b), 1, one_ne_zero, funext fun w => by cases w <;> simp [to_function, product_powers, h1, h2, h3, h4, h5]⟩
    obtain ⟨j, n⟩ : ∃ j, G j none ≠ 0 := by
      by_contra! n
      obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 (one_2 ((ξ 0 o * ξ 0 o) • L₀ i))).1 fun p => by
        rw [dotProduct, Fintype.sum_option, ← e₀]
        exact (congrArg₂ (· + ·) (one_mul _) (smul_dotProduct _ _ _)).trans (neg_add_cancel _))
      simpa [n, one_2] using congrFun e none
    refine ⟨(G j none)⁻¹ • G j ∘ some, fun w => mul_mem (inv_mem (g1 j none)) (g1 j (some w)), fun a b => ?_, fun H h => ?_⟩
    · have := (g2 _).2 (Submodule.subset_span ⟨j, rfl⟩) (a, b)
      rw [dotProduct, Fintype.sum_option] at this
      rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ n]
      exact (eq_neg_of_add_eq_zero_right this).trans ((neg_mul_eq_mul_neg _ _).trans (congrArg _ (neg_neg _)))
    · rw [← (hk _ Unit (G j) 1).2.1 _ ⟨_, n, funext fun w => by cases w <;> simp [one_2, n]⟩]
      refine (sub_2 hk (x := one_2 (G j)) fun w => ⟨some w, .inl rfl⟩).trans ((eta2_over_eta3_cubed (4 * H) (mul_nonneg (by norm_num) ((hk _ Unit _ 1).1.trans (h 0 Fin.elim0))) (fun p => ?_) j).trans_eq ?_)
      · refine (sub_2 hk (x := product_powers 4 fun q : Fin 5 × ι => ξ (![p.1, p.2, p.1 + p.2, p.1 - p.2, 0] q.1) q.2) ?_).trans
          (((hk _ Unit _ 1).2.2.2.2.1 4).trans_le (mul_le_mul_of_nonneg_left (h 5 _) (Nat.cast_nonneg 4)))
        rintro (_ | ⟨u, w⟩)
        · exact ⟨![(4, o), (4, o), (2, i.1), (3, i.2)], .inr (by simp [to_function, product_powers, Fin.prod_univ_four, mul_assoc])⟩
        · exact ⟨![(0, u 0), (0, u 1), (1, w 0), (1, w 1)], .inl (by simp [to_function, product_powers, Fin.prod_univ_four, mul_assoc])⟩
      · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
  choose L l1 sum_type_cardinality_bound H1_pi_plus_terms_le_exp_T using this
  exact ⟨L, l1, fun a b => funext fun i => by
    show ((ξ 0 o * ξ 0 o)⁻¹ • L i) ⬝ᵥ to_function (product_powers 2 (ξ a)) (product_powers 2 (ξ b)) = _
    rw [smul_dotProduct, sum_type_cardinality_bound, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero z z)], fun H h i => H1_pi_plus_terms_le_exp_T i H h⟩

theorem index_type_constructor (joint_vanishing_ideal : growack_function_properties) (hk : tensor_extension_with_matrix_compatibility) (lin : matrix_extension_degree_bound) {T : Type} [AddCommGroup T] {β : ℕ} {x : T → ι → Q} {τ : D →+ T} (m : height_bound_setup k R β x ξ τ) {o : ι} (z : ξ 0 o ≠ 0) :
    ∃ (L : arithmetic_geometry_heights ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q), (∀ i, closure_under_ops_analytic_closure_operations k (L i)) ∧ (∀ i, closure_under_ops_analytic_closure_operations k (G i)) ∧ compatible_shift_sequences ξ ((ξ 0 o * ξ 0 o)⁻¹ • L) ∧ (∀ y ≠ 0, G *ᵥ product_powers β y = 0 ↔ ∃ a, sieve_parameter_conditions y (x a)) ∧
      CompatibleResidueMapClass k (x 0) ∧ ∀ H, poly_ring_galois_valuation_descent ξ H → ht (co L G) ≤ iterated_power_tower_bounded_height_finiteness 1 R * (H + 1) := by
  obtain ⟨L, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T⟩ := existence_of_lattice_with_height_bound hk lin m.tor z
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := lin D _ k (fun a => product_powers β (ξ a)) fun s a => by
    obtain ⟨a', -, h, -⟩ := implies_4 m.tor s a a
    exact ⟨a', 1, one_ne_zero, funext fun w => by simp [product_powers, h]⟩
  have e : ∀ {p y y'}, sieve_parameter_conditions y y' → (p ⬝ᵥ product_powers β y = 0 ↔ p ⬝ᵥ product_powers β (y' : ι → Q) = 0) := by
    rintro p _ y ⟨c, c0, rfl⟩
    rw [scalar_compat, dotProduct_smul, smul_eq_zero_iff_right (pow_ne_zero _ c0)]
  refine ⟨L, G, l1, g1, sum_type_cardinality_bound, fun y residual_vector => ⟨fun h => m.cut y residual_vector fun p k => ?_, fun ⟨a, h⟩ => funext fun i => (e h).2 (m.dense a β (G i) (Set.forall_mem_range.2 fun b =>
    (e (m.par b)).1 ((g2 _).2 (Submodule.subset_span ⟨i, rfl⟩) b)))⟩, ⟨_, zero_2 m.tor, ?_⟩, fun H h => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 p).1 fun a => (e (m.par a)).2 (k _))
    rw [sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ (congrFun h i))
  · obtain ⟨c, c0, u⟩ := m.par 0
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [u, inv_smul_smul₀ c0, map_zero]⟩
  have H0 : 0 ≤ H := (hk _ Unit _ 1).1.trans (h 0 Fin.elim0)
  have h1 := row_at_label hk L (H1_pi_plus_terms_le_exp_T H h)
  have h2 := row_at_label hk G (eta2_over_eta3_cubed (β * H) (by positivity) fun a => ((hk _ Unit _ 1).2.2.2.2.1 β).trans_le
    (mul_le_mul_of_nonneg_left ((sub_2 hk fun i => ⟨(0, i), .inl rfl⟩).trans (h 1 fun _ => a)) β.cast_nonneg))
  have h3 := (Nat.cast_le (α := ℝ)).2 ((le_of_le_default (N := card ι) (β := β) (Nat.le_add_left _ R) (by have := m.le.1; omega)).trans (joint_vanishing_ideal.2.2.1 0 R _ (joint_vanishing_ideal.2.1 0 R)))
  rw [Fintype.card_prod] at h1
  rw [Fintype.card_fun, Fintype.card_fin] at h2
  exact (hk _ _ _ _).2.2.2.2.2.2.1.trans ((add_le_add h1 h2).trans ((cell_lifting_data.linear_map_preserves_reduction H0).trans (mul_le_mul_of_nonneg_right h3 (by positivity))))

end theta_abelian_variety_heights.P.cell_lifting_data
open theta_abelian_variety_heights theta_abelian_variety_heights.P.cell_lifting_data

theorem theta_abelian_variety_heights.P.computable_int_mod (joint_vanishing_ideal : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (lin : theta_abelian_variety_heights.matrix_extension_degree_bound) : theta_abelian_variety_heights.exists_reduction_family := by
  intro ι T D _ _ _ k R β x ξ τ m
  obtain ⟨L₀, e₀⟩ := m.tor.exact
  obtain ⟨o, z⟩ : ∃ o, ξ 0 o ≠ 0 := Function.ne_iff.1 (by
    obtain ⟨c, c0, u⟩ := m.par 0
    rw [u]
    exact smul_ne_zero c0 ((m.ext L₀ e₀).ne _))
  obtain ⟨L, G, l1, g1, sum_type_cardinality_bound, c, fiber_over_set, h⟩ := index_type_constructor joint_vanishing_ideal hk lin m z
  refine ⟨L, G, ⟨l1, g1, ⟨_, inv_mem (mul_mem (zero_2 m.tor o) (zero_2 m.tor o)), sum_type_cardinality_bound⟩, ⟨(m.ext _ sum_type_cardinality_bound).ne, fun a b => ?_⟩, c⟩, fiber_over_set, h⟩
  obtain ⟨c, c0, u⟩ := (m.ext _ sum_type_cardinality_bound).add a b
  rw [ad_equiv_t_scalar_action, smul_mulVec, inv_smul_eq_iff₀ (mul_ne_zero z z), smul_smul] at u
  exact ⟨_, mul_ne_zero (mul_ne_zero z z) c0, u⟩
