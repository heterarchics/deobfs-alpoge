import Proofs.homogeneous_poly_vanishing_3
import Proofs.homogeneous_poly_integrality

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Matrix MvPolynomial Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {κ κ' Y : Type} {a a' : κ → ℂ} {b b' c c' : κ' → ℂ} {R R' : ℕ}
theorem integrality_preserved_under_ring_extension (h : contraction_like_map R a) (l : R ≤ R') : contraction_like_map R' a := ⟨h.1, h.2.imp fun _ u => ⟨u.1, fun i => denominator_monotone (u.2 i) l⟩⟩
theorem subst_preserves_relation (h : contraction_like_map R a) (p : valid_params_probabilistic_independence_bounds a a') : contraction_like_map R a' := by
  obtain ⟨n, s, s0, h⟩ := h
  refine ⟨sum_of_coefficients p n, ?_⟩
  obtain ⟨t, t0, rfl⟩ := p
  exact ⟨s / t, div_ne_zero s0 t0, fun i => (congrArg _ (by rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ s t0])).mpr (h i)⟩
theorem association_respects_triple_operation (h : valid_params_probabilistic_independence_bounds a a') (k : valid_params_probabilistic_independence_bounds b b') (l : valid_params_probabilistic_independence_bounds c c') : valid_params_probabilistic_independence_bounds (reindexed_product_function a b c) (reindexed_product_function a' b' c') := by
  obtain ⟨⟨s, s0, rfl⟩, ⟨t, t0, rfl⟩, u, u0, rfl⟩ := And.intro h (And.intro k l)
  exact ⟨s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), funext fun i => by simp only [reindexed_product_function, Pi.smul_apply, smul_eq_mul]; ring⟩
theorem integrality_of_triple_operation (g : growth_param_conditions R) (n : reindexed_product_function a b c ≠ 0) (h : contraction_like_map R a) (k : contraction_like_map R b) (l : contraction_like_map R c) : contraction_like_map (A 1 R) (reindexed_product_function a b c) := by
  obtain ⟨⟨s, s0, h⟩, ⟨t, t0, k⟩, u, u0, l⟩ := And.intro h.2 (And.intro k.2 l.2)
  refine ⟨n, s * (t * u), mul_ne_zero s0 (mul_ne_zero t0 u0), fun i => ?_⟩
  have := bounded_finprod (s := Finset.univ) (f := ![s * a i.1, t * b i.2.1, u * c i.2.2]) (le_trans (by simp) g) fun j _ => by
    fin_cases j; exacts [h _, k _, l _]
  refine denominator_monotone ((congrArg _ ?_).mp this) (iterated_map_bound_bounded_k g)
  simp only [reindexed_product_function, Fin.prod_univ_three, Matrix.cons_val]; ring
theorem pointwise_association_implies_global {X : Set Y} {s : Y → κ → ℂ} {y : Y} (hy : y ∈ X) (p : valid_params_probabilistic_independence_bounds (s y) a) : vanishing_on_ideal X s a := fun j P h v => by
  obtain ⟨t, -, rfl⟩ := p
  rw [homogeneous_eval_scalar_mul h, v y hy, mul_zero]
theorem normalize_eigenvalue (n : a ≠ 0) : ∃ i p, valid_params_probabilistic_independence_bounds a p ∧ p i = 1 ∧ ∀ q, valid_params_probabilistic_independence_bounds a q → q i = 1 → q = p := by
  obtain ⟨i, h : a i ≠ 0⟩ := Function.ne_iff.1 n
  refine ⟨i, _, ⟨_, inv_ne_zero h, rfl⟩, inv_mul_cancel₀ h, ?_⟩
  rintro _ ⟨t, -, rfl⟩ e
  rw [eq_inv_of_mul_eq_one_left e]
variable [Fintype κ] [Fintype κ'] (g : growth_param_conditions R) (n : Fintype.card κ ≤ R) (n' : Fintype.card κ' ≤ R)
include g n n'
theorem integrality_from_local_association_condition (iso : def_conjecture_hypothesis_coercions_4) {T : (κ × κ' × κ' → ℂ) → Prop} (d : complex_invariance R T) (a0 : a ≠ 0) (index_three : b ≠ 0) (h : ∀ p₁ p, valid_params_probabilistic_independence_bounds a p₁ → valid_params_probabilistic_independence_bounds b p →
    T (reindexed_product_function p₁ p p) ∧ ∀ᶠ q in 𝓝 (p₁, p), T (reindexed_product_function q.1 q.2 q.2) → valid_params_probabilistic_independence_bounds a q.1 ∧ valid_params_probabilistic_independence_bounds b q.2) : contraction_like_map (A 16 R) b := by
  obtain ⟨⟨i, p₁, q_bracket_bound, e1, u1⟩, j, p, q, e, u⟩ := And.intro (normalize_eigenvalue a0) (normalize_eigenvalue index_three)
  have : sc_reaches_class (iterated_ack_right_bound g) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound g) (Fintype.card κ') 0 := ⟨n'⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound g) d).comp
  have k : complex_invariance (A 1 R) fun x : κ ⊕ κ' → ℂ => x (.inl i) = 1 ∧ x (.inr j) = 1 ∧
      T fun o => x (.inl o.1) * (x (.inr o.2.1) * x (.inr o.2.2)) := valuation_bound_implies_coverage g
  have c : Continuous fun x : κ ⊕ κ' → ℂ => (x ∘ Sum.inl, x ∘ Sum.inr) := by fun_prop
  have := iso _ _ _ (Sum.elim p₁ p) (g.trans (P.bound_A_monotone 1 R)) (ackermann_bound_index_leq_A1 g _) k ⟨e1, e, (h _ _ q_bracket_bound q).1⟩ (eventually_nhdsWithin_iff.2
    (((c.tendsto (Sum.elim p₁ p)).eventually (h _ _ q_bracket_bound q).2).mono fun x v m w => m (funext (Sum.rec
      (congrFun (u1 _ (v w.2.2).1 w.1)) (congrFun (u _ (v w.2.2).2 w.2.1))))))
  exact subst_preserves_relation ⟨sum_of_coefficients q index_three, 1, one_ne_zero, fun l => (one_mul (p l)).symm ▸ this (.inr l, ())⟩ (embed_to_r_vector q)
theorem existence_of_nonzero_matrix_with_symmetry {S : Set Y} {z : Y → κ → ℂ} {z' : Y → κ' → ℂ} (h : ∀ y ∈ S, contraction_like_map R (z y) ∧ contraction_like_map R (z' y)) {L : Matrix κ κ' ℂ} (h_zero_smul : L ≠ 0)
    (e : ∀ y ∈ S, z y = L *ᵥ z' y) : ∃ L : Matrix κ κ' ℂ, L ≠ 0 ∧ coordinate_integrality ℂ (A 4 R) L ∧
      ∀ y ∈ S, ∀ i j, (L *ᵥ z' y) i * z y j = (L *ᵥ z' y) j * z y i := by
  choose s s0 property_B_monotone_in_R using fun y : S => (h y y.2).1.2
  choose t t0 ta using fun y : S => (h y y.2).2.2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = s y • z y := ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x : S → κ' → ℂ, ∀ y, x y = t y • z' y := ⟨_, fun _ => rfl⟩
  have : sc_reaches_class (iterated_ack_right_bound g) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound g) (Fintype.card κ') 0 := ⟨n'⟩
  have : ∀ y, algebraic_element ℂ (iterated_ack_right_bound g) (x y) 0 := fun y => ⟨fun i => hx y ▸ property_B_monotone_in_R y i.1⟩
  have : ∀ y, algebraic_element ℂ (iterated_ack_right_bound g) (x' y) 0 := fun y => ⟨fun i => hx' y ▸ ta y i.1⟩
  have k : complex_invariance (A 1 R) fun p : Unit × Matrix κ κ' ℂ => p.2 ≠ 0 ∧ ∀ y i j, (p.2 *ᵥ x' y) i * x y j = (p.2 *ᵥ x' y) j * x y i := valuation_bound_implies_coverage g
  have c1 : to_lex_ordering ℂ Unit ≤ A 1 R := ackermann_bound_index_leq_A1 g _
  have c2 : to_lex_ordering ℂ (Matrix κ κ' ℂ) ≤ A 1 R := ackermann_bound_index_leq_A1 g _
  have bound_iterated : growth_param_conditions (A 1 R) := g.trans (P.bound_A_monotone 1 R)
  have l := P.bound_A_monotone 2 (A 1 R)
  obtain ⟨L', ⟨l1, choice_q_H_pi_bound⟩, m_divisible_by_three⟩ := (holds_free_lattice_evaluation.main_K_tensor_ranking_instance _ _ _ bound_iterated c1 c2 _ k () () L ⟨h_zero_smul, fun y i j => by
    simp only [hx, hx', mulVec_smul, ← e y y.2, Pi.smul_apply, smul_eq_mul]; ring⟩).1
  refine ⟨L', l1, holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 _ _ _ (bound_iterated.trans l) (c1.trans l) (c2.trans l) () L' (·.elim) m_divisible_by_three, fun y hy i j => ?_⟩
  have := choice_q_H_pi_bound ⟨y, hy⟩ i j
  simp only [hx, hx', mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ (mul_ne_zero (s0 ⟨y, hy⟩) (t0 ⟨y, hy⟩)) (by linear_combination this)
omit n in
theorem integrality_of_matrix_vector_product {L : Matrix κ κ' ℂ} (l : coordinate_integrality ℂ R L) (h : contraction_like_map R b) (z : L *ᵥ b ≠ 0) : contraction_like_map (A 1 R) (L *ᵥ b) := by
  obtain ⟨-, s, s0, h⟩ := h
  obtain ⟨x, hx⟩ : ∃ x, x = s • b := ⟨_, rfl⟩
  have : sc_reaches_class (iterated_ack_right_bound g) (Fintype.card κ') 0 := ⟨n'⟩
  have : algebraic_element ℂ (iterated_ack_right_bound g) x 0 := ⟨fun i => hx ▸ h i.1⟩
  have : algebraic_element ℂ (iterated_ack_right_bound g) L 0 := ⟨l⟩
  have k : coordinate_integrality ℂ ((iterated_ack_right_bound g).tower_10_pow_100 9) (L *ᵥ x) := cons_bit _ _
  rw [hx, mulVec_smul] at k
  exact ⟨z, s, s0, fun i => denominator_monotone (k (i, ())) (iterated_ack_right_bound_bounded_by_A1 g 9)⟩

end fast_growing_bounds_algebraic.irreducible_triple_structure.iterate_growth_properties
