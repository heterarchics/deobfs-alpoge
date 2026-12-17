module

public import Proofs.flow_val_entropy_growth
import Auxiliary.pseudo_random_cut_rank_bound

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant.main_implication_framework

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def auxiliary_structure_for_height_bound (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  approximation_data_structure_inner_product_convergence S (proj_second_component (of_finset_x (A := Fin J) univ) T)

theorem auxiliary_structure_for_height_bound.relation_transfer_via_composition {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : approximation_data_structure_inner_product_convergence S (proj_second_component (of_finset_x (A := A) univ) T)) :
    auxiliary_structure_for_height_bound J S T := by
  let e := Fintype.equivFinOfCardEq hA
  exact h.trans (approximation_data_structure_inner_product_convergence.sub' (fun _ z => (e z.1, z.2)) fun _ => by simp [proj_second_component, of_finset_x])

theorem auxiliary_structure_for_height_bound.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h' : approximation_data_structure_inner_product_convergence S' S) (h : auxiliary_structure_for_height_bound J S T) : auxiliary_structure_for_height_bound J S' T := h'.trans h

theorem auxiliary_structure_for_height_bound.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : auxiliary_structure_for_height_bound J S T) (h' : approximation_data_structure_inner_product_convergence T T') : auxiliary_structure_for_height_bound J S T' := h.trans ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component h')

protected theorem auxiliary_structure_for_height_bound.proj_second_component {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : auxiliary_structure_for_height_bound J S T) (h' : auxiliary_structure_for_height_bound J' S' T') :
    auxiliary_structure_for_height_bound (J * J') (proj_second_component S S') (proj_second_component T T') := by
  refine auxiliary_structure_for_height_bound.relation_transfer_via_composition (A := Fin J × Fin J') (by simp) <| (approximation_data_structure_inner_product_convergence.proj_second_component h h').trans <|
    approximation_data_structure_inner_product_convergence.trans ?_ ((product_type_eq univ).1.lift_zmod_equidistribution_approximation.proj_second_component (approximation_data_structure_inner_product_convergence.identity_2 (proj_second_component T T')))
  exact approximation_data_structure_inner_product_convergence.sub' (fun v (z : (Fin J × Y v) × Fin J' × Y' v) => ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ => by simp only [proj_second_component]; ring

protected theorem auxiliary_structure_for_height_bound.nat_poly_bound_growth_bound_predicates {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : auxiliary_structure_for_height_bound J S T)
    (n : ℕ) : auxiliary_structure_for_height_bound (J ^ n) (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) :=
  auxiliary_structure_for_height_bound.relation_transfer_via_composition (A := Fin n → Fin J) (by simp) <| (approximation_data_structure_inner_product_convergence.nat_poly_bound_growth_bound_predicates h n).trans <|
    (shift_mul_compat _ _ n).1.lift_zmod_equidistribution_approximation.trans ((fin_arrow_eq univ n).1.lift_zmod_equidistribution_approximation.proj_second_component (approximation_data_structure_inner_product_convergence.identity_2 _))

theorem auxiliary_structure_for_height_bound.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    auxiliary_structure_for_height_bound (Fintype.card (∀ v, X v)) S T := by
  classical
  refine auxiliary_structure_for_height_bound.relation_transfer_via_composition rfl <| (approximation_data_structure_inner_product_convergence.lift_mul_invariance S id fun x _ => ⟨x, rfl⟩).trans <|
    approximation_data_structure_inner_product_convergence.trans ?_ ((approximation_data_structure_inner_product_convergence.identity_2 _).proj_second_component (approximation_data_structure_inner_product_convergence.product_equiv_nonzero (fun _ (_ : Unit) => 1) hT))
  exact approximation_data_structure_inner_product_convergence.sub' (fun _ a => (a, ())) fun _ => by simp [proj_second_component]

theorem push_equiv_forward (S : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (IsEmpty.false x).elim⟩
  · exact approximation_data_structure_inner_product_convergence.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem push_equiv_backward (S : (∀ v, X v) → ℚ) : approximation_data_structure_inner_product_convergence (push id S) S :=
  approximation_data_structure_inner_product_convergence.sub' (fun v z => z v) fun _ => rfl

theorem push_preserves_inequality [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_3 V, F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) {φ : cone_color_count.indexed_function ℚ V → ℝ}
    (hφ : cone_color_count.multiplicative_submultiplicative φ) : φ (cone_color_count.mk_indexed_function (push id S)) ≤ φ (cone_color_count.mk_indexed_function (push id T)) := by
  obtain ⟨F, hF⟩ := valuation_class_entropy_decomposition_determinant_3.log_construction_from_potential hφ
  have key := h F
  rw [hF, hF] at key
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_nonzero_2 h0 id)
  have h1 := hφ.lam_ge_1 _ t ht
  rcases (hφ.s_nonneg (cone_color_count.mk_indexed_function (push id S))).eq_or_lt with h2 | h2
  · rw [← h2]; linarith
  · exact (Real.log_le_log_iff h2 (by linarith)).1 key

theorem subset_sum_approximation [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_3 V, F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ auxiliary_structure_for_height_bound J (nat_poly_bound_growth_bound_predicates (m * k) S) (nat_poly_bound_growth_bound_predicates (m * k) T) := by
  haveI : Inhabited V := Classical.inhabited_of_nonempty ‹_›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensor_power_nonzero (push_nonzero_2 h0 id) k)
  obtain ⟨m, J, hm, left_kernel_of_one_minus_eps, R, hR, hS⟩ := cone_color_count.dual_rep (cone_color_count.nat_poly_bound_growth_bound_predicates k (push id S))
    (cone_color_count.nat_poly_bound_growth_bound_predicates k (push id T)) ht fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.s_nonneg _) (push_preserves_inequality h0 h hφ) k
  refine ⟨m, J, hm, left_kernel_of_one_minus_eps, auxiliary_structure_for_height_bound.left ((group_element_mul S m k).1.lift_zmod_equidistribution_approximation.trans (((push_equiv_forward S).nat_poly_bound_growth_bound_predicates k).nat_poly_bound_growth_bound_predicates m))
    (auxiliary_structure_for_height_bound.right ?_ ((((push_equiv_backward T).nat_poly_bound_growth_bound_predicates k).nat_poly_bound_growth_bound_predicates m).trans (group_element_mul T m k).2.lift_zmod_equidistribution_approximation))⟩
  have := approximation_data_structure_inner_product_convergence.height_sum_le_bounded_arithmetic_instances_3 (T := nat_poly_bound_growth_bound_predicates m (nat_poly_bound_growth_bound_predicates k (push id T))) hR
  rwa [← hS] at this

theorem auxiliary_structure_for_height_bound.fin_curry_equiv [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : auxiliary_structure_for_height_bound J (nat_poly_bound_growth_bound_predicates N S) (nat_poly_bound_growth_bound_predicates N T)) (l r : ℕ) :
    auxiliary_structure_for_height_bound (J ^ l * Fintype.card (∀ v, X v) ^ r) (nat_poly_bound_growth_bound_predicates (l * N + r) S) (nat_poly_bound_growth_bound_predicates (l * N + r) T) :=
  auxiliary_structure_for_height_bound.left (add_apply_2 S _ r).1.lift_zmod_equidistribution_approximation <| auxiliary_structure_for_height_bound.right (.proj_second_component (auxiliary_structure_for_height_bound.left (group_element_mul S l N).1.lift_zmod_equidistribution_approximation <|
    auxiliary_structure_for_height_bound.right (h.nat_poly_bound_growth_bound_predicates l) (group_element_mul T l N).2.lift_zmod_equidistribution_approximation) ((auxiliary_structure_for_height_bound.card S h0).nat_poly_bound_growth_bound_predicates r)) (add_apply_2 T _ r).2.lift_zmod_equidistribution_approximation

theorem pow_le_exp_mul {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (left_kernel_of_one_minus_eps : J ≤ 2 ^ m)
    (hn : l * (m * k) ≤ n) : ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ (Real.exp 1 ^ m) ^ l := by
        push_cast; gcongr; exact (Nat.cast_le.2 left_kernel_of_one_minus_eps).trans (by push_cast; gcongr)
    _ = Real.exp (l * (m * 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn' hη, mul_le_mul_of_nonneg_left hk
          (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m) : (0 : ℝ) ≤ l * m)])

theorem eventually_subexponential_relation [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_3 V, F.val (approx_of_leq_R S id) ≤ F.val (approx_of_leq_R T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ auxiliary_structure_for_height_bound J (nat_poly_bound_growth_bound_predicates n S) (nat_poly_bound_growth_bound_predicates n T) := by
  have hk : 1 ≤ η / 2 * ⌈2 / η⌉₊ := by
    have := (div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))
    linarith
  obtain ⟨m, J, hm, left_kernel_of_one_minus_eps, hc⟩ := subset_sum_approximation h0 h ⌈2 / η⌉₊
  have hN : 0 < m * ⌈2 / η⌉₊ := Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity))
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop
      (((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * ⌈2 / η⌉₊) ▸ hc.fin_curry_equiv h0 (n / _) (n % _)⟩
  have h2 : ((Fintype.card (∀ v, X v) ^ (n % (m * ⌈2 / η⌉₊)) : ℕ) : ℝ) ≤
      ((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) := Nat.cast_le.2 <|
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mod_lt n hN).le)
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul (pow_le_exp_mul hk left_kernel_of_one_minus_eps (Nat.div_mul_le_self _ _)) (h2.trans hn) (Nat.cast_nonneg _)
    (Real.exp_pos _).le

end entropy_decomposition_determinant.main_implication_framework
