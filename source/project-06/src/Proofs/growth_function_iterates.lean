module
public import Proofs.good_point_height_bounds
public import Proofs.degree_bound_growth_iterate

public section

namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

variable {a : ℕ} {G G' : ℕ → ℕ}

namespace admissible_growth

theorem c_plus_8_le_C (h : admissible_growth a G) (b : ℕ) : a + b + 2 ≤ G b := (Nat.le_self_pow (by norm_num) _).trans (h.grow_function b)

theorem iterate_monotone_field_jacobian_criterion_main (h : admissible_growth a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  have le : id ≤ G := fun x => le_trans (by change x ≤ a + x + 2; omega) (h.c_plus_8_le_C x)
  (h.mono.iterate i hb).trans (Function.monotone_iterate_of_id_le le hij b')

theorem iterate_growth_lower_bound_field_lifting_and_implicit_function (h : admissible_growth a G) (i b : ℕ) : b ≤ G^[i] b := h.iterate_monotone_field_jacobian_criterion_main (Nat.zero_le i) le_rfl

theorem iterate_g_sum_bound (h : admissible_growth a G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.c_plus_8_le_C (G^[i] b)
    rw [Function.iterate_succ_apply']
    omega

theorem iterate_bound_apply_g (h : admissible_growth a G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.mono hx

theorem two_pow_q_le_C (h : admissible_growth a G) {x i b : ℕ} (hx : x ≤ a + G^[i] b + 2) : x ^ 4 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_left hx 4).trans (h.grow_function _)

theorem iterate_bound_sum_product (h : admissible_growth a G) {x y i b : ℕ} (hx : x ≤ a + G^[i] b) (hy : y ≤ a + G^[i] b) :
    4 * (x * y + x + y + 1) ≤ G^[i + 1] b := by
  refine le_trans ?_ (h.two_pow_q_le_C le_rfl)
  generalize a + G^[i] b = t at hx hy
  have h₁ : (x + 1) * (y + 1) ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 2 * 2 ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  calc 4 * (x * y + x + y + 1) = 2 * 2 * ((x + 1) * (y + 1)) := by ring
    _ ≤ (t + 2) * (t + 2) * ((t + 2) * (t + 2)) := Nat.mul_le_mul h₂ h₁
    _ = (t + 2) ^ 4 := by ring

theorem valuation_nonzero_on_units_height_bound_algebraic_independence_2 (h : admissible_growth a G) {K F τ : Type} [Field K] [CharZero K] [Field F] [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g s : ℕ} (hs : G g ≤ s) {z : pointed_stalk_hom K F} (hz : exponent_bound_membership s y z) {x : K}
    (hx : bounded_dependence_with_constant g y x) (hx₀ : x ≠ 0) : z.val x * z.val x⁻¹ = 1 := by
  have inv := (h.height_closed_under_ring_ops ⟨K, τ, y, hy⟩ g x x hx hx).2.2.2.1
  have hg : g ≤ s := le_trans (by have := h.c_plus_8_le_C g; omega) hs
  have h₁ := hz x (property_monotone_degree_transcendence_basis_existence_3_3 hg hx)
  have h₂ := hz x⁻¹ (property_monotone_degree_transcendence_basis_existence_3_3 hs inv)
  rw [field_val_agrees_with_phi z h₁, field_val_agrees_with_phi z h₂, ← map_mul, ← map_one z.φ]
  exact congrArg z.φ (Subtype.ext (mul_inv_cancel₀ hx₀))

theorem pair_iterate_four_bound (h : admissible_growth a G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : pair_transcendence_condition a P T)
    (hD : height_bound_implication_chain.pair_orthogonality_condition P T) {g : ℕ} {u : Fin P.n → P.K} (hu : ∀ l, bounded_dependence_with_constant g (P.x ∘ T) (u l)) :
    bounded_dependence_with_constant (G^[4] g) (P.x ∘ T) (P.determinant_ratio u) := by
  have law := h.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := h.height_closed_under_ring_ops ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have entry : ∀ i j, bounded_dependence_with_constant (G (G (G g))) (P.x ∘ T) (P.shift_deriv j (u i) / u i) := fun i j => by
    obtain ⟨-, -, -, inv, -, int⟩ := am g (u i) (u i) (hu i) (hu i)
    have shift_deriv := law.deriv (G g) (P.shift_deriv j) (u i) (fun l => by
      change bounded_dependence_with_constant _ _ (P.shift_deriv j (P.x (T l)))
      rw [hD l j]
      split_ifs
      · simpa using int 1 Nat.one_le_two_pow
      · simpa using int 0 (Nat.zero_le _)) (property_monotone_degree_transcendence_basis_existence_3_3 (h.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 g) (hu i))
    rw [div_eq_mul_inv]
    exact (am _ _ _ shift_deriv (property_monotone_degree_transcendence_basis_existence_3_3 (h.iterate_growth_lower_bound_field_lifting_and_implicit_function 1 _) inv)).2.1
  exact law.det _ _ fun i j => entry _ _

end admissible_growth

namespace field_lifting_and_implicit_function

theorem le (h : field_lifting_and_implicit_function a G G') {i b b' : ℕ} (hi : i ≤ 99) (hb : b ≤ b') : G^[i] b ≤ G' b' :=
  (h.1.iterate_monotone_field_jacobian_criterion_main hi hb).trans (h.2 b')

theorem iterate_monotone_in_exponent_height_bounds_transfer (h : field_lifting_and_implicit_function a G G') {i L : ℕ} (hi : i ≤ 99 * L) (b : ℕ) : G^[i] b ≤ G'^[L] b := by
  refine (h.1.iterate_monotone_field_jacobian_criterion_main hi le_rfl).trans ?_
  rw [Function.iterate_mul]
  exact (h.1.mono.iterate 99).iterate_le_of_le h.2 L b

end field_lifting_and_implicit_function

end bounded_height_framework.transcendence_degree_height_bounds
