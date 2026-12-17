module

public import Proofs.coprime_polynomial_invariants
public import Proofs.gl2_poly_transform

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

section valuation_linear_combination_transcendence
variable {k : Type} [Field k] [DecidableEq k]

theorem invariant_under_involution_on_fixed_set (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < global_weighted_sum (fun _ => a) N f g) (s : OnePoint k) : γ • reduce_modulo_place f g (γ • s) = reduce_modulo_place f g s := by
  obtain ⟨h₁, e₁, v₁⟩ := gl2_transform_preserves_coprimality_and_invariants γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := gl2_linear_combination_preserves_coprimality γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := gl2_polynomial_transform γ (max_nat_degree f g) f
  set g₁ := gl2_polynomial_transform γ (max_nat_degree f g) g
  set f₂ := C (γ 1 0) * g₁ + C (γ 1 1) * f₁
  set g₂ := C (γ 0 0) * g₁ + C (γ 0 1) * f₁
  have e₃ : global_weighted_sum (fun _ => a) N f₂ g₂ = approx_error (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [global_weighted_sum, approx_error, id]
    congr 1
    exact Finset.sum_congr rfl fun v boolean_component_weight => by rw [hγ v boolean_component_weight]
  have e₄ : approx_error (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = global_weighted_sum (fun _ => a) N f g := by
    simp only [global_weighted_sum, approx_error, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e : global_weighted_sum (fun _ => a) N f₂ g₂ = global_weighted_sum (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have h_c_prime_2 := invariant_well_defined_on_ratios h₂ h (positive_invariant_uniqueness (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, h_c_prime_2]

def approx_pi (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4 : k) * -4 - -12 * 1 = -(2 * 2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))

theorem specific_gl2_matrix_action_on_point (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    approx_pi h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [approx_pi, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e

theorem fixed_points_of_specific_gl2_matrix (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : approx_pi h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [approx_pi] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [approx_pi, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have : (s - 6) * (s - 2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])

theorem specific_gl2_matrix_sends_zero_to_three (h2 : (2 : k) ≠ 0) : approx_pi h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  specific_gl2_matrix_action_on_point h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)

theorem specific_gl2_matrix_sends_three_to_zero (h2 : (2 : k) ≠ 0) : approx_pi h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  specific_gl2_matrix_action_on_point h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)

theorem specific_gl2_matrix_fixes_two (h2 : (2 : k) ≠ 0) : approx_pi h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  specific_gl2_matrix_action_on_point h2 (fun e => h2 (by linear_combination -e)) (by ring)

theorem specific_gl2_matrix_fixes_six (h2 : (2 : k) ≠ 0) : approx_pi h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  specific_gl2_matrix_action_on_point h2 (fun e => h2 (by linear_combination e)) (by ring)
end valuation_linear_combination_transcendence

variable {p : ℕ} [Fact p.Prime]

theorem orbit_membership_in_zmod {v : OnePoint (ZMod p)} :
    v ∈ small_primes_finset p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  simp only [small_primes_finset, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem two_ne_zero_in_zmod_p_for_large_p (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega

theorem value_at_six_is_two_or_six (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < global_weighted_sum (fun _ => a) (small_primes_finset p) f g) :
    reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := two_ne_zero_in_zmod_p_for_large_p hp
  have hN : ∀ v ∈ small_primes_finset p, approx_pi h2 • v ∈ small_primes_finset p ∧ approx_pi h2 • approx_pi h2 • v = v := by
    intro v boolean_component_weight
    rcases orbit_membership_in_zmod.1 boolean_component_weight with rfl | rfl | rfl <;> simp [orbit_membership_in_zmod, specific_gl2_matrix_sends_zero_to_three, specific_gl2_matrix_fixes_two, specific_gl2_matrix_sends_three_to_zero]
  have := invariant_under_involution_on_fixed_set (approx_pi h2) (fun v boolean_component_weight => (hN v boolean_component_weight).1) (fun v boolean_component_weight => (hN v boolean_component_weight).2) ha h hpos (6 : ZMod p)
  rw [specific_gl2_matrix_fixes_six] at this
  exact fixed_points_of_specific_gl2_matrix h2 this

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
