module
public import Proofs.coprime_pair_weighted_sum
public import Proofs.gl2_polynomial_action

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

section valuation_linear_combination_transcendence
variable {k : Type} [Field k] [DecidableEq k]

theorem gamma_invariant_frobenius_polynomial_weights (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < global_weighted_sum (fun _ => a) N f g) (s : OnePoint k) : γ • reduce_modulo_place f g (γ • s) = reduce_modulo_place f g s := by
  obtain ⟨hB, block_count_with_ceil, q_one_identity_bound⟩ := gl_action_preserves_coprimality_and_invariants γ (fun _ => a) N id (γ • ·) h
  obtain ⟨hF, monomial_basis_function, fiber_measure_def⟩ := gl_linear_combination_coprimality γ (fun _ => a) N id (γ • ·) hB
  have back : approx_error (fun _ => a) N (fun v => γ • id v) (γ • ·) f g = global_weighted_sum (fun _ => a) N f g := by
    unfold global_weighted_sum approx_error
    congr 1
    exact Finset.sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ => rfl
  have key : ∀ {F G : k[X]}, approx_error (fun _ => a) N id (fun v => γ • γ • v) F G = global_weighted_sum (fun _ => a) N F G :=
    fun {F G} => by
      unfold global_weighted_sum approx_error
      congr 1
      exact Finset.sum_congr rfl fun v boolean_component_weight => by simp only [id, hγ v boolean_component_weight]
  have pos := hpos
  rw [← back, ← block_count_with_ceil, ← monomial_basis_function, key] at pos
  rw [congrFun (well_defined_on_proportional h hF (positive_implies_proportional (fun _ => ha) h hF hpos pos)) s, fiber_measure_def, q_one_identity_bound]

def sigma_family (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem specific_gl2_matrix_eq (h2 : (2 : k) ≠ 0) : (sigma_family h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem gl2_action_on_onepoint (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    sigma_family h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, specific_gl2_matrix_eq, hs']
  rw [div_eq_iff hs']
  linear_combination e

theorem fixed_points_of_gl2 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : sigma_family h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [specific_gl2_matrix_eq, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx => by simp [specific_gl2_matrix_eq, OnePoint.smul_some_eq_ite, hx] at hs
    simp [specific_gl2_matrix_eq, OnePoint.smul_some_eq_ite, hx] at hs
    have e := (div_eq_iff hx).1 hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by rw [sub_eq_zero.1 h])
    · exact .inr (by rw [sub_eq_zero.1 h])

theorem gl2_maps_zero_to_three (h2 : (2 : k) ≠ 0) : sigma_family h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  gl2_action_on_onepoint h2 (fun h => h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)

theorem gl2_maps_three_to_zero (h2 : (2 : k) ≠ 0) : sigma_family h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  gl2_action_on_onepoint h2 (fun h => h2 (by linear_combination -2 * h)) (by ring)

theorem scalar_two_smul_one_point_eq_two (h2 : (2 : k) ≠ 0) : sigma_family h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  gl2_action_on_onepoint h2 (fun h => h2 (by linear_combination -h)) (by ring)

theorem scalar_six_smul_one_point_eq_six (h2 : (2 : k) ≠ 0) : sigma_family h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  gl2_action_on_onepoint h2 (fun h => h2 (by linear_combination h)) (by ring)
end valuation_linear_combination_transcendence

variable {p : ℕ} [Fact p.Prime]

theorem mem_special_set_iff_zero_two_three {v : OnePoint (ZMod p)} :
    v ∈ small_primes_finset p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

theorem two_neq_zero_in_zmod_p (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem coprime_eval_six_is_two_or_six (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < global_weighted_sum (fun _ => a) (small_primes_finset p) f g) :
    reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := two_neq_zero_in_zmod_p hp
  have hN : ∀ v ∈ small_primes_finset p, sigma_family h2 • v ∈ small_primes_finset p ∧ sigma_family h2 • sigma_family h2 • v = v := fun v boolean_component_weight => by
    rcases mem_special_set_iff_zero_two_three.1 boolean_component_weight with rfl | rfl | rfl <;>
      simp [mem_special_set_iff_zero_two_three, gl2_maps_zero_to_three, scalar_two_smul_one_point_eq_two, gl2_maps_three_to_zero]
  refine fixed_points_of_gl2 h2 ?_
  have := gamma_invariant_frobenius_polynomial_weights (sigma_family h2) (fun v boolean_component_weight => (hN v boolean_component_weight).1) (fun v boolean_component_weight => (hN v boolean_component_weight).2) ha h hpos (6 : ZMod p)
  rwa [scalar_six_smul_one_point_eq_six] at this

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
