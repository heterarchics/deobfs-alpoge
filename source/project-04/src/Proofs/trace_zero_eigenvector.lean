module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

private lemma linear_dependence_2d {K : Type*} [Field K] {v u : Fin 2 → K} (fatou_component : v ≠ 0)
    (h : v 0 * u 1 - v 1 * u 0 = 0) : ∃ c : K, u = c • v := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply fatou_component
      funext i
      fin_cases i <;> simp [h0, h1]
    have hu0 : u 0 = 0 := by
      have h' : v 1 * u 0 = 0 := by linear_combination -h + u 1 * h0
      exact (mul_eq_zero.mp h').resolve_left h1
    refine ⟨u 1 / v 1, ?_⟩
    funext i
    fin_cases i
    · simp [h0, hu0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨u 0 / v 0, ?_⟩
    funext i
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination h

private lemma mat_vec_mul_eigen_componentwise {K : Type*} [CommRing K] (J : Matrix (Fin 2) (Fin 2) K) (a : K)
    (u : Fin 2 → K) :
    J *ᵥ u = a • u ↔
      J 0 0 * u 0 + J 0 1 * u 1 = a * u 0 ∧ J 1 0 * u 0 + J 1 1 * u 1 = a * u 1 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem trace_zero_det_nonzero_eigenvector {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (pred_trace : J.trace = 0) (det_bound_divisibility : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g : Matrix (Fin 2) (Fin 2) (ZMod p), g * J = J * g → ∃ c : ZMod p, g *ᵥ v = c • v := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
  rw [Matrix.trace_fin_two] at pred_trace
  rw [Matrix.det_fin_two] at det_bound_divisibility ha
  obtain ⟨v, fatou_component, h_index_set_def, h_shift_degree_eq⟩ : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ J *ᵥ v = a • v ∧
      ∀ u : Fin 2 → ZMod p, J *ᵥ u = a • u → v 0 * u 1 - v 1 * u 0 = 0 := by
    by_cases h1 : (![J 0 0 + a, J 1 0] : Fin 2 → ZMod p) = 0
    · have e0 : J 0 0 + a = 0 := by simpa using congrFun h1 0
      refine ⟨![J 0 1, a - J 0 0], ?_, ?_, ?_⟩
      · intro h3
        have pair_zero_eq_encode_decode_state : J 0 1 = 0 := by simpa using congrFun h3 0
        have f1 : a - J 0 0 = 0 := by simpa using congrFun h3 1
        have ha0 : a = 0 := by
          have h_abs_bound_2 : (2 : ZMod p) * a = 0 := by linear_combination e0 + f1
          exact (mul_eq_zero.mp h_abs_bound_2).resolve_left h2
        apply det_bound_divisibility
        have hx : J 0 0 = 0 := by linear_combination e0 - ha0
        rw [hx, pair_zero_eq_encode_decode_state]
        ring
      · rw [mat_vec_mul_eigen_componentwise]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor
        · ring
        · linear_combination -ha + a * pred_trace
      · intro u hu
        rw [mat_vec_mul_eigen_componentwise] at hu
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hu.1
    · refine ⟨![J 0 0 + a, J 1 0], h1, ?_, ?_⟩
      · rw [mat_vec_mul_eigen_componentwise]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor
        · linear_combination -ha + J 0 0 * pred_trace
        · linear_combination J 1 0 * pred_trace
      · intro u hu
        rw [mat_vec_mul_eigen_componentwise] at hu
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination -hu.2 + u 1 * pred_trace
  refine ⟨v, fatou_component, fun g hg => ?_⟩
  have hgu : J *ᵥ (g *ᵥ v) = a • (g *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, ← hg, ← Matrix.mulVec_mulVec, h_index_set_def, Matrix.mulVec_smul]
  exact linear_dependence_2d fatou_component (h_shift_degree_eq _ hgu)

end valuation_height_bounds_4.entropy_structure
