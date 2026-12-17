module

public import Proofs.polynomial_interpolation_coloring

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.shift_admissible_point

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P)

theorem truncation_preserves_val_bound (φ : ∀ v, X v → ℕ) (e : ℕ) (T : (∀ v, X v) → ℚ) (h : ∀ x, T x ≠ 0 → e ≤ ∑ v, φ v (x v))
    (y : V → P) : F.val (mk_valuation_data_entropy_decomposition_determinant (fun x => if ∑ v, φ v (x v) = e then T x else 0) y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
  classical
  refine F.map_gen_x (A := fun v a b => if b = a then Polynomial.X ^ φ v a else 0) (e := e) (fun x i hi => ?_) y
  rw [sum_eq_single x]
  · simp only [ite_true, prod_pow_eq_pow_sum, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases hx : T x = 0
    · simp [hx]
    have he := h x hx
    by_cases h_level_bound_2 : i = e
    · simp [h_level_bound_2, eq_comm]
    · rw [ite_eq_right h_level_bound_2, ite_eq_right (by omega), zero_mul]
  · intro z _ hz
    obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 hz
    rw [prod_eq_zero (mem_univ v) (ite_eq_right boolean_component_weight), zero_mul]
  · exact fun hx => absurd (mem_univ x) hx

def fin3_increment_if (e : Fin 3) (b : Bool) : Fin 3 := if b then e + 1 else e

def triangular_map (m : ℕ) : (Fin 3 → Fin 3 → Fin (m + 1)) → ℚ := edge_indicator fin3_increment_if fun _ => Fin (m + 1)

def quadratic_term_def (m : ℕ) (v : Fin 3) (a : Fin 3 → Fin (m + 1)) : ℕ := (m - a v) ^ 2 + 2 * a v * a (v + 2)

theorem eq_witness_weighted_valuation (m : ℕ) (z : Fin 3 → Fin 3 → Fin (m + 1)) :
    triangular_map m z = if z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2 then 1 else 0 := by
  have h : (∀ e, z (fin3_increment_if e false) e = z (fin3_increment_if e true) e) ↔ z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    rfl
  simp only [triangular_map, edge_indicator, h]

theorem quadratic_sum_identity_coupling_measure_entropy {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ((∑ v, quadratic_term_def m v (z v) : ℕ) : ℤ) =
      2 * m ^ 2 + ((z 0 0 : ℕ) + (z 1 1 : ℕ) + (z 2 2 : ℕ) - m) ^ 2 := by
  have hsub : ∀ a : Fin (m + 1), ((m - a : ℕ) : ℤ) = m - (a : ℕ) := fun a => Nat.cast_sub (Nat.lt_succ_iff.1 a.2)
  have hsum : ∑ v, quadratic_term_def m v (z v) = ((m - z 0 0) ^ 2 + 2 * z 0 0 * z 0 2) +
      ((m - z 1 1) ^ 2 + 2 * z 1 1 * z 1 0) + ((m - z 2 2) ^ 2 + 2 * z 2 2 * z 2 1) := Fin.sum_univ_three _
  rw [hsum, ← h.1, ← h.2.1, ← h.2.2]
  push_cast [hsum, hsub]
  ring

theorem quadratic_sum_min_iff {m : ℕ} {z : Fin 3 → Fin 3 → Fin (m + 1)}
    (h : z 0 0 = z 1 0 ∧ z 1 1 = z 2 1 ∧ z 2 2 = z 0 2) :
    ∑ v, quadratic_term_def m v (z v) = 2 * m ^ 2 ↔ (z 0 0 : ℕ) + z 1 1 + z 2 2 = m := by
  rw [← Nat.cast_inj (R := ℤ), quadratic_sum_identity_coupling_measure_entropy h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, add_eq_left,
    sq_eq_zero_iff, sub_eq_zero]
  exact_mod_cast Iff.rfl

def triangle_to_finite_triple (k : ℕ) (p : Fin (k + 1) × Fin (k + 1)) : Fin 3 → Fin (2 * k + 1) :=
  ![⟨p.1, by omega⟩, ⟨p.2, by omega⟩, ⟨2 * k - p.1 - p.2, by omega⟩]

theorem sum_over_triples_equals_power (k : ℕ) : approximation_data_structure_inner_product_convergence (constant_on_finset_indicator (A := Fin (k + 1) × Fin (k + 1)) (univ : Finset (Fin 3)))
    fun z => if ∑ v, quadratic_term_def (2 * k) v (z v) = 2 * (2 * k) ^ 2 then triangular_map (2 * k) z else 0 := by
  refine approximation_data_structure_inner_product_convergence.sub' (fun _ => triangle_to_finite_triple k) fun w => ?_
  rw [eq_witness_weighted_valuation, ← ite_and, constant_on_finset_indicator]
  congr 1
  refine propext ?_
  have hb : ∀ v, ((w v).1 : ℕ) ≤ k ∧ ((w v).2 : ℕ) ≤ k := fun v => ⟨by omega, by omega⟩
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have key : ∀ h : triangle_to_finite_triple k (w 0) 0 = triangle_to_finite_triple k (w 1) 0 ∧ triangle_to_finite_triple k (w 1) 1 = triangle_to_finite_triple k (w 2) 1 ∧
      triangle_to_finite_triple k (w 2) 2 = triangle_to_finite_triple k (w 0) 2, ∑ v, quadratic_term_def (2 * k) v (triangle_to_finite_triple k (w v)) = 2 * (2 * k) ^ 2 ↔
        ((w 0).1 : ℕ) + (w 1).2 + (2 * k - (w 2).1 - (w 2).2) = 2 * k :=
    fun h => quadratic_sum_min_iff (z := fun v => triangle_to_finite_triple k (w v)) h
  constructor
  · intro h
    have e1 : w 1 = w 0 := h _ (mem_univ _) _ (mem_univ _)
    have e2 : w 2 = w 0 := h _ (mem_univ _) _ (mem_univ _)
    refine ⟨(key (by simp [e1, e2])).2 ?_, by simp [e1, e2]⟩
    rw [e1, e2]
    omega
  · rintro ⟨hs, h⟩
    have hs' := (key h).1 hs
    obtain ⟨ha, hb, hc⟩ : ((w 0).1 : ℕ) = (w 1).1 ∧ ((w 1).2 : ℕ) = (w 2).2 ∧
        2 * k - (w 2).1 - (w 2).2 = 2 * k - (w 0).1 - (w 0).2 :=
      ⟨Fin.mk.inj h.1, Fin.mk.inj h.2.1, Fin.mk.inj h.2.2⟩
    have cubic_diophantine_bound_for_helper_fn : ∀ v, w v = w 0 := by
      have e1 : w 1 = w 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have e2 : w 2 = w 0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      intro v
      fin_cases v
      exacts [rfl, e1, e2]
    exact fun u _ v _ => (cubic_diophantine_bound_for_helper_fn u).trans (cubic_diophantine_bound_for_helper_fn v).symm

theorem graph_times_log_bound (y : Fin 3 → P) (k : ℕ) : F.g y * (2 * Real.log (k + 1)) ≤
    (F.d (y 0) (y 1) + F.d (y 1) (y 2) + F.d (y 2) (y 0)) * Real.log (2 * k + 1) := by
  have h1 := F.project_x (sum_over_triples_equals_power k) y
  have h2 := truncation_preserves_val_bound F (quadratic_term_def (2 * k)) (2 * (2 * k) ^ 2) (triangular_map (2 * k)) (fun z hz => by
    have h := quadratic_sum_identity_coupling_measure_entropy (z := z) (by_contra fun h => hz (by rw [eq_witness_weighted_valuation, ite_eq_right h]))
    have := sq_nonneg (((z 0 0 : ℕ) : ℤ) + (z 1 1 : ℕ) + (z 2 2 : ℕ) - (2 * k : ℕ))
    exact_mod_cast (by rw [h]; push_cast at this ⊢; linarith :
      ((2 * (2 * k) ^ 2 : ℕ) : ℤ) ≤ (∑ v, quadratic_term_def (2 * k) v (z v) : ℕ))) y
  have h3 : F.val (mk_valuation_data_entropy_decomposition_determinant (triangular_map (2 * k)) y) = F.d (y 0) (y 1) * Real.log (Fintype.card (Fin (2 * k + 1))) +
      F.d (y 1) (y 2) * Real.log (Fintype.card (Fin (2 * k + 1))) +
      F.d (y 2) (y 0) * Real.log (Fintype.card (Fin (2 * k + 1))) :=
    (F.edge_indicator fin3_increment_if (fun _ => Fin (2 * k + 1)) y).trans (Fin.sum_univ_three _)
  rw [F.stdBasis_x, Fintype.card_prod, Fintype.card_fin, ← sq, Nat.cast_pow, Real.log_pow] at h1
  rw [Fintype.card_fin] at h3
  push_cast at h1 h3
  linarith

end entropy_decomposition_determinant.shift_admissible_point
