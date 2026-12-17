import Proofs.bost_height_bound
import Proofs.ackermann_tower_properties
import Proofs.place_sum_log_height

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.derivative_height_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H Matrix MvPolynomial
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties Indep)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
open Height (logHeight logHeight₁)

theorem sum_x_coords {ι F : Type} [Fintype ι] [CommRing F] (x u : ι → F) (j : ι) :
    ∑ l, u l * aeval x (pderiv l (X j : MvPolynomial ι ℤ)) = u j := by
  rw [Finset.sum_eq_single j (fun l _ n => by rw [pderiv_X_of_ne n.symm, map_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
theorem error_bound_for_injective_evaluation {τ ι F : Type} [Fintype τ] [Fintype ι] [CommRing F] (f : τ → ι) (x v : ι → F) (P : MvPolynomial τ ℤ) :
    ∑ l, v l * aeval x (pderiv l (rename f P)) = ∑ o, v (f o) * aeval (x ∘ f) (pderiv o P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [rename_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add P Q h k => simp only [map_add, mul_add, Finset.sum_add_distrib, h, k]
  | mul_X P o h =>
    simp only [map_mul, rename_X, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib, aeval_X, ← mul_assoc, ← Finset.sum_mul, h,
      aeval_rename, sum_x_coords, Function.comp_apply]
theorem project_all {σ τ : Type} {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : integer_matrix_properties f D B) (e : σ → τ) : integer_matrix_properties (rename e f) D B := fun t ρ r u => by
  rw [aeval_rename]; exact h _ ρ r fun i => u _
theorem growth_bound_by_ackermann (k x : ℕ) : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    show 2 ^ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ _
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, pow_add]
    have h1 : 2 ^ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem partial_sum_bound_by_A {k b : ℕ} (h : k ≤ b) : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k b ≤ A 1 b :=
  (growth_bound_by_ackermann _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 b by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem rational_num_bound {S φ T H D l a s m c b Z G E : ℝ} (g : S ≤ a * φ + (a * s + m) * D) (q : φ ≤ T / Z + D * (G * (l + D)))
    (t : T ≤ H + c * (b * (H + D))) (n1 : a * (1 + c * b) ≤ Z) (shift_two : 1 + a * G + a * s + m ≤ E) (edge_valuation_dichotomy : 0 < Z) (a0 : 0 ≤ a) (H0 : 0 ≤ H)
    (D1 : 1 ≤ D) (p_adic_prime_nonzero : 0 ≤ l) (s0 : 0 ≤ a * s + m) : S ≤ H + E * D * (l + D) := by
  have h1 : a * (T / Z) ≤ H + D := by
    rw [← mul_div_assoc, div_le_iff₀ edge_valuation_dichotomy]
    have := mul_le_mul_of_nonneg_left t a0
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ H + D by linarith)
    have := mul_nonneg a0 (zero_le_one.trans D1)
    linarith
  generalize T / Z = u at h1 q
  have h2 := mul_le_mul_of_nonneg_left q a0
  have h3 : D ≤ D * (l + D) := le_mul_of_one_le_right (by linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 s0
  have h5 := mul_le_mul_of_nonneg_right shift_two ((zero_le_one.trans D1).trans h3)
  linarith
theorem product_bound_by_ackermann {a c b : ℕ} (h : a ≤ b) (k : c ≤ b) : a * (1 + c * b) ≤ A 1 b :=
  trace_nilpotency_bound ((Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) 1)).trans (by nlinarith [Nat.zero_le (b ^ 2)]))
theorem linear_combination_bound_by_ackermann {a g s m b : ℕ} (h : a ≤ b) (k : g ≤ b) (l : s ≤ b) (n : m ≤ b) : 1 + a * g + a * s + m ≤ A 1 b :=
  trace_nilpotency_bound (by nlinarith [Nat.zero_le (b ^ 2), Nat.zero_le (b ^ 3), Nat.mul_le_mul h k, Nat.mul_le_mul h l])

theorem neighborhood_property_conclusion : main_theorem_implication_independence_tower := by
  intro neg_j_times_tau ht k _ s R a m ν β _ _ κ _ w y d Q X e tower_one_lower_bound sz hQ ind schwarz_form_and_metric_smoothness loc
  classical
  let x : (Fin s ⊕ Fin 0) ⊕ ν → k := Sum.elim (Sum.elim w Fin.elim0) y
  let V : Fin s ⊕ Fin 0 → (Fin s ⊕ Fin 0) ⊕ ν → k := fun c => Sum.elim (fun t => if c = t then 1 else 0) (Sum.elim d Fin.elim0 c)
  let f : ν → Option (Fin s) → (Fin s ⊕ Fin 0) ⊕ ν := fun q o => o.elim (.inr q) fun c => .inl (.inl c)
  have shift_odd_indexed_linear_map : ∀ q, x ∘ f q = fun o : Option _ => o.elim (y q) w := fun q => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A', B, A1, germ_valuation_axioms, g⟩ := theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.eq_on_X_from_aeq x V (fun _ _ => rfl) d 1 (fun i j => by simp [V, Matrix.one_apply]) X e a m
    (option_condition := fun _ => False) (t := 0)
    (fun T hT => by rw [Finset.eq_empty_of_forall_notMem fun v boolean_component_weight => (hT v boolean_component_weight).elim fun _ c => c.1]; simp) schwarz_form_and_metric_smoothness fun v t t0 boolean_component_weight =>
      (loc v t t0 boolean_component_weight).imp fun I h => ⟨fun _ => false, h.1, fun _ c => (Bool.false_ne_true c).elim, h.2⟩
  have l1 := bound_A_monotone 1 R
  have choice_q_H_pi_bound := bound_A_monotone 2 R
  have m_divisible_by_three := bound_A_monotone 3 R
  have f_preserves_bound : 65536 ≤ R := tower_one_lower_bound
  have eta2_over_eta3_cubed : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 20 (A 2 R) ≤ A 3 R := (partial_sum_bound_by_A (by omega)).trans_eq (tower_law_A 2 R).symm
  have i0 : Indep (x ∘ .inl) (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 20 (A 2 R)) := fun P p z => rename_injective (Sum.elim id Fin.elim0 : Fin s ⊕ Fin 0 → Fin s)
    (by rintro (c | c) (c' | c') h; exacts [congrArg _ h, c'.elim0, c.elim0, c.elim0])
    ((indep_antitone ind (eta2_over_eta3_cubed.trans (ackermann_level_ordering (by omega) R)) _ (project_all p _) (by
      rwa [aeval_rename, show w ∘ Sum.elim id Fin.elim0 = x ∘ .inl from funext (Sum.rec (fun _ => rfl) fun c => c.elim0)])).trans
        (map_zero _).symm)
  have mk_indexed_function : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K.shifted_lattice_map (fun j => rename (f j) (Q j)) x V := by
    refine ⟨fun j => by rw [aeval_rename, shift_odd_indexed_linear_map]; exact (hQ j).2.1, ?_, fun _ _ => rfl, ?_⟩
    · rw [show (of fun i j => aeval x (pderiv (.inr j) (rename (f i) (Q i)))) =
        diagonal fun j => aeval (fun o : Option _ => o.elim (y j) w) (pderiv none (Q j)) from Matrix.ext fun i j => by
          have := error_bound_for_injective_evaluation (f i) x (fun l => if l = .inr j then 1 else 0) (Q i)
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, shift_odd_indexed_linear_map] at this
          rw [of_apply, this, Fintype.sum_option]
          simp [f, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => (hQ j).2.2.1
    · rintro (c | c) j
      · rw [error_bound_for_injective_evaluation, shift_odd_indexed_linear_map, Fintype.sum_option]
        simpa [V, f] using (hQ j).2.2.2 c
      · exact c.elim0
  have q := neg_j_times_tau _ _ _ (A 2 R) (delta_pow_lower_bound tower_one_lower_bound choice_q_H_pi_bound) (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (fun j => project_all (int_poly_pred_monotone (hQ j).1 choice_q_H_pi_bound) _) k x V mk_indexed_function i0 A' B A1 germ_valuation_axioms
  have hy := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => ht k s R w (y j) tower_one_lower_bound (by omega) ⟨Q j, (hQ j).1, (hQ j).2.1, (hQ j).2.2.1⟩
  rw [Finset.card_univ, nsmul_eq_mul] at hy
  have n1 : a * (1 + Fintype.card ν * A 1 R) ≤ A 2 R := (product_bound_by_ackermann (by omega) (by omega)).trans_eq (tower_law_A 1 R).symm
  have shift_two : 1 + a * approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 20 (A 2 R) + a * s + m ≤ A 4 R := (linear_combination_bound_by_ackermann (by omega) eta2_over_eta3_cubed (by omega) (by omega)).trans_eq (tower_law_A 3 R).symm
  refine rational_num_bound (a := a) (s := s) (m := m) (c := Fintype.card ν) (b := A 1 R) (by simpa using g) q ?_ (by exact_mod_cast n1)
    (by exact_mod_cast shift_two) (Nat.cast_pos.2 (by omega)) a.cast_nonneg (Finset.sum_nonneg fun c _ => by
      rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _) (Nat.one_le_cast.2 Module.finrank_pos)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)) (by positivity)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
  exact add_le_add le_rfl hy

end fast_growing_bounds_algebraic.Z.derivative_height_bounds
