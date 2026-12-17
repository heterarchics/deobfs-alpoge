import Proofs.derivation_flatness
import Proofs.bounded_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.rho_structure
open Matrix almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.bounded_integrality
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (rho_structure)
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : derivation_eval_structure A N)

def j_invariant_like : List (Fin N) → A →ₗ[ℂ] ℂ
  | [] => R.ev.toLinearMap
  | a :: w => j_invariant_like w ∘ₗ (R.d a : A →ₗ[ℂ] A)
theorem coincidence : ∀ w f, R.cons_vector w f = j_invariant_like R w f
  | [], _ => rfl
  | _ :: w, _ => coincidence w _
theorem iterated_derivation_levitz_rule (a : Fin N) (w : List (Fin N)) (f g : A) :
    R.cons_vector (a :: w) (f * g) = R.cons_vector w (f * R.d a g) + R.cons_vector w (R.d a f * g) := by
  rw [derivation_eval_structure.cons_vector, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, coincidence, map_add, coincidence, coincidence]
variable {R}
theorem flat_mul_right {M : ℕ} {f : A} (h : R.Flat M f) (g : A) : R.Flat M (f * g) := fun w l => by
  replace h : R.Flat w.length f := fun v k => h v (k.trans l)
  clear l
  induction w generalizing f g with
  | nil => exact (map_mul R.ev f g).trans (mul_eq_zero_of_left (h [] le_rfl) _)
  | cons a w ih => rw [iterated_derivation_levitz_rule, ih _ fun v k => h v (k.trans (Nat.le_succ _)), ih _ fun v k => h (a :: v) (Nat.succ_le_succ k),
      add_zero]

variable (R) in
def flat_up_to_order (K : vector_field_and_frame_conditions) (M D : ℕ) (f : A) : Prop := ∀ w : List (Fin N), w.length ≤ M → bounded_integral_element_bounded_integrality K D (R.cons_vector w f)
variable {K : vector_field_and_frame_conditions} {M M' D D' E a b : ℕ} {f g : A}
theorem flat_up_to_order.lo (h : flat_up_to_order R K M D f) (l : M' ≤ M) : flat_up_to_order R K M' D f := fun w k => h w (k.trans l)
theorem flat_up_to_order.shift_deriv (h : flat_up_to_order R K (M + 1) D f) (i : Fin N) : flat_up_to_order R K M D (R.d i f) := fun w k => h (i :: w) (Nat.succ_le_succ k)
theorem flat_up_to_order.up (h : flat_up_to_order R K M D f) (d : D ∣ D') (p : 0 < D') : flat_up_to_order R K M D' f := fun w k => (h w k).up d p
theorem flat_up_to_order.le (h : flat_up_to_order R K M (E ^ a) f) (p : 0 < E) (l : a ≤ b) : flat_up_to_order R K M (E ^ b) f := fun w k => (h w k).le p l
theorem flat_algebra_map_schmidt_subspace_flat_order {c : ℂ} (h : bounded_integral_element_bounded_integrality K D c) : flat_up_to_order R K M D (algebraMap ℂ A c)
  | [], _ => by rw [derivation_eval_structure.cons_vector, R.ev.commutes]; exact h
  | i :: w, _ => by rw [derivation_eval_structure.cons_vector, Derivation.map_algebraMap, coincidence, map_zero]; exact zero_bounded_integral
theorem flat_one : flat_up_to_order R K M (E ^ 0) (1 : A) := by
  rw [← map_one (algebraMap ℂ A)]; exact flat_algebra_map_schmidt_subspace_flat_order (one_bounded_integral_bounded_integrality one_pos)
theorem flat_product_bound (w : List (Fin N)) : ∀ {f g : A}, flat_up_to_order R K w.length D f → flat_up_to_order R K w.length D' g →
    bounded_integral_element_bounded_integrality K (D * D' * 2 ^ w.length) (R.cons_vector w (f * g)) := by
  induction w with
  | nil =>
      intro f g h h'
      rw [List.length_nil, pow_zero, mul_one, derivation_eval_structure.cons_vector, map_mul]; exact (h [] le_rfl).mul (h' [] le_rfl)
  | cons i w ih =>
      intro f g h h'
      rw [iterated_derivation_levitz_rule, List.length_cons, pow_succ, ← mul_assoc]
      exact (ih (h.lo (Nat.le_succ _)) (h'.shift_deriv i)).add (ih (h.shift_deriv i) (h'.lo (Nat.le_succ _))) le_rfl
theorem sum_judgment_rule {ι : Type} {s : Finset ι} {F : ι → A} (h : ∀ i ∈ s, flat_up_to_order R K M (E ^ a) (F i)) (c : s.card ≤ E) :
    flat_up_to_order R K M (E ^ (a + 1)) (∑ i ∈ s, F i) := fun w k => by
  rw [coincidence, map_sum]
  exact integrality_sum_finite (fun i m => by rw [← coincidence]; exact h i m w k) c
theorem integral_composition_bound {ψ : A →ₐ[ℂ] A} {T : sq_matrix N ℂ} (s : R.Sub ψ T) (t : ∀ i j, bounded_integral_element_bounded_integrality K E (T i j)) (n : N ≤ E) (w : List (Fin N)) :
    ∀ {f : A}, flat_up_to_order R K w.length E f → bounded_integral_element_bounded_integrality K (E ^ (2 * w.length + 1)) (R.cons_vector w (ψ f)) := by
  induction w with
  | nil =>
      intro f h
      rw [List.length_nil, mul_zero, zero_add, pow_one, derivation_eval_structure.cons_vector, (s _).1]; exact h [] le_rfl
  | cons i w ih =>
      intro f h
      rw [derivation_eval_structure.cons_vector, (s _).2, coincidence, map_sum, show E ^ (2 * (i :: w).length + 1) = E * E ^ (2 * w.length + 1) * E by
        rw [List.length_cons]; ring]
      exact integrality_sum_finite (fun j _ => by rw [_root_.map_smul, ← coincidence]; exact (t j i).mul (ih (h.shift_deriv j))) (by simpa using n)

section
variable (p : 0 < E) (d : 2 ^ M ∣ E)
include p d
theorem j_cocycle_multiplicative (h : flat_up_to_order R K M (E ^ a) f) (h' : flat_up_to_order R K M (E ^ b) g) : flat_up_to_order R K M (E ^ (a + b + 1)) (f * g) := fun w k =>
  (flat_product_bound w (h.lo k) (h'.lo k)).up (by
    rw [pow_succ, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow 2 k).trans d)) (pow_pos p _)
theorem integral_prod_bound {ι : Type} (s : Finset ι) {F : ι → A} (h : ∀ i, flat_up_to_order R K M (E ^ a) (F i)) :
    flat_up_to_order R K M (E ^ ((a + 1) * s.card)) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact flat_one
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (F i)]; exact j_cocycle_multiplicative p d ih (h i)
theorem integral_pow_bound (h : flat_up_to_order R K M (E ^ a) f) (k : ℕ) : flat_up_to_order R K M (E ^ ((a + 1) * k)) (f ^ k) := by
  simpa using integral_prod_bound p d (Finset.range k) fun _ => h
theorem integral_det_bound {n : ℕ} {X : Matrix (Fin n) (Fin n) A} (c : n.factorial ≤ E) (h : ∀ i j, flat_up_to_order R K M (E ^ a) (X i j)) :
    flat_up_to_order R K M (E ^ ((a + 1) * n + 1)) X.det := by
  rw [det_apply]
  refine sum_judgment_rule (fun σ _ w k => ?_) (by simpa [Fintype.card_perm] using c)
  have := integral_prod_bound p d Finset.univ (fun i => h (σ i) i) w k
  rw [Finset.card_univ, Fintype.card_fin] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul, coincidence, map_neg, ← coincidence]
    exact this.neg_2
end

theorem substitution_measure_bound_wrapper : self_referential_le_bound_2 := fun K N k => by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun W => ((2 * N + 1 + 1) * k + (2 * W + 1) + 1 + 1) * (N + 1) + 1 := ⟨_, rfl⟩
  have pa : rho_structure a := by
    rw [ha]
    repeat' first | exact .identity_is_polynomial_growth | exact .const _ | apply rho_structure.add | apply rho_structure.mul
  obtain ⟨c, hc⟩ : rho_structure fun W => (2 * W + (W + (N + 1).factorial)) * (1 + (a W + (a W + 1) * (k - 1) + 1) + 1) := by
    repeat' first | exact pa | exact .identity_is_polynomial_growth | exact .const _ | apply rho_structure.add | apply rho_structure.mul
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H s h => ?_⟩
  obtain ⟨D, zero_pos_def, D1, hD⟩ := integrality_bound_existence h
  obtain ⟨E, p, e1, d, e2, g_inverse_lipschitz⟩ : ∃ E, 0 < E ∧ D ∣ E ^ 1 ∧ 2 ^ (M + 1) ∣ E ∧ (N + 1).factorial ≤ E ∧
      E ≤ 2 ^ (2 * (M + H + 2) + (M + H + 2 + (N + 1).factorial)) :=
    ⟨D * (2 ^ (M + 1) * (N + 1).factorial), by positivity, by rw [pow_one]; exact dvd_mul_right _ _,
      (dvd_mul_right _ _).mul_left _, (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ zero_pos_def), by
      rw [pow_add 2 (2 * _), pow_add 2 (M + H + 2)]
      exact Nat.mul_le_mul (D1.trans (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) Nat.lt_two_pow_self.le)⟩
  replace hD := fun a m => (hD a m).up e1 (pow_pos p 1)
  have d' := (pow_dvd_pow 2 M.le_succ).trans d
  have f1 : ∀ i, flat_up_to_order R K (M + 1) (E ^ 1) (φ i) := fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩)
  have t1 := fun g i j => hD (T g i j) (.inr (.inr ⟨g, i, j, rfl⟩))
  have ideal_map_preservation : ∀ F : Fin (N + 1) → A, (∀ i, flat_up_to_order R K (M + 1) (E ^ ((2 * N + 1 + 1) * k + (2 * (M + H + 2) + 1) + 1)) (F i)) →
      flat_up_to_order R K M (E ^ a (M + H + 2)) (R.ideal_map_preservation F).det := fun F h => by
    rw [ha]
    refine integral_det_bound p d' e2 fun i j => ?_
    cases j using Fin.cases
    exacts [(h i).lo M.le_succ, (h i).shift_deriv _]
  refine integral_set_from_bound (pow_pos p _) ((Nat.pow_le_pow_left g_inverse_lipschitz _).trans ((pow_mul _ _ _).symm.trans_le
    (Nat.pow_le_pow_right two_pos (hc _ (by omega))))) ?_
  rintro _ (⟨i, w, l, rfl⟩ | ⟨⟨g, I, i, j⟩, w, l, rfl⟩)
  · exact (f1 i w (l.trans M.le_succ)).le p (by omega)
  beta_reduce
  rw [Algebra.smul_def]
  refine j_cocycle_multiplicative p d' (flat_algebra_map_schmidt_subspace_flat_order (hD z (.inr (.inl rfl)))) (j_cocycle_multiplicative p d' (ideal_map_preservation _ fun i' => ?_)
    (integral_pow_bound p d' (ideal_map_preservation _ fun i => (f1 _).le p (by omega)) _)) w l
  rw [Function.update_apply]
  split_ifs
  · rw [Algebra.smul_def, map_pow, RingHom.map_det]
    exact j_cocycle_multiplicative p d (integral_pow_bound p d (integral_det_bound p d ((Nat.factorial_le N.le_succ).trans e2) fun i j => flat_algebra_map_schmidt_subspace_flat_order (t1 g i j)) k)
      fun w l => (integral_composition_bound (s g) (fun i j => by simpa only [pow_one] using t1 g i j) (N.le_succ.trans ((Nat.self_le_factorial _).trans e2)) w
        (by simpa only [pow_one] using (f1 j).lo l)).le p (by omega)
  · exact (f1 _).le p (by omega)

end almost_complex_lattice_automorphic.transcendence_flatness_framework.rho_structure
