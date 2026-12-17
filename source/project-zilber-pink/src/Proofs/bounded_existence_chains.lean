import Proofs.bounded_witness_structure
import Proofs.big_o_asymptotic_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.H
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H gl_scaling_invariance Matrix
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_add_group_action_estimates entrywise_bound_neg_group_action_estimates entrywise_bound_transpose_group_action_estimates)
variable {R R' j k a : ℕ} {P : ℕ → Prop}
theorem growth_bound_by_ackermann (k x : ℕ) : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, approximation_growth_bounds.tower_succ_recurrence, pow_add]
    have h1 : 2 ^ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    omega
theorem E_one_le_A_one (k R : ℕ) : approximation_growth_bounds.E k R ≤ A k R := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [approximation_growth_bounds.E_succ_eq, tower_law_A]
    refine (growth_bound_by_ackermann _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans
      (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem Q_holds_for_large_primes (h : ∃ c, c ≤ approximation_growth_bounds.E j R ∧ P c) : ∃ c ≤ A j R, P c := h.imp fun _ h => ⟨h.1.trans (E_one_le_A_one j R), h.2⟩
theorem height_one_inv_le_two (h : ∃ c ≤ R, P c) (e : R ≤ R') : ∃ c ≤ R', P c := h.imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem poly_eval_comp {K : ℝ} (h : K ≤ a) (k : ℕ) (B : ℝ) (b : 2 ≤ B) : K * B ^ k ≤ B ^ (a + k) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two b a)))
    (by positivity)
theorem h_structure.up {D : data_bundle_almost_complex_lattice_automorphic} (h : h_structure D R) (e : R ≤ R') : h_structure D R' :=
  have c : (R : ℝ) ≤ R' := Nat.cast_le.2 e
  ⟨h.tower_one_lower_bound.trans e, ⟨h.sz.1.trans e, fun i j k => (h.sz.2 i j k).trans e⟩, h.y0_in_domain_X.trans c, fun y m => (h.co y m).trans c, height_one_inv_le_two h.us e⟩
theorem separating_set_monotone {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (h : bounded_growth_height_transcendence.evaluation_set_equivalence C R) (e : R ≤ R') : bounded_growth_height_transcendence.evaluation_set_equivalence C R' := fun c₀ =>
  (h c₀).imp fun _ h => ⟨fun p m => ⟨(h.1 p m).1.trans e, fun ν => monotone_nat_index ((h.1 p m).2 ν) e⟩, h.2⟩
theorem main_hypothesis_structure_hypothesis_chains_and_bounded_existence.up {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} (h : main_hypothesis_structure_hypothesis_chains_and_bounded_existence R C ζ) (e : R ≤ R') : main_hypothesis_structure_hypothesis_chains_and_bounded_existence R' C ζ :=
  ⟨h.mk_derivative_from_leibniz.up e, h.epsilon_M, ⟨h.cast_vec_int_to_rat.1.trans e, h.cast_vec_int_to_rat.2.1.trans e, monotone_nat_index h.cast_vec_int_to_rat.2.2.1 e, separating_set_monotone h.cast_vec_int_to_rat.2.2.2 e⟩, height_one_inv_le_two h.weight_div_mul_left e, height_one_inv_le_two h.modular_form_norm_estimates e, fun c₀ =>
    (h.eqn c₀).imp fun _ h => ⟨fun f m t ρ r s => (h.1 f m t ρ r s).trans (by gcongr; exact one_le_two), h.2⟩⟩

section
variable {n c c' : ℕ} {X K : Type} [NormedField K] (w : X → ℝ → Prop) (m : X → ℝ)
def growth_bound_def (c : ℕ) (M : X → sq_matrix n K) : Prop := ∀ x B, 2 ≤ B → w x B → shift_le_out (B ^ c * |m x|) (M x)
variable {w m} {M M' : X → sq_matrix n K}
theorem growth_bound_def.of_exists_and_bound (a c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → shift_le_out (a * B ^ c * |m x|) (M x)) : growth_bound_def w m (a + c) M :=
  fun x B b p => bound_mono_real (h x B b p) (mul_le_mul_of_nonneg_right (poly_eval_comp le_rfl c B b) (abs_nonneg _))
theorem growth_bound_def.up (h : growth_bound_def w m c M) (l : c ≤ c') : growth_bound_def w m c' M := fun x B b p => bound_mono_real (h x B b p)
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem growth_bound_def.b_matrix_equality_from_gamma (h : growth_bound_def w 1 c M) (h' : growth_bound_def w m c' M') : growth_bound_def w m (n + (c + c')) fun x => M x * M' x :=
  .of_exists_and_bound n _ fun x B b p => bound_mono_real (mul_closed_in (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem growth_bound_def.r (h : growth_bound_def w m c M) (h' : growth_bound_def w 1 c' M') : growth_bound_def w m (n + (c + c')) fun x => M x * M' x :=
  .of_exists_and_bound n _ fun x B b p => bound_mono_real (mul_closed_in (h x B b p) (h' x B b p)) (le_of_eq (by rw [Pi.one_apply, abs_one, Fintype.card_fin]; ring))
theorem growth_bound_def.add (h : growth_bound_def w m c M) (k : growth_bound_def w m c' M') : growth_bound_def w m (2 + (c + c')) fun x => M x + M' x :=
  .of_exists_and_bound 2 _ fun x B b p => bound_mono_real (entrywise_bound_add_group_action_estimates (h.up (Nat.le_add_right c c') x B b p) (k.up (Nat.le_add_left c' c) x B b p))
    (le_of_eq (by push_cast; ring))
theorem growth_bound_def.neg_2 (h : growth_bound_def w m c M) : growth_bound_def w m c fun x => -M x := fun x B b p => entrywise_bound_neg_group_action_estimates (h x B b p)
theorem growth_bound_def.transpose_2 (h : growth_bound_def w m c M) : growth_bound_def w m c fun x => (M x)ᵀ := fun x B b p => entrywise_bound_transpose_group_action_estimates (h x B b p)
theorem growth_bound_def.sub_2 (h : growth_bound_def w m c M) (k : growth_bound_def w m c' M') : growth_bound_def w m (2 + (c + c')) fun x => M x - M' x := by
  simpa only [sub_eq_add_neg] using h.add k.neg_2
theorem growth_bound_def.smul (r : K) (s : ‖r‖ ≤ a) (h : growth_bound_def w m c M) : growth_bound_def w m (a + c) fun x => r • M x := .of_exists_and_bound a c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul s (h x B b p i j) (norm_nonneg _) a.cast_nonneg).trans_eq (mul_assoc _ _ _).symm)
theorem growth_bound_def.const {C : sq_matrix n K} (h : shift_le_out a C) : growth_bound_def w 1 (a + 0) fun _ => C := .of_exists_and_bound a 0 fun _ _ _ _ i j => (h i j).trans_eq (by simp)
theorem growth_bound_def.one_2 : growth_bound_def w 1 0 fun _ => (1 : sq_matrix n K) := fun _ _ _ _ i j => by
  change ‖(1 : sq_matrix n K) i j‖ ≤ _
  rw [one_apply]; split_ifs <;> simp
theorem growth_bound_def.projection_2 (h : ∀ x B, w x B → shift_le_out B (M x)) : growth_bound_def w 1 1 M := fun x B _ p => bound_mono_real (h x B p) (by simp)
theorem growth_bound_def.wt (h : ∀ x B, w x B → shift_le_out (m x) (M x)) : growth_bound_def w m 0 M :=
  fun x B _ p => bound_mono_real (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)
theorem growth_bound_def.val_adjugate {D : data_bundle_almost_complex_lattice_automorphic} (s : gl_scaling_invariance.spectral_gap_data D R) {v : X → vec_2 D.n K} (a : ℕ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ a * B) :
    growth_bound_def w 1 (D.n * (a * R) + 1) fun x => ad D.L K (v x) := by
  have hC : ∀ i j k, ‖(D.L.c i j k : K)‖ ≤ R := fun i j k => by
    have : ‖(D.L.c i j k : K)‖ ≤ (D.L.c i j k).natAbs := by
      rw [← mul_one (D.L.c i j k : K), ← zsmul_eq_mul]
      refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
      rw [norm_one, mul_one, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    exact this.trans (Nat.cast_le.2 (s.2 i j k))
  refine .of_exists_and_bound _ 1 fun x B b p i j => ?_
  rw [almost_complex_lattice_automorphic.ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * B * R) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC l i j) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  push_cast
  ring
end
end fast_growing_bounds_algebraic.H
