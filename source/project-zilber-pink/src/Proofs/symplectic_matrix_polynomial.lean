import Proofs.quadratic_form_adjoints
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
open Matrix Finset

section
variable {F n : Type} [CommRing F] [Fintype n] [DecidableEq n] {d : ℕ} {G c u : Matrix n n F}
def list_to_fin_function (c : Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F := of fun k l => ((-c) ^ k.1 * c ^ l.1).trace
def main_hypotheses_bundle_automorphic_transfer_framework_2 (c : Matrix n n F) (k : ℕ) : Matrix n n F := if Odd k then c ^ k else 0
theorem odd_power_conjugation_symmetry (a : adjoint_pair_integral_symplectic_embedding G c (-c)) (k : ℕ) : adjoint_pair_integral_symplectic_embedding G (main_hypotheses_bundle_automorphic_transfer_framework_2 c k) (-main_hypotheses_bundle_automorphic_transfer_framework_2 c k) := by
  unfold main_hypotheses_bundle_automorphic_transfer_framework_2
  split_ifs with h
  exacts [h.neg_pow c ▸ a.pow k, by simp [adjoint_pair_integral_symplectic_embedding]]
theorem commute_odd_power_matrix (e : Commute u c) (k : ℕ) : Commute u (main_hypotheses_bundle_automorphic_transfer_framework_2 c k) := by
  unfold main_hypotheses_bundle_automorphic_transfer_framework_2
  split_ifs
  exacts [e.pow_right k, Commute.zero_right u]
end
variable {d : ℕ} [NeZero d] {G c u D M M' : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
def permutation_coding_structure (c : Matrix (Fin d) (Fin d) ℝ) : Prop := ∀ k : Fin d, c ^ k.1 *ᵥ Pi.single 0 1 = Pi.single k 1
def ev (c : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := ∑ k, x k • c ^ k.1
omit [NeZero d] in
theorem commute_matrix_polynomial_eval (e : Commute D c) (x : Fin d → ℝ) : Commute D (ev c x) := Commute.sum_right _ _ _ fun k _ => (e.pow_right _).smul_right _
omit [NeZero d] in
theorem ev_neg_commutes_with_ev (a : adjoint_pair_integral_symplectic_embedding G c (-c)) (x : Fin d → ℝ) : adjoint_pair_integral_symplectic_embedding G (ev c x) (ev (-c) x) := adjoint_pair_integral_symplectic_embedding.height_sum_le_bounded_arithmetic_instances_3 fun k => (a.pow k).smul _
omit [NeZero d] in
theorem dot_product_ev_trace_identity (x y : Fin d → ℝ) : x ⬝ᵥ list_to_fin_function c *ᵥ y = (ev (-c) x * ev c y).trace := by
  rw [ev, ev, Finset.sum_mul_sum]
  simp only [trace_sum, smul_mul_smul_comm, trace_smul, dotProduct, mulVec, list_to_fin_function, of_apply, Finset.mul_sum, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
variable (y : permutation_coding_structure c)
include y
theorem permutation_coding_structure.eval_constant_coeff (x : Fin d → ℝ) : ev c x *ᵥ Pi.single 0 1 = x := by
  rw [ev, sum_mulVec, sum_congr rfl fun k _ => by rw [smul_mulVec, y k]]
  exact (pi_eq_sum_univ' x).symm
theorem permutation_coding_structure.commute_D_recovered_from_ev (e : Commute D c) : D = ev c (D *ᵥ Pi.single 0 1) := Matrix.ext fun i l => by
  have k : ∀ D, Commute D c → D i l = (c ^ l.1 *ᵥ D *ᵥ Pi.single 0 1) i := fun D e => by
    rw [mulVec_mulVec, ← (e.pow_right _).eq, ← mulVec_mulVec, y l]; simp
  rw [k D e, k _ (commute_matrix_polynomial_eval (Commute.refl c) _).symm, y.eval_constant_coeff]
variable (h : subspace_data_structure G) (a : adjoint_pair_integral_symplectic_embedding G c (-c))
include h a
theorem permutation_coding_structure.list_to_fin_function : subspace_data_structure (list_to_fin_function c) ∧ adjoint_pair_integral_symplectic_embedding (list_to_fin_function c) c (-c) := by
  have e : ∀ x, ev c (c *ᵥ x) = c * ev c x := fun x => by
    rw [y.commute_D_recovered_from_ev ((Commute.refl c).mul_left (commute_matrix_polynomial_eval (Commute.refl c) x).symm), ← mulVec_mulVec, y.eval_constant_coeff]
  refine ⟨⟨Matrix.ext fun k l => h.gcd_succ_eq_9999 (((a.symm h.1).pow k).mul (a.pow l)), fun x z => not_le.1 fun k => z ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [← y.eval_constant_coeff x, h.integer_bounded_by_99 (ev_neg_commutes_with_ev a x) ((dot_product_ev_trace_identity x x).symm.trans_le k), zero_mulVec]
  · rw [matrix_eq_entrywise (_ * _), matrix_eq_entrywise (_ * -c), ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, neg_mulVec, mulVec_neg,
      dotProduct_neg, dot_product_ev_trace_identity, dot_product_ev_trace_identity, e, h.equiv_uniqueness (ev_neg_commutes_with_ev a _) ((e _).symm ▸ a.mul (ev_neg_commutes_with_ev a _)), mul_neg, neg_mul, trace_neg, mul_assoc]
theorem permutation_coding_structure.invertible_diagonalization (e : Commute D c) (t : ∀ k : ℕ, (c ^ k * D).trace = 0) : D = 0 :=
  h.integer_bounded_by_99 (M' := ev (-c) (D *ᵥ Pi.single 0 1)) (by have := ev_neg_commutes_with_ev a (D *ᵥ Pi.single 0 1); rwa [← y.commute_D_recovered_from_ev e] at this) (by
    rw [ev, Finset.sum_mul, trace_sum, sum_eq_zero fun k _ => by
      rw [← neg_one_smul ℝ c, smul_pow, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul, t, smul_zero, smul_zero]])
theorem permutation_coding_structure.z_in_odd_power_span (e : Commute u c) (s : u * u = -1) : adjoint_pair_integral_symplectic_embedding G u (-u) ∧ ∃ x : Fin d → ℝ, u = ∑ k, x k • main_hypotheses_bundle_automorphic_transfer_framework_2 c k := by
  obtain ⟨x, rfl⟩ : ∃ x, u = ev c x := ⟨_, y.commute_D_recovered_from_ev e⟩
  have o := h.z_in_odd_power_span (ev_neg_commutes_with_ev a x) (commute_matrix_polynomial_eval e.neg_right x).symm s
  refine ⟨o ▸ ev_neg_commutes_with_ev a x, x, smul_right_injective _ (two_ne_zero' ℝ) ?_⟩
  show (2 : ℝ) • _ = (2 : ℝ) • _
  rw [two_smul, ← sub_neg_eq_add, ← o, ev, ev, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold main_hypotheses_bundle_automorphic_transfer_framework_2
  split_ifs with i
  · rw [i.neg_pow]; module
  · rw [(Nat.not_odd_iff_even.1 i).neg_pow]; simp
variable (T1 : 1 ≤ T) (t : -(c * c).trace ≤ T)
include T1 t
omit [NeZero d] y in
theorem op_fixes_pow (k : Fin d) : growth_bound_structure G (c ^ k.1) (T ^ d) :=
  (((h.has_transition a).2.mono h (by rwa [neg_mul, trace_neg])).pow (by linarith) k).mono h (pow_le_pow_right₀ T1 k.2.le)
omit [NeZero d] y in
theorem basis_vector_has_property_G (k : Fin d) : growth_bound_structure G (main_hypotheses_bundle_automorphic_transfer_framework_2 c k) (T ^ d) := by
  unfold main_hypotheses_bundle_automorphic_transfer_framework_2
  split_ifs
  exacts [op_fixes_pow h a T1 t k, fun x => by simpa [q] using mul_nonneg (by positivity) (h.q_nonneg x)]
theorem permutation_coding_structure.matrix_eq_entrywise {E s : ℝ} (o : growth_bound_structure G M s) (s0 : 0 ≤ s) (l : G 0 0 ≤ E) (i j : Fin d) : |(G * M) i j| ≤ (1 + s) * (T ^ d * E) := by
  have : ∀ k, G k k ≤ T ^ d * E := fun k => by
    have := op_fixes_pow h a T1 t k (Pi.single 0 1)
    rw [y k, q, q, ← integral_symplectic_embedding.matrix_eq_entrywise, ← integral_symplectic_embedding.matrix_eq_entrywise] at this
    exact this.trans (by gcongr)
  nlinarith [h.matrix_eq_entrywise o i j, this i, this j]
theorem permutation_coding_structure.bounded_height_from_chain (iterated_tower_bounds : 2 ≤ T) (formal_derivative_coeffwise : d ≤ T) (e : Commute u c) (s : u * u = -1) : ∃ z : Fin d → ℤ,
    subspace_data_structure (-(integral_symplectic_embedding.list_to_fin_function c * (∑ k, (z k : ℝ) • main_hypotheses_bundle_automorphic_transfer_framework_2 c k) * u)) ∧ ∀ i j, |(integral_symplectic_embedding.list_to_fin_function c * ∑ k, (z k : ℝ) • main_hypotheses_bundle_automorphic_transfer_framework_2 c k) i j| ≤ (T ^ d) ^ 7 := by
  obtain ⟨h, a⟩ := y.list_to_fin_function h a
  obtain ⟨o, x, hx⟩ := y.z_in_odd_power_span h a e s
  have l : T ≤ T ^ d := le_self_pow₀ T1 (NeZero.ne d)
  have b := basis_vector_has_property_G h a T1 t
  have g := fun {M s} o s0 => y.matrix_eq_entrywise (M := M) (s := s) h a T1 t o s0 ((by simp [integral_symplectic_embedding.list_to_fin_function] : _ = (d : ℝ)).trans_le (formal_derivative_coeffwise.trans l))
  generalize T ^ d = E at l b g
  generalize integral_symplectic_embedding.list_to_fin_function c = G at *
  have E2 := iterated_tower_bounds.trans l
  have f : ∑ k, (⌊E ^ 3 * x k⌋ : ℝ) • main_hypotheses_bundle_automorphic_transfer_framework_2 c k = E ^ 3 • u - ∑ k, Int.fract (E ^ 3 * x k) • main_hypotheses_bundle_automorphic_transfer_framework_2 c k := by
    rw [hx, smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [smul_smul, ← sub_smul, Int.self_sub_fract]
  have submatrix_2 : ∀ (w : Fin d → ℝ) B, (∀ k, |w k| ≤ B) → |∑ k, Int.fract (E ^ 3 * x k) * w k| ≤ E * B := fun w B k =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun i _ => by
      rw [abs_mul, Int.abs_fract]; exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (k i)).trans (by
        simpa using mul_le_mul_of_nonneg_right (formal_derivative_coeffwise.trans l) ((abs_nonneg _).trans (k 0))))
  refine ⟨fun k => ⌊E ^ 3 * x k⌋, ⟨?_, fun v z => ?_⟩, fun i j => ?_⟩
  · have := (adjoint_pair_integral_symplectic_embedding.height_sum_le_bounded_arithmetic_instances_3 fun k : Fin d => (odd_power_conjugation_symmetry a k).smul (⌊E ^ 3 * x k⌋ : ℝ)).mul o
    rw [transpose_neg, mul_assoc, transpose_mul G, h.1, this, ← (Commute.sum_right _ _ _ fun (k : Fin d) _ => (commute_odd_power_matrix e k).smul_right _).eq]
    simp
  · have := submatrix_2 (fun k => v ⬝ᵥ (G * (main_hypotheses_bundle_automorphic_transfer_framework_2 c k * u)) *ᵥ v) ((1 + E) * q G v) fun k => by
      rw [← mulVec_mulVec]
      exact (h.abs_bound _ _).trans (by linarith [(b k).mul (subspace_data_structure.lift_map_ring_equiv_compat o s) (by linarith) v])
    have p := h.2 v z
    simp only [f, q, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, s, neg_sub, sub_mulVec,
      sum_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_neg, mul_one, neg_mulVec,
      dotProduct_neg, smul_neg] at this p ⊢
    nlinarith [(abs_le.1 this).1, mul_pos p (by nlinarith [mul_pos (by linarith : 0 < E) (by nlinarith : 0 < E * E - (1 + E))] :
      0 < E ^ 3 - E * (1 + E))]
  · have := submatrix_2 (fun k => (G * main_hypotheses_bundle_automorphic_transfer_framework_2 c k) i j) _ fun k => g (b k) (by linarith) i j
    have p := g (subspace_data_structure.lift_map_ring_equiv_compat o s) zero_le_one i j
    simp only [f, mul_sub, Finset.mul_sum, mul_smul_comm, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ E ^ 3)]
    calc _ ≤ E ^ 3 * ((1 + 1) * (E * E)) + E * ((E * E + E * E) * (E * E)) := by gcongr; exact this.trans (by gcongr <;> nlinarith)
      _ = 2 * 2 * E ^ 5 := by ring
      _ ≤ E * E * E ^ 5 := by gcongr
      _ = _ := by ring
end almost_complex_lattice_automorphic.descent_approximation_framework.integral_symplectic_embedding
