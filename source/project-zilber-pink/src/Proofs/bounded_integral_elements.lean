import Proofs.bounded_degree_measure
import Proofs.fast_growing_bounds_algebraic
import Proofs.integral_element_degree_bound
import Proofs.matrix_det_nullspace
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.conjecture_hypothesis_coercions
open Matrix
structure bounded_integral_element_conjecture_hypothesis_coercions (B : ℝ) (d : ℂ) : Prop where
  int : IsIntegral ℤ d
  le : ∀ σ : ℂ ≃+* ℂ, ‖σ d‖ ≤ Real.exp B
  deg : d = 0 ∨ cyclic_vector_property_cartan_subalgebra_spectral (Real.exp B - 1) d
def nonvanishing_up_to_scalar {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (s * x i)
def null_space_span_bound_patching_and_fixed_points : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, bounded_integral_element_conjecture_hypothesis_coercions B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions (ρ * (B + ρ)) (v j)}
theorem ext : algebra_extension_step := automorphism_property_from_embedding_extension fun L c => (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main L c).1
variable {B B' : ℝ} {x y : ℂ} {n : ℕ}
theorem bounded_integral_element_conjecture_hypothesis_coercions.exists_witness_bounded_search_witness (h : bounded_integral_element_conjecture_hypothesis_coercions B x) : W.bounded_integral_element_conjecture_hypothesis_coercions B x := ⟨h.1, h.2⟩
theorem le_exp_sub_one (B : ℝ) : B ≤ Real.exp B - 1 := by linarith [Real.add_one_le_exp B]
theorem exists_weight_one (b : 0 ≤ B) (b' : 0 ≤ B') : Real.exp B - 1 + (Real.exp B' - 1) ≤ Real.exp (B + B') - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_nonneg (b.trans (le_exp_sub_one B)) (b'.trans (le_exp_sub_one B'))]
theorem nat_mul_exp_sub_one_le (b : 0 ≤ B) (b' : 0 ≤ B') (l : n ≤ Real.exp B') : n * (Real.exp B - 1) ≤ Real.exp (B' + B) - 1 := by
  rw [Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right l (b.trans (le_exp_sub_one B)), le_exp_sub_one B']
theorem bounded_integral_element_conjecture_hypothesis_coercions.q_nonneg (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (x0 : x ≠ 0) : 0 ≤ B := (h.3.resolve_left x0).elim fun _ a => Real.one_le_exp_iff.1 (sub_nonneg.1 a.1.q_nonneg)
theorem bounded_integral_element_conjecture_hypothesis_coercions.digit_weighted_with_piecewise_gamma (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (b : 0 ≤ B) : cyclic_vector_property_cartan_subalgebra_spectral (Real.exp B - 1) x :=
  h.3.elim (fun e => ⟨⊥, zero_has_bounded_measure.mono (b.trans (le_exp_sub_one B)), e ▸ zero_mem _⟩) id
theorem bounded_integral_element_conjecture_hypothesis_coercions.of_exists_and_bound {K} {t : ℝ} (h : W.bounded_integral_element_conjecture_hypothesis_coercions B x) (k : field_containment_structure t K) (m : x ∈ K) (l : t ≤ Real.exp B - 1) : bounded_integral_element_conjecture_hypothesis_coercions B x := ⟨h.1, h.2, .inr ⟨K, k.mono l, m⟩⟩
theorem finite_set_bounded_integral_element_module {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i ∈ s, bounded_integral_element_conjecture_hypothesis_coercions B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (l : s.card ≤ Real.exp B') :
    ∃ K, field_containment_structure (Real.exp (B' + B) - 1) K ∧ ∀ i ∈ s, f i ∈ K :=
  (finite_sum_bounded_measure s fun i m => (h i m).digit_weighted_with_piecewise_gamma b).imp fun _ a => ⟨a.1.mono (nat_mul_exp_sub_one_le b b' l), a.2⟩
namespace P
theorem mono (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (hB : B ≤ B') : bounded_integral_element_conjecture_hypothesis_coercions B' x :=
  ⟨h.1, (W.matrix_determinant_and_nullspace.mono h.exists_witness_bounded_search_witness hB).2, h.3.imp_right (·.mono (sub_le_sub_right (Real.exp_le_exp.2 hB) 1))⟩
theorem integrable_zero_2 : bounded_integral_element_conjecture_hypothesis_coercions B 0 := ⟨isIntegral_zero, W.matrix_determinant_and_nullspace.integrable_zero_2.2, .inl rfl⟩
theorem one_2 : bounded_integral_element_conjecture_hypothesis_coercions 0 1 := .of_exists_and_bound W.matrix_determinant_and_nullspace.one_2 zero_has_bounded_measure (one_mem _) (le_exp_sub_one 0)
theorem mul (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (h' : bounded_integral_element_conjecture_hypothesis_coercions B' y) : bounded_integral_element_conjecture_hypothesis_coercions (B + B') (x * y) := ⟨h.1.mul h'.1, (W.matrix_determinant_and_nullspace.mul h.exists_witness_bounded_search_witness h'.exists_witness_bounded_search_witness).2, or_iff_not_imp_left.2 fun z =>
  have a := h.q_nonneg (left_ne_zero_of_mul z)
  have b := h'.q_nonneg (right_ne_zero_of_mul z)
  ((h.digit_weighted_with_piecewise_gamma a).iterate_R_ge_two (h'.digit_weighted_with_piecewise_gamma b) fun _ => mul_mem).mono (exists_weight_one a b)⟩
theorem pow (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (n : ℕ) : bounded_integral_element_conjecture_hypothesis_coercions (n * B) (x ^ n) := by
  induction n with
  | zero => simpa using one_2
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_one_mul]; exact mul ih h
theorem int (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : bounded_integral_element_conjecture_hypothesis_coercions B n := by
  obtain rfl | z := eq_or_ne n 0
  · simpa using integrable_zero_2
  exact .of_exists_and_bound ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩ zero_has_bounded_measure (intCast_mem _ n)
    (sub_nonneg.2 (le_trans (by exact_mod_cast Int.one_le_abs z) h))
theorem prop_to_sign (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (q : ℕ) : bounded_integral_element_conjecture_hypothesis_coercions B ((-1) ^ q * x) := by
  simpa using mul (int (B := 0) ((-1) ^ q) (by simp)) h
theorem height_prod_le {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, bounded_integral_element_conjecture_hypothesis_coercions (b i) (f i)) :
    bounded_integral_element_conjecture_hypothesis_coercions (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem linear_combination_of_evaluations {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, bounded_integral_element_conjecture_hypothesis_coercions B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : bounded_integral_element_conjecture_hypothesis_coercions (B' + B) (∑ i ∈ s, c i * f i) := by
  classical
  by_cases z : ∑ i ∈ s, c i * f i = 0
  · rw [z]; exact integrable_zero_2
  obtain ⟨i, m, a⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have l : ((s.filter (c · ≠ 0)).card : ℝ) ≤ Real.exp B' := le_trans (by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with e
    exacts [by exact_mod_cast Int.one_le_abs e, by simp]) hc
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse⟩ := finite_set_bounded_integral_element_module _ (fun j m => h j (Finset.mem_filter.1 m).1) ((h i m).q_nonneg (right_ne_zero_of_mul a))
    (Real.one_le_exp_iff.1 (le_trans (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2
      ⟨m, Int.cast_ne_zero.1 (left_ne_zero_of_mul a)⟩⟩)) l)) l
  refine .of_exists_and_bound (W.matrix_determinant_and_nullspace.linear_combination_of_evaluations s c f (fun i m => (h i m).exists_witness_bounded_search_witness) hc) matrix_right_inverse (sum_mem fun j m => ?_) le_rfl
  by_cases e : c j = 0
  · rw [e, Int.cast_zero, zero_mul]; exact zero_mem _
  · exact mul_mem (intCast_mem _ _) (matrix_left_inverse j (Finset.mem_filter.2 ⟨m, e⟩))
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, bounded_integral_element_conjecture_hypothesis_coercions B (M i j)) : bounded_integral_element_conjecture_hypothesis_coercions (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (linear_combination_of_evaluations (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => height_prod_le Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem null_space_span_bound_bounded_integral_element : null_space_span_bound_patching_and_fixed_points := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := W.matrix_determinant_and_nullspace.det_divides_d_power_n a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact integrable_zero_2
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (prop_to_sign (det _ fun p q => ha _ _) q) (by gcongr)
theorem star (h : bounded_integral_element_conjecture_hypothesis_coercions B x) : bounded_integral_element_conjecture_hypothesis_coercions B (star x) := ⟨h.1.map (starRingEnd ℂ).toIntAlgHom, fun σ => h.2 ((starRingAut (R := ℂ)).trans σ),
  h.3.imp (fun e => by simp [e]) (·.map starRingAut)⟩
theorem support_power_descends (hn : 0 < n) (hB : 0 ≤ B) (h : bounded_integral_element_conjecture_hypothesis_coercions B (x ^ n)) : bounded_integral_element_conjecture_hypothesis_coercions (B + n) x := ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact (le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))).trans
      (Real.exp_le_exp.2 (le_add_of_nonneg_right n.cast_nonneg)),
  .inr (((h.digit_weighted_with_piecewise_gamma hB).support_power_descends hn (y := Real.exp n - 1) (by linarith [le_exp_sub_one n, le_exp_sub_one (Real.exp n - 1)])).mono (exists_weight_one hB n.cast_nonneg))⟩
theorem root_of_unity_height_bounded_integral_element (hn : 0 < n) (h : x ^ n = 1) : bounded_integral_element_conjecture_hypothesis_coercions n x := by simpa using support_power_descends hn le_rfl (h ▸ one_2)
theorem degree_2 {K : IntermediateField ℚ ℂ} [i : FiniteDimensional ℚ K] (h : W.bounded_integral_element_conjecture_hypothesis_coercions B x) (m : x ∈ K) (l : Module.finrank ℚ K ≤ Real.exp B) :
    bounded_integral_element_conjecture_hypothesis_coercions B x := .of_exists_and_bound h ⟨i, l⟩ m (le_exp_sub_one B)
theorem jet_universe_contains_special_set {ι : Type} [Fintype ι] {f : ι → ℂ} {t : ℝ} (h : W.bounded_integral_element_conjecture_hypothesis_coercions (t + B + B') x) (a : ∀ i, bounded_integral_element_conjecture_hypothesis_coercions B (f i)) (b : 0 ≤ B) (b' : 0 ≤ B') (t0 : 0 ≤ t)
    (l : Fintype.card ι ≤ Real.exp t) (T : Finset ℂ) (c : T.card ≤ Real.exp B') (o : ∀ σ : ℂ ≃+* ℂ, (∀ i, σ (f i) = f i) → σ x ∈ T) :
    bounded_integral_element_conjecture_hypothesis_coercions (t + B + B') x := by
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse⟩ := finite_set_bounded_integral_element_module Finset.univ (fun i _ => a i) b t0 l
  obtain ⟨L, l1, -, choice_q_H_pi_bound⟩ := matrix_right_inverse.jet_universe_contains_special_set ext h.1.tower_top T c fun σ e => o σ fun i => e _ (matrix_left_inverse i (Finset.mem_univ i))
  exact .of_exists_and_bound h l1 choice_q_H_pi_bound (le_trans (add_le_add le_rfl (le_exp_sub_one _)) (exists_weight_one (add_nonneg t0 b) b'))
theorem property_z_monotone_in_R (h : bounded_integral_element_conjecture_hypothesis_coercions B x) (l : B ≤ n) : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 1 n) x := by
  have e : ∀ k : ℕ, Real.exp k ≤ 2 ^ (2 * k) := fun k => by
    rw [← Real.exp_one_pow, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  obtain ⟨P, p0, p1, p2, two_pow_le_ack_three⟩ := ((mono h l).digit_weighted_with_piecewise_gamma n.cast_nonneg).poly_eval_comp ext h.1 (b := 2 * n) (n := 2 ^ (2 * 2 ^ (2 * n)))
    (fun σ => ((mono h l).2 σ).trans (e n)) (le_trans (Real.exp_le_exp.2 (show _ ≤ ((2 ^ (2 * n) : ℕ) : ℝ) by
      push_cast; linarith [e n])) (by exact_mod_cast e (2 ^ (2 * n))))
  have m := ack_mono_right 3
  have k := fast_growing_bounds_algebraic.K.seminorm_structure.ack_monotone_add 0
  have t : ∀ y, 2 ^ (2 * y) ≤ ack 3 (ack 3 y) := fun y => (k _).1.trans (m ((Nat.le_add_right _ 3).trans (k y).2))
  have a : 2 ^ (2 * 2 ^ (2 * n)) ≤ (ack 3)^[4] n := (t _).trans (m (m (t n)))
  have b : 2 * n ≤ 2 ^ (2 * 2 ^ (2 * n)) := Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans Nat.lt_two_pow_self.le)
  have c : 2 ^ ((2 * n + 1) * 2 ^ (2 * 2 ^ (2 * n))) ≤ fast_growing_bounds_algebraic.A 1 n := ((k _).1.trans (m (le_trans (by
    have := Nat.mul_le_mul (Nat.add_le_add_right (b.trans a) 1) a
    omega) (fast_growing_bounds_algebraic.K.seminorm_structure.ackermann_double_iteration_bound 0 ((ack 3)^[4] n))))).trans ((fast_growing_bounds_algebraic.K.seminorm_structure.iterate_le_g_r 3 7 n).trans ((ack_mono_right 4 (le_trans (le_trans
      (by omega) (k (n + 1 + 1)).2) ((ack_succ_right_le_ack_succ_left 3 (n + 1)).trans (ack_succ_right_le_ack_succ_left 4 n)))).trans
        ((ack_succ_succ 4 n).ge.trans (ack_succ_right_le_ack_succ_left 5 n))))
  exact ⟨P, p0, p1.trans (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans Nat.lt_two_pow_self.le).trans c),
    fun j => (p2 j).trans (by exact_mod_cast c), two_pow_le_ack_three⟩
end P

end almost_complex_lattice_automorphic.conjecture_hypothesis_coercions
