module
public import Proofs.bounded_height_lift
public import Proofs.vandermonde_power_basis

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

namespace bounded_coefficient_subrings

section Ring
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)

private def unit_ball_subring_bounded_coefficient_subrings : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    rw [map_mul]
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AbsoluteValue.map_neg] using ha

private def bounded_coefficient_polynomials : Subring F[X] := (mapRingHom (unit_ball_subring_bounded_coefficient_subrings w hw).subtype).range

private lemma mem_bounded_coefficient_iff {p : F[X]} : p ∈ bounded_coefficient_polynomials w hw ↔ ∀ n, w (p.coeff n) ≤ 1 := by
  rw [bounded_coefficient_polynomials, mem_map_range, Subring.range_subtype]
  rfl

private lemma derivative_preserves_bounded_coefficients {p : F[X]} (hp : p ∈ bounded_coefficient_polynomials w hw) : derivative p ∈ bounded_coefficient_polynomials w hw := by
  rw [mem_bounded_coefficient_iff] at *
  intro n
  rw [coeff_derivative]
  exact (unit_ball_subring_bounded_coefficient_subrings w hw).mul_mem (hp _)
    ((unit_ball_subring_bounded_coefficient_subrings w hw).add_mem (natCast_mem (unit_ball_subring_bounded_coefficient_subrings w hw) n) (unit_ball_subring_bounded_coefficient_subrings w hw).one_mem)

private lemma const_coeff_in_valuation_set {a : F} (ha : w a ≤ 1) : C a ∈ bounded_coefficient_polynomials w hw := by
  rw [mem_bounded_coefficient_iff]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma holds_for_eval_mem {p : F[X]} (hp : p ∈ bounded_coefficient_polynomials w hw) {c : F} (hc : w c ≤ 1) :
    w (p.eval c) ≤ 1 := by
  obtain ⟨p', rfl⟩ := hp
  have e : (mapRingHom (unit_ball_subring_bounded_coefficient_subrings w hw).subtype p').eval c =
      (unit_ball_subring_bounded_coefficient_subrings w hw).subtype (p'.eval ⟨c, hc⟩) := by
    rw [coe_mapRingHom, eval_map, ← eval₂_hom]
    rfl
  rw [e]
  exact (p'.eval ⟨c, hc⟩).2

private lemma det_adjugate_bounded_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    (hM : ∀ i j, M i j ∈ bounded_coefficient_polynomials w hw) :
    M.det ∈ bounded_coefficient_polynomials w hw ∧ ∀ i j, M.adjugate i j ∈ bounded_coefficient_polynomials w hw := by
  choose M' hM' using hM
  have e : M = (mapRingHom (unit_ball_subring_bounded_coefficient_subrings w hw).subtype).mapMatrix (Matrix.of M') := by
    ext i j : 1
    exact (hM' i j).symm
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, ← e]
  · rw [e, ← RingHom.map_adjugate]
    rfl

variable (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

private lemma taylor_coefficient_bounded (hT : ∀ l l' a, T l l' a ∈ bounded_coefficient_polynomials w hw)
    (hm : w ((m + 1 : F))⁻¹ ≤ 1) (l : Fin (m + 1)) (k : ℕ) (a : Fin (m + 1)) :
    iterated_derivative_coefficient m T l k a ∈ bounded_coefficient_polynomials w hw := by
  have hC := const_coeff_in_valuation_set w hw hm
  obtain ⟨det_bound_divisibility, hadj⟩ := det_adjugate_bounded_matrix w hw (matrix_from_bilinear_form m T) fun i j => hT i j 0
  have h_matrix_identity_2 : ∀ l a, inverse_vandermonde_matrix m T l a ∈ bounded_coefficient_polynomials w hw := fun l a => by
    simp only [inverse_vandermonde_matrix, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact (bounded_coefficient_polynomials w hw).mul_mem hC (hadj _ _)
  have hderiv : ∀ l a, derivative_table_times_adjugate m T l a ∈ bounded_coefficient_polynomials w hw := fun l a => by
    simp only [derivative_table_times_adjugate, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    refine (bounded_coefficient_polynomials w hw).mul_mem hC (Subring.sum_mem _ fun j _ => (bounded_coefficient_polynomials w hw).mul_mem
      (Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ =>
        (bounded_coefficient_polynomials w hw).mul_mem (derivative_preserves_bounded_coefficients w hw (hT _ _ _)) (hT _ _ _)) (hadj _ _))
  induction k generalizing a with
  | zero => exact h_matrix_identity_2 l a
  | succ k ih =>
    simp only [iterated_derivative_coefficient]
    refine (bounded_coefficient_polynomials w hw).add_mem ((bounded_coefficient_polynomials w hw).sub_mem
      ((bounded_coefficient_polynomials w hw).mul_mem (derivative_preserves_bounded_coefficients w hw (ih a)) det_bound_divisibility)
      ((bounded_coefficient_polynomials w hw).mul_mem ((bounded_coefficient_polynomials w hw).mul_mem (natCast_mem (bounded_coefficient_polynomials w hw) _) (ih a))
        (derivative_preserves_bounded_coefficients w hw det_bound_divisibility)))
      (Subring.sum_mem _ fun b _ => (bounded_coefficient_polynomials w hw).mul_mem (ih b) (hderiv b a))

end Ring


section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valuation_ring_homomorphism_properties (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, valuation_apply_x O (x + y) = valuation_apply_x O x + valuation_apply_x O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, valuation_apply_x O (x * y) = valuation_apply_x O x * valuation_apply_x O y) ∧
    ∀ c : F, valuation_apply_x O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

variable (w : AbsoluteValue F ℝ) (𝓑 : witt_polynomial_data F K) (O : upper_range_set F K)

private def all_derivatives_bounded (f : K) : Prop := ∀ n : ℕ, 𝓑.D^[n] f ∈ O.1 ∧ w (valuation_apply_x O (𝓑.D^[n] f)) ≤ 1

variable {w 𝓑 O}

omit [NumberField F] in
private lemma all_derivatives_bounded.realized_L_right_derivative {f : K} (hf : all_derivatives_bounded w 𝓑 O f) : all_derivatives_bounded w 𝓑 O (𝓑.D f) := fun n => by
  rw [← Function.iterate_succ_apply]
  exact hf (n + 1)

omit [NumberField F] in
private lemma all_derivatives_bounded.all_derivatives_bounded_step {f : K} (hf : f ∈ O.1) (boolean_component_weight : w (valuation_apply_x O f) ≤ 1)
    (hd : all_derivatives_bounded w 𝓑 O (𝓑.D f)) : all_derivatives_bounded w 𝓑 O f
  | 0 => ⟨hf, boolean_component_weight⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact hd n

private lemma all_derivatives_bounded.const (hV : ultrafilter_limit_field_axioms) {c : F} (hc : w c ≤ 1) :
    all_derivatives_bounded w 𝓑 O (algebraMap F K c) := by
  refine all_derivatives_bounded.all_derivatives_bounded_step (O.2.1 c) (by rwa [(valuation_ring_homomorphism_properties hV O).2.2]) fun n => ?_
  rw [Derivation.map_algebraMap, iterate_map_zero]
  refine ⟨O.1.zero_mem, ?_⟩
  rw [← (algebraMap F K).map_zero, (valuation_ring_homomorphism_properties hV O).2.2, map_zero]
  exact zero_le_one

private lemma all_derivatives_bounded.add (hV : ultrafilter_limit_field_axioms) (hw : IsNonarchimedean w) {f g : K}
    (hf : all_derivatives_bounded w 𝓑 O f) (hg : all_derivatives_bounded w 𝓑 O g) : all_derivatives_bounded w 𝓑 O (f + g) := fun n => by
  rw [iterate_map_add]
  refine ⟨add_mem (hf n).1 (hg n).1, ?_⟩
  rw [(valuation_ring_homomorphism_properties hV O).1 _ (hf n).1 _ (hg n).1]
  exact (hw _ _).trans (max_le (hf n).2 (hg n).2)

private lemma all_derivatives_bounded.mul (hV : ultrafilter_limit_field_axioms) (hw : IsNonarchimedean w) {f g : K}
    (hf : all_derivatives_bounded w 𝓑 O f) (hg : all_derivatives_bounded w 𝓑 O g) : all_derivatives_bounded w 𝓑 O (f * g) := by
  intro n
  induction n generalizing f g with
  | zero =>
    have rational_in_zmultiples_implies_zero : f ∈ O.1 ∧ w (valuation_apply_x O f) ≤ 1 := hf 0
    have hg0 : g ∈ O.1 ∧ w (valuation_apply_x O g) ≤ 1 := hg 0
    refine ⟨mul_mem rational_in_zmultiples_implies_zero.1 hg0.1, ?_⟩
    change w (valuation_apply_x O (f * g)) ≤ 1
    rw [(valuation_ring_homomorphism_properties hV O).2.1 _ rational_in_zmultiples_implies_zero.1 _ hg0.1, map_mul]
    nlinarith [rational_in_zmultiples_implies_zero.2, hg0.2, w.nonneg (valuation_apply_x O f), w.nonneg (valuation_apply_x O g)]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih hf hg.realized_L_right_derivative
    have h2 := ih hg hf.realized_L_right_derivative
    rw [iterate_map_add]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [(valuation_ring_homomorphism_properties hV O).1 _ h1.1 _ h2.1]
    exact (hw _ _).trans (max_le h1.2 h2.2)

private lemma all_derivatives_bounded.pow (hV : ultrafilter_limit_field_axioms) (hw : IsNonarchimedean w) {f : K}
    (hf : all_derivatives_bounded w 𝓑 O f) (k : ℕ) : all_derivatives_bounded w 𝓑 O (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, ← (algebraMap F K).map_one]
    exact all_derivatives_bounded.const hV (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hV hw hf

end Values

section Dual
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valuation_aeval_preservation_heights_valuations_kahler (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ valuation_apply_x O (aeval t p) = p.eval (valuation_apply_x O t) := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul, hc⟩ := valuation_ring_homomorphism_properties hV O
  have house_pow_le_pow_house : ∀ n : ℕ, t ^ n ∈ O.1 ∧ valuation_apply_x O (t ^ n) = valuation_apply_x O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, bound_add_diophantine_approximation_bounds_7 _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (house_pow_le_pow_house n).1, by rw [hmul _ ha _ (house_pow_le_pow_house n).1, hc, (house_pow_le_pow_house n).2]⟩

private theorem valuation_finset_sum_preservation_heights_valuations_kahler (hV : ultrafilter_limit_field_axioms) (O : upper_range_set F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ valuation_apply_x O (∑ i ∈ s, f i) = ∑ i ∈ s, valuation_apply_x O (f i) := by
  classical
  obtain ⟨bound_add_diophantine_approximation_bounds_7, -, hc⟩ := valuation_ring_homomorphism_properties hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [bound_add_diophantine_approximation_bounds_7 _ (hf a) _ ih.1, ih.2]⟩

private theorem valuation_iterated_derivative_formula (hV : ultrafilter_limit_field_axioms) (𝓑 : witt_polynomial_data F K) (O : upper_range_set F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_matrix_identity_2 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    valuation_apply_x O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (iterated_derivative_coefficient 𝓑.m 𝓑.table l k a).eval (valuation_apply_x O 𝓑.t) * valuation_apply_x O (𝓑.ω a)) /
        (determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := valuation_ring_homomorphism_properties hV O
  have tower_growth_result : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_matrix_identity_2 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have h_delta_in_p : ∀ n : ℕ, aeval 𝓑.t (determinant_of_matrix_form 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      valuation_apply_x O (aeval 𝓑.t (determinant_of_matrix_form 𝓑.m 𝓑.table) ^ n) =
        (determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := valuation_aeval_preservation_heights_valuations_kahler hV O ht (determinant_of_matrix_form 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have log_height_bound : ∀ a, aeval 𝓑.t (iterated_derivative_coefficient 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (valuation_aeval_preservation_heights_valuations_kahler hV O ht _).1 (hω a)
  have h := congrArg (valuation_apply_x O) (aeval_table_power_iterated_dual_expansion 𝓑 l k)
  rw [hmul _ (h_delta_in_p (k + 1)).1 _ (tower_growth_result k), (h_delta_in_p (k + 1)).2,
    (valuation_finset_sum_preservation_heights_valuations_kahler hV O Finset.univ _ log_height_bound).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (valuation_aeval_preservation_heights_valuations_kahler hV O ht _).1 _ (hω a), (valuation_aeval_preservation_heights_valuations_kahler hV O ht _).2]

theorem iterated_derivative_integral_bound_bounded_coefficient_subrings (hV : ultrafilter_limit_field_axioms) (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ) (O : upper_range_set F K)
    (hP : witt_vector_construction 𝓑 y H O) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1) (hm : w ((𝓑.m + 1 : F))⁻¹ ≤ 1)
    (h_const_apply : w (valuation_apply_x O 𝓑.t) ≤ 1) (h_tensor_bound_2 : ∀ a, w (valuation_apply_x O (𝓑.ω a)) ≤ 1)
    (h_delta_exp_bound : w ((determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t))⁻¹ ≤ 1) (b : 𝓑.witt_polynomial_data_index_type) (n : ℕ) :
    𝓑.D^[n] (𝓑.s b) ∈ O.1 ∧ w (valuation_apply_x O (𝓑.D^[n] (𝓑.s b))) ≤ 1 := by
  obtain ⟨closed_under_d, hdisc, h_intro_var_27⟩ := hP
  have t_in_o : 𝓑.t ∈ O.1 := (h_intro_var_27 𝓑.t (Or.inl rfl)).1
  have hω : ∀ a, 𝓑.ω a ∈ O.1 := fun a => (h_intro_var_27 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))).1
  have h_matrix_identity_2 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_intro_var_27 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hΔ : (determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t) ≠ 0 := hdisc
  have coefficients_realizable_as_mvpolynomials : ∀ l k a, iterated_derivative_coefficient 𝓑.m 𝓑.table l k a ∈ bounded_coefficient_polynomials w hw := fun l k a =>
    taylor_coefficient_bounded w hw 𝓑.m 𝓑.table (fun l l' a => (mem_bounded_coefficient_iff w hw).2 (hT l l' a)) hm l k a
  have h_derivatives_bounded : ∀ l, all_derivatives_bounded w 𝓑 O (𝓑.dual l) := by
    intro l k
    have hk : 𝓑.D^[k] (𝓑.dual l) ∈ O.1 := by
      induction k with
      | zero => exact h_matrix_identity_2 l
      | succ j ih => rw [Function.iterate_succ_apply']; exact closed_under_d _ ih
    refine ⟨hk, ?_⟩
    rw [valuation_iterated_derivative_formula hV 𝓑 O closed_under_d t_in_o hω h_matrix_identity_2 hΔ l k, div_eq_mul_inv, map_mul, ← inv_pow,
      map_pow]
    have hnum : w (∑ a, (iterated_derivative_coefficient 𝓑.m 𝓑.table l k a).eval (valuation_apply_x O 𝓑.t) *
        valuation_apply_x O (𝓑.ω a)) ≤ 1 :=
      (unit_ball_subring_bounded_coefficient_subrings w hw).sum_mem fun a _ => (unit_ball_subring_bounded_coefficient_subrings w hw).mul_mem (holds_for_eval_mem w hw (coefficients_realizable_as_mvpolynomials l k a) h_const_apply)
        (h_tensor_bound_2 a)
    have house_pow_le_pow_house : w ((determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t))⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (w.nonneg _) h_delta_exp_bound
    have h0 := pow_nonneg (w.nonneg ((determinant_of_matrix_form 𝓑.m 𝓑.table).eval (valuation_apply_x O 𝓑.t))⁻¹) (k + 1)
    nlinarith [w.nonneg (∑ a, (iterated_derivative_coefficient 𝓑.m 𝓑.table l k a).eval (valuation_apply_x O 𝓑.t) *
        valuation_apply_x O (𝓑.ω a))]
  have h_derivs_bounded : all_derivatives_bounded w 𝓑 O 𝓑.t := by
    refine all_derivatives_bounded.all_derivatives_bounded_step t_in_o h_const_apply ?_
    rw [𝓑.det_t_eq_one, ← (algebraMap F K).map_one]
    exact all_derivatives_bounded.const hV (by simp)
  exact ((h_derivs_bounded.pow hV hw _).mul hV hw (h_derivatives_bounded b.1)) n

end Dual

end bounded_coefficient_subrings

end valuation_height_bounds_4.heights_valuations_kahler
