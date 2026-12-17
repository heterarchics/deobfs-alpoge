import Proofs.factorial_growth_bounds
import Proofs.solution_set_bijection
import Proofs.computable_field_search

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec ring_automorphism_lifting.K NumberField Module Finset rational_grid_height_bounds factorial_growth_bounds_and_computability galois_stabilizer_arithmetic.padic_norm_roots_of_unity

variable {n : ℕ} {K : field_structure_def} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (solution_encoding_type n)}

omit [NumberField K] in
theorem integral_if_bounded_at_all_finite_places (int : IsIntegral ℤ (encode_2 β δ)) : ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem good_reduction_equiv_norm_condition (int : IsIntegral ℤ (encode_2 β δ)) {g m : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (v : c.good_hypotheses K ν) (nine : 9 ∣ k)
    {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (d : c.chamber_condition A) : c.cover_structure K (2 * encode_2 β δ) ∧ c.good_table_structure K (3 * encode_2 β δ) ↔
      ∀ (w : rule_entry K) (E : padic_data w), ‖E.e (encode_2 β δ)‖ = 1 → ramification_condition_ramification_uniformization A w := by
  obtain ⟨x, hx⟩ := integral_if_bounded_at_all_finite_places int
  rw [encode_2, ← hx]
  exact (and_congr (v.ring_membership_equiv d x) (v.three_x_torsion_criterion nine (fun B _ _ => bounded_degree_ring_existence B) d x)).trans (integral_element_norm_two_three x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem discriminant_bound_solution_search_encoding : (discr K).natAbs ≤ height_bound_formula_solution_search_encoding T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, basis_elements_are_integral_rational_grid_height_bounds table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) := Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a) (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ => (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (embedding_bound_by_coefficient_sum table hM σ i) (embedding_bound_by_coefficient_sum table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card, finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem element_satisfies_property : ∀ z ∈ K, p_adic_galois_invariance (height_bound_formula_solution_search_encoding T δ b) z :=
  (p_adic_invariance_discriminant_criterion_result K _).2 fun _ _ lt q => lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (discriminant_bound_solution_search_encoding table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encode_2 β δ))
include δ₀ int

theorem padic_norm_unit_at_large_prime (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (hp : height_bound_formula_solution_search_encoding T δ b < p) :
    ‖ι (encode_2 β δ)‖ = 1 ∧ ‖ι (2 * encode_2 β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := integral_if_bounded_at_all_finite_places int
  have x₀ : x ≠ 0 := fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [height_bound_formula_solution_search_encoding, as_left_mul_matrix table, ← Algebra.norm_eq_matrix_det, ← hx, ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (norm_nat_lt_one_iff_dvd.1 o)).not_gt lt
  have one : ‖ι (encode_2 β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [encode_2, ← hx]
    exact le_antisymm (norm_embedding_le_one (ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) x) (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_embedding_le_one _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by omega))⟩

omit table δ₀ in
theorem existence_good_reduction_element (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms g k m, c.good_hypotheses K ν ∧
    c.cover_structure K (2 * encode_2 β δ) ∧ c.good_table_structure K (3 * encode_2 β δ) ∧
      ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.mv_to_adjoin β) A) :
    ∀ x ∈ out, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (x.mv_to_adjoin β) A := fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, trivial_cone_ring_equiv_extension⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.existence_of_dim_g_field_with_property
  ⟨A, ⟨dim.trans_le hg, (good_reduction_equiv_norm_condition int valid nine d).1 ⟨two, three⟩⟩, trivial_cone_ring_equiv_extension A d⟩

theorem bounded_search_good_reduction {S : ℕ} (bound : bounded_height_number_field_conditions (b + n) (height_bound_formula_solution_search_encoding T δ b) S)
    (hk : (aux_func_bS_composition (b + n) S).factorial = k)
    (hH : aux_func_bnS_expansion (b + n) (height_bound_formula_solution_search_encoding T δ b) S + 2 * scaled_tower_exponent_bound b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses K (height_bound_formula_solution_search_encoding T δ b) → c.cover_structure K (2 * encode_2 β δ) →
      c.good_table_structure K (3 * encode_2 β δ) → c.choice_admissibility H → 2 * scaled_tower_exponent_bound g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.mv_to_adjoin β) A)
    (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (good : cover_structure b (encode_2 β δ) A) : ∃ x ∈ out, cone_lift_structure (x.mv_to_adjoin β) A := by
  have := bound.computable_structure_def K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, height_bound_formula_solution_search_encoding]
    omega) (discriminant_bound_solution_search_encoding table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (padic_norm_unit_at_large_prime table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (good_reduction_equiv_norm_condition int valid (hk ▸ nine_divides_factorial _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le, q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (monotone_in_first_arg_matrix_quadratic_forms (mul_ne_zero (by decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

theorem main_existence_with_height_bound (E b : ℕ) : ∃ out ∈ full_partial_solution_search T E δ b,
    (∀ x ∈ out, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (x.mv_to_adjoin β) A) ∧
      (bounded_height_number_field_conditions (b + n) (height_bound_formula_solution_search_encoding T δ b) (bounding_function_b_n_E (b + n) (height_bound_formula_solution_search_encoding T δ b) E) →
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A → ∃ x ∈ out, cone_lift_structure (x.mv_to_adjoin β) A) := by
  unfold full_partial_solution_search
  generalize bounding_function_b_n_E (b + n) (height_bound_formula_solution_search_encoding T δ b) E = S
  exact (output_set_bijection table δ₀ int (Nat.factorial_ne_zero _) (nine_divides_factorial _ S)
    (element_satisfies_property table) (fun p _ ι l => (padic_norm_unit_at_large_prime table δ₀ int p ι l).2) b _).imp fun _ q =>
      ⟨q.1, existence_good_reduction_element int (nine_divides_factorial _ S) q.2.1,
        fun bound => bounded_search_good_reduction table δ₀ int bound rfl rfl q.2.2⟩

omit table δ₀ int in
theorem main_correctness_of_search_procedure : main_correctness_statement := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (main_existence_with_height_bound table δ₀ int _ b).imp fun _ q => ⟨q.1, q.2.1, q.2.2 (main_theorem_10 e C h _ _ _ le_rfl)⟩

end matrix_quadratic_forms_2.solution_search_encoding
