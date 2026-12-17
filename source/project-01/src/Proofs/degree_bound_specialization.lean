import Proofs.bounded_complexity_polynomials
import Proofs.option_eval_polynomial
set_option autoImplicit false

namespace hilbert_function_degree_bounds.C
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction poly_roots_set Height
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation number_field_data norm_compatible_with_embedding)
open Fintype (card)
noncomputable section
variable {γ : Type} {g : ℕ}

theorem degree_bound_shift_lemma {j R a : ℕ} (h : Le j R (a + 3)) : Le (j + 4) R (aux_bound_exp a a) :=
  (((h.add h).mono (Nat.le_succ _)).pow ((h.mul h).mul ((Le.le_of_le_default (a := 4)).mul h))).Le_antitone
    ((Nat.pow_le_pow_left (show a + a + 3 ≤ a + 3 + (a + 3) by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show a + 2 ≤ a + 3 by omega) 3)).trans_eq (by ring))))
theorem bound_mono_real {σ : Type} {a b : ℕ} {p : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions a p) (l : a ≤ b) : bounded_height_number_field_conditions b p :=
  ⟨h.1.trans l, h.2.trans (Nat.pow_le_pow_right two_pos l)⟩
theorem degree_rename_injective {σ τ : Type} {f : σ → τ} (i : Function.Injective f) {p : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g p) :
    bounded_height_number_field_conditions g (rename f p) := ⟨(totalDegree_rename_le f p).trans h.1, (injective_rename_preserves_coeff_sum i p).trans_le h.2⟩
theorem field_extension_of_algebraic_closure_has_char_zero (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] : CharZero Ω := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q Ω).injective
theorem gen {P : algebraic_dependence_evaluation (Option γ)} (h : invariant_under_equivalence g P) (c : γ → dual_algebraic_closure_Q) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra dual_algebraic_closure_Q Ω] {a : Ω}
    (t : ¬IsAlgebraic dual_algebraic_closure_Q a) : ∃ μ, bounded_height_number_field_conditions (aux_bound_exp g g) μ ∧ linear_form_shift c μ ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] [IsAlgClosed Ω'] [Algebra dual_algebraic_closure_Q Ω'] (b : Ω'), Polynomial.aeval b (linear_form_shift c μ) ≠ 0 →
        (P Ω' (fun o => o.elim b fun j => algebraMap dual_algebraic_closure_Q Ω' (c j)) ↔ P Ω fun o => o.elim a fun j => algebraMap dual_algebraic_closure_Q Ω (c j)) := by
  obtain ⟨ι, κ, _, _, Y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := h
  have := field_extension_of_algebraic_closure_has_char_zero Ω
  obtain ⟨μ, R, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := hilbert_function_degree_bounds.lifts_to_property _ ι κ Ω g g Y (fun o : Option γ => o.elim a fun j => algebraMap dual_algebraic_closure_Q Ω (c j)) parameter_y_at_least_one y2
  refine ⟨μ, bound_mono_real r1 (Nat.sub_le _ _), fun z => r2 ((aeval_commutes_with_option_eval a).symm.trans (by rw [z, map_zero])), fun Ω' _ _ _ b n => ?_⟩
  have := field_extension_of_algebraic_closure_has_char_zero Ω'
  rw [h_zero_set_cover, h_zero_set_cover]
  exact zmod4_eval_ring_hom Ω' _ (fun z => n ((aeval_commutes_with_option_eval b).trans z)) fun r m => (aeval_commutes_with_option_eval b).symm.trans (by
    rw [show linear_form_shift c r = 0 from by_contra fun z => t ⟨_, z, (aeval_commutes_with_option_eval a).trans (real_inequality_convexity r m).2⟩, map_zero])
theorem nonvanishing_degree_bound (d : bounded_complexity_predicate_closure) {μ : MvPolynomial γ ℤ} (h : bounded_height_number_field_conditions g μ) : invariant_under_equivalence (g + 2) fun Ω _ (c : γ → Ω) => aeval c μ ≠ 0 := by
  have a : place_type_measure_minkowski_constructions (τ := Empty) g fun Ω _ (c : γ → Ω) => C (aeval c μ) :=
    ⟨_, degree_rename_injective Sum.inr_injective h, fun Ω _ c => constant_eval_rename_identity c μ⟩
  have b := d.ne a
  rw [Fintype.card_eq_zero, add_zero] at b
  exact d.iff (fun Ω _ c => by simp only [eval_C, exists_const]) b
theorem common_zero_degree_bound {R : Finset (MvPolynomial γ ℤ)} (h : ∀ r ∈ R, bounded_height_number_field_conditions g r) :
    invariant_under_equivalence g fun Ω _ (c : γ → Ω) => ∀ r ∈ R, aeval c r = 0 :=
  ⟨Empty, R, inferInstance, inferInstance, fun r => rename Sum.inl r.1, Fintype.card_eq_zero.trans_le g.zero_le,
    fun r => degree_rename_injective Sum.inl_injective (h _ r.2), fun Ω _ c => by
      simp only [fiber_nonempty_noether_lemma_and_nullstellensatz, aeval_rename, Sum.elim_comp_inl, exists_const, Subtype.forall]⟩
theorem int_neg_primrec (d : bounded_complexity_predicate_closure) {P : algebraic_dependence_evaluation γ} (h : invariant_under_equivalence g P) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] {c : γ → F} (n : ¬P F c) :
    ∃ N : algebraic_dependence_evaluation γ, invariant_under_equivalence (2 * aux_bound_exp g g + 2) N ∧ N F c ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (c' : γ → Ω), N Ω c' → ¬P Ω c' := by
  obtain ⟨ι, κ, _, _, Y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := h
  obtain ⟨μ, R, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := hilbert_function_degree_bounds.lifts_to_property _ ι κ F g g Y c parameter_y_at_least_one y2
  have a := d.and (nonvanishing_degree_bound d (bound_mono_real r1 (Nat.sub_le _ _))) (common_zero_degree_bound fun r m => (real_inequality_convexity r m).1)
  rw [add_right_comm, ← two_mul] at a
  exact ⟨_, a, ⟨r2, fun r m => (real_inequality_convexity r m).2⟩, fun Ω _ _ _ c' u p => n ((h_zero_set_cover F c).2 ((zmod4_eval_ring_hom Ω c' u.1 u.2).1 ((h_zero_set_cover Ω c').1 p)))⟩
theorem pointwise_2 (K : number_field_data) (x : K.F) : logHeight ![1, x] = Module.finrank ℚ K.F * weighted_sum_sieve_parameters_and_approximation ![1, (x : dual_algebraic_closure_Q)] := by
  rw [show ![1, (x : dual_algebraic_closure_Q)] = fun i => ((![1, x] i : K.F) : dual_algebraic_closure_Q) from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), norm_compatible_with_embedding,
    mul_div_cancel₀ _ (height_chain_conjectures.number_field_degree_positive K.F).ne']
theorem height_nat_bound_polynomial_degree_height_tower (n : ℕ) : weighted_sum_sieve_parameters_and_approximation ![1, (n : dual_algebraic_closure_Q)] ≤ n + 1 := by
  have := logHeight_pair_nat_bound (K := (number_field_data.gen ![0]).F) n
  rw [pointwise_2] at this
  exact le_of_mul_le_mul_left this (height_chain_conjectures.number_field_degree_positive _)
theorem height_root_bound_polynomial_degree_height_tower [Fintype γ] {μ : MvPolynomial (Option γ) ℤ} (b : bounded_height_number_field_conditions g μ) {c : γ → dual_algebraic_closure_Q} (n : linear_form_shift c μ ≠ 0) {a : dual_algebraic_closure_Q}
    (h : (linear_form_shift c μ).eval a = 0) : weighted_sum_sieve_parameters_and_approximation ![1, a] ≤ g + (2 ^ g : ℕ) + g * ∑ j, weighted_sum_sieve_parameters_and_approximation ![1, c j] := by
  obtain ⟨K, a, c, rfl, rfl⟩ : ∃ (K : number_field_data) (a' : K.F) (c' : γ → K.F), a = algebraMap K.F dual_algebraic_closure_Q a' ∧ c = algebraMap K.F dual_algebraic_closure_Q ∘ c' :=
    ⟨.gen fun o : Option γ => o.elim a c, ⟨_, number_field_data.mem_3 _ none⟩, fun j => ⟨_, number_field_data.mem_3 _ (some j)⟩, rfl, rfl⟩
  rw [← map_option_eval_hom] at n h
  have := exists_root_extending_independent_tuple b.1 b.2 (fun z => n (by rw [z, Polynomial.map_zero])) ((algebraMap K.F dual_algebraic_closure_Q).injective
    ((Polynomial.eval_map_apply _ _).symm.trans (h.trans (map_zero _).symm)))
  simp only [pointwise_2] at this
  rw [← Finset.mul_sum, mul_left_comm, ← mul_add] at this
  exact le_of_mul_le_mul_left this (height_chain_conjectures.number_field_degree_positive _)

theorem main_assembly : lattice_pair_bound := fun γ _ g P c H l d H1 hc al => by
  classical
  obtain ⟨t, ht⟩ : ∃ t : AlgebraicClosure (RatFunc dual_algebraic_closure_Q), ¬IsAlgebraic dual_algebraic_closure_Q t :=
    ⟨algebraMap (RatFunc dual_algebraic_closure_Q) _ RatFunc.X, (transcendental_algebraMap_iff (RingHom.injective _)).2 RatFunc.transcendental_X⟩
  obtain ⟨μ, m1, rho_inv_mul_eq_one, implication_chain_14⟩ := gen d c ht
  have e := degree_bound_shift_lemma (Le.le_of_le_R (j := 0) (show g + 3 ≤ T 0 g from Nat.add_le_add_left (by norm_num) g))
  generalize aux_bound_exp g g = n at m1 e
  have b : 2 ^ n + n * (g + 1) ≤ T 6 g := T_inequality_via_sum_indices 6 0 (Le.add (fun r => Nat.pow_le_pow_right two_pos (e r))
    (e.mul (Le.le_of_le_R (Nat.add_le_add_left (by norm_num) g))))
  refine ⟨(linear_form_shift c μ).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (option_eval_degree_bound.trans (m1.1.trans (T_inequality_via_sum_indices 4 0 e)))), fun a m => ?_, fun a p => Multiset.mem_toFinset.2 ((Polynomial.mem_roots rho_inv_mul_eq_one).2
      (by_contra fun z => ht (al _ t ((implication_chain_14 dual_algebraic_closure_Q a (by rwa [Polynomial.coe_aeval_eq_eval])).1 p))))⟩
  have s : ∑ j, weighted_sum_sieve_parameters_and_approximation ![1, c j] ≤ g * H := (Finset.sum_le_card_nsmul _ _ H fun j _ => hc j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by linarith))
  refine ((height_root_bound_polynomial_degree_height_tower m1 rho_inv_mul_eq_one ((Polynomial.mem_roots rho_inv_mul_eq_one).1 (Multiset.mem_toFinset.1 m))).trans ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left s n.cast_nonneg, mul_le_mul_of_nonneg_left H1 n.cast_nonneg,
    mul_le_mul_of_nonneg_left H1 (2 ^ n : ℕ).cast_nonneg]

end
end hilbert_function_degree_bounds.C
