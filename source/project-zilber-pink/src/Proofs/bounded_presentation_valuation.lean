import Proofs.galois_descent_vanishing_transfer
import Proofs.integral_closure_valuation_subring

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.I
open MvPolynomial
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds

section
variable {σ L : Type} [Field L] [CharZero L] {m X Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L}
  {ev : integral_closure_with_rationals T →+* ℂ}

theorem xi_i_in_T_span (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (i) : ξ i ∈ integral_closure_with_rationals T := by
  have := mul_mem (mem_adjoin_of_ratCast T (N : ℚ)⁻¹) (h.hs i).val_in_ring_of_int
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this

theorem norm_xi_bound (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) (φ : integral_closure_with_rationals T →+* ℂ) {ρ : ℝ} (h1 : 1 ≤ ρ)
    (h2 : ∀ i, ‖val φ (T i)‖ ≤ ρ) (i) : ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := by
  have := (h.hs i).2 φ ρ h1 h2
  rw [val_map_mul φ (natCast_mem _ N) (xi_i_in_T_span h i), norm_mul] at this
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simpa using Nat.succ_le_of_lt h.pos)).trans this

theorem minpoly_degree_le_finrank_analytic_combinatorics {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] {a}
    (ha : a ∈ IntermediateField.adjoin K (Set.range ξ)) :
    (minpoly K a).natDegree ≤ Module.finrank K (IntermediateField.adjoin K (Set.range ξ)) := by
  have := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range ξ) fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact (congrArg Polynomial.natDegree (IntermediateField.minpoly_eq
    (⟨a, ha⟩ : IntermediateField.adjoin K (Set.range ξ)))).ge.trans
    (minpoly.natDegree_le _)

theorem norm_le_total_norm (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) {a} (ha : a ∈ IntermediateField.adjoin (kernel_sub T) (Set.range ξ)) :
    degree_2 T a ≤ X := by
  have := h.basis.isAlgebraic_field
  exact (minpoly_degree_le_finrank_analytic_combinatorics ha).trans h.rank

end

theorem rel (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (st : linear_recurrence_and_polynomial_bounds.equivariance_valuation_approximation) : definable_lattice_transfer := fun m => ⟨5, fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX one_point_weighted_sum_probabilistic_independence_bounds f hf e => by
  have a1 := xi_i_in_T_span h
  have v : ∀ φ : integral_closure_with_rationals T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [val_map_mul φ (pow_mem (natCast_mem _ N) _) (aeval_in_subfield _ a1 f), val_map_pow φ (natCast_mem _ N),
      val_phi_aeval φ a1]
    simp
  have matrix_right_inverse := Nat.mul_le_mul_right Y hX
  have matrix_left_inverse : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ one_point_weighted_sum_probabilistic_independence_bounds)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (norm_le_total_norm h (mul_mem (pow_mem (natCast_mem _ N) _) (aeval_in_subfield _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans matrix_left_inverse) matrix_left_inverse
    (by rw [v, funext h.eval_linear_map_equals_eval, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_xi_bound h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩

theorem product_card_bound_analytic_combinatorics {ι σ : Type} (s : Finset ι) (k : ι → σ) : integer_matrix_properties (∏ c ∈ s, X (k c)) s.card 1 :=
  fun t ρ _ h => by
    simp only [map_prod, aeval_X, norm_prod, one_mul, ← Finset.prod_const]
    gcongr with c
    exact h _

theorem r_implies (r : definable_lattice_transfer) : inductive_vanishing_transfer := fun g M m => by
  obtain ⟨c, H⟩ := r m
  refine ⟨(2 * g + 2) * c, fun σ _ L _ _ _ S X Z T ξ ev N I t h c0_prime_bound one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ one_point_weighted_sum_probabilistic_independence_bounds⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, integer_matrix_properties f D B → integer_matrix_properties f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) h_zero_set_cover _ (((p.mono d le_rfl).sub_2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := integer_matrix_properties.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (product_card_bound_analytic_combinatorics T I.u)) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (product_card_bound_analytic_combinatorics T I.u')) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub_2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub_2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨q_bracket_bound, pm_identity, ev_negation_identity, h1, h2, h3, h4, q⟩
    refine ⟨q_bracket_bound, pm_identity, ev_negation_identity, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (integer_matrix_properties.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := ev_negation_identity c
      have := ev_negation_identity c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) integer_matrix_properties.one_2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

end matrix_quadratic_form_bounds.number_theoretic_transfer.I
