module
public import Proofs.bounded_integral_presentation
public import Proofs.fast_growing_iterate_bounds
public import Proofs.monic_substitution_degree

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation
namespace monic_factorization_degree_bounds

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.nonarchimedean_valuation_structures
open scoped Nat

section Main

theorem lift_nonvanishing_transfer {G G' : ℕ → ℕ} (hL : Lift G G') (hN : factorial_in_ideal_from_nonvanishing G) {g : ℕ} {τ κ : Type} [Fintype
    τ]
    [Fintype κ] (f : κ → MvPolynomial τ ℤ) (hc : Fintype.card τ + Fintype.card κ ≤ G^[6] g)
    (hb : ∀ j, main_estimates_and_descent (G^[6] g) (f j)) (hz : ∀ x : τ → ℂ, ∃ j,
        MvPolynomial.aeval x (f j) ≠ 0) {k : Type}
    [Field k] (hk : ((G' g)! : k) ≠ 0) (y : τ → k) : ∃ j, MvPolynomial.aeval y (f j) ≠ 0 := by
  by_contra hy
  push Not at hy
  have hmem := hN (G^[6] g) τ κ f hc hb hz
  have existence_of_differentiable_determinant_function : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h0 : ((G (G^[6] g))! : k) = 0 := by
    have := existence_of_differentiable_determinant_function hmem
    rw [RingHom.mem_ker] at this
    simpa using this
  have hle : G (G^[6] g) ≤ G' g := Lift.le hL (i := 7) (Function.iterate_succ_apply' G 6 g).symm.le
      (by norm_num)
  obtain ⟨c, hc'⟩ := Nat.factorial_dvd_factorial hle
  exact hk (by rw [hc', Nat.cast_mul, h0, zero_mul])

theorem good_seq_iterated_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g c a b : ℕ} (hc : c ≤ g) (ha : a ≤ g) (hb : b ≤ g) :
    a * ((g + 1) * g + 1) ^ c + b * ((g + 1) * g + 1) ^ c + 1 + ((g + 1) * 2 ^ g +
      (1 + a * ((g + 1) * g + 1) ^ c) * (1 + b * ((g + 1) * g + 1) ^ c) + 1) ≤ G^[6] g ∧ g + 2 ≤
          G^[6] g := by
  generalize hM : ((g + 1) * g + 1) ^ c = M
  have h0 : (g + 1) * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hG.2 g))
    nlinarith
  have hM2 : M ≤ G^[2] g := hM ▸ good_function_structure_probabilistic_independence_bounds.two_pow_q_le_C hG h0 (hc.trans (good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 1 g))
  have hg2 : g ≤ G^[2] g := good_function_structure_probabilistic_independence_bounds.le_iterate_self hG 2 g
  have h_vec_mul_zero_2 : g * M ≤ G^[3] g := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG hg2 hM2
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (good_function_structure_probabilistic_independence_bounds.up hG (good_function_structure_probabilistic_independence_bounds.thousand_le_double_iterate hG g) (by norm_num
      : 2 ≤ 3))
  have c_plus_le_iter : 1 + g * M ≤ G^[4] g := good_function_structure_probabilistic_independence_bounds.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG h1 h_vec_mul_zero_2
  have hsq : (1 + g * M) * (1 + g * M) ≤ G^[5] g := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG c_plus_le_iter c_plus_le_iter
  have h2g : 2 ^ g ≤ G^[1] g := good_function_structure_probabilistic_independence_bounds.two_pow_le_next_iterate hG (i := 0) le_rfl
  have hg1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; have := good_function_structure_probabilistic_independence_bounds.g_lower_bound_linear hG g; omega
  have hP : (g + 1) * 2 ^ g ≤ G^[2] g := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG hg1 h2g
  have hab : (1 + a * M) * (1 + b * M) ≤ (1 + g * M) * (1 + g * M) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have haM : a * M ≤ g * M := Nat.mul_le_mul_right _ ha
  have bm_def : b * M ≤ g * M := Nat.mul_le_mul_right _ hb
  have eval_sum_result : 10 ≤ G^[5] g := le_trans (by norm_num) (good_function_structure_probabilistic_independence_bounds.up hG (good_function_structure_probabilistic_independence_bounds.thousand_le_double_iterate hG g) (by
      norm_num : 2 ≤ 5))
  have h_entropy_subadd : 10 * G^[5] g ≤ G^[6] g := good_function_structure_probabilistic_independence_bounds.dual_scalar_mul_le hG eval_sum_result le_rfl
  have e1 : g * M ≤ G^[5] g := good_function_structure_probabilistic_independence_bounds.up hG h_vec_mul_zero_2 (by norm_num)
  have e2 : (g + 1) * 2 ^ g ≤ G^[5] g := good_function_structure_probabilistic_independence_bounds.up hG hP (by norm_num)
  have eval_rename_sum_inr_eq_aeval_map : g ≤ G^[5] g := good_function_structure_probabilistic_independence_bounds.up hG hg2 (by norm_num)
  constructor <;> linarith

theorem spec_total_degree_le {σ : Type*} {k : Type*} [Field k] (ω : k) (P : MvPolynomial (Option σ)
    ℤ) :
    (spec σ ω P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_is_valuation.aeval_mvpolynomial_bound_by_coeff_sum _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (MvPolynomial.totalDegree_C ω).le.trans (Nat.zero_le _)
    | some s => exact (MvPolynomial.totalDegree_X s).le
  · rw [eq_intCast, show ((c : MvPolynomial σ k)) = MvPolynomial.C (c : k) by simp,
      MvPolynomial.totalDegree_C]

theorem irreducible_specialization_no_factorization {G G' : ℕ → ℕ} (hL : Lift G G') (hN : factorial_in_ideal_from_nonvanishing G) {g : ℕ} {σ : Type}
    [Fintype σ]
    {Φ : Polynomial ℤ} {W : Polynomial (MvPolynomial (Option σ) ℤ)} (hσ : Fintype.card σ ≤ g)
    (h_nat_degree_le : Φ.natDegree ≤ g) (forall_degree_cond : ∀ i,
        (Φ.coeff i).natAbs ≤ 2 ^ g) (h_int_structure : W.Monic) (h_bound_91 : bounded_univariate_poly_of_mv g W)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → Irreducible (W.map (spec σ ω)))
    {k : Type} [Field k] {ω : k} (hk : ((G' g)! : k) ≠ 0) (h_aeval_zero_13 : Polynomial.aeval ω Φ = 0)
    {A B : Polynomial (MvPolynomial σ k)} (hA : A.Monic) (hB : B.Monic) (hAB : A * B = W.map (spec
        σ ω))
    (h_degree_cond : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0)
    (hAD : ∀ j, (A.coeff j).totalDegree ≤ (g + 1) * g) (hBD : ∀ j,
        (B.coeff j).totalDegree ≤ (g + 1) * g) :
    False := by
  classical
  have hab : A.natDegree + B.natDegree = W.natDegree := by
    rw [← h_int_structure.natDegree_map (spec σ ω), ← hAB, hA.natDegree_mul hB]
  have h_first_3 := h_bound_91.1
  have h_sum_le_tower : A.natDegree ≤ g := by omega
  have hbg : B.natDegree ≤ g := by omega
  let y : variable_index_type_monic_factorization_degree_bounds σ ((g + 1) * g) A.natDegree B.natDegree → k := fun u => match u with
    | none => ω
    | some (Sum.inl (j, e)) => (A.coeff j).coeff (mono e)
    | some (Sum.inr (j, e)) => (B.coeff j).coeff (mono e)
  have aeval_eqns_zero : ∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0 := by
    refine (equation_system_satisfaction_iff Φ W y).2 ⟨h_aeval_zero_13, ?_⟩
    rw [← hAB]
    exact congrArg₂ (· * ·) (monic_poly_eq_build hA hAD) (monic_poly_eq_build hB hBD)
  have hz : ∀ x : variable_index_type_monic_factorization_degree_bounds σ ((g + 1) * g) A.natDegree B.natDegree → ℂ,
      ∃ j, MvPolynomial.aeval x (eqns Φ W j) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨h_diff_at_2, hWx⟩ := (equation_system_satisfaction_iff Φ W x).1 hx
    obtain ⟨hgA, h_val_nonneg⟩ := build_monic_poly_monic (D := (g + 1) * g) A.natDegree fun j e => x (some (Sum.inl
        (j, e)))
    obtain ⟨hgB, d_le_b⟩ := build_monic_poly_monic (D := (g + 1) * g) B.natDegree fun j e => x (some (Sum.inr
        (j, e)))
    exact monic_factorization_implies_not_irreducible hgA hgB hWx.symm (by rw [h_val_nonneg, d_le_b]; exact h_degree_cond) (hC _ h_diff_at_2)
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := good_seq_iterated_bound hL.1 hσ h_sum_le_tower hbg
  have inv_decomp_hypotheses : (W.natDegree + 1) * 2 ^ g ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  have hb : ∀ j, main_estimates_and_descent (G^[6] g) (eqns Φ W j) := fun j => by
    obtain ⟨h1, h2⟩ := equation_totalDegree_and_coeff_bound (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) Φ W
        h_bound_91 h_nat_degree_le forall_degree_cond j
    refine ⟨h1.trans pfaffian_as_determinant_of_submatrix, h2.trans (le_trans ?_ Nat.lt_two_pow_self.le)⟩
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  have hcard : Fintype.card (variable_index_type_monic_factorization_degree_bounds σ ((g + 1) * g) A.natDegree B.natDegree) +
      Fintype.card (Option (delta_support_pairs (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree)
          W)) ≤ G^[6] g := by
    have h1 := support_card_bound_delta (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W
    have h2 := coeff_sum_bound_delta (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W h_bound_91
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun,
      Fintype.card_coe]
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  obtain ⟨j, hj⟩ := lift_nonvanishing_transfer hL hN (eqns Φ W) hcard hb hz hk y
  exact hj (aeval_eqns_zero j)

end Main

end monic_factorization_degree_bounds

open monic_factorization_degree_bounds in
theorem lift_preserves_irreducibility_transfer_instance : lift_preserves_bounded_integral_presentation_7 := by
  intro G G' hL hN g σ _ Φ W hσ h_nat_degree_le forall_degree_cond h_int_structure h_bound_91 hC k _ ω hk h_aeval_zero_13
  classical
  by_contra hirr
  have monic_mapped : (W.map (spec σ ω)).Monic := h_int_structure.map _
  obtain ⟨A, B, hA, hB, hAB, h_degree_cond⟩ := monic_not_irreducible_factorization monic_mapped hirr
  have hn : (W.map (spec σ ω)).natDegree = W.natDegree := h_int_structure.natDegree_map _
  have w_integral_x : ∀ i ≤ (W.map (spec σ ω)).natDegree,
      ((W.map (spec σ ω)).coeff i).totalDegree + (g + 1) * i ≤
      (g + 1) * (W.map (spec σ ω)).natDegree := by
    intro i hi
    rw [hn] at hi ⊢
    rw [Polynomial.coeff_map]
    rcases hi.lt_or_eq with hi | rfl
    · have h1 := (spec_total_degree_le ω (W.coeff i)).trans (h_bound_91.2 i).1
      have h2 := Nat.mul_le_mul_left (g + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    · rw [h_int_structure.coeff_natDegree, map_one, MvPolynomial.totalDegree_one]
      omega
  have hAD := total_degree_bound_factor (Nat.succ_pos g) hA hB hAB w_integral_x
  have hBD := total_degree_bound_factor (Nat.succ_pos g) hB hA (by rw [mul_comm, hAB]) w_integral_x
  have hab : A.natDegree + B.natDegree = W.natDegree := by rw [← hn, ← hAB, hA.natDegree_mul hB]
  have h_first_3 := h_bound_91.1
  exact irreducible_specialization_no_factorization hL hN hσ h_nat_degree_le forall_degree_cond h_int_structure h_bound_91 hC hk h_aeval_zero_13 hA hB hAB h_degree_cond
    (fun j => (hAD j).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun j => (hBD j).trans (Nat.mul_le_mul_left _ (by omega)))

end bounded_height_framework.bounded_integral_presentation
