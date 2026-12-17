import Proofs.bivariate_poly_homogenization
import Proofs.coefficient_sum_house_bound
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace multivariate_polynomial_homogeneous.house_gauss_norm_bounds
open bounded_height_framework bounded_height_framework.height_bound_transcendence
open NumberField Polynomial IntermediateField Module bounded_height_framework.D

variable {K : Type} [Field K] [NumberField K]

private theorem gauss_norm_zero_poly : house_sum_bivariate_poly (0 : (𝓞 K)[X][X]) = 0 := by
  simp [house_sum_bivariate_poly]

private theorem gauss_norm_one_poly_le_one : house_sum_bivariate_poly (1 : (𝓞 K)[X][X]) ≤ 1 := by
  simpa using house_sum_pow_le (1 : (𝓞 K)[X][X]) 0

private theorem gauss_norm_neg_poly (P : (𝓞 K)[X][X]) : house_sum_bivariate_poly (-P) = house_sum_bivariate_poly P := by
  simp [house_sum_bivariate_poly, house]

private theorem height_of_coeff_le_poly_height (P : (𝓞 K)[X][X]) (i : ℕ) : house_sum_bivariate_poly (C (P.coeff i)) ≤
    house_sum_bivariate_poly P := by
  rw [house_of_constant_poly]
  by_cases hi : i ∈ P.support
  · exact Finset.single_le_sum (f := fun k => ∑ j ∈ (P.coeff k).support,
        house (((P.coeff k).coeff j : 𝓞 K) : K))
      (fun k _ => Finset.sum_nonneg fun _ _ => house_nonneg _) hi
  · rw [notMem_support_iff.mp hi]
    simpa using iterated_house_nonneg P

private theorem gauss_norm_prod_le_prod {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K)[X]) :
    house_sum_bivariate_poly (C (∏ i ∈ s, f i)) ≤ ∏ i ∈ s, house_sum_bivariate_poly (C (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gauss_norm_one_poly_le_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, map_mul]
    exact (house_mul_le_mul_height_bound_transcendence _ _).trans (mul_le_mul_of_nonneg_left ih (iterated_house_nonneg _))

private theorem det_degree_and_house_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 K)[X]) (d : ℕ) (H : ℝ)
    (hd : ∀ i j, (M i j).natDegree ≤ d) (hh : ∀ i j, house_sum_bivariate_poly (C (M i j)) ≤ H) :
    M.det.natDegree ≤ n * d ∧ house_sum_bivariate_poly (C M.det) ≤ (Nat.factorial n : ℝ) * H ^ n := by
  have bounded_dep_constant : ∀ (u : ℤˣ) (p : (𝓞 K)[X]), u • p = p ∨ u • p = -p := fun u p => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_, ?_⟩
  · have hp : (∏ i, M (σ i) i).natDegree ≤ n * d :=
      (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => hd (σ i) i).trans (by simp))
    rcases bounded_dep_constant (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
    · exact hp
    · rwa [natDegree_neg]
  · rw [map_sum]
    refine (Finset.le_sum_of_subadditive house_sum_bivariate_poly gauss_norm_zero_poly.le iterated_house_add_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin n), house_sum_bivariate_poly (C (Equiv.Perm.sign σ • ∏ i, M (σ i) i))
        ≤ ∑ _σ : Equiv.Perm (Fin n), H ^ n := Finset.sum_le_sum fun σ _ => by
          have hp : house_sum_bivariate_poly (C (∏ i, M (σ i) i)) ≤ H ^ n :=
            (gauss_norm_prod_le_prod _ _).trans ((Finset.prod_le_prod₀ (fun i _ => iterated_house_nonneg _)
              fun i _ => hh (σ i) i).trans (by simp))
          rcases bounded_dep_constant (Equiv.Perm.sign σ) (∏ i, M (σ i) i) with h | h <;> rw [h]
          · exact hp
          · rwa [map_neg, gauss_norm_neg_poly]
      _ = (Nat.factorial n : ℝ) * H ^ n := by simp [Fintype.card_perm]

private theorem factorial_times_exponential_bound (δ n : ℕ) (Λ : ℝ) (hδ : 1 ≤ δ) (hΛ : 0 ≤ Λ) (hn : n ≤ 2 * δ) :
    (Nat.factorial n : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ) ^ n ≤
      Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
  have h_delta_prime_bound : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have he : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have ceiling_quotient_formula : 2 * (δ : ℝ) * (1 + 3 * (δ + 2)) ≤ ((δ : ℝ) + 2) ^ 3 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ) (sq_nonneg ((δ : ℝ) - 1)),
        sq_nonneg ((δ : ℝ) - 1)]
  have degree_formula_local_embedding_approximation : 2 * (δ : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by nlinarith
  have abs_d_exp_log : (δ : ℝ) + 2 ≤ Real.exp (((δ : ℝ) + 2) / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := ((δ : ℝ) + 2) / 2) (by positivity)
    nlinarith [sq_nonneg ((δ : ℝ))]
  have reduction_coordinate_height_dichotomy : ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (3 * ((δ : ℝ) + 2)) := by
    calc ((δ : ℝ) + 2) ^ 6 ≤ Real.exp (((δ : ℝ) + 2) / 2) ^ 6 :=
          pow_le_pow_left₀ (by positivity) abs_d_exp_log 6
      _ = Real.exp (3 * ((δ : ℝ) + 2)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) ≤ 2 * ((δ : ℝ) + 2) ^ 6 := by
    have a : (δ : ℝ) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have b : (δ : ℝ) ^ 2 + 1 ≤ ((δ : ℝ) + 2) ^ 2 := by nlinarith
    have c : (δ : ℝ) ^ 2 * ((δ : ℝ) ^ 2 + 1) ^ 2 ≤ ((δ : ℝ) + 2) ^ 2 * (((δ : ℝ) + 2) ^ 2) ^ 2 := by
      gcongr
    nlinarith
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h_delta_prime_bound (one_le_pow₀ (by nlinarith))) he
  have h_pow_pos_2 : 1 ≤ 2 * (δ : ℝ) * A := by nlinarith
  have coefficients_realizable_as_mvpolynomials : 2 * (δ : ℝ) * A ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by
    calc 2 * (δ : ℝ) * A = 2 * (δ : ℝ) * ((δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2) * Real.exp Λ := by
          rw [hA]; ring
      _ ≤ 2 * ((δ : ℝ) + 2) ^ 6 * Real.exp Λ := by gcongr
      _ ≤ Real.exp 1 * Real.exp (3 * ((δ : ℝ) + 2)) * Real.exp Λ := by gcongr
      _ = Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) := by rw [← Real.exp_add, ← Real.exp_add]
  have hfac : (Nat.factorial n : ℝ) ≤ (2 * (δ : ℝ)) ^ n := by
    calc (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ (2 * (δ : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) n
  calc (Nat.factorial n : ℝ) * A ^ n ≤ (2 * (δ : ℝ)) ^ n * A ^ n := by gcongr
    _ = (2 * (δ : ℝ) * A) ^ n := (mul_pow (2 * (δ : ℝ)) A n).symm
    _ ≤ (2 * (δ : ℝ) * A) ^ (2 * δ) := pow_le_pow_right₀ h_pow_pos_2 hn
    _ ≤ Real.exp (1 + 3 * ((δ : ℝ) + 2) + Λ) ^ (2 * δ) := pow_le_pow_left₀ (by linarith) coefficients_realizable_as_mvpolynomials _
    _ = Real.exp (((2 * δ : ℕ) : ℝ) * (1 + 3 * ((δ : ℝ) + 2) + Λ)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp ((δ + 2) ^ 3 * (Λ + 1)) := by
      rw [Real.exp_le_exp]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left degree_formula_local_embedding_approximation hΛ]

private theorem height_bound_via_coefficient_estimates {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (total_coeff_degree : P.natDegree ≤ n)
    (h : ∀ i, (P.coeff i).natDegree ≤ n ∧ house_sum_bivariate_poly (C (P.coeff i)) ≤ Real.exp Λ) : poly_bounded_predicate P n Λ := by
  refine ⟨total_coeff_degree, fun i => ⟨(h i).1, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  refine max_le (Real.one_le_exp hΛ) ?_
  have := coeff_house_le_iterated_house (C (P.coeff i)) 0 j
  rw [coeff_C_zero] at this
  exact this.trans (h i).2

theorem bivariate_polynomial_divisibility_bound (g : (𝓞 K)[X][X]) (δ : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) (h_nat_degree_bound : g.Monic)
    (hN : 1 ≤ g.natDegree) (h_power_bound : g.natDegree ≤ δ)
    (hw : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i))
    (hsize : ∀ i j, Real.log (max 1 (house (((g.coeff i).coeff j : 𝓞 K) : K))) ≤ Λ)
    (hsep : ∃ (L : Type) (_ : Field L) (φ : (𝓞 K)[X] →+* L), Function.Injective φ ∧
        (g.map φ).Separable) :
    ∃ (B : (𝓞 K)[X][X]) (Δ : (𝓞 K)[X]), g ∣ B * derivative g - C Δ ∧ Δ ≠ 0 ∧
      poly_bounded_predicate B (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) ∧
          poly_bounded_predicate (C Δ) (2 * δ ^ 3) ((δ + 2) ^ 3 * (Λ + 1)) := by
  classical
  obtain ⟨L, _, φ, hinj, hsep⟩ := hsep
  set N := g.natDegree with card_def_2
  have hδ : 1 ≤ δ := hN.trans h_power_bound
  have h_delta_prime_bound : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hg' : (derivative g).natDegree ≤ N - 1 := natDegree_derivative_le g
  have hn : N + (N - 1) ≤ 2 * δ := by omega
  have delta_cubed_bound : δ ≤ δ ^ 3 := Nat.le_self_pow (by norm_num) δ
  have hnd : (N + (N - 1)) * δ ^ 2 ≤ 2 * δ ^ 3 := by
    calc (N + (N - 1)) * δ ^ 2 ≤ (2 * δ) * δ ^ 2 := Nat.mul_le_mul_right _ hn
      _ = 2 * δ ^ 3 := by ring
  have h_lambda_nonneg_2 : 0 ≤ ((δ : ℝ) + 2) ^ 3 * (Λ + 1) := by positivity
  have hcd : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 := fun k =>
    (hw k).trans (by rw [sq]; exact Nat.mul_le_mul_left δ ((Nat.sub_le N k).trans h_power_bound))
  have h_mul_le_mul_2 : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 := fun k => by
    rw [coeff_derivative]
    refine (natDegree_mul_le).trans ?_
    rw [show ((k : (𝓞 K)[X]) + 1) = ((k + 1 : ℕ) :
        (𝓞 K)[X]) by push_cast; ring, natDegree_natCast, add_zero]
    exact hcd _
  set A := (δ : ℝ) * ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ with hA
  have hQ : 0 ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by positivity
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h_delta_prime_bound (one_le_pow₀ (by nlinarith))) (Real.one_le_exp hΛ)
  have h_poly_coeff_nonneg : 0 ≤ A := zero_le_one.trans hA1
  have hgs : house_sum_bivariate_poly g ≤ ((δ : ℝ) ^ 2 + 1) ^ 2 * Real.exp Λ := by
    have := house_bound_polynomial_total (P := g) (n := δ ^ 2) (Λ := Λ)
      ⟨h_power_bound.trans (Nat.le_self_pow two_ne_zero δ), fun i => ⟨hcd i, fun j => hsize i j⟩⟩
    push_cast at this
    exact this
  have hgA : house_sum_bivariate_poly g ≤ A := by
    rw [hA, mul_assoc]; nlinarith [mul_le_mul_of_nonneg_right h_delta_prime_bound hQ]
  have g_prime_in_set : house_sum_bivariate_poly (derivative g) ≤ A := by
    refine (house_derivative_le_degree_mul_house g).trans ?_
    rw [hA, mul_assoc]
    exact mul_le_mul (by exact_mod_cast h_power_bound) hgs (iterated_house_nonneg g) (by positivity)
  set S := sylvester g (derivative g) N (N - 1) with hS
  have house_zero_eq_zero_house_function_and_theta_polynomials : ((0 : (𝓞 K)[X])).natDegree ≤ δ ^ 2 ∧ house_sum_bivariate_poly (C (0 : (𝓞 K)[X])) ≤ A := by
    simp [gauss_norm_zero_poly, h_poly_coeff_nonneg]
  have hG : ∀ k, (g.coeff k).natDegree ≤ δ ^ 2 ∧ house_sum_bivariate_poly (C (g.coeff k)) ≤ A := fun k =>
    ⟨hcd k, (height_of_coeff_le_poly_height _ _).trans hgA⟩
  have hG' : ∀ k, ((derivative g).coeff k).natDegree ≤ δ ^ 2 ∧
      house_sum_bivariate_poly (C ((derivative g).coeff k)) ≤ A :=
    fun k => ⟨h_mul_le_mul_2 k, (height_of_coeff_le_poly_height _ _).trans g_prime_in_set⟩
  have h_degree_house : ∀ i j, (S i j).natDegree ≤ δ ^ 2 ∧ house_sum_bivariate_poly (C (S i j)) ≤ A := by
    intro i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      exacts [hG' _, house_zero_eq_zero_house_function_and_theta_polynomials]
    · simp only [hS, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      exacts [hG _, house_zero_eq_zero_house_function_and_theta_polynomials]
  have h_update_col : ∀ (i j : Fin (N + (N - 1))) a b,
      ((S.updateRow j (Pi.single i 1)) a b).natDegree ≤ δ ^ 2 ∧
        house_sum_bivariate_poly (C ((S.updateRow j (Pi.single i 1)) a b)) ≤ A := by
    intro i j a b
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact ⟨by simp, by rw [map_one]; exact gauss_norm_one_poly_le_one.trans hA1⟩
      · exact house_zero_eq_zero_house_function_and_theta_polynomials
    · exact h_degree_house a b
  have hadj : ∀ i j, (S.adjugate i j).natDegree ≤ 2 * δ ^ 3 ∧
      house_sum_bivariate_poly (C (S.adjugate i j)) ≤ Real.exp (((δ : ℝ) + 2) ^ 3 * (Λ + 1)) := by
    intro i j
    rw [Matrix.adjugate_apply]
    obtain ⟨h1, h2⟩ := det_degree_and_house_bound (S.updateRow j (Pi.single i 1)) (δ ^ 2) A
      (fun a b => (h_update_col i j a b).1) (fun a b => (h_update_col i j a b).2)
    exact ⟨h1.trans hnd, h2.trans (factorial_times_exponential_bound δ _ Λ hδ hΛ hn)⟩
  set Δ := resultant g (derivative g) N (N - 1) with hΔ
  have h_lower_bound_9 : Δ = S.det := rfl
  obtain ⟨hypothesis_ref, h_is_homogeneous⟩ := det_degree_and_house_bound S (δ ^ 2) A (fun i j => (h_degree_house i j).1) (fun i j => (h_degree_house i j).2)
  rw [← h_lower_bound_9] at hypothesis_ref h_is_homogeneous
  have hpos : 0 < N + (N - 1) := by omega
  have hmem : (1 : (𝓞 K)[X][X]) ∈ degreeLT (𝓞 K)[X] (N + (N - 1)) := by
    rw [mem_degreeLT]
    exact degree_one_le.trans_lt (by exact_mod_cast hpos)
  set v : degreeLT (𝓞 K)[X] (N + (N - 1)) := ⟨1, hmem⟩ with boolean_component_weight
  set Y := adjSylvester (m := N) (n := N - 1) g (derivative g) v with hY
  have v_le_bound_expr : ((sylvesterMap g (derivative g) le_rfl hg') Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester g (derivative g) le_rfl hg') v).1)
  have h_intro_var_9 : g * (Y.2 : (𝓞 K)[X][X]) + derivative g * Y.1 = C Δ := by
    simpa [Algebra.smul_def, boolean_component_weight] using v_le_bound_expr
  set B : (𝓞 K)[X][X] := (Y.1 : (𝓞 K)[X][X]) with hB
  have coeff_vanishes : ∀ k, N ≤ k → B.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp Y.1.2).trans_le (by exact_mod_cast hk))
  have h_divisibility_4 : (((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
      finSumFinEquiv).repr Y = S.adjugate.mulVec ((degreeLT.basis (𝓞 K)[X] (N + (N - 1))).repr v) :=
    Matrix.repr_toLin _ _ S.adjugate v
  have coeff_eq_adjugate : ∀ k (hk : k < N), ∃ i, B.coeff k = S.adjugate i ⟨0, hpos⟩ := by
    intro k hk
    refine ⟨finSumFinEquiv (Sum.inl ⟨k, hk⟩), ?_⟩
    calc B.coeff k = (degreeLT.basis (𝓞 K)[X] N).repr Y.1 ⟨k, hk⟩ := by rw [degreeLT.basis_repr]
      _ = ((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).repr Y
          (Sum.inl ⟨k, hk⟩) :=
          (Basis.prod_repr_inl _ _ _ _).symm
      _ = ((((degreeLT.basis (𝓞 K)[X] N).prod (degreeLT.basis (𝓞 K)[X] (N - 1))).reindex
            finSumFinEquiv).repr Y) (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) := by
          rw [Basis.repr_reindex_apply, Equiv.symm_apply_apply]
      _ = ∑ j, S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) j * (1 : (𝓞 K)[X][X]).coeff j := by
          rw [h_divisibility_4]; simp [Matrix.mulVec, dotProduct, boolean_component_weight]
      _ = S.adjugate (finSumFinEquiv (Sum.inl ⟨k, hk⟩)) ⟨0, hpos⟩ := by
          rw [Fintype.sum_eq_single ⟨0, hpos⟩ fun j hj => by
            have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp only [mul_eq_zero]
            exact Or.inr (by simp [coeff_one, hj0])]
          simp
  refine ⟨B, Δ, ⟨-(Y.2 : (𝓞 K)[X][X]), by rw [← h_intro_var_9]; ring⟩, ?_, ?_, ?_⟩
  ·
    intro h0
    have hfN : (g.map φ).natDegree = N := h_nat_degree_bound.natDegree_map φ
    have homogeneous_poly_deriv_at_zero : derivative (g.map φ) = (derivative g).map φ := derivative_map g φ
    have hd' : (derivative (g.map φ)).natDegree ≤ N - 1 := by
      rw [homogeneous_poly_deriv_at_zero]; exact natDegree_map_le.trans hg'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd'
    have hres := resultant_add_right_deg (g.map φ) (derivative (g.map φ)) N
      (derivative (g.map φ)).natDegree k le_rfl
    have hc : (g.map φ).coeff N = 1 := by rw [← hfN]; exact (h_nat_degree_bound.map φ).coeff_natDegree
    have h_submodule_map : φ Δ = resultant (g.map φ) (derivative (g.map φ)) := by
      rw [hΔ, ← resultant_map_map, ← homogeneous_poly_deriv_at_zero, hk, hres, hc, one_pow, one_mul, hfN]
    exact resultant_ne_zero _ _ hsep (by rw [← h_submodule_map, h0, map_zero])
  · refine height_bound_via_coefficient_estimates h_lambda_nonneg_2 ((natDegree_le_iff_coeff_eq_zero).mpr fun k hk => coeff_vanishes k (by omega))
      fun k => ?_
    by_cases hk : k < N
    · obtain ⟨i, hi⟩ := coeff_eq_adjugate k hk
      rw [hi]
      exact hadj _ _
    · rw [coeff_vanishes k (not_lt.mp hk)]
      exact ⟨by simp, by simpa [gauss_norm_zero_poly] using (Real.exp_pos _).le⟩
  · refine height_bound_via_coefficient_estimates h_lambda_nonneg_2 (by rw [natDegree_C]; exact Nat.zero_le _) fun k => ?_
    rw [coeff_C]
    split_ifs
    · exact ⟨hypothesis_ref.trans hnd, h_is_homogeneous.trans (factorial_times_exponential_bound δ _ Λ hδ hΛ hn)⟩
    · exact ⟨by simp, by simpa [gauss_norm_zero_poly] using (Real.exp_pos _).le⟩

end multivariate_polynomial_homogeneous.house_gauss_norm_bounds
