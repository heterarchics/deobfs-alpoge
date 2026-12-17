import Proofs.height_bound_constructions

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

namespace polynomial_height_bound

section Laws
variable {ι : Type} (hB : polynomial_l1_norm_height)
include hB

theorem height_bound_monotonicity_resultant_height_bounds_2 {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem of_zero_x (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem of_X_variable (i : ι) : main_estimates_and_descent 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem integer_height_bound_height_bound_arithmetic_3 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    main_estimates_and_descent g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem degree_one_is_any (g : ℕ) : main_estimates_and_descent g (1 : MvPolynomial ι ℤ) := by
  simpa using integer_height_bound_height_bound_arithmetic_3 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem neg_preserves_height_bound {g : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem add_preserves_height_bound {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem height_mul_polynomial_l1_norm_height {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem power_height_bound {g : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P) (k : ℕ) :
    main_estimates_and_descent (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem matrix_lead_height_bound {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ))
    (hM : ∀ l j, main_estimates_and_descent g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : main_estimates_and_descent (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact height_bound_monotonicity_resultant_height_bounds_2 hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : polynomial_l1_norm_height)
include hB

theorem entry_height_bound_W_plus_2 (κ : reduction_problem_data σ s s' r) (hL : κ.bounded_error_term W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    main_estimates_and_descent (W + 2) (κ.eval_finsupp_at_omega (mv_polynomial_generators (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, main_estimates_and_descent 1 (Fin.append ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact of_X_variable hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact degree_one_is_any hB 1
      · exact of_zero_x hB 1
  have he : ∀ l, main_estimates_and_descent W ((κ.e l : ℤ) : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    integer_height_bound_height_bound_arithmetic_3 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [reduction_problem_data.eval_finsupp_at_omega]
  split_ifs
  · rw [sub_eq_add_neg]
    exact add_preserves_height_bound hB (height_mul_polynomial_l1_norm_height hB (he _) (hcol _))
        (neg_preserves_height_bound hB (height_mul_polynomial_l1_norm_height hB (he _) (hcol _)))
  · exact height_bound_monotonicity_resultant_height_bounds_2 hB (hcol l) (by omega)

theorem column_and_entry_height_bound (κ : reduction_problem_data σ s s' r) (hL : κ.bounded_error_term W) :
    (∀ i, main_estimates_and_descent ((s + r) * (W + 2 + (s + r))) (κ.reduction_leading_minor (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, main_estimates_and_descent ((s + r) * (W + 2 + (s + r)))
        (matrix_det_of_places (κ.eval_finsupp_at_omega (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => matrix_lead_height_bound hB _ (entry_height_bound_W_plus_2 hB κ hL) _ i,
    fun i _ => matrix_lead_height_bound hB _ (entry_height_bound_W_plus_2 hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem determinant_height_bound_s_prime (κ : reduction_problem_data σ s s' r) :
    main_estimates_and_descent (s' * (1 + s')) (κ.sieve_main_bound (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mv_polynomial_generators (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ =>
        of_X_variable hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem lead_entry_height_bound (κ : reduction_problem_data σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    main_estimates_and_descent ((s' + 1) * (1 + (s' + 1))) (lead
      (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ)
        ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').A l') ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').ν l' a))
            (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine matrix_lead_height_bound hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact of_X_variable hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact of_X_variable hB _

theorem sequence_selector_def [Fintype σ] (κ : reduction_problem_data σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r)
    (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.bounded_error_term W) :
    let z := mv_polynomial_generators (σ ⊕ Fin r) s s' r'
    let b := aux_bound_nwdl (s + r) W D l'
    (∀ i, main_estimates_and_descent b (κ.reduction_leading_minor z i)) ∧ main_estimates_and_descent b (κ.sieve_main_bound z) ∧
      (∀ i, main_estimates_and_descent b (κ.indicator_map z i).1 ∧ main_estimates_and_descent b (κ.indicator_map z i).2.1) ∧
      main_estimates_and_descent b (κ.power_param z D W l').1 ∧ main_estimates_and_descent b (κ.power_param z D W l').2.1 := by
  intro z b
  set N := s + r with card_def_2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h_third_component_2 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have finrank_eq_2 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have cl_plus_aj_bound : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) cl_plus_aj_bound
  obtain ⟨h_height_bound_8, exists_orthogonal_nilpotent_element⟩ := column_and_entry_height_bound (r' := r') hB κ hL
  have house_one_le_one_house_function_and_theta_polynomials : main_estimates_and_descent b (1 : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) := degree_one_is_any hB b
  have hx : ∀ l, main_estimates_and_descent b (z.x l) := fun l => height_bound_monotonicity_resultant_height_bounds_2 hB (of_X_variable hB _) h1
  refine ⟨fun i => height_bound_monotonicity_resultant_height_bounds_2 hB (h_height_bound_8 i) hP, height_bound_monotonicity_resultant_height_bounds_2 hB (determinant_height_bound_s_prime hB κ) hbase, fun i =>
      ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials⟩
    · exact ⟨hx l, house_one_le_one_house_function_and_theta_polynomials⟩
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, hx l⟩
    · exact ⟨of_zero_x hB b, house_one_le_one_house_function_and_theta_polynomials⟩
    · refine ⟨?_, height_bound_monotonicity_resultant_height_bounds_2 hB (h_height_bound_8 _) hP⟩
      dsimp only [reduction_problem_data.indicator_map]
      split_ifs
      · exact height_bound_monotonicity_resultant_height_bounds_2 hB (exists_orthogonal_nilpotent_element _ _) hP
      · exact of_zero_x hB b
    · refine ⟨height_bound_monotonicity_resultant_height_bounds_2 hB (height_mul_polynomial_l1_norm_height hB (g := W) ?_ (lead_entry_height_bound hB κ a l)) h_third_component_2,
        height_bound_monotonicity_resultant_height_bounds_2 hB (determinant_height_bound_s_prime hB κ) hbase⟩
      split_ifs
      · exact integer_height_bound_height_bound_arithmetic_3 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact degree_one_is_any hB W
    · refine ⟨?_, height_bound_monotonicity_resultant_height_bounds_2 hB (h_height_bound_8 _) hP⟩
      dsimp only [reduction_problem_data.indicator_map]
      split_ifs
      · exact of_zero_x hB b
      · exact height_bound_monotonicity_resultant_height_bounds_2 hB (exists_orthogonal_nilpotent_element _ _) hP
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials⟩
    · refine ⟨height_bound_monotonicity_resultant_height_bounds_2 hB (h_height_bound_8 _) hP,
          height_bound_monotonicity_resultant_height_bounds_2 hB (height_mul_polynomial_l1_norm_height hB (g := N) ?_ (h_height_bound_8 _)) finrank_eq_2⟩
      split_ifs
      · have h := integer_height_bound_height_bound_arithmetic_3 hB (ι := extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact degree_one_is_any hB N
  · have H_product_rule := ((hB (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => of_X_variable hB _).2
    rw [Finset.card_univ, hN] at H_product_rule
    exact height_bound_monotonicity_resultant_height_bounds_2 hB (height_mul_polynomial_l1_norm_height hB (power_height_bound hB H_product_rule D)
        (power_height_bound hB (h_height_bound_8 _) l')) cl_plus_aj_bound
  · exact height_bound_monotonicity_resultant_height_bounds_2 hB (power_height_bound hB (h_height_bound_8 _) l') hden

end polynomial_height_bound

theorem construction_output_height_bound_height_bound_main_4_3 : polynomial_height_bound := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact polynomial_height_bound.sequence_selector_def hB κ D l' (by omega) hN hL

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
