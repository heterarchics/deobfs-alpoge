module

public import Proofs.rational_height_bound

public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.One
open Fintype (card)

namespace polynomial_height_bound

section Laws
variable {ι : Type} (hB : polynomial_l1_norm_height)
include hB

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') : bounded_height_number_field_conditions g' P :=
  (hB ι ι g g' P 0).1 hg h

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial ι ℤ) := (hB ι ι g g 0 0).2.1

theorem coeff_bound_variable_coefficient_bound_shift (i : ι) : bounded_height_number_field_conditions 1 (X i : MvPolynomial ι ℤ) := (hB ι ι 1 1 0 0).2.2.1 i

theorem height_bound_integer_constant_polynomial_height_bound_3 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (m : MvPolynomial ι ℤ) := by
  rw [← eq_intCast C m]
  exact (hB ι ι g g 0 0).2.2.2.1 m hm

theorem one_has_property (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial ι ℤ) := by
  simpa using height_bound_integer_constant_polynomial_height_bound_3 hB (g := g) 1 (by simpa using Nat.one_le_two_pow)

theorem degree_neg_height_degree_bounds_2 {g : ℕ} {P : MvPolynomial ι ℤ} (h : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) :=
  (hB ι ι g g P 0).2.2.2.2.1 h

theorem degree_add_height_degree_bounds_2 {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g Q) :
    bounded_height_number_field_conditions (g + 1) (P + Q) :=
  (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) :
    bounded_height_number_field_conditions (g + g') (P * Q) :=
  (hB ι ι g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem pow_ball_containment_algebraic_dependence {g : ℕ} {P : MvPolynomial ι ℤ} (h : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) :=
  (hB ι ι g g P 0).2.2.2.2.2.2.2.1 h k

theorem height_bound_lead_determinant {κ : Type} {n g : ℕ} (M : Matrix κ (Fin n) (MvPolynomial ι ℤ)) (hM : ∀ l j, bounded_height_number_field_conditions g (M l j))
    (τ : Fin n → κ) (i : Fin (n + 1)) : bounded_height_number_field_conditions (n * (g + n)) (lead M τ i) := by
  have h := (hB ι (Fin i) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (M.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le)) fun _ _ => hM _ _
  rw [Fintype.card_fin] at h
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.is_lt
  exact poly_degree_monotone_algebraic_independence_bounding hB h (Nat.mul_le_mul hi (Nat.add_le_add_left hi g))
end Laws

variable {σ : Type} [DecidableEq σ] {s s' r r' W : ℕ} (hB : polynomial_l1_norm_height)
include hB

theorem height_bound_coefficient_entry (κ : refined_local_solution_data σ s s' r) (hL : κ.monomial_kind_bounded W) (l : σ ⊕ Fin r) (c : Fin (s + r)) :
    bounded_height_number_field_conditions (W + 2) (κ.triple_from_pair (mv_polynomial_generators (σ ⊕ Fin r) s s' r') l c) := by
  have hcol : ∀ l, bounded_height_number_field_conditions 1 (Fin.append ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').V l)
      (fun j => if l = .inr j then (1 : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) else 0) c) := by
    intro l
    induction c using Fin.addCases with
    | left a => rw [Fin.append_left]; exact coeff_bound_variable_coefficient_bound_shift hB _
    | right j =>
      rw [Fin.append_right]
      split_ifs
      · exact one_has_property hB 1
      · exact coeff_bound_zero_coefficient_bound_shift hB 1
  have he : ∀ l, bounded_height_number_field_conditions W ((κ.e l : ℤ) : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) := fun l =>
    height_bound_integer_constant_polynomial_height_bound_3 hB _ ((hL.1 l).trans Nat.lt_two_pow_self.le)
  simp only [refined_local_solution_data.triple_from_pair]
  split_ifs
  · rw [sub_eq_add_neg]
    exact degree_add_height_degree_bounds_2 hB (coeff_bound_mul_coefficient_bound_shift hB (he _) (hcol _)) (degree_neg_height_degree_bounds_2 hB (coeff_bound_mul_coefficient_bound_shift hB (he _) (hcol _)))
  · exact poly_degree_monotone_algebraic_independence_bounding hB (hcol l) (by omega)

theorem height_bound_matrix_entries_and_derivatives (κ : refined_local_solution_data σ s s' r) (hL : κ.monomial_kind_bounded W) :
    (∀ i, bounded_height_number_field_conditions ((s + r) * (W + 2 + (s + r))) (κ.reduction_leading_minor (mv_polynomial_generators (σ ⊕ Fin r) s s' r') i)) ∧
    ∀ i l, bounded_height_number_field_conditions ((s + r) * (W + 2 + (s + r))) (det_update_col_def (κ.triple_from_pair (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) κ.τ i l) :=
  ⟨fun i => height_bound_lead_determinant hB _ (height_bound_coefficient_entry hB κ hL) _ i,
    fun i _ => height_bound_lead_determinant hB _ (height_bound_coefficient_entry hB κ hL) _ i.succ⟩

omit [DecidableEq σ] in
theorem height_bound_special_matrix (κ : refined_local_solution_data σ s s' r) :
    bounded_height_number_field_conditions (s' * (1 + s')) (κ.lift_to_extended_index (mv_polynomial_generators (σ ⊕ Fin r) s s' r')) := by
  have h := (hB (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (Fin s') 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Matrix.of fun i j => (mv_polynomial_generators (σ ⊕ Fin r) s s' r').A (κ.B i) j) fun _ _ => coeff_bound_variable_coefficient_bound_shift hB _
  rwa [Fintype.card_fin] at h

omit [DecidableEq σ] in
theorem lead_coefficient_evaluation (κ : refined_local_solution_data σ s s' r) (a : Fin r') (l : σ ⊕ Fin r) :
    bounded_height_number_field_conditions ((s' + 1) * (1 + (s' + 1))) (lead (Matrix.of fun l' => Fin.snoc (α := fun _ => MvPolynomial
      (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').A l')
        ((mv_polynomial_generators (σ ⊕ Fin r) s s' r').ν l' a)) (Fin.snoc (α := fun _ => σ ⊕ Fin r) κ.B l) (Fin.last _)) := by
  refine height_bound_lead_determinant hB _ (fun l' j => ?_) _ _
  induction j using Fin.lastCases with
  | last => simp only [Matrix.of_apply, Fin.snoc_last]; exact coeff_bound_variable_coefficient_bound_shift hB _
  | cast j => simp only [Matrix.of_apply, Fin.snoc_castSucc]; exact coeff_bound_variable_coefficient_bound_shift hB _

theorem sequence_selector_def [Fintype σ] (κ : refined_local_solution_data σ s s' r) (D l' : ℕ) (hs : s' ≤ s + r) (hN : card (σ ⊕ Fin r) = s + r)
    (hL : κ.monomial_kind_bounded W) :
    let z := mv_polynomial_generators (σ ⊕ Fin r) s s' r'
    let b := aux_bound_nwdl (s + r) W D l'
    (∀ i, bounded_height_number_field_conditions b (κ.reduction_leading_minor z i)) ∧ bounded_height_number_field_conditions b (κ.lift_to_extended_index z) ∧
      (∀ i, bounded_height_number_field_conditions b (κ.indicator_map z i).1 ∧ bounded_height_number_field_conditions b (κ.indicator_map z i).2.1) ∧
      bounded_height_number_field_conditions b (κ.modified_energy_functional z D W l').1 ∧ bounded_height_number_field_conditions b (κ.modified_energy_functional z D W l').2.1 := by
  intro z b
  set N := s + r with card_def_2
  have hQ : (N + 2) * (W + N + 2) ≤ b := Nat.le_mul_of_pos_right _ (by omega)
  have hP : N * (W + 2 + N) ≤ b := le_trans (Nat.mul_le_mul (by omega) (by omega)) hQ
  have h1 : 1 ≤ b := le_trans (by nlinarith) hQ
  have hbase : s' * (1 + s') ≤ b := le_trans (Nat.mul_le_mul hs (by omega)) hP
  have h_third_component_9 : W + (s' + 1) * (1 + (s' + 1)) ≤ b := by
    have : (s' + 1) * (1 + (s' + 1)) ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
    exact le_trans (by nlinarith) hQ
  have finrank_eq_3 : N + N * (W + 2 + N) ≤ b := le_trans (by nlinarith) hQ
  have cl_plus_aj_bound : D * (N * 1) + l' * (N * (W + 2 + N)) ≤ b := by
    have h2 : N * (W + 2 + N) ≤ (N + 2) * (W + N + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N * 1 ≤ (N + 2) * (W + N + 2) := by nlinarith
    have hb : b = (N + 2) * (W + N + 2) * (D + l' + 2) := rfl
    rw [hb]
    nlinarith [Nat.mul_le_mul_left D h3, Nat.mul_le_mul_left l' h2]
  have hden : l' * (N * (W + 2 + N)) ≤ b := le_trans (by omega) cl_plus_aj_bound
  obtain ⟨h_height_bound_35, exists_orthogonal_nilpotent_element⟩ := height_bound_matrix_entries_and_derivatives (r' := r') hB κ hL
  have house_one_le_one_house_function_and_theta_polynomials : bounded_height_number_field_conditions b (1 : MvPolynomial (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') ℤ) := one_has_property hB b
  have hx : ∀ l, bounded_height_number_field_conditions b (z.x l) := fun l => poly_degree_monotone_algebraic_independence_bounding hB (coeff_bound_variable_coefficient_bound_shift hB _) h1
  refine ⟨fun i => poly_degree_monotone_algebraic_independence_bounding hB (h_height_bound_35 i) hP, poly_degree_monotone_algebraic_independence_bounding hB (height_bound_special_matrix hB κ) hbase, fun i => ?_, ?_, ?_⟩
  · rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | _ | j
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials⟩
    · exact ⟨hx l, house_one_le_one_house_function_and_theta_polynomials⟩
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, hx l⟩
    · exact ⟨coeff_bound_zero_coefficient_bound_shift hB b, house_one_le_one_house_function_and_theta_polynomials⟩
    · refine ⟨?_, poly_degree_monotone_algebraic_independence_bounding hB (h_height_bound_35 _) hP⟩
      dsimp only [refined_local_solution_data.indicator_map]
      split_ifs
      · exact poly_degree_monotone_algebraic_independence_bounding hB (exists_orthogonal_nilpotent_element _ _) hP
      · exact coeff_bound_zero_coefficient_bound_shift hB b
    · refine ⟨poly_degree_monotone_algebraic_independence_bounding hB (coeff_bound_mul_coefficient_bound_shift hB (g := W) ?_ (lead_coefficient_evaluation hB κ a l)) h_third_component_9,
        poly_degree_monotone_algebraic_independence_bounding hB (height_bound_special_matrix hB κ) hbase⟩
      split_ifs
      · exact height_bound_integer_constant_polynomial_height_bound_3 hB _ ((hL.1 _).trans Nat.lt_two_pow_self.le)
      · exact one_has_property hB W
    · refine ⟨?_, poly_degree_monotone_algebraic_independence_bounding hB (h_height_bound_35 _) hP⟩
      dsimp only [refined_local_solution_data.indicator_map]
      split_ifs
      · exact coeff_bound_zero_coefficient_bound_shift hB b
      · exact poly_degree_monotone_algebraic_independence_bounding hB (exists_orthogonal_nilpotent_element _ _) hP
    · exact ⟨house_one_le_one_house_function_and_theta_polynomials, house_one_le_one_house_function_and_theta_polynomials⟩
    · refine ⟨poly_degree_monotone_algebraic_independence_bounding hB (h_height_bound_35 _) hP, poly_degree_monotone_algebraic_independence_bounding hB (coeff_bound_mul_coefficient_bound_shift hB (g := N) ?_ (h_height_bound_35 _)) finrank_eq_3⟩
      split_ifs
      · have h := height_bound_integer_constant_polynomial_height_bound_3 hB (ι := extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (g := N) (2 ^ N) (by simp)
        push_cast at h
        exact h
      · exact one_has_property hB N
  · have H_product_rule := ((hB (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s s' r') (σ ⊕ Fin r) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ (fun l => z.x l) fun l _ => coeff_bound_variable_coefficient_bound_shift hB _).2
    rw [Finset.card_univ, hN] at H_product_rule
    exact poly_degree_monotone_algebraic_independence_bounding hB (coeff_bound_mul_coefficient_bound_shift hB (pow_ball_containment_algebraic_dependence hB H_product_rule D) (pow_ball_containment_algebraic_dependence hB (h_height_bound_35 _) l')) cl_plus_aj_bound
  · exact poly_degree_monotone_algebraic_independence_bounding hB (pow_ball_containment_algebraic_dependence hB (h_height_bound_35 _) l') hden

end polynomial_height_bound

theorem construction_output_height_bound_height_bound_main_4_3 : polynomial_height_bound := by
  intro hB σ _ _ s s' r r' D W l' κ hs hL
  have hN : card (σ ⊕ Fin r) = s + r := by
    simpa using (Fintype.card_congr κ.τ).symm
  have hN' : card σ + r = s + r := by simpa using hN
  rw [hN']
  exact polynomial_height_bound.sequence_selector_def hB κ D l' (by omega) hN hL

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
