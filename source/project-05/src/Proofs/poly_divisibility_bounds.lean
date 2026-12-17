module
public import Proofs.master_complement_polynomials
public import Proofs.polynomial_l1_norm_height
public import Proofs.bounded_model_framework

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_model_framework.diophantine_degree_bounds
open entropy_decomposition_determinant MvPolynomial bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.subalgebra_extension_existence bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

section Calculus
variable {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} {q q' : Polynomial (MvPolynomial σ ℤ)}

theorem mvpoly_bound_monotone (h : bounded_height_number_field_structure a P) (hab : a ≤ b) : bounded_height_number_field_structure b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

theorem height_zero_polynomial_l1_norm_height : bounded_height_number_field_structure a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem one_is_approximable_at_every_degree : bounded_height_number_field_structure a (1 : MvPolynomial σ ℤ) := ⟨by simp, max_coeff_one_polynomial_l1_norm_height.le.trans Nat.one_le_two_pow⟩

theorem poly_variable_degree_bound (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (mv_polynomial_l1_norm_monomial (Finsupp.single i 1) 1).le.trans (by norm_num)⟩

theorem g_tightness_mul (h : bounded_height_number_field_structure a P) (h' : bounded_height_number_field_structure b Q) : bounded_height_number_field_structure (a + b) (P * Q) :=
  (multivariate_polynomial_height_axioms_hold σ 2 a b P Q le_rfl).2.2.2.1 h h'

theorem divisibility_pow_le (h : bounded_height_number_field_structure a P) {k n : ℕ} (hk : k ≤ n) : bounded_height_number_field_structure (a * n) (P ^ k) := by
  refine mvpoly_bound_monotone ?_ (Nat.mul_le_mul_left a hk)
  clear hk
  induction k with
  | zero => exact pow_zero P ▸ one_is_approximable_at_every_degree
  | succ k ih => exact pow_succ P k ▸ g_tightness_mul ih h

theorem g_tightness_prod {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i, bounded_height_number_field_structure a (f i)) {n : ℕ}
    (hn : t.card ≤ n) : bounded_height_number_field_structure (a * n) (∏ i ∈ t, f i) := by
  classical
  refine mvpoly_bound_monotone ?_ (Nat.mul_le_mul_left a hn)
  clear hn
  induction t using Finset.induction_on with
  | empty => exact one_is_approximable_at_every_degree
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add_one, add_comm]
    exact g_tightness_mul (h i) ih

theorem rename_preserved {τ : Type} (e : σ → τ) (h : bounded_height_number_field_structure a P) : bounded_height_number_field_structure (2 * a) (rename e P) := by
  rw [rename_eq_aeval]
  exact mvpoly_bound_monotone ((multivariate_polynomial_height_axioms_hold σ 2 a 1 P P le_rfl).2.2.2.2.2 τ (X ∘ e) h fun i => poly_variable_degree_bound (e i))
    (by omega)

theorem pred_monotone_upper (h : poly_of_mv_poly_bounded_bounded_model_framework a q) (hab : a ≤ b) : poly_of_mv_poly_bounded_bounded_model_framework b q :=
  ⟨h.1.trans hab, fun k => mvpoly_bound_monotone (h.2 k) hab⟩

theorem pred_const_poly (h : bounded_height_number_field_structure a P) : poly_of_mv_poly_bounded_bounded_model_framework a (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [h, height_zero_polynomial_l1_norm_height]

theorem height_bound_polynomial_X : poly_of_mv_poly_bounded_bounded_model_framework 1 (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [one_is_approximable_at_every_degree, height_zero_polynomial_l1_norm_height]

theorem pred_add_mul (h : bounded_height_number_field_structure a P) (h' : poly_of_mv_poly_bounded_bounded_model_framework b q) : poly_of_mv_poly_bounded_bounded_model_framework (a + b) (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le P q).trans (h'.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]
    exact g_tightness_mul h (h'.2 k)⟩

theorem pred_mul_pair (h : poly_of_mv_poly_bounded_bounded_model_framework a q) (h' : poly_of_mv_poly_bounded_bounded_model_framework b q') : poly_of_mv_poly_bounded_bounded_model_framework (2 * (a + b)) (q * q') := by
  have deg : (q * q').natDegree ≤ a + b := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1)
  refine ⟨deg.trans (by omega), fun k => ?_⟩
  by_cases hk : a + b < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (deg.trans_lt hk)]
    exact height_zero_polynomial_l1_norm_height
  have term : ∀ x : ℕ × ℕ, bounded_height_number_field_structure (a + b) (q.coeff x.1 * q'.coeff x.2) := fun x => g_tightness_mul (h.2 _) (h'.2 _)
  rw [Polynomial.coeff_mul]
  refine ⟨totalDegree_finsetSum_le fun x _ => (term x).1.trans (by omega), (mv_polynomial_l1_norm_finset_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ (a + b)) fun x _ => (term x).2).trans ?_)⟩
  rw [Finset.Nat.card_antidiagonal, smul_eq_mul, two_mul (a + b), pow_add 2 (a + b) (a + b)]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (not_lt.1 hk)).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))

theorem pred_pow_diophantine_degree_bounds (h : poly_of_mv_poly_bounded_bounded_model_framework a q) (l : ℕ) : poly_of_mv_poly_bounded_bounded_model_framework (4 ^ l * a) (q ^ l) := by
  induction l with
  | zero =>
    rw [pow_zero q, ← Polynomial.C_1]
    exact pred_const_poly one_is_approximable_at_every_degree
  | succ l ih =>
    have ha : a ≤ 4 ^ l * a := Nat.le_mul_of_pos_left a (by positivity)
    rw [pow_succ q, pow_succ' 4, mul_assoc]
    exact pred_monotone_upper (pred_mul_pair ih h) (by omega)

end Calculus

variable {γ Φ B : Type} [Fintype B] {s A : ℕ}

theorem main_construction_exists_diophantine_degree_bounds (𝓜 : generating_tuple_data γ s Φ B) (l c W D₀ : ℕ) (proper_subgroup_existence : index_tuple B s A) :
    auxiliary_data_valid 𝓜 l c W D₀ (construct_monic_system 𝓜 A l c W D₀ proper_subgroup_existence) := by
  unfold auxiliary_data_valid
  dsimp only
  refine ⟨fun f => by simp [construct_monic_system], rfl, fun f => ⟨rfl, rfl⟩, fun f i => ⟨rfl, rfl⟩,
    fun κ S _ x Θ => ⟨?_, fun f => ⟨fun a => ?_, ?_, fun i => ?_, ?_, ?_, fun i Ξ => ?_⟩⟩⟩
  · simp only [construct_monic_system, master_polynomial, map_mul, map_pow, map_prod, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable,
      IsUnit.mul_iff, isUnit_pow_iff (by omega : l + 1 ≠ 0), isUnit_pow_iff (by omega : A + W + D₀ + 1 ≠ 0),
      IsUnit.prod_univ_iff, Prod.forall, Bool.forall_bool]
  · have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1) (a := 0) (b := 0)
      (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, Sum.elim_inl, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_map_ring_hom_witt_coefficient_bounds, map_mul, eval_negative_variable]
    linear_combination (x (.inr (f, true)) * eval_mod_p κ (fun i => x (.inl i)) Θ (𝓜.el a)) * h
  · simp only [construct_monic_system, Sum.elim_inr, Sum.elim_inl, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, map_mul, eval_negative_variable]
  · have he := f.bounded_element_range i
    have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (-(f.index_tuple_exponent i + f.sqrt_expression_nr)).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, Sum.elim_inr, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_polynomial_pow, eval_map_ring_hom_witt_coefficient_bounds, map_mul, map_pow, eval_positive_variable]
    linear_combination (x (.inr (f, false)) ^ (f.index_tuple_exponent i + f.sqrt_expression_nr).toNat *
      eval_mod_p κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.inv (𝓜.fr f.1 i)))) * h
  · have hu := f.weighted_sum_bounded_by_W l c W
    have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := l)
      (a := f.index_tuple_weight_bound l c W) (b := D₀) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_polynomial_pow, eval_map_ring_hom_witt_coefficient_bounds]
    linear_combination (eval_mod_p κ (fun i => x (.inl i)) Θ (𝓜.el (𝓜.lattice_elem_from_scalars f.1)) ^ l) * h
  · simp only [construct_monic_system, Option.elim, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, map_mul, eval_positive_variable]
  · have he := f.bounded_element_range i
    have h := congrArg (mv_eval_with_integer_and_ring_vars κ x) (master_complement_product_identity 𝓜 A l (A + W + D₀ + 1) f (j := 1)
      (a := (f.index_tuple_exponent i).toNat) (b := 0) (by omega) (by omega) (by omega))
    simp only [map_mul, map_pow, eval_inclusion_ignores_extra_vars, eval_positive_variable, eval_negative_variable] at h
    simp only [construct_monic_system, Option.elim, eval_polynomial_multiplicativity, eval_const_polynomial_eq_eval_mv, eval_polynomial_X_eq_theta, eval_polynomial_pow, map_mul, map_pow, eval_positive_variable]
    linear_combination (x (.inr (f, false)) ^ (-f.index_tuple_exponent i).toNat * Ξ) * h

def degree_bound_formula_diophantine_degree_bounds_2 (b n l E : ℕ) : ℕ := 2 * b * (l + 1) + 2 * E * n + 3 * E + 4 ^ l * (2 * b) + 1

theorem main_bound_theorem_diophantine_degree_bounds {𝓜 : generating_tuple_data γ s Φ B} {b n l c W D₀ E g : ℕ} (h : model_bounded_at_level b 𝓜)
    (hn : Fintype.card (index_tuple B s A) ≤ n) (hE : A + W + D₀ + 1 ≤ E) (hg : degree_bound_formula_diophantine_degree_bounds_2 b n l E ≤ g)
    (proper_subgroup_existence : index_tuple B s A) : algebraic_structure_bounded_at_level g (construct_monic_system 𝓜 A l c W D₀ proper_subgroup_existence) := by
  classical
  obtain ⟨hdl, hW, slope_eq_lambda, hmp, -⟩ := h
  have multi_poly_index_map : ∀ {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, poly_of_mv_poly_bounded_bounded_model_framework b q →
      poly_of_mv_poly_bounded_bounded_model_framework (2 * b) (q.map (variable_inclusion_ring_hom γ B s A)) := fun hq =>
    ⟨Polynomial.natDegree_map_le.trans (hq.1.trans (by omega)), fun k => by
      rw [Polynomial.coeff_map]
      exact rename_preserved _ (hq.2 k)⟩
  have dl : bounded_height_number_field_structure (2 * b) (variable_inclusion_ring_hom γ B s A 𝓜.dl) := rename_preserved _ hdl
  have u : ∀ f : index_tuple B s A, bounded_height_number_field_structure 1 (positive_variable (γ := γ) f) := fun _ => poly_variable_degree_bound _
  have w : ∀ f : index_tuple B s A, bounded_height_number_field_structure 1 (negative_variable (γ := γ) f) := fun _ => poly_variable_degree_bound _
  have adjusted_weight : ∀ f : index_tuple B s A, bounded_height_number_field_structure (2 * E) ((positive_variable (γ := γ) f * negative_variable f) ^ (A + W + D₀ + 1)) := fun f =>
    divisibility_pow_le (g_tightness_mul (u f) (w f)) hE
  have den : bounded_height_number_field_structure (2 * b * (l + 1) + 2 * E * n) (master_polynomial 𝓜 A l (A + W + D₀ + 1)) :=
    g_tightness_mul (divisibility_pow_le dl le_rfl) (g_tightness_prod _ adjusted_weight hn)
  have cof : ∀ f j x y, bounded_height_number_field_structure (2 * b * (l + 1) + 2 * E * n + 1 * E + 1 * E)
      (complement_polynomial 𝓜 A l (A + W + D₀ + 1) f j x y) := fun f j x y =>
    g_tightness_mul (g_tightness_mul (g_tightness_mul (divisibility_pow_le dl (Nat.sub_le _ _))
      (g_tightness_prod _ adjusted_weight ((Finset.card_le_univ _).trans hn))) (divisibility_pow_le (u f) ((Nat.sub_le _ _).trans hE)))
      (divisibility_pow_le (w f) ((Nat.sub_le _ _).trans hE))
  have hb : 2 * b ≤ 4 ^ l * (2 * b) := Nat.le_mul_of_pos_left _ (by positivity)
  rw [degree_bound_formula_diophantine_degree_bounds_2] at hg
  generalize 2 * b * (l + 1) + 2 * E * n = Z at den cof hg
  refine ⟨mvpoly_bound_monotone den (by omega), pred_monotone_upper (multi_poly_index_map hW) (by omega),
    fun f => pred_monotone_upper (pred_add_mul (cof _ _ _ _) (pred_pow_diophantine_degree_bounds (multi_poly_index_map (slope_eq_lambda _)) l)) (by omega),
    ?_, ?_, ?_, ?_⟩
  · rintro f (a | _ | i)
    · exact pred_monotone_upper (pred_add_mul (g_tightness_mul (cof _ _ _ _) (w f)) (multi_poly_index_map (slope_eq_lambda a))) (by omega)
    · exact pred_monotone_upper (pred_const_poly (g_tightness_mul den (w f))) (by omega)
    · have he := f.bounded_element_range i
      have hε : f.sqrt_expression_nr ≤ 1 := by
        unfold index_tuple.sqrt_expression_nr
        split_ifs <;> omega
      have hk : (f.index_tuple_exponent i + f.sqrt_expression_nr).toNat ≤ E := by omega
      exact pred_monotone_upper (pred_add_mul (g_tightness_mul (cof _ _ _ _) (divisibility_pow_le (u f) hk)) (multi_poly_index_map (slope_eq_lambda _)))
        (by omega)
  · rintro f (_ | i)
    · exact ⟨Nat.zero_le _, fun _ => height_zero_polynomial_l1_norm_height⟩
    · exact pred_monotone_upper (multi_poly_index_map (slope_eq_lambda _)) (by omega)
  · rintro f (_ | i)
    · exact pred_monotone_upper height_bound_polynomial_X (by omega)
    · exact pred_monotone_upper (multi_poly_index_map (hmp _)) (by omega)
  · rintro f (_ | i)
    · exact pred_monotone_upper (pred_const_poly (g_tightness_mul den (u f))) (by omega)
    · have he := f.bounded_element_range i
      have hk : (-f.index_tuple_exponent i).toNat ≤ E := by omega
      exact pred_monotone_upper (pred_add_mul (g_tightness_mul (cof _ _ _ _) (divisibility_pow_le (u f) hk)) height_bound_polynomial_X)
        (by omega)

theorem card_bound_diophantine_degree_bounds {b A' : ℕ} (hB : Fintype.card B ≤ b) (hs : s ≤ b) (hA : A ≤ A') :
    Fintype.card (index_tuple B s A) ≤ b * (3 * (2 * A' + 1) ^ b) := by
  have card : Fintype.card (Set.Icc (-(A : ℤ)) A) ≤ 2 * A' + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -(A : ℤ)) (b := A) (by omega)
    omega
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul hB (Nat.mul_le_mul_left 3
    ((Nat.pow_le_pow_left card s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)))

end bounded_height_framework.height_bound_implications.bounded_model_framework.diophantine_degree_bounds
