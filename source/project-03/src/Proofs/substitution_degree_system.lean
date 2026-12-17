module
public import Proofs.bounded_degree_witness
public import Proofs.bordered_matrix_determinant
public import Proofs.partial_deriv_decomposition
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.partial_derivative_expansion (eval_additive_in_y s_eval_fintype_linear_comb wronskian_style_cross_term cross_term_evaluation_product_formula cross_term_height_bound
  lift_commutes_with_evaluation lift_preserves_height_bound_partial_deriv_sum_properties)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness (conditions derivative_bound_preservation)
open Fintype (card)
open scoped Matrix

namespace substitution_degree_system

section Subst
variable {π : Type} {s : ℕ}

def subst (pt : Fin s → π) (θ : π) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) →+* MvPolynomial π ℤ :=
  Polynomial.eval₂RingHom (rename (Sum.elim id pt)).toRingHom (X θ)

theorem subst_then_aeval_equals_custom_eval {S : Type} [CommRing S] (pt : Fin s → π) (θ : π) (q : π → S)
    (f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)) :
    aeval q (subst pt θ f) = poly_eval_via_split_hom q (q ∘ pt) (q θ) f := by
  rw [subst, Polynomial.coe_eval₂RingHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, poly_eval_via_split_hom]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun m => by simp [eval_at_derivation]) fun i => ?_
    rcases i with k | j <;> simp [eval_at_derivation]
  · simp

theorem subst_preserves_degree_bound (pt : Fin s → π) (θ : π) {d b : ℕ} {f : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ)}
    (hf : conditions d b f) : main_estimates_and_descent (b + 2 * d + 1) (subst pt θ f) := by
  rw [subst, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf.1)]
  have := order_bound_sum (Finset.range (d + 1))
    (fun k => (rename (Sum.elim id pt)).toRingHom (f.coeff k) * X θ ^ k) fun k hk =>
      poly_degree_monotone_algebraic_independence_bounding (g' := b + d) (by have := Finset.mem_range.mp hk; omega)
        (coeff_bound_mul_coefficient_bound_shift (rename_preserves_bound_admissible_structure_main_existence (hf.2 k) _) (pow_ball_containment_algebraic_dependence (variable_has_bounded_coeff θ) k))
  rw [Finset.card_range] at this
  exact poly_degree_monotone_algebraic_independence_bounding (by omega) this

end Subst

section Field
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [Field S] {s r : ℕ}
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype γ] in
theorem nondegeneracy_iff : 𝒮.place_good_condition c t ϑ ↔ poly_eval_via_split_hom c t ϑ 𝒮.W = 0 ∧
    poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W) * ∏ l, (poly_eval_via_split_hom c t ϑ (𝒮.A l) * poly_eval_via_split_hom c t ϑ 𝒮.B) ≠ 0 := by
  simp only [structure_submodule_embedding_data.place_good_condition, structure_submodule_embedding_data.var_image, ne_eq, div_eq_zero_iff, not_or, mul_eq_zero, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, not_exists]

def eval_component (z : Fin (card σ) → γ → S) (p : Fin (card σ) ⊕ Fin s) (l : σ ⊕ Fin r) : S :=
  p.elim (fun b => 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (z b) 0) l) fun j => 𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim 0 (Pi.single j 1)) l

theorem eval_linearity (z : Fin (card σ) → γ → S) (y : Fin s → S) (y' : Fin (card σ) → S) (l : σ ⊕ Fin r) :
    𝒮.mv_polynomial_log_derivative c t ϑ (Sum.elim (∑ b, y' b • z b) y) l = ∑ p, eval_component 𝒮 c t ϑ z p l * Sum.elim y' y p := by
  rw [eval_additive_in_y, s_eval_fintype_linear_comb, Fintype.sum_sum_type]
  simp only [eval_component, Sum.elim_inl, Sum.elim_inr, mul_comm]

theorem surjectivity_iff_matrix (z : Fin (card σ) → γ → S) : 𝒮.surjectivity_of_solution_map c t ϑ z ↔
    ∀ v : σ → S, ∃ x, (Matrix.of fun i p => eval_component 𝒮 c t ϑ z p (.inl i)) *ᵥ x = v := by
  constructor
  · intro h v
    obtain ⟨y, y', hy⟩ := h v
    refine ⟨Sum.elim y' y, funext fun i => ?_⟩
    rw [hy i, eval_linearity]
    simp [Matrix.mulVec, dotProduct]
  · intro h v
    obtain ⟨x, hx⟩ := h v
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [eval_linearity, ← hx, Sum.elim_comp_inl_inr]
    simp [Matrix.mulVec, dotProduct]

omit [Fintype γ] [Fintype σ] in
theorem matrix_scaling_surjectivity {κ : Type} [Fintype κ] (M : Matrix σ κ S) (δ : σ → S) (hδ : ∀ i, δ i ≠ 0) :
    (∀ v : σ → S, ∃ x, M *ᵥ x = v) ↔ ∀ v : σ → S, ∃ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = v := by
  have key : ∀ x, (Matrix.of fun i p => δ i * M i p) *ᵥ x = fun i => δ i * (M *ᵥ x) i := by
    intro x; funext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => v i / δ i
    refine ⟨x, ?_⟩
    rw [key, hx]
    funext i
    field_simp [hδ i]
  · intro h v
    obtain ⟨x, hx⟩ := h fun i => δ i * v i
    refine ⟨x, funext fun i => ?_⟩
    have := congrFun hx i
    rw [key] at this
    exact mul_left_cancel₀ (hδ i) this

end Field

section Poly
variable {γ σ : Type} [Fintype σ] {s r n : ℕ}

abbrev index_type_sigma_s (σ : Type) [Fintype σ] (s : ℕ) : Type := Unit ⊕ ((Fin (card σ) ⊕ Fin s) × σ)

abbrev index_type_full_substitution_degree_system (γ σ : Type) [Fintype σ] (s r n : ℕ) : Type := γ ⊕ (variable_index_type_bounded_solvability_iteration γ σ s r n ⊕ index_type_sigma_s σ s)

def embed_fin_s : Fin s → index_type_full_substitution_degree_system γ σ s r n := fun j => .inr (.inl (.inr (.inr (.inl j))))

def y_false : index_type_full_substitution_degree_system γ σ s r n := .inr (.inl (.inr (.inr (.inr ()))))

def var_map : Fin (card σ) ⊕ Fin s → γ ⊕ Fin s → MvPolynomial (index_type_full_substitution_degree_system γ σ s r n ⊕ Fin s) ℤ :=
  Sum.elim (fun b => Sum.elim (fun k => X (.inl (.inr (.inl (.inl (b, k)))))) 0) fun j => Sum.elim 0 (Pi.single j 1)

def indicator_map [Fintype γ] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (i : σ) (p : Fin (card σ) ⊕ Fin s) :
    MvPolynomial (index_type_full_substitution_degree_system γ σ s r n) ℤ :=
  subst embed_fin_s y_false (wronskian_style_cross_term 𝒮 Sum.inl (var_map p) (.inl i))

def wronskian_denominator (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) : MvPolynomial (index_type_full_substitution_degree_system γ σ s r n) ℤ :=
  subst embed_fin_s y_false (partial_derivative_expansion.lift Sum.inl (Polynomial.derivative 𝒮.W) *
    ∏ l, (partial_derivative_expansion.lift Sum.inl (𝒮.A l) * partial_derivative_expansion.lift Sum.inl 𝒮.B))

def eqns [Fintype γ] [DecidableEq σ] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) :
    Unit ⊕ Unit ⊕ (σ × σ) → MvPolynomial (index_type_full_substitution_degree_system γ σ s r n) ℤ
  | .inl _ => subst embed_fin_s y_false (partial_derivative_expansion.lift Sum.inl 𝒮.W)
  | .inr (.inl _) => X (.inr (.inr (.inl ()))) * wronskian_denominator 𝒮 - 1
  | .inr (.inr (i, i')) => (∑ p, indicator_map 𝒮 i p * X (.inr (.inr (.inr (p, i'))))) - if i = i' then 1 else 0

variable {S : Type} [Field S] (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → S) (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S)
  (w : index_type_sigma_s σ s → S)

omit [Field S] in
theorem elim_composition_on : Sum.elim c (Sum.elim u w) ∘ embed_fin_s = auxiliary_variable_extraction u := rfl

omit [Field S] in
theorem elim_applied_to : Sum.elim c (Sum.elim u w) y_false = nonarchimedean_abs_val_pow u := rfl

theorem aeval_subst_lift_polynomial (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim c (Sum.elim u w)) (subst embed_fin_s y_false (partial_derivative_expansion.lift Sum.inl f)) =
      poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) f := by
  rw [subst_then_aeval_equals_custom_eval, lift_commutes_with_evaluation]
  rfl

theorem aeval_w_prime_times_a_product : aeval (Sum.elim c (Sum.elim u w)) (wronskian_denominator 𝒮) =
    poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (𝒮.A l) * poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) 𝒮.B) := by
  simp only [wronskian_denominator, map_mul, map_prod, aeval_subst_lift_polynomial]

theorem aeval_coefficient_formula [Fintype γ] (i : σ) (p : Fin (card σ) ⊕ Fin s)
    (hW : poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (Polynomial.derivative 𝒮.W) ≠ 0)
    (hA : poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (𝒮.A (.inl i)) ≠ 0) (hB : poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) 𝒮.B ≠ 0) :
    aeval (Sum.elim c (Sum.elim u w)) (indicator_map 𝒮 i p) =
      poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (Polynomial.derivative 𝒮.W) *
        poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (𝒮.A (.inl i)) * poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) 𝒮.B *
          eval_component 𝒮 c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (base_variable_extraction u) p (.inl i) := by
  have h := cross_term_evaluation_product_formula 𝒮 Sum.inl (Sum.elim c (Sum.elim u w)) (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (var_map p) (.inl i) hW hA hB
  rw [indicator_map, subst_then_aeval_equals_custom_eval, elim_composition_on, elim_applied_to, h, mul_comm]
  congr 1
  rcases p with b | j
  · simp only [eval_component, Sum.elim_inl]
    congr 1
    funext k
    rcases k with k | j <;> simp [var_map, eval_at_derivation, base_variable_extraction]
  · simp only [eval_component, Sum.elim_inr]
    congr 1
    funext k
    rcases k with k | j' <;> simp [var_map, eval_at_derivation, Pi.single_apply, apply_ite]

end Poly

section Equivalence
variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r n : ℕ} {S : Type} [Field S]
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (c : γ → S) (u : variable_index_type_bounded_solvability_iteration γ σ s r n → S)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem nonvanishing_from_valid_point {t : Fin s → S} {ϑ : S} (h : 𝒮.place_good_condition c t ϑ) :
    poly_eval_via_split_hom c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 ∧ ∀ l, poly_eval_via_split_hom c t ϑ (𝒮.A l) ≠ 0 ∧ poly_eval_via_split_hom c t ϑ 𝒮.B ≠ 0 :=
  ⟨h.2.1, fun l => div_ne_zero_iff.mp (h.2.2 l)⟩

theorem equations_satisfiable_iff_solution_exists : (𝒮.place_good_condition c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) ∧ 𝒮.surjectivity_of_solution_map c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (base_variable_extraction u)) ↔
    ∃ w : index_type_sigma_s σ s → S, ∀ j, aeval (Sum.elim c (Sum.elim u w)) (eqns 𝒮 j) = 0 := by
  constructor
  · rintro ⟨hreg, h_deformation⟩
    have h_level_bounds := (nondegeneracy_iff 𝒮 c _ _).mp hreg
    obtain ⟨hW, hAB⟩ := nonvanishing_from_valid_point 𝒮 c hreg
    rw [surjectivity_iff_matrix, matrix_scaling_surjectivity _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, matrix_border_surjectivity.surjective_iff_right_invertible] at h_deformation
    obtain ⟨R, hR⟩ := h_deformation
    refine ⟨Sum.elim (fun _ => (poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (Polynomial.derivative 𝒮.W) *
      ∏ l, (poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (𝒮.A l) * poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) 𝒮.B))⁻¹)
        fun q => R q.1 q.2, ?_⟩
    rintro (_ | _ | ⟨i, i'⟩)
    · simp only [eqns, aeval_subst_lift_polynomial]
      exact h_level_bounds.1
    · simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_w_prime_times_a_product, Sum.elim_inr, Sum.elim_inl]
      rw [inv_mul_cancel₀ h_level_bounds.2, sub_self]
    · have e := fun p => aeval_coefficient_formula 𝒮 c u (Sum.elim (fun _ => (poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u)
        (Polynomial.derivative 𝒮.W) * ∏ l, (poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) (𝒮.A l) *
          poly_eval_via_split_hom c (auxiliary_variable_extraction u) (nonarchimedean_abs_val_pow u) 𝒮.B))⁻¹) fun q => R q.1 q.2) i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
      have h_ev_eq_2 := congrFun (congrFun hR i) i'
      rw [Matrix.mul_apply, Matrix.one_apply] at h_ev_eq_2
      simp only [Matrix.of_apply] at h_ev_eq_2
      simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, h_ev_eq_2]
      split_ifs <;> simp
  · rintro ⟨w, hw⟩
    have h1 := hw (.inl ())
    have h2 := hw (.inr (.inl ()))
    simp only [eqns, aeval_subst_lift_polynomial] at h1
    simp only [eqns, map_sub, map_mul, aeval_X, map_one, aeval_w_prime_times_a_product, Sum.elim_inr, sub_eq_zero] at h2
    have hreg := (nondegeneracy_iff 𝒮 c _ _).mpr ⟨h1, right_ne_zero_of_mul_eq_one h2⟩
    refine ⟨hreg, ?_⟩
    obtain ⟨hW, hAB⟩ := nonvanishing_from_valid_point 𝒮 c hreg
    rw [surjectivity_iff_matrix, matrix_scaling_surjectivity _ _ fun i => mul_ne_zero (mul_ne_zero hW (hAB (.inl i)).1)
      (hAB (.inl i)).2, matrix_border_surjectivity.surjective_iff_right_invertible]
    refine ⟨Matrix.of fun p i' => w (.inr (p, i')), ?_⟩
    ext i i'
    have h3 := hw (.inr (.inr (i, i')))
    have e := fun p => aeval_coefficient_formula 𝒮 c u w i p hW (hAB (.inl i)).1 (hAB (.inl i)).2
    simp only [eqns, map_sub, map_sum, map_mul, aeval_X, e, Sum.elim_inr, sub_eq_zero] at h3
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [h3]
    split_ifs <;> simp

end Equivalence

section approximation_condition_weighted_triple_approximation
variable {γ σ : Type} [Fintype γ] [Fintype σ] {s r n g : ℕ} (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r))

omit [Fintype γ] [Fintype σ] in
theorem bounded_degree_subtraction {τ : Type} {b : ℕ} {P Q : MvPolynomial τ ℤ} (hP : main_estimates_and_descent b P) (hQ : main_estimates_and_descent b Q) :
    main_estimates_and_descent (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact add_height_succ hP (neg_ball_containment_algebraic_dependence hQ)

omit [Fintype γ] [Fintype σ] in
theorem one_isDiv {τ : Type} (b : ℕ) : main_estimates_and_descent b (1 : MvPolynomial τ ℤ) := by
  simpa using int_coeff_bounded (σ := τ) (g := b) (m := 1) (by simpa using Nat.one_le_two_pow)

omit [Fintype γ] in
theorem bounded_degree_substitution_degree_system (p : Fin (card σ) ⊕ Fin s) (k : γ ⊕ Fin s) :
    main_estimates_and_descent (g + 1) (var_map (r := r) (n := n) p k) := by
  rcases p with b | j <;> rcases k with k | j'
  · exact poly_degree_monotone_algebraic_independence_bounding (by omega) (variable_has_bounded_coeff _)
  · exact coeff_bound_zero_coefficient_bound_shift _
  · exact coeff_bound_zero_coefficient_bound_shift _
  · simp only [var_map, Sum.elim_inr, Pi.single_apply]
    split_ifs
    · exact one_isDiv _
    · exact coeff_bound_zero_coefficient_bound_shift _

omit [Fintype γ] in
theorem bounded_degree_subst_polynomial {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : conditions g g f) :
    main_estimates_and_descent (4 * g + 1) (subst (embed_fin_s (σ := σ) (r := r) (n := n)) y_false (partial_derivative_expansion.lift Sum.inl f)) :=
  poly_degree_monotone_algebraic_independence_bounding (by omega) (subst_preserves_degree_bound _ _ (lift_preserves_height_bound_partial_deriv_sum_properties Sum.inl_injective hf))

omit [Fintype γ] in
theorem bounded_degree_subst_derivative {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : conditions g g f) :
    main_estimates_and_descent (4 * g + 1)
      (subst (embed_fin_s (σ := σ) (r := r) (n := n)) y_false (partial_derivative_expansion.lift Sum.inl (Polynomial.derivative f))) :=
  poly_degree_monotone_algebraic_independence_bounding (by omega) (subst_preserves_degree_bound _ _ (lift_preserves_height_bound_partial_deriv_sum_properties Sum.inl_injective (derivative_bound_preservation hf)))

omit [Fintype γ] in
theorem bounded_degree_w_prime_times_a_product (hW : conditions g g 𝒮.W) (hB : conditions g g 𝒮.B) (hA : ∀ l, conditions g g (𝒮.A l)) :
    main_estimates_and_descent ((4 * g + 1) + (card σ + r) * ((4 * g + 1) + (4 * g + 1))) (wronskian_denominator (n := n) 𝒮) := by
  rw [wronskian_denominator, map_mul, map_prod]
  simp_rw [map_mul]
  have := gheight_finset_prod Finset.univ _ fun l _ =>
    coeff_bound_mul_coefficient_bound_shift (bounded_degree_subst_polynomial (σ := σ) (r := r) (n := n) (hA l)) (bounded_degree_subst_polynomial hB)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
  exact coeff_bound_mul_coefficient_bound_shift (bounded_degree_subst_derivative hW) this

theorem bounded_degree_coefficient_polynomial (hγ : card γ ≤ g) (hW : conditions g g 𝒮.W) (hB : conditions g g 𝒮.B) (hA : ∀ l, conditions g g (𝒮.A l))
    (i : σ) (p : Fin (card σ) ⊕ Fin s) : main_estimates_and_descent (16 * g + s + 21) (indicator_map (n := n) 𝒮 i p) := by
  have mono : ∀ {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}, conditions g g f → conditions (g + 1) (g + 1) f :=
    fun hf => ⟨hf.1.trans (by omega), fun k => poly_degree_monotone_algebraic_independence_bounding (by omega) (hf.2 k)⟩
  have h := subst_preserves_degree_bound (embed_fin_s (σ := σ) (r := r) (n := n)) y_false
    (cross_term_height_bound 𝒮 Sum.inl_injective (bounded_degree_substitution_degree_system p) (mono hW) (mono hB) (.inl i) (mono (hA _)))
  exact poly_degree_monotone_algebraic_independence_bounding (by omega) h

variable [DecidableEq σ]

theorem bounded_cardinality_eqns_solvability (hγ : card γ ≤ g) (hW : conditions g g 𝒮.W) (hB : conditions g g 𝒮.B) (hA : ∀ l, conditions g g (𝒮.A l))
    (j : Unit ⊕ Unit ⊕ (σ × σ)) : main_estimates_and_descent (16 * (card σ + r + s + g + 2) ^ 2) (eqns (n := n) 𝒮 j) := by
  have hN : 2 ≤ card σ + r + s + g + 2 := by omega
  have hsq : 2 * (card σ + r + s + g + 2) ≤ (card σ + r + s + g + 2) ^ 2 := by nlinarith
  rcases j with _ | _ | ⟨i, i'⟩
  · refine poly_degree_monotone_algebraic_independence_bounding ?_ (bounded_degree_subst_polynomial (σ := σ) (r := r) (n := n) hW)
    nlinarith
  · have h := bounded_degree_subtraction
      (coeff_bound_mul_coefficient_bound_shift (variable_has_bounded_coeff (.inr (.inr (.inl ())) : index_type_full_substitution_degree_system γ σ s r n)) (bounded_degree_w_prime_times_a_product 𝒮 hW hB hA))
      (one_isDiv _)
    refine poly_degree_monotone_algebraic_independence_bounding ?_ h
    have hm := Nat.mul_le_mul (show card σ + r ≤ card σ + r + s + g + 2 by omega)
      (show 4 * g + 1 + (4 * g + 1) ≤ 8 * (card σ + r + s + g + 2) by omega)
    nlinarith
  · have hs := order_bound_sum Finset.univ _ fun p _ =>
      coeff_bound_mul_coefficient_bound_shift (bounded_degree_coefficient_polynomial 𝒮 hγ hW hB hA i p) (variable_has_bounded_coeff (.inr (.inr (.inr (p, i'))) : index_type_full_substitution_degree_system γ σ s r n))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hs
    have hc : main_estimates_and_descent (16 * g + s + 21 + 1 + (card σ + s))
        (if i = i' then 1 else 0 : MvPolynomial (index_type_full_substitution_degree_system γ σ s r n) ℤ) := by
      split_ifs
      · exact one_isDiv _
      · exact coeff_bound_zero_coefficient_bound_shift _
    refine poly_degree_monotone_algebraic_independence_bounding ?_ (bounded_degree_subtraction hs hc)
    nlinarith

end approximation_condition_weighted_triple_approximation

end substitution_degree_system

open substitution_degree_system in
theorem single_iteration_bounded_bounded_solvability_iteration_3 : single_iteration_bounded_bounded_solvability_iteration_2 := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS
  obtain ⟨hγ, hW, hB, hA, -⟩ := hS
  have ha' : card σ + r + 1 ≤ a := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha
  have hX : 64 * (a + g + 2) ^ 2 ≤ G g := by
    have h1 : 2 ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ 6 * (a + g + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 6)
    have h2 : (a + g + 2) ^ 6 * (a + g + 2) ^ 2 ≤ (a + g + 2) ^ (a + 10) ^ 2 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    exact (h1.trans h2).trans (hG.2 g)
  have hN : 16 * (card σ + r + s + g + 2) ^ 2 ≤ 64 * (a + g + 2) ^ 2 := by
    have : card σ + r + s + g + 2 ≤ 2 * (a + g + 2) := by omega
    calc 16 * (card σ + r + s + g + 2) ^ 2 ≤ 16 * (2 * (a + g + 2)) ^ 2 := by gcongr
      _ = 64 * (a + g + 2) ^ 2 := by ring
  refine ⟨index_type_sigma_s σ s, Unit ⊕ Unit ⊕ (σ × σ), inferInstance, inferInstance, eqns 𝒮, ?_,
    fun j => poly_degree_monotone_algebraic_independence_bounding (hN.trans hX) (bounded_cardinality_eqns_solvability 𝒮 hγ hW hB hA j), fun S _ _ c u => equations_satisfiable_iff_solution_exists 𝒮 c u⟩
  simp only [index_type_sigma_s, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
