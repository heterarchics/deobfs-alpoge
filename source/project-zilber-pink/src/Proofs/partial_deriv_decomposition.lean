module
public import Proofs.modified_derivative_jacobian
public import Proofs.coeff_bound_arithmetic_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.partial_derivative_expansion
open Polynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.coefficientwise_boundedness
open bounded_height_framework.elliptic_curve_height_bounds_2.uniform_filtration_lift_structure.has_bound_predicate (sum_abs_coeffs_bounded_complexity_framework multivariate_polynomial_weight_subadditivity)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def partial_deriv_sum (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * poly_eval_via_split_hom c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem s_function_decomposition (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.sc_bound_coefficient c t ϑ z f = partial_deriv_sum c t ϑ z f -
      poly_eval_via_split_hom c t ϑ (derivative f) * partial_deriv_sum c t ϑ z 𝒮.W / poly_eval_via_split_hom c t ϑ (derivative 𝒮.W) := rfl

theorem partial_deriv_sum_additive (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    partial_deriv_sum c t ϑ (z + z') h = partial_deriv_sum c t ϑ z h + partial_deriv_sum c t ϑ z' h := by
  simp only [partial_deriv_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem partial_deriv_sum_smul (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    partial_deriv_sum c t ϑ (a • z) h = a * partial_deriv_sum c t ϑ z h := by
  simp only [partial_deriv_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem partial_deriv_sum_zero (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : partial_deriv_sum c t ϑ 0 h = 0 := by
  simp [partial_deriv_sum]

theorem partial_derivative_log_ratio_additive_in_vector (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (z + z') l = 𝒮.partial_derivative_log_ratio c t ϑ z l + 𝒮.partial_derivative_log_ratio c t ϑ z' l := by
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, s_function_decomposition, partial_deriv_sum_additive]
  ring

theorem polynomial_eval_scalar_mul (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (a • z) l = a * 𝒮.partial_derivative_log_ratio c t ϑ z l := by
  simp only [structure_quotient_projection_lift.partial_derivative_log_ratio, s_function_decomposition, partial_deriv_sum_smul]
  ring

theorem zero_input_gives_zero (l : σ ⊕ Fin r) : 𝒮.partial_derivative_log_ratio c t ϑ 0 l = 0 := by
  simp [structure_quotient_projection_lift.partial_derivative_log_ratio, s_function_decomposition, partial_deriv_sum_zero]

theorem S_function_linearity {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.partial_derivative_log_ratio c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using zero_input_gives_zero 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, partial_derivative_log_ratio_additive_in_vector, polynomial_eval_scalar_mul, ih]

theorem S_sum_elim_decomposition (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z y) l = 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, partial_derivative_log_ratio_additive_in_vector, S_function_linearity]

theorem s_eval_fintype_linear_comb {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.partial_derivative_log_ratio c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, S_function_linearity]

end Linear

section good_hypothesis
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def lifted_partial_deriv_sum (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def quotient_rule_numerator (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  lifted_partial_deriv_sum emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * lifted_partial_deriv_sum emb Z 𝒮.W

def wronskian_style_cross_term (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  quotient_rule_numerator 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - quotient_rule_numerator 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem lift_commutes_with_evaluation (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom p t θ (lift emb h) = poly_eval_via_split_hom (p ∘ emb) t θ h := by
  unfold poly_eval_via_split_hom lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [eval_at_derivation]
  · cases i <;> simp [eval_at_derivation]

theorem substitution_preserves_evaluation_partial_deriv_sum_properties (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    poly_eval_via_split_hom p t θ (lifted_partial_deriv_sum emb Z h) = partial_deriv_sum (p ∘ emb) t θ (fun k => eval_at_derivation p t (Z k)) h := by
  unfold lifted_partial_deriv_sum partial_deriv_sum
  rw [show poly_eval_via_split_hom p t θ = fun a => a.eval₂ (eval_at_derivation p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← lift_commutes_with_evaluation emb p t θ]
  rfl

theorem derivative_substitution_evaluation_formula (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : poly_eval_via_split_hom (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    poly_eval_via_split_hom p t θ (quotient_rule_numerator 𝒮 emb Z h) =
      𝒮.sc_bound_coefficient (p ∘ emb) t θ (fun k => eval_at_derivation p t (Z k)) h * poly_eval_via_split_hom (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), poly_eval_via_split_hom p t θ (a * b) = poly_eval_via_split_hom p t θ a * poly_eval_via_split_hom p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), poly_eval_via_split_hom p t θ (a - b) = poly_eval_via_split_hom p t θ a - poly_eval_via_split_hom p t θ b :=
    fun a b => eval₂_sub _
  rw [quotient_rule_numerator, e', e, e, substitution_preserves_evaluation_partial_deriv_sum_properties, substitution_preserves_evaluation_partial_deriv_sum_properties, lift_commutes_with_evaluation, lift_commutes_with_evaluation, s_function_decomposition]
  field_simp

theorem cross_term_evaluation_product_formula (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : poly_eval_via_split_hom (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : poly_eval_via_split_hom (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : poly_eval_via_split_hom (p ∘ emb) t θ 𝒮.B ≠ 0) :
    poly_eval_via_split_hom p t θ (wronskian_style_cross_term 𝒮 emb Z l) = 𝒮.partial_derivative_log_ratio (p ∘ emb) t θ (fun k => eval_at_derivation p t (Z k)) l *
      (poly_eval_via_split_hom (p ∘ emb) t θ (derivative 𝒮.W) * poly_eval_via_split_hom (p ∘ emb) t θ (𝒮.A l) * poly_eval_via_split_hom (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), poly_eval_via_split_hom p t θ (a * b) = poly_eval_via_split_hom p t θ a * poly_eval_via_split_hom p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), poly_eval_via_split_hom p t θ (a - b) = poly_eval_via_split_hom p t θ a - poly_eval_via_split_hom p t θ b :=
    fun a b => eval₂_sub _
  rw [wronskian_style_cross_term, e', e, e, derivative_substitution_evaluation_formula 𝒮 emb p t θ Z _ hW, derivative_substitution_evaluation_formula 𝒮 emb p t θ Z _ hW,
    lift_commutes_with_evaluation, lift_commutes_with_evaluation, structure_quotient_projection_lift.partial_derivative_log_ratio]
  field_simp

end good_hypothesis

section lifting_structure_weighted_triple_approximation

theorem ball_containment_preserved_under_rename {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : main_estimates_and_descent b P) : main_estimates_and_descent b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem nat_abs_sum_finsum_le {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ u, f i) ≤ ∑ i ∈ u, sum_abs_coeffs_bounded_complexity_framework (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [sum_abs_coeffs_bounded_complexity_framework]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (multivariate_polynomial_weight_subadditivity _ _).trans (Nat.add_le_add_left ih _)

private theorem monomial_weight_bounded_by_coefficient {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem fx_le_total_degree_of_finsupp {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem degree_pderiv {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : main_estimates_and_descent b P) (k : α) :
    main_estimates_and_descent (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show sum_abs_coeffs_bounded_complexity_framework _ ≤ _
    have hP2 : sum_abs_coeffs_bounded_complexity_framework P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc sum_abs_coeffs_bounded_complexity_framework (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (nat_abs_sum_finsum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (monomial_weight_bounded_by_coefficient _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (fx_le_total_degree_of_finsupp m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = sum_abs_coeffs_bounded_complexity_framework P * b := by rw [sum_abs_coeffs_bounded_complexity_framework, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem pderiv_commutes_with_coeff_extract {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem pderiv_preserves_height_bound {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : has_bound_predicate d b h) (k : α) :
    has_bound_predicate d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [pderiv_commutes_with_coeff_extract]; exact degree_pderiv (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [pderiv_commutes_with_coeff_extract, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : structure_quotient_projection_lift γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem lift_preserves_height_bound_partial_deriv_sum_properties (h_next_component : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : has_bound_predicate d b h) : has_bound_predicate d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact ball_containment_preserved_under_rename (h_next_component.sumMap Function.injective_id) (hh.2 j)⟩

theorem substitution_height_bound (h_next_component : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, main_estimates_and_descent g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : has_bound_predicate d g h) :
    has_bound_predicate d (3 * g + 1 + (Fintype.card γ + s)) (lifted_partial_deriv_sum emb Z h) := by
  have log_height_bound_2 : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), has_bound_predicate d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact poly_degree_coeff_bound_monotone (poly_degree_coeff_bound_mul (coeff_bound_const_poly (one_point_weighted_sum_probabilistic_independence_bounds k)) (lift_preserves_height_bound_partial_deriv_sum_properties h_next_component (pderiv_preserves_height_bound hh k))) (by omega) (by omega)
  have := poly_degree_coeff_bound_finset_sum _ _ log_height_bound_2
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem cross_term_height_bound (h_next_component : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ k, main_estimates_and_descent g (Z k)) (hW : has_bound_predicate g g 𝒮.W) (hB : has_bound_predicate g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : has_bound_predicate g g (𝒮.A l)) : has_bound_predicate (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (wronskian_style_cross_term 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), has_bound_predicate g g h →
      has_bound_predicate (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (quotient_rule_numerator 𝒮 emb Z h) := by
    intro h hh
    have h1 := poly_degree_coeff_bound_mul (substitution_height_bound h_next_component one_point_weighted_sum_probabilistic_independence_bounds hh) (lift_preserves_height_bound_partial_deriv_sum_properties h_next_component (derivative_bound_preservation hW))
    have h2 := poly_degree_coeff_bound_mul (lift_preserves_height_bound_partial_deriv_sum_properties h_next_component (derivative_bound_preservation hh)) (substitution_height_bound h_next_component one_point_weighted_sum_probabilistic_independence_bounds hW)
    have h_coeff_eq_15 : has_bound_predicate (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := poly_degree_coeff_bound_monotone h1 (by omega) (by omega)
    have h2' : has_bound_predicate (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := poly_degree_coeff_bound_monotone h2 (by omega) (by omega)
    exact poly_degree_coeff_bound_monotone (poly_degree_coeff_bound_sub h_coeff_eq_15 h2') le_rfl (by omega)
  have h1 := poly_degree_coeff_bound_mul (hS _ hA) (lift_preserves_height_bound_partial_deriv_sum_properties h_next_component hB)
  have h2 := poly_degree_coeff_bound_mul (hS _ hB) (lift_preserves_height_bound_partial_deriv_sum_properties h_next_component hA)
  have h_coeff_eq_15 : has_bound_predicate (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := poly_degree_coeff_bound_monotone h1 (by omega) (by omega)
  have h2' : has_bound_predicate (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := poly_degree_coeff_bound_monotone h2 (by omega) (by omega)
  exact poly_degree_coeff_bound_monotone (poly_degree_coeff_bound_sub h_coeff_eq_15 h2') le_rfl (by omega)

end lifting_structure_weighted_triple_approximation

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.partial_derivative_expansion
