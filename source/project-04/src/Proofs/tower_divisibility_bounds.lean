import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
import Proofs.polynomial_eval_degree
import Proofs.algebraic_dependence_degree_2
import Proofs.card_bound_equivalence
import Proofs.option_polynomial_transfer
import Proofs.multivariate_degree_support
import Proofs.poly_approximation_scaling
import Proofs.derivation_aeval_identity
set_option autoImplicit false
open MvPolynomial reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open hilbert_function_degree_bounds (T_inequality_via_sum_indices T_lower_bound_via_x shifted_iterate_le_self tower_le_monotone shifted_iterate_monotone)
open hilbert_function_degree_bounds.B.Z (mv_poly_approximation_monotone X_is_unit base_parameter_b box_power height_of_sub height_mul_approximation_height_integral height_of_rename_algebraic_adjoin_dependence height_of_coeff_via_option_equiv aeval_commute_algHom optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence)
open Fintype (card)
open scoped Classical
noncomputable section
namespace effective_complexity_bounds.K
namespace mv_poly_8_vars

variable {ι σ κ : Type} {g g' : ℕ}
theorem vdiv_aeval_substitution {P : MvPolynomial σ ℤ} (b : main_estimates_and_descent g P) {f : σ → MvPolynomial κ ℤ} (h : ∀ i, main_estimates_and_descent g' (f i)) :
    main_estimates_and_descent (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := hilbert_function_degree_bounds.interleaved_element_construction σ κ g g' P P
  exact k b f h
theorem vdiv_sum_and_product [Fintype κ] {f : κ → MvPolynomial σ ℤ} (h : ∀ i, main_estimates_and_descent g (f i)) :
    main_estimates_and_descent (g + card κ) (∑ i, f i) ∧ main_estimates_and_descent (card κ * g) (∏ i, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := hilbert_function_degree_bounds.interleaved_element_construction σ κ g g 0 0
  exact k _ f fun i _ => h i
theorem vdiv_coefficient_extraction {R : MvPolynomial (σ ⊕ κ) ℤ} (b : main_estimates_and_descent g R) (m : σ →₀ ℕ) : main_estimates_and_descent g ((sumAlgEquiv ℤ σ κ R).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := hilbert_function_degree_bounds.interleaved_element_construction σ κ g g 0 0
  exact k R b m
theorem word_map_in_power {P : MvPolynomial σ ℤ} (b : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) ∧ ∀ i, main_estimates_and_descent (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, k, -, -, -, k', -⟩ := hilbert_function_degree_bounds.interleaved_element_construction σ σ g g P P
  exact ⟨k b, k' b⟩
theorem tower_lower_bound (g : ℕ) : g + 65536 ≤ hilbert_function_degree_bounds.T 0 g := le_rfl
theorem sum_deriv_f_eval (k g : ℕ) : 1 ≤ hilbert_function_degree_bounds.T k g := le_trans (by decide : 1 ≤ 65536) (hilbert_function_degree_bounds.shifted_iterate_satisfies_predicate k g)
theorem tower_bounded_by_base_polynomial_evaluation_and_height {k a : ℕ} (h : a ≤ hilbert_function_degree_bounds.T k g) (e : k ≤ 99 := by omega) : a ≤ U 1 g := h.trans (T_small_le_U_succ (c := 0) (U_lower_bound 0 g) e)
theorem scale_param (j k n : ℕ) (h : j + k + 1 ≤ n := by omega) : hilbert_function_degree_bounds.T j (hilbert_function_degree_bounds.T k g) ≤ hilbert_function_degree_bounds.T n g := hilbert_function_degree_bounds.T_monotone_in_both_args (tower_le_monotone le_rfl) h le_rfl
theorem vdiv_implies_at_least_one {a : dual_algebraic_closure_Q} (h : dimension_parameters g a) : 1 ≤ g :=
  let ⟨_, o, d, _, e⟩ := polynomial_coefficient_height_bounds.algebraic_degree_iff_poly_bound.1 h
  (Polynomial.natDegree_pos_of_aeval_root o e fun x z => by simpa using z).trans_le d
theorem vdiv_poly_implies_at_least_one {P : MvPolynomial σ dual_algebraic_closure_Q} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) : 1 ≤ g := vdiv_implies_at_least_one (h.2 0)

def efficient_domain_existence (g : ℕ) : Finset dual_algebraic_closure_Q := (polynomial_coefficient_height_bounds.encard_cover_bound g).choose
theorem mem_small_element_set_iff {a : dual_algebraic_closure_Q} : a ∈ efficient_domain_existence g ↔ dimension_parameters g a := (Set.ext_iff.1 (polynomial_coefficient_height_bounds.encard_cover_bound g).choose_spec.1 a).symm
theorem small_element_set_cardinality_bound : card (efficient_domain_existence g) ≤ hilbert_function_degree_bounds.T 10 g := (Fintype.card_coe _).trans_le (polynomial_coefficient_height_bounds.encard_cover_bound g).choose_spec.2
theorem cons_bit [Fintype σ] (c : card σ ≤ g) : card (σ ⊕ efficient_domain_existence g) ≤ hilbert_function_degree_bounds.T 11 g :=
  Fintype.card_sum.trans_le (T_inequality_via_sum_indices 1 10 (.add (.le_of_le_R (T_lower_bound_via_x 10 c)) (.le_of_le_R small_element_set_cardinality_bound)))
theorem exists_integer_poly_lift_polynomial_evaluation_and_height [Fintype σ] (c : card σ ≤ g) {Q : MvPolynomial σ dual_algebraic_closure_Q} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g Q) : ∃ P : MvPolynomial (σ ⊕ efficient_domain_existence g) ℤ,
    main_estimates_and_descent (hilbert_function_degree_bounds.T 4 g) P ∧ ∀ (B : Type) [CommRing B] [Algebra dual_algebraic_closure_Q B] (ξ : σ → B),
      int_mv_polynomial_eval (Sum.elim ξ fun n : efficient_domain_existence g => algebraMap dual_algebraic_closure_Q B n) P = aeval ξ Q := by
  have x : ∀ {j}, hilbert_function_degree_bounds.Le j (hilbert_function_degree_bounds.T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (monomial m 1) * X (.inr ⟨_, mem_small_element_set_iff.2 (h.2 m)⟩),
    mv_poly_approximation_monotone (transcendence_cone_data.product_D_functional fun m k => transcendence_cone_data.monomial_X_mul_ball_containment m ((le_totalDegree k).trans h.1) _ _) ((Nat.add_le_add_left (transcendence_cone_data.support_function_set h.1) _).trans
      (T_inequality_via_sum_indices 4 0 (.add (.add x .le_of_le_default) (.pow (.add x .le_of_le_default) (x.Le_antitone c))))), fun B _ _ ξ => ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_rename, aeval_monomial, aeval_monomial, aeval_X, map_one, one_mul]
  exact mul_comm _ _
theorem eval_preserves_small_height [Fintype ι] {c : ι → dual_algebraic_closure_Q} {H : MvPolynomial ι ℤ} (l : card ι ≤ g) (h : ∀ i, dimension_parameters g (c i)) (b : main_estimates_and_descent g H) :
    dimension_parameters (hilbert_function_degree_bounds.T 20 g) (int_mv_polynomial_eval c H) :=
  lie_algebra_integral_bounds.norm_map_2.2 ((bounded_ackermann_dependence_framework.algebraic_identity_TEPQ dual_algebraic_closure_Q Empty ι g Empty.elim c algebraicIndependent_empty_type (Nat.zero_le _) l fun i => lie_algebra_integral_bounds.norm_map_2.1 (h i)).2.1 _
    ⟨H, 1, b, box_power, by rw [map_one]; exact one_ne_zero, by rw [map_one]; exact one_mul _⟩)
theorem substitution_preserves_bounded_height [Fintype κ] {H : MvPolynomial ι ℤ} {f : ι → MvPolynomial κ dual_algebraic_closure_Q} (c : card κ ≤ g) (b : main_estimates_and_descent g H)
    (h : ∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds g (f i)) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (hilbert_function_degree_bounds.T 31 g) (int_mv_polynomial_eval f H) := by
  refine ⟨(aeval_total_degree_bound_polynomial_evaluation_and_height f H fun i => (h i).1).trans (T_inequality_via_sum_indices 1 0 (.mul (.le_of_le_R (T_lower_bound_via_x 0 b.1)) (.le_of_le_R (shifted_iterate_le_self 0 g)))), fun m => ?_⟩
  choose F hF e using fun i => exists_integer_poly_lift_polynomial_evaluation_and_height c (h i)
  have r : int_mv_polynomial_eval f H = int_mv_polynomial_eval (Sum.elim X fun n : efficient_domain_existence g => algebraMap dual_algebraic_closure_Q (MvPolynomial κ dual_algebraic_closure_Q) n) (aeval F H) :=
    (congrArg (fun c => int_mv_polynomial_eval c H) (_root_.funext fun i => ((e i _ X).trans (aeval_X_left_apply _)).symm)).trans (aeval_aeval_composition_polynomial_evaluation_and_height _ F H).symm
  rw [r, aeval_coeff_sum_alg_equiv (fun n : efficient_domain_existence g => (n : dual_algebraic_closure_Q))]
  exact (eval_preserves_small_height small_element_set_cardinality_bound (fun n => (mem_small_element_set_iff.1 n.2).mono (shifted_iterate_le_self 10 g)) (vdiv_coefficient_extraction (mv_poly_approximation_monotone (vdiv_aeval_substitution b hF)
    (T_inequality_via_sum_indices 2 4 (.add (.le_of_le_R (shifted_iterate_le_self 4 g)) (.mul (.le_of_le_R (shifted_iterate_le_self 4 g)) (.le_of_le_R le_rfl))))) m)).mono (scale_param 20 10 31)
theorem bind1_preserves_bounded_height [Fintype σ] [Fintype κ] {P : MvPolynomial σ dual_algebraic_closure_Q} {f : σ → MvPolynomial κ dual_algebraic_closure_Q} (c : card σ ≤ g) (c' : card κ ≤ g)
    (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (hf : ∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds g (f i)) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (hilbert_function_degree_bounds.T 36 g) (bind₁ f P) := by
  obtain ⟨R, b, e⟩ := exists_integer_poly_lift_polynomial_evaluation_and_height c h
  have : monomial_product_eval_multilinear_expansion_and_weighted_bounds (hilbert_function_degree_bounds.T 31 (hilbert_function_degree_bounds.T 4 g)) (aeval f P) := by
    rw [← e _ f]
    refine substitution_preserves_bounded_height (T_lower_bound_via_x 4 c') b ?_
    rintro (i | n)
    exacts [(hf i).mono (shifted_iterate_le_self 4 g), (constant_polynomial_valuation (vdiv_poly_implies_at_least_one h) (mem_small_element_set_iff.1 n.2)).mono (shifted_iterate_le_self 4 g)]
  exact this.mono (scale_param 31 4 36)
theorem iterated_bind1_preserves_bounded_height [Fintype σ] {P : MvPolynomial σ dual_algebraic_closure_Q} {f : σ → MvPolynomial σ dual_algebraic_closure_Q} (c : card σ ≤ g) (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P)
    (hf : ∀ i, monomial_product_eval_multilinear_expansion_and_weighted_bounds g (f i)) (b : ℕ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds ((bounded_ackermann_dependence_framework.A 0)^[b] g) ((bind₁ f)^[b] P) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    have l := bounded_ackermann_dependence_framework.A_iterate_increasing 0 b g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (bind1_preserves_bounded_height (c.trans l) (c.trans l) ih fun i => (hf i).mono l).mono (bounded_ackermann_dependence_framework.T_bound_by_A_effective_complexity_bounds 0 (by omega) le_rfl)
theorem pderiv_preserves_bounded_height {P : MvPolynomial σ dual_algebraic_closure_Q} (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (i : σ) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (hilbert_function_degree_bounds.T 21 g) (pderiv i P) := by
  refine ⟨(pderiv_total_degree_and_coeff_structure P i).1.trans (T_lower_bound_via_x 21 h.1), fun m => ?_⟩
  have := tower_lower_bound g
  obtain e | ⟨m', n, l, e⟩ := (pderiv_total_degree_and_coeff_structure P i).2 m
  · rw [e]; exact zero_valuation_bound (sum_deriv_f_eval _ _)
  · rw [e]
    exact (eval_preserves_small_height (g := hilbert_function_degree_bounds.T 0 g) (Fintype.card_unit.trans_le (sum_deriv_f_eval _ _)) (fun _ => (h.2 m').mono (shifted_iterate_le_self 0 g)) (mv_poly_approximation_monotone (height_mul_approximation_height_integral (X_is_unit ())
      (base_parameter_b (g := g) ((Int.natAbs_natCast n).trans_le ((l.trans h.1).trans Nat.lt_two_pow_self.le)))) (by omega))).mono (scale_param 20 0 21)
theorem map_int_poly_bounded_height {H : MvPolynomial σ ℤ} (b : main_estimates_and_descent g H) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (g + 2) (map (algebraMap ℤ dual_algebraic_closure_Q) H) :=
  ⟨(map_total_degree_bound_polynomial_evaluation_and_height _ H).trans (b.1.trans le_self_add), fun m => ⟨X () - C (H.coeff m), X_sub_C_ne_zero_2 _, height_of_sub (g := g + 1) (mv_poly_approximation_monotone (X_is_unit ()) (by omega))
    (mv_poly_approximation_monotone (base_parameter_b ((coeff_natAbs_le_support_sum_polynomial_evaluation_and_height H m).trans b.2)) (by omega)), by simp [coeff_map]⟩⟩
theorem encard_bounded_height_polys [Fintype σ] (c : card σ ≤ g) : {P : MvPolynomial σ dual_algebraic_closure_Q | monomial_product_eval_multilinear_expansion_and_weighted_bounds g P}.encard ≤ (hilbert_function_degree_bounds.T 21 g : ℕ) := by
  have : {P : MvPolynomial σ dual_algebraic_closure_Q | monomial_product_eval_multilinear_expansion_and_weighted_bounds g P} ⊆ (fun H => int_mv_polynomial_eval (Sum.elim X fun n : efficient_domain_existence g => algebraMap dual_algebraic_closure_Q (MvPolynomial σ dual_algebraic_closure_Q) n) H) ''
      {H | main_estimates_and_descent (hilbert_function_degree_bounds.T 4 g) H} := fun P h =>
    let ⟨R, b, e⟩ := exists_integer_poly_lift_polynomial_evaluation_and_height c h; ⟨R, b, (e _ X).trans (aeval_X_left_apply _)⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ((hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds.card_bound_trivial _ _).trans (Nat.cast_le.2
    (tower_le_monotone (k := 12) (T_inequality_via_sum_indices 1 11 (.add (.le_of_le_R (shifted_iterate_monotone (by omega) le_rfl)) (.le_of_le_R (cons_bit c))))))))
theorem pull {A L K : Type} [CommRing A] [IsDomain A] [CommRing L] [CommRing K] (φ : A →+* L) (hφ : Function.Injective φ)
    (ψ : A →+* K) {β : A} {t : σ → A} (n : β ≠ 0) (z : ψ β = 0) (h : bounded_dependence_with_constant g (φ ∘ t) (φ β)) : bounded_algebraic_dependence g (ψ ∘ t) := by
  obtain ⟨H, o, b, e⟩ := h
  have e' : aeval (fun o : Option σ => o.elim β t) H = 0 := hφ (by
    rw [aeval_commute_algHom, map_zero]
    exact (congrArg (fun c => aeval c H) (_root_.funext fun o => by cases o <;> rfl)).trans e)
  obtain ⟨j, a, d, hd⟩ := eval2_zero_divisibility _ β n _ ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 o) ((optionEquivLeft_eval2_aeval_algebraic_adjoin_dependence β t H).trans e')
  exact ⟨_, a, height_of_coeff_via_option_equiv b j, (aeval_commute_algHom ψ t _).symm.trans ((congrArg ψ hd).trans (by rw [map_mul, z, zero_mul]))⟩

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [Fintype κ] {y : κ → K} (i : AlgebraicIndependent dual_algebraic_closure_Q y) (c : card κ ≤ g)
section
include i
omit [Fintype κ] in
theorem not_small_height : ¬ bounded_algebraic_dependence g y := fun ⟨P, o, _, e⟩ =>
  o (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ dual_algebraic_closure_Q).injective_int) P e)
include c
theorem y_satisfies_witness_properties : (1 ≤ g → ∀ t, cardinality_bounded_dependence_with_constant y g (y t)) ∧ ∀ a, dimension_parameters g a → cardinality_bounded_dependence_with_constant y g (algebraMap dual_algebraic_closure_Q K a) :=
  (bounded_ackermann_dependence_framework.algebraic_identity_TEPQ K κ Empty g y Empty.elim i c (Nat.zero_le _) (·.elim)).2.2.2.2
theorem eval_witness_bounded_height [Fintype σ] (c' : card σ ≤ g) {w : σ → K} (hw : ∀ l, cardinality_bounded_dependence_with_constant y g (w l)) {a : K} (h : exists_bounded_degree_ratio_representation g w a) : cardinality_bounded_dependence_with_constant y (hilbert_function_degree_bounds.T 32 g) a := by
  obtain ⟨p, q, hp, hq, n, e⟩ := h
  obtain ⟨P, conditional_selector, nonvanishing_product_lambda_action_and_filtration⟩ := exists_integer_poly_lift_polynomial_evaluation_and_height c' hp
  obtain ⟨Q, bQ, ring_of_integers_equiv_primitive_recursive_computability⟩ := exists_integer_poly_lift_polynomial_evaluation_and_height c' hq
  rw [← ring_of_integers_equiv_primitive_recursive_computability K w] at n e
  rw [← nonvanishing_product_lambda_action_and_filtration K w] at e
  refine ((bounded_ackermann_dependence_framework.algebraic_identity_TEPQ K κ (σ ⊕ efficient_domain_existence g) (hilbert_function_degree_bounds.T 11 g) y (Sum.elim w fun n : efficient_domain_existence g => algebraMap dual_algebraic_closure_Q K n) i (T_lower_bound_via_x 11 c) (cons_bit c') ?_).2.1 a
    ⟨P, Q, mv_poly_approximation_monotone conditional_selector (shifted_iterate_monotone (by omega) le_rfl), mv_poly_approximation_monotone bQ (shifted_iterate_monotone (by omega) le_rfl), n, e⟩).mono (scale_param 20 11 32)
  rintro (l | n)
  exacts [(hw l).mono (shifted_iterate_le_self 11 g), ((y_satisfies_witness_properties i c).2 _ (mem_small_element_set_iff.1 n.2)).mono (shifted_iterate_le_self 11 g)]
theorem count_both_true_false : {a | cardinality_bounded_dependence_with_constant y g a}.encard ≤ (hilbert_function_degree_bounds.T 12 g : ℕ) := by
  obtain ⟨s, l, h⟩ := option_polynomial_transfer.encard_cover_bound (c := g) (not_small_height i)
  have x : ∀ {j}, hilbert_function_degree_bounds.Le j (hilbert_function_degree_bounds.T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  have a : g + card (Option κ) ≤ hilbert_function_degree_bounds.T 2 g := by
    rw [Fintype.card_option]; exact T_inequality_via_sum_indices 2 0 (.add x (.add (x.Le_antitone c) .le_of_le_default))
  refine (Set.encard_le_encard (t := s) fun a k => h a k.2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact l.trans (T_inequality_via_sum_indices 1 11 (.mul (.le_of_le_R (tower_le_monotone (j := 8) (k := 2) a)) (.le_of_le_R (shifted_iterate_le_self 11 g))))
theorem derivation_preserves_predicate {a : K} (h : cardinality_bounded_dependence_with_constant y g a) (δ : Derivation dual_algebraic_closure_Q K K) (hδ : ∀ t, cardinality_bounded_dependence_with_constant y g (δ (y t))) : cardinality_bounded_dependence_with_constant y (hilbert_function_degree_bounds.T 27 g) (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  obtain ⟨ρ, b, e, n⟩ := hilbert_function_degree_bounds.B.eigenvalue_lattice_bounds.small_norm_equiv K κ y a g (not_small_height i) h.2
  have x : ∀ {j}, hilbert_function_degree_bounds.Le j (hilbert_function_degree_bounds.T 0 g) g := .le_of_le_R (shifted_iterate_le_self 0 g)
  have delta_le_v0_times_2T : hilbert_function_degree_bounds.Le 4 (hilbert_function_degree_bounds.T 0 g) (2 * (2 ^ g * g)) := .mul .le_of_le_default (.mul (.pow .le_of_le_default x) x)
  have k := height_chain_conjectures.v_condition_univ_linear_bound.chain_property δ (fun o : Option κ => o.elim a y) ρ
  rw [e, map_zero, Fintype.sum_option] at k
  refine ((bounded_ackermann_dependence_framework.algebraic_identity_TEPQ K κ (Option κ ⊕ κ) (hilbert_function_degree_bounds.T 6 g) y (Sum.elim (fun o => o.elim a y) fun t => δ (y t)) i (T_lower_bound_via_x 6 c) ?_ ?_).2.1 (δ a)
    ⟨-∑ t, X (.inr t) * rename .inl (pderiv (some t) ρ), rename .inl (pderiv none ρ),
      mv_poly_approximation_monotone (word_map_in_power (vdiv_sum_and_product fun t => height_mul_approximation_height_integral (X_is_unit _) (height_of_rename_algebraic_adjoin_dependence ((word_map_in_power b).2 _) _)).1).1 (T_inequality_via_sum_indices 6 0 (.add (.add .le_of_le_default delta_le_v0_times_2T) (x.Le_antitone c))),
      mv_poly_approximation_monotone (height_of_rename_algebraic_adjoin_dependence ((word_map_in_power b).2 _) _) (T_inequality_via_sum_indices 4 0 delta_le_v0_times_2T), by rw [aeval_rename]; exact n, ?_⟩).mono (scale_param 20 6 27)
  · rw [Fintype.card_sum, Fintype.card_option]
    exact T_inequality_via_sum_indices 2 0 (.add (.add (x.Le_antitone c) .le_of_le_default) (x.Le_antitone c))
  · rintro ((_ | t) | t)
    exacts [h.mono (shifted_iterate_le_self 6 g), (y_satisfies_witness_properties i (T_lower_bound_via_x 6 c)).1 (sum_deriv_f_eval _ _) t, (hδ t).mono (shifted_iterate_le_self 6 g)]
  · simp only [map_neg, map_sum, map_mul, aeval_rename, aeval_X]
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left k.symm)
end
omit [Fintype κ] in
theorem schwarz_lemma_type_bound_polynomial_evaluation_and_height [Fintype σ] (c : card σ ≤ g) {z : σ → K} {P : MvPolynomial σ dual_algebraic_closure_Q} (o : P ≠ 0) (h : monomial_product_eval_multilinear_expansion_and_weighted_bounds g P) (e : aeval z P = 0) :
    bounded_algebraic_dependence (hilbert_function_degree_bounds.T 33 g) z := by
  obtain ⟨L, _, _, φ, hφ, i, v⟩ := fraction_ring_exists dual_algebraic_closure_Q σ
  have := tower_lower_bound g
  have s := (eval_witness_bounded_height i (T_lower_bound_via_x 0 c) (T_lower_bound_via_x 0 c) ((y_satisfies_witness_properties i (T_lower_bound_via_x 0 c)).1 (sum_deriv_f_eval _ _)) (aeval_valuation_bound_effective_complexity_bounds (h.mono (shifted_iterate_le_self 0 g)) (by omega))).2
  rw [v] at s
  have r := pull φ.toRingHom hφ (aeval z : MvPolynomial σ dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] K).toRingHom (t := X) o e s
  rw [show ⇑(aeval z : MvPolynomial σ dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] K).toRingHom ∘ X = z from _root_.funext (aeval_X z)] at r
  exact ex_pow_two_monotone (scale_param 32 0 33) r
end mv_poly_8_vars
open mv_poly_8_vars
theorem main_result_polynomial_closure_properties : ranking_property := fun K σ κ _ _ _ _ g c => by
  have degree_param : card σ ≤ g := by omega
  have obtain_pair_2 : card κ ≤ g := by omega
  have := tower_lower_bound g
  refine ⟨fun P h => ⟨fun e => ⟨(homogeneous_component_total_degree_bound P e).trans h.1, fun m => ?_⟩, fun i => (pderiv_preserves_bounded_height h i).mono (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl),
    fun f hf => (bind1_preserves_bounded_height degree_param obtain_pair_2 h hf).mono (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl), fun f hf b l => (iterated_bind1_preserves_bounded_height degree_param h hf b).mono
      ((bounded_ackermann_dependence_framework.A_iterate_bound 0 (by omega) le_rfl).trans (A_small_le_U_succ (c := 0) (U_lower_bound 0 g))), fun f => ?_, fun a ha => ?_⟩, fun f hf => ⟨?_, ?_⟩,
    fun H b => map_int_poly_bounded_height b, (encard_bounded_height_polys degree_param).trans (Nat.cast_le.2 (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl)),
    (power_2 (encard_bounded_height_polys degree_param) Ideal.span fun I h => ⟨_, fun P p => p.2, h⟩).trans
      (Nat.cast_le.2 (tower_bounded_by_base_polynomial_evaluation_and_height (k := 23) (T_inequality_via_sum_indices 2 21 (.pow .le_of_le_default (.le_of_le_R le_rfl))))),
    fun z ⟨P, o, h, e⟩ => ex_pow_two_monotone (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl) (schwarz_lemma_type_bound_polynomial_evaluation_and_height degree_param o h e), fun y i => ⟨(count_both_true_false i obtain_pair_2).trans (Nat.cast_le.2 (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl)),
      fun w hw => ⟨fun a h => (eval_witness_bounded_height i obtain_pair_2 degree_param hw h).mono (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl), fun δ hδ l => (derivation_preserves_predicate i obtain_pair_2 (hw l) δ hδ).mono (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl)⟩⟩⟩
  · rw [coeff_homogeneousComponent]
    split_ifs
    exacts [h.2 m, zero_valuation_bound (vdiv_poly_implies_at_least_one h)]
  · rw [rename_eq_bind1_X]
    exact (bind1_preserves_bounded_height (T_lower_bound_via_x 0 degree_param) (T_lower_bound_via_x 0 obtain_pair_2) (h.mono (shifted_iterate_le_self 0 g)) fun i => mvpoly_variable_in_norm_set (by omega) _).mono (tower_bounded_by_base_polynomial_evaluation_and_height (scale_param 36 0 37))
  · rw [← bind1_C_coeff_zero_eq_aeval (κ := σ)]
    exact ((bind1_preserves_bounded_height degree_param degree_param h fun i => constant_polynomial_valuation (vdiv_poly_implies_at_least_one h) (ha i)).2 0).mono (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl)
  · rw [← (aeval_sum_and_prod_X f).1]
    exact (substitution_preserves_bounded_height (T_lower_bound_via_x 0 degree_param) (mv_poly_approximation_monotone (vdiv_sum_and_product X_is_unit).1 (by omega)) fun l => (hf l).mono (shifted_iterate_le_self 0 g)).mono (tower_bounded_by_base_polynomial_evaluation_and_height (scale_param 31 0 32))
  · rw [← (aeval_sum_and_prod_X f).2]
    exact (substitution_preserves_bounded_height degree_param (mv_poly_approximation_monotone (vdiv_sum_and_product X_is_unit).2 (by omega)) hf).mono (tower_bounded_by_base_polynomial_evaluation_and_height le_rfl)
end effective_complexity_bounds.K
