import Proofs.rank_bound_monotonicity
import Proofs.monomial_expansion_ideal

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.analytic_root_selection
open MvPolynomial Finset fast_growing_bounds_algebraic.tower_exp_and_integral_bounds Matrix
open scoped Classical
variable {α β σ : Type} [derivation_basis_structure ℂ α] [derivation_basis_structure ℂ β] [Fintype σ] {R R' N : ℕ} {f g : α → ℂ} {a a' : α} {w w' : base_scale_factor.W}

def is_bounded_degree_poly_eval (R : ℕ) (f : α → ℂ) : Prop := ∃ P, analytic_path_structure R P ∧ ∀ a, f a = ev a P
theorem is_bounded_degree_poly_eval.mono (h : is_bounded_degree_poly_eval R f) (l : R ≤ R') : is_bounded_degree_poly_eval R' f := h.imp fun _ h => ⟨mv_poly_height_bound_mono h.1 l, h.2⟩
theorem is_bounded_degree_poly_eval.co (l : 1 ≤ R) (j : derivation_basis_structure.ι ℂ α) : is_bounded_degree_poly_eval R fun a : α => derivation_basis_structure.e a j := ⟨X j, variable_satisfies l j, fun _ => (eval_X j).symm⟩
theorem is_bounded_degree_poly_eval.integrable_zero_2 (l : 1 ≤ R) : is_bounded_degree_poly_eval R fun _ : α => 0 := ⟨C 0, constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds l), fun _ => (eval_C 0).symm⟩
theorem is_bounded_degree_poly_eval.eq (h : is_bounded_degree_poly_eval R f) (h' : is_bounded_degree_poly_eval R g) (q : Eqv base_scale_factor R w a w' a') : f a = g a ↔ f a' = g a' := by
  obtain ⟨P, p, e⟩ := h
  obtain ⟨Q, p', e'⟩ := h'
  rw [e a, e a', e' a, e' a']
  exact q P Q p p'
theorem predicate_exists_snd (alternating_form : K.bounded_equivalence_instance_one) (b : growth_param_conditions R) (n : to_lex_ordering ℂ α ≤ R) (n' : to_lex_ordering ℂ β ≤ R) {S : α × β → Prop} (h : complex_invariance R S) :
    complex_invariance (A 1 R) fun a => ∃ y, S (a, y) := fun w a w' a' q ⟨y, k⟩ => (alternating_form α β R b n n' w a w' a' q y).imp fun _ e => h _ _ _ _ e k
variable (n : to_lex_ordering ℂ α ≤ R) (l : 2 ≤ R)
include n l
theorem is_bounded_degree_poly_eval.mul (h : is_bounded_degree_poly_eval R f) (h' : is_bounded_degree_poly_eval R g) : is_bounded_degree_poly_eval (nat_poly_bound_growth_bound_predicates^[8] R) fun a => f a * g a :=
  let ⟨P, p, e⟩ := h; let ⟨Q, p', e'⟩ := h'; ⟨P * Q, mv_poly_height_bound_mul n p p' l, fun a => (congrArg₂ (· * ·) (e a) (e' a)).trans (map_mul (eval _) P Q).symm⟩
variable (n' : Fintype.card σ ≤ R) {v : α → σ → ℂ} (boolean_component_weight : ∀ j, is_bounded_degree_poly_eval R (v · j))
include n' boolean_component_weight
theorem is_bounded_degree_poly_eval.ev {T : MvPolynomial σ ℂ} (t : analytic_path_structure R T) : is_bounded_degree_poly_eval (nat_poly_bound_growth_bound_predicates^[28] R) fun a => eval (v a) T := by
  choose P p e using boolean_component_weight
  exact ⟨bind₁ P T, valuation_bind n n' l p t, fun a => ((eval₂Hom_bind₁ (RingHom.id ℂ) _ P T).trans
    (congrArg (eval₂Hom (RingHom.id ℂ) · T) (funext fun j => (e j a).symm))).symm⟩
theorem is_bounded_degree_poly_eval.to_mvpolynomial (k : N ≤ R) {c : α → (σ → Fin (N + 1)) → ℂ} (hc : ∀ m, is_bounded_degree_poly_eval R (c · m)) :
    is_bounded_degree_poly_eval (nat_poly_bound_growth_bound_predicates^[28] R) fun a => eval (v a) (to_mvpolynomial N (c a)) := by
  choose P p e using boolean_component_weight
  choose Q p' e' using hc
  refine ⟨∑ m, Q m * ∏ j, P j ^ (m j).1, valuation_finsum (R := nat_poly_bound_growth_bound_predicates^[24] R) (le_trans ?_ (subring_monotonicity (k := 1) (by omega) R)) fun m _ =>
    mv_poly_height_bound_mul (R := nat_poly_bound_growth_bound_predicates^[16] R) (n.trans (R_le_iterated_F _ _)) (mv_poly_height_bound_mono (p' m) (R_le_iterated_F _ _)) (product_card_bound_analytic_combinatorics (R := nat_poly_bound_growth_bound_predicates^[8] R) (n.trans (R_le_iterated_F _ _))
      (n'.trans (R_le_iterated_F _ _)) fun j _ => ?_) (l.trans (R_le_iterated_F _ _)), fun a => ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact two_pow_q_leq_C (x := R) (by omega) (by omega)
  · simpa only [prod_const, card_range] using product_card_bound_analytic_combinatorics n (s := range (m j)) ((card_range _).trans_le (by omega)) fun _ _ => p j
  · simp only [monomial_expansion_formula_bounded_degree_poly_eval, fast_growing_bounds_algebraic.ev, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X] at e e' ⊢
    simp only [e, e']
omit n l boolean_component_weight in
theorem lift_mul_invariance (he : K.matrix_kernel_degree_bound_bounded_complex_field_properties) (b : growth_param_conditions R) {I : Ideal (MvPolynomial σ ℂ)} (h : I = Ideal.span {f ∈ I | f.totalDegree ≤ R}) (i : σ)
    {B : MvPolynomial σ ℂ} (m : 1 - X i * B ∈ I) : ∃ B, B.totalDegree ≤ A 2 R ∧ 1 - X i * B ∈ I := by
  obtain ⟨k, matrix_right_inverse, f, f1, f2⟩ := def_dense_subspace_set {f ∈ I | f.totalDegree ≤ R} fun f m => m.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (f2 (h.le m))
  have r := bound_A_monotone 1 R
  have e : ∀ y : Option (Fin k) → MvPolynomial σ ℂ, ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ y) () =
      X i * y none + ∑ j, y (some j) * f j := fun y => by simp [mulVec, dotProduct, mul_comm]
  have e1 : ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ fun o => o.elim B g) () = 1 :=
    (e _).trans ((congrArg _ hg).trans (add_sub_cancel _ _))
  obtain ⟨y, one_le_y_x, y2⟩ := (he ℂ σ Unit (Option (Fin k)) (A 1 R) (of fun _ o => o.elim (X i) f) (le_trans b r) (n'.trans r) (by
    have := matrix_right_inverse.trans (two_pow_q_leq_C (x := R) (by omega) (by omega))
    have := sq_le_pow_three (nat_poly_bound_growth_bound_predicates R)
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (show _ ≤ nat_poly_bound_growth_bound_predicates (nat_poly_bound_growth_bound_predicates R) by nlinarith) (iterated_map_bound_bounded_k (k := 2) b)) (by
      rintro _ (_ | j)
      exacts [(totalDegree_X i).trans_le (le_trans (le_trans (by omega) (show 65536 ≤ R from b)) r), (f1 j).2.trans r])).2
    (fun o => o.elim B g) 0 fun _ => (congrArg totalDegree e1).trans_le totalDegree_one.le
  refine ⟨y none, (y2 none).trans_eq ((mul_one _).trans (A_composition_law_bounded_growth_height_transcendence 1 1 R)), ?_⟩
  rw [← e1, ← one_le_y_x, e, add_sub_cancel_left]
  exact sum_mem fun j _ => I.mul_mem_left _ (f1 j).1

end fast_growing_bounds_algebraic.Z.analytic_root_selection
