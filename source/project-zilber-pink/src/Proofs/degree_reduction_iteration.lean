import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.Z.subalgebra_etale_solvability
open MvPolynomial fast_growing_bounds_algebraic.K tower_exp_and_integral_bounds
open scoped Classical
variable {κ τ : Type} [Fintype κ] [Fintype τ] {N : ℕ}

def ext (S : Set κ) (μ : monic_weighted_homogeneous_structure S N) : monic_weighted_homogeneous_structure κ N := fun j => if h : j ∈ S then μ ⟨j, h⟩ else 0
def algebraic_dependence_condition_algebraic_dependence_reduction (V : (κ → ℂ) → Prop) (g a b : MvPolynomial κ ℂ) (S : Set κ) (e : Fin N → MvPolynomial S ℂ) : Prop := ∀ y z, V y →
  ¬ eval y b = 0 → z * eval y b = eval y a * eval y g → z ^ N + ∑ i : Fin N, eval (y ∘ Subtype.val) (e i) * z ^ i.1 = 0
abbrev LT_condition_structure (κ τ : Type) (N : ℕ) := (monic_weighted_homogeneous_structure κ N → ℂ) × (monic_weighted_homogeneous_structure κ N → ℂ) × (τ → Fin N → monic_weighted_homogeneous_structure κ N → ℂ)
theorem cube_eq_neg_self_implies (o : growth_param_conditions N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : complex_invariance N V) {g : MvPolynomial κ ℂ}
    (hg : analytic_path_structure N g) (S : Set κ) (t : τ) : complex_invariance (A 1 N) fun p : Unit × LT_condition_structure κ τ N =>
      algebraic_dependence_condition_algebraic_dependence_reduction V g (perm_cond_apply p.2.1) (perm_cond_apply p.2.2.1) S fun i => perm_cond_apply (p.2.2.2 t i ∘ ext S) := by
  have : sc_reaches_class (iterated_ack_right_bound o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : sc_reaches_class (iterated_ack_right_bound o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound o) hV).comp
  have := transcendental_witness.mv_polynomial_eval (s := iterated_ack_right_bound o) hg
  unfold algebraic_dependence_condition_algebraic_dependence_reduction
  exact valuation_bound_implies_coverage o
theorem span_element_cubic_implies (o : growth_param_conditions N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : complex_invariance N V) :
    (complex_invariance (A 1 N) fun p : Unit × LT_condition_structure κ τ N => ∃ y, V y ∧ ¬ eval y (perm_cond_apply p.2.1) * eval y (perm_cond_apply p.2.2.1) = 0) ∧ to_lex_ordering ℂ (LT_condition_structure κ τ N) ≤ A 1 N ∧
      N * N ≤ A 1 N := by
  have : sc_reaches_class (iterated_ack_right_bound o) (Fintype.card κ) 0 := ⟨hκ⟩
  have : sc_reaches_class (iterated_ack_right_bound o) (Fintype.card τ) 0 := ⟨hτ⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound o) hV).comp
  exact ⟨valuation_bound_implies_coverage o, ackermann_bound_index_leq_A1 o _, ackermann_bound_index_leq_A1 o _⟩
theorem index_type_constructor (o : growth_param_conditions N) (hκ : Fintype.card κ ≤ N) (hτ : Fintype.card τ ≤ N) {V : (κ → ℂ) → Prop} (hV : complex_invariance N V)
    {g : τ → MvPolynomial κ ℂ} (hg : ∀ t, analytic_path_structure N (g t)) (S : τ → Set κ) {a b : MvPolynomial κ ℂ} (ha : a.totalDegree ≤ N)
    (hb : b.totalDegree ≤ N) (e : ∀ t, Fin N → MvPolynomial (S t) ℂ) (he : ∀ t i, (e t i).totalDegree ≤ N)
    (n : ∃ y, V y ∧ ¬ eval y a * eval y b = 0) (h : ∀ t, algebraic_dependence_condition_algebraic_dependence_reduction V (g t) a b (S t) (e t)) :
    ∃ a b, analytic_path_structure (A 4 N) a ∧ analytic_path_structure (A 4 N) b ∧ (∃ y, V y ∧ ¬ eval y a * eval y b = 0) ∧
      ∀ t, ∃ e : Fin N → MvPolynomial (S t) ℂ, (∀ i, analytic_path_structure (A 4 N) (e i)) ∧ algebraic_dependence_condition_algebraic_dependence_reduction V (g t) a b (S t) e := by
  obtain ⟨d, c, m⟩ := span_element_cubic_implies o hκ hτ hV
  have l : ∀ j R, R ≤ A j R := fun j R => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) j R
  have u : ∀ R, to_lex_ordering ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le (Nat.zero_le _)
  obtain ⟨⟨x, ⟨x1, c0_prime_bound⟩, r⟩, -⟩ := holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit (LT_condition_structure κ τ N) (A 1 N) (o.trans (l 1 N)) (u _) c (fun _ p => (∃ y, V y ∧
      ¬ eval y (perm_cond_apply p.2.1) * eval y (perm_cond_apply p.2.2.1) = 0) ∧ ∀ t, algebraic_dependence_condition_algebraic_dependence_reduction V (g t) (perm_cond_apply p.2.1) (perm_cond_apply p.2.2.1) (S t) fun i => perm_cond_apply (p.2.2.2 t i ∘ ext (S t)))
    (fun _ _ _ _ q k => ⟨d _ _ _ _ q k.1, fun t => cube_eq_neg_self_implies o hκ hτ hV (hg t) (S t) t _ _ _ _ q (k.2 t)⟩) () ()
    (fun μ => a.coeff (monomial_to_poly μ), fun μ => b.coeff (monomial_to_poly μ), fun t i μ => (e t i).coeff (monomial_to_poly fun j => μ j.1)) (by
      have : ∀ t i, perm_cond_apply ((fun μ : monic_weighted_homogeneous_structure κ N => (e t i).coeff (monomial_to_poly fun j : S t => μ j.1)) ∘ ext (S t)) = e t i := fun t i =>
        (congrArg perm_cond_apply (funext fun μ => congrArg (fun ν => (e t i).coeff (monomial_to_poly ν)) (funext fun j => dif_pos j.2))).trans (truncation_inverse_of_bounded_degree (he t i))
      simp only [truncation_inverse_of_bounded_degree ha, truncation_inverse_of_bounded_degree hb, this]
      exact ⟨n, h⟩)
  have s : coordinate_integrality ℂ (A 4 N) x := holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit (LT_condition_structure κ τ N) (A 3 N) (o.trans (l 3 N)) (u _) (c.trans (l 2 _)) () x (fun j => j.elim) r
  have k := (Nat.mul_le_mul_right N hκ).trans (m.trans (l 3 _))
  exact ⟨_, _, coefficients_bounded_implies_height_bound (fun μ => s (.inl (μ, ()))) k, coefficients_bounded_implies_height_bound (fun μ => s (.inr (.inl (μ, ())))) k, x1, fun t =>
    ⟨_, fun i => coefficients_bounded_implies_height_bound (fun μ => s (.inr (.inr (t, i, ext _ μ, ())))) ((Nat.mul_le_mul_right N (Fintype.card_subtype_le _)).trans k), c0_prime_bound t⟩⟩

end fast_growing_bounds_algebraic.Z.subalgebra_etale_solvability
