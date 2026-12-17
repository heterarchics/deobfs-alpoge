import Proofs.ackermann_function_growth
import Proofs.bounded_equivalence_classes
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open fast_growing_bounds_algebraic.K MvPolynomial
variable {κ T T' : Type} [Fintype κ] [DecidableEq κ] {N d δ h r R : ℕ}
def ad_mul_vec_swap_right (d : ℕ) (c : (κ → Fin N) → ℂ) : MvPolynomial κ ℂ :=
  ∑ μ, if ∑ i, (μ i : ℕ) = d then monomial (Finsupp.equivFunOnFinite.symm fun i => μ i) (c μ) else 0
theorem integrality_descends (c : (κ → Fin N) → ℂ) (x : κ → ℂ) : eval x (ad_mul_vec_swap_right d c) = ∑ μ, if ∑ i, (μ i : ℕ) = d then c μ * ∏ i, x i ^ (μ i : ℕ) else 0 := by
  simp [ad_mul_vec_swap_right, apply_ite (eval x), eval_monomial, Finsupp.prod_pow]
theorem homogenize_is_homogeneous_homogenize_polynomial_ideal (d : ℕ) (c : (κ → Fin N) → ℂ) : (ad_mul_vec_swap_right d c).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun μ _ => ?_
  split_ifs with e
  exacts [isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum] using e), isHomogeneous_zero _ _ _]
theorem homogeneous_poly_representable {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous d) (l : d < N) : ∃ c : (κ → Fin N) → ℂ, ad_mul_vec_swap_right d c = P := by
  refine ⟨fun μ => P.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i), MvPolynomial.ext _ _ fun ν => ?_⟩
  by_cases e : ν.degree = d
  · rw [ad_mul_vec_swap_right, coeff_sum, Finset.sum_eq_single (fun i => ⟨ν i, ((Finsupp.le_degree i ν).trans e.le).trans_lt l⟩) (fun μ _ n => ?_) (by simp)]
    · simp [← e, Finsupp.degree_eq_sum]
    · split_ifs
      exacts [(coeff_monomial _ _ _).trans (ite_eq_right fun a => n (funext fun i => Fin.ext (DFunLike.congr_fun a i))), rfl]
  · rw [hP.coeff_eq_zero e, (homogenize_is_homogeneous_homogenize_polynomial_ideal d _).coeff_eq_zero e]
theorem eval_degree_bound_diophantine_homogeneous_fraction_bounds {s : Sc} {α : Type} [derivation_basis_structure ℂ α] {i j k l : ℕ} {f : α → (κ → Fin N) → ℂ} {x : κ → ℂ} [u : transcendental_witness ℂ s f i] [algebraic_element ℂ s x j]
    [sc_reaches_class s (Fintype.card κ) k] [sc_reaches_class s N l] : transcendental_witness ℂ s (fun a => eval x (ad_mul_vec_swap_right d (f a))) (max (max i j) (max k l) + 5) := by
  have : sc_reaches_class s (to_lex_ordering ℂ α) i := ⟨u.c⟩
  exact (inferInstance : transcendental_witness ℂ s (fun a => ∑ μ, if ∑ i, (μ i : ℕ) = d then f a μ * ∏ i, x i ^ (μ i : ℕ) else 0) _).up.congr_pred fun a => integrality_descends _ _
attribute [local instance] eval_degree_bound_diophantine_homogeneous_fraction_bounds
theorem char_zero_cancellation {β : Type} [derivation_basis_structure ℂ β] (b : growth_param_conditions R) (c : to_lex_ordering ℂ β ≤ R) {S : β → Prop} (h : complex_invariance R fun p : Unit × β => S p.2) {x : β} (m : S x) :
    (∃ x', S x' ∧ coordinate_integrality ℂ (A 3 R) x') ∧ ({x | S x}.Countable → coordinate_integrality ℂ (A 3 R) x) := by
  have u : ∀ R, to_lex_ordering ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le R.zero_le
  have k : ∀ x : β, triangular_group_structure ℂ (A 2 R) () x → coordinate_integrality ℂ (A 3 R) x := fun x a =>
    tower_additivity 1 2 R ▸ dependence_transfer.bounded_field_operations_property_holds.1 Unit β _ (le_trans b (bound_A_monotone 2 R)) (u _) (c.trans (bound_A_monotone 2 R)) () x (·.elim) a
  exact (arithmetical_definability.main_K_tensor_ranking_instance Unit β R b (u R) c _ h () () x m).imp (·.imp fun x a => ⟨a.1, k x a.2⟩) fun a n => k x (a n).1
variable (δ h) {n : Fin r → ℕ} (l : ∀ t, n t ≤ N) (x : T → κ → ℂ)
def polynomial_system_condition (p : ((κ → Fin N) → ℂ) × (Fin r → (κ → Fin N) → ℂ) × (Fin r → Fin N → (κ → Fin N) → ℂ)) : Prop :=
  (¬∀ y, eval (x y) (ad_mul_vec_swap_right δ p.1) = 0) ∧ (∀ a : Fin r → ℂ, (∀ y, ∑ t, a t * eval (x y) (ad_mul_vec_swap_right (δ + h) (p.2.1 t)) = 0) → a = 0) ∧
    ∀ t y, eval (x y) (ad_mul_vec_swap_right (δ + h) (p.2.1 t)) ^ n t + ∑ i : Fin (n t), eval (x y) (ad_mul_vec_swap_right ((n t - i) * h) (p.2.2 t (i.castLE (l t)))) *
      eval (x y) (ad_mul_vec_swap_right (δ + h) (p.2.1 t)) ^ (i : ℕ) * eval (x y) (ad_mul_vec_swap_right δ p.1) ^ (n t - i) = 0
variable {δ h l x}
theorem polynomial_system_condition.transpose_2 {p} (s : polynomial_system_condition δ h l x p) {x' : T' → κ → ℂ} (a : ∀ t, (δ + h) * n t ≤ N) (b : δ + h ≤ N)
    (e : ∀ j ≤ N, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → ((∀ y, eval (x y) P = 0) ↔ ∀ y, eval (x' y) P = 0)) : polynomial_system_condition δ h l x' p := by
  refine ⟨mt (e _ (by omega) _ (homogenize_is_homogeneous_homogenize_polynomial_ideal _ _)).2 s.1, fun c k => s.2.1 c ?_, fun t => ?_⟩
  · simpa using (e _ b _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (homogenize_is_homogeneous_homogenize_polynomial_ideal (δ + h) (p.2.1 t)).C_mul (c t))).2 (by simpa using k)
  · simpa using (e _ (a t) _ (((homogenize_is_homogeneous_homogenize_polynomial_ideal (δ + h) (p.2.1 t)).pow (n t)).add (IsHomogeneous.sum Finset.univ (fun i : Fin (n t) =>
      ad_mul_vec_swap_right ((n t - i) * h) (p.2.2 t (i.castLE (l t))) * ad_mul_vec_swap_right (δ + h) (p.2.1 t) ^ (i : ℕ) * ad_mul_vec_swap_right δ p.1 ^ (n t - i)) _ fun i _ => by
        convert ((homogenize_is_homogeneous_homogenize_polynomial_ideal _ _).mul ((homogenize_is_homogeneous_homogenize_polynomial_ideal _ _).pow _)).mul ((homogenize_is_homogeneous_homogenize_polynomial_ideal _ _).pow _) using 1
        obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
        rw [Nat.sub_eq_of_eq_add' e]
        conv_lhs => rw [e]
        ring))).1 (by simpa using s.2.2 t)
theorem polynomial_system_condition.leaf_2 {p} (s : polynomial_system_condition δ h l x p) (b : growth_param_conditions R) (l1 : Fintype.card κ ≤ R) (choice_q_H_pi_bound : N ≤ R) (m_divisible_by_three : r ≤ R) (a : ∀ y, coordinate_integrality ℂ R (x y)) :
    ∃ p, polynomial_system_condition δ h l x p ∧ coordinate_integrality ℂ (A 63 R) p := by
  have := arithmetical_definability.K_satisfies_bounded_equivalence_instance.sc_from_ack_two b
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨l1⟩
  have : sc_reaches_class (sc_from_ack_two b) N 0 := ⟨choice_q_H_pi_bound⟩
  have : sc_reaches_class (sc_from_ack_two b) r 0 := ⟨m_divisible_by_three⟩
  have : ∀ t, sc_reaches_class (sc_from_ack_two b) (n t) 0 := fun t => ⟨(l t).trans choice_q_H_pi_bound⟩
  have : ∀ y, algebraic_element ℂ (sc_from_ack_two b) (x y) 0 := fun y => ⟨a y⟩
  exact tower_additivity 3 60 R ▸ (char_zero_cancellation ((sc_from_ack_two b).f_preserves_bound 60) (count_in_set (sc_from_ack_two b) _ 60) (by unfold polynomial_system_condition; exact bounded_equivalence_monotone (sc_from_ack_two b) 60) s).1
theorem factorization_exponent_stability_result {n : ℕ} {c : Fin n → (κ → Fin N) → ℂ} {x : κ → ℂ} {e : Fin n → ℕ} {τ : ℂ} (b : growth_param_conditions R) (l1 : Fintype.card κ ≤ R) (choice_q_H_pi_bound : N ≤ R)
    (m_divisible_by_three : n ≤ R) (a : coordinate_integrality ℂ R c) (a' : coordinate_integrality ℂ R x) (z : τ ^ n + ∑ i, eval x (ad_mul_vec_swap_right (e i) (c i)) * τ ^ (i : ℕ) = 0) : vanishing_ideal_cone_geometry (A 27 R) τ := by
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card κ) 0 := ⟨l1⟩
  have : sc_reaches_class (sc_from_ack_two b) N 0 := ⟨choice_q_H_pi_bound⟩
  have : sc_reaches_class (sc_from_ack_two b) n 0 := ⟨m_divisible_by_three⟩
  have : algebraic_element ℂ (sc_from_ack_two b) c 0 := ⟨a⟩
  have : algebraic_element ℂ (sc_from_ack_two b) x 0 := ⟨a'⟩
  refine tower_additivity 3 24 R ▸ (char_zero_cancellation (S := fun τ : ℂ => τ ^ n + ∑ i, eval x (ad_mul_vec_swap_right (e i) (c i)) * τ ^ (i : ℕ) = 0) ((sc_from_ack_two b).f_preserves_bound 24) (count_in_set (sc_from_ack_two b) _ 24)
    (bounded_equivalence_monotone (sc_from_ack_two b) 24) z).2 (((Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt
      fun i => eval x (ad_mul_vec_swap_right (e i) (c i)))).ne_zero).subset fun τ m => ?_).countable) ()
  simpa [Polynomial.eval_finset_sum] using m

end fast_growing_bounds_algebraic.irreducible_triple_structure.diophantine_homogeneous_fraction_bounds
