import Proofs.independence_tower_height
import Proofs.bounded_predicate_tower
import Proofs.submatrix_isomorphism_lift

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.Z.trivial_iteration_bounds
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open approximation_growth_bounds (iterated_power_tower_bounded_height_finiteness)

theorem e_is_idempotent {x : ℕ} (h : 5 ≤ x) : x + x * x ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem ring_hom_agreement_on_vanishing_elements {σ F : Type} [Field F] [CharZero F] {t : σ → F} {f : MvPolynomial σ ℤ} {c : ℤ} (d : f = C c) (e : aeval t f = 0) :
    f = 0 := by
  subst d
  rw [show c = 0 by simpa using e, map_zero]
theorem bounded_iteration_property_trivial : bounded_iteration_property := fun ι _ x f s b g => by
  classical
  have up : ∀ n, f^[n] s ≤ f^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']; exact (approximation_growth_bounds.iterate_extensive 3 _).trans (g _)
  have f_preserves_bound : ∀ n, 5 ≤ f^[n] s := fun n => le_trans (le_trans (by norm_num) b) (monotone_nat_of_le_succ up n.zero_le)
  have l1 : ∀ n, 1 ≤ f^[n] s := fun n => le_trans (by norm_num) (f_preserves_bound n)
  obtain ⟨i, l, st⟩ : ∃ i ≤ 2 ^ Fintype.card ι, Stab (f^[i] s) (f^[i + 1] s) x := by
    by_contra hn
    obtain ⟨B, mem⟩ : ∃ B : ℕ → Finset (Set ι), ∀ n t, t ∈ B n ↔ Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s) :=
      ⟨fun n => Finset.univ.filter fun t => Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s), fun n t => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (B n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
      induction n with
      | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
      | succ n ih =>
        intro h
        have : (B (n + 1)).card < (B n).card := Finset.card_lt_card ⟨fun t u => (mem _ _).2 (indep_decrease ((mem _ _).1 u) (up n)),
          fun sub => hn ⟨n, by omega, stab_iff_indep_implication (l1 n) fun t u => (mem _ _).1 (sub ((mem _ _).2 u))⟩⟩
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega
  obtain ⟨I, a, max_bound_bounded_arithmetic_instances_3_2⟩ := Set.exists_max_image {I : Finset ι | Indep (x ∘ (Subtype.val : I → ι)) (f^[i] s)} Finset.card
    (Set.toFinite _) ⟨∅, fun q _ => ring_hom_agreement_on_vanishing_elements (eq_C_of_isEmpty q)⟩
  obtain ⟨P, c⟩ := stab_exists_polynomial st (l1 i) a fun j h => by
    choose e he using fun a : Finset.univ.map ⟨_, indep_implies_injective h (l1 i)⟩ => Finset.mem_map.1 a.2
    have := max_bound_bounded_arithmetic_instances_3_2 _ (indep_congr_x (indep_precompose_injective h (e := e) fun u v z => Subtype.ext ((he u).2.symm.trans (z ▸ (he v).2)))
      fun a => congrArg x (he a).2.symm)
    simp at this
  refine ⟨i, l, I, P, c.ind, fun j => (c.sz j).mono (e_is_idempotent (f_preserves_bound i)), fun j => ?_, c.free, by simp⟩
  rw [show (fun o : Option I => o.elim (x j) fun i => x i) = x ∘ option_elim_extend Subtype.val j from funext fun o => by cases o <;> rfl]
  exact ⟨c.root j, c.sep j⟩
theorem iterated_bound_succ (k R : ℕ) : iterated_power_tower_bounded_height_finiteness k (R + 1) ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[k + 1] R := by
  induction k with
  | zero => exact (pow_one (R + 1)).ge.trans (tower_exp_and_integral_bounds.two_pow_q_leq_C (x := R) (by omega) (by omega))
  | succ k ih => rw [Function.iterate_succ_apply']; exact tower_exp_and_integral_bounds.two_pow_q_leq_C (Nat.le_add_left _ _) (ih.trans (Nat.le_add_right _ _))
theorem alternative_bound_from_bundle_holds : large_radius_conclusion := fun k _ s R w z b l ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ => by
  rw [← show (fun o : Option (Fin s) => o.elim z w) ∘ option_elim_extend some none = fun o => o.elim z w from
    funext fun o => by cases o <;> rfl] at pm_identity ev_negation_identity
  have c : matrix_inverse_data (R + 1) 0 (fun o : Option (Fin s) => o.elim z w) some fun o => o.elim Q fun a => X none - X (some a) :=
    ⟨fun f p => ring_hom_agreement_on_vanishing_elements (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (form_preservation_diophantine.poly_q_is _ _ _ _ p).1)),
      Option.rec (theta_function_properties_trace_identities_and_valuation_bounds.mono q_bracket_bound R.le_succ) fun a => (strong_pred_sub none (some a)).mono (by omega),
      Option.rec pm_identity fun a => by simp [option_elim_extend], Option.rec ev_negation_identity fun a => by simp, fun _ => rfl⟩
  have := (theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.component_height_bounded_by_tuple_height _ none).trans ((c.ht (le_trans b R.le_succ) (by simpa) (by simp; omega)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((iterated_bound_succ 12 R).trans (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k b))) (add_nonneg (height_of_finite_family_nonneg _) zero_le_one)))
  rw [theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport.recursive_sequence_def, div_le_iff₀ cyclotomic_field_degree_at_least_one, theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ht, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ cyclotomic_field_degree_at_least_one.ne'] at this
  exact this

end fast_growing_bounds_algebraic.Z.trivial_iteration_bounds
