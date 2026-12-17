import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
import Proofs.bounded_poly_predicate
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial hiding funext
open reduction_valuation_roth E291425 bounded_ackermann_dependence_framework
open Fintype (card)
open scoped Classical
noncomputable section
namespace effective_complexity_bounds.K

namespace bounded_degree_lifting
variable {K ι : Type} [Field K] [Algebra dual_algebraic_closure_Q K] {g : ℕ}
theorem lift {f : MvPolynomial ι K} (d : f.totalDegree ≤ g) (h : ∀ m, ∃ c, dimension_parameters g c ∧ algebraMap dual_algebraic_closure_Q K c = f.coeff m) :
    ∃ P, monomial_product_eval_multilinear_expansion_and_weighted_bounds g P ∧ map (algebraMap dual_algebraic_closure_Q K) P = f := by
  choose c c1 c2 using h
  obtain ⟨P, rfl⟩ : ∃ P, map (algebraMap dual_algebraic_closure_Q K) P = f := ⟨∑ m ∈ f.support, monomial m (c m), by
    simp only [map_sum, map_monomial, c2]
    exact f.as_sum.symm⟩
  refine ⟨P, ⟨le_of_eq_of_le ?_ d, fun m => ?_⟩, rfl⟩
  · rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap dual_algebraic_closure_Q K).injective]
  · rw [← (algebraMap dual_algebraic_closure_Q K).injective ((c2 m).trans (coeff_map _ _ _))]
    exact c1 m
theorem complex_e_root (S_k : effective_field_structure) (binomial_poly_def : ranking_property) (hK : IsAlgClosed K) {x : K} (h : fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization.bounded_degree_lifting.monic_poly_invertibility_envelope g x) : ∃ c, dimension_parameters (U (1 + 1) g) c ∧ algebraMap dual_algebraic_closure_Q K c = x := by
  obtain ⟨P, p, z, t, n⟩ := h
  have b := U_succ_lower_bound 0 g
  obtain ⟨P, q, rfl⟩ := lift (ι := Empty ⊕ Unit) (g := U 1 g) (f := P) (p.1.trans (U_lower_bound 1 g)) fun m =>
    ((S_k K Empty Empty g (Nat.zero_le g) hK).2.2.2.1 _ (p.2 m)).imp fun _ u => ⟨u.1.mono (le_trans (by omega) b), u.2⟩
  have e : ∀ y : K, fast_growing_bounds_algebraic.ev ((), y) (map (algebraMap dual_algebraic_closure_Q K) P) = aeval (fun _ : Unit => y) (rename (fun _ => ()) P) := fun y =>
    ((eval_map _ _ _).trans (congrArg (aeval · P) (funext (Sum.rec (fun e => e.elim) fun _ => rfl)))).trans (aeval_rename _ _ _).symm
  rw [e] at z n
  have o : rename (fun _ => ()) P ≠ 0 := fun u => n (by rw [u, map_zero])
  have a : IsAlgebraic dual_algebraic_closure_Q x := by_contra fun u => o (algebraicIndependent_iff.1
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 u) _ z)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one dual_algebraic_closure_Q x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [← U_iterate_add 1 1 g]
  refine ⟨c, (binomial_poly_def dual_algebraic_closure_Q Unit Empty (U 1 g) (le_trans (show 1 + 0 ≤ _ by omega) b)).2.2.2.2.2.1 (fun _ => c)
    ⟨_, o, q.multi_poly_index_map (le_trans (by omega) b) ?_, ?_⟩, rfl⟩
  · rintro (e | _) (e' | _) -
    exacts [e.elim, e.elim, e'.elim, rfl]
  · exact (map_eq_zero (algebraMap dual_algebraic_closure_Q K)).1 ((aeval_algebraMap_apply K (fun _ : Unit => c) _).symm.trans z)
end bounded_degree_lifting
open bounded_degree_lifting
theorem field_property_result (S_k : effective_field_structure) (arbitrary_element_extension : effective_transfer_property) (binomial_poly_def : ranking_property) : effective_vanishing_ideal := fun K σ κ _ _ _ _ g hc hK => by
  have b := U_succ_lower_bound 0 g
  refine ⟨fun S a un ideal_subset_vanishing_set => ?_, fun V ideal_subset_vanishing_set => le_antisymm ((fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization.submodule_covered_by_unique_unit_vectors V).trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 fun _ => And.left)⟩
  swap
  · rintro c ⟨i, Z, e, u⟩
    obtain ⟨c', n, joint_filter⟩ := (arbitrary_element_extension dual_algebraic_closure_Q σ Empty (U 1 g) (le_trans (show card σ + 0 ≤ _ by omega) b) inferInstance).2.1 c
    have m : c' ∈ V := ideal_subset_vanishing_set c c' (joint_filter.prop_antitone_in_c (U_lower_bound 1 g)) e.1
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by simpa only [aeval_X] using joint_filter (X j) (mvpoly_variable_in_norm_set (le_trans (by omega) b) j)
    rw [← u ((c' i)⁻¹ • c') ⟨V.smul_mem _ m, inv_mul_cancel₀ fun y => one_ne_zero (e.2.1.symm.trans ((z i).2 y)),
      fun j y => mul_eq_zero_of_right _ ((z j).1 (e.2.2 j y))⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, fun j => (n j).mono (lie_ideal_dimension_bounds le_rfl)⟩)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  have hc' : card (κ ⊕ σ) + card Empty ≤ g := show card (κ ⊕ σ) + 0 ≤ g by rw [Fintype.card_sum]; omega
  have n := (binomial_poly_def K (κ ⊕ σ) Empty g hc').2.2.2.1
  have pull_preserves_finite_type := Set.finite_of_encard_le_coe n
  rw [pull_preserves_finite_type.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  obtain ⟨x1, -, C0prime_lower_bound, -, -, n0_cubed_le_n⟩ := S_k K (κ ⊕ σ) Empty g hc' hK
  obtain ⟨φ, q_bracket_bound, pm_identity⟩ : ∃ φ : MvPolynomial (κ ⊕ σ) dual_algebraic_closure_Q → MvPolynomial σ K, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ (x : σ → K) P, aeval x (φ P) = aeval (Sum.elim a x) P :=
    ⟨fun P => aeval (Sum.elim (fun i => C (a i)) X) (map (algebraMap dual_algebraic_closure_Q K) P), fun P => (fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization.aeval_total_degree_bound_mv_poly_degree_noether_normalization (Sum.rec
      (fun _ => (totalDegree_C _).trans_le zero_le_one) fun _ => (totalDegree_X _).le) _).trans (Finset.sup_mono (support_map_subset _ _)),
      fun x P => (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap K _ P).trans
        (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun _ => aeval_X _ _))))⟩
  have l : g ≤ U 2 g := U_lower_bound 2 g
  have box_scalar_multiple : 65536 ≤ U 2 g := le_add_self.trans (U_succ_lower_bound 1 g)
  obtain ⟨c1, c2⟩ := fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization.bounded_degree_lifting.combined_construction (R := U 2 g) (S := {x | Sum.elim a x ∈ S}) (𝓕 := pull_preserves_finite_type.toFinset.image φ) box_scalar_multiple ((le_self_add.trans hc).trans l)
    (fun x u x' v => ideal_subset_vanishing_set _ _ (fun P p => by simpa only [pm_identity] using v _ (Finset.mem_image_of_mem _ (pull_preserves_finite_type.mem_toFinset.2 p))) u)
    (Finset.forall_mem_image.2 fun P p => (q_bracket_bound P).trans ((pull_preserves_finite_type.mem_toFinset.1 p).1.trans l)) (Finset.card_image_le.trans (n.trans U_monotone))
  have symplectic_action_implies_matrix_en : fast_growing_bounds_algebraic.A 4 (U 2 g) ≤ U 9 g := (A_le_U_shift (k := 4) (c := 2) le_rfl).trans U_monotone
  have t8 : fast_growing_bounds_algebraic.A 8 (U 2 g) ≤ U 10 g := A_le_U_shift (k := 8) (c := 2) le_rfl
  refine ⟨c1.trans symplectic_action_implies_matrix_en, fun q u => ⟨ideal_generated_by_total_degree_bounded_elements.mono (c2 q u).1 symplectic_action_implies_matrix_en, fun em => le_antisymm (((c2 q u).2 x1 (C0prime_lower_bound un) ?_).trans
    (Ideal.span_mono fun f m => ⟨m.1, lift (m.2.1.trans (t8.trans U_monotone)) fun i => (m.2.2 i).elim
      (fun z => ⟨0, zero_valuation_bound (le_trans (by omega) (U_succ_lower_bound 14 g)), (map_zero _).trans z.symm⟩) fun z =>
        (complex_e_root S_k binomial_poly_def hK z).imp fun _ y => ⟨y.1.mono (lie_ideal_dimension_bounds t8), y.2⟩⟩)) (Ideal.span_le.2 fun _ => And.left)⟩⟩
  refine fast_growing_bounds_algebraic.K.mv_poly_degree_noether_normalization.bounded_degree_lifting.bounded_relation_map (S := fun z : κ ⊕ σ → K => z ∈ S) (by omega) ((n0_cubed_le_n S).1 ideal_subset_vanishing_set) (fun t : Unit × (σ → K) => Sum.elim a t.2)
    (j := fun p : (κ ⊕ σ) × Unit => (p.1.elim em.elim' fun i => .inr (i, ()) : Empty ⊕ σ × Unit)) ?_ fun _ => funext ?_
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩ e
    exacts [em.elim i, em.elim i, em.elim j, congrArg (fun y => (Sum.inr y, ())) (Prod.mk.inj (Sum.inr.inj e)).1]
  · rintro ⟨i | i, _⟩
    exacts [em.elim i, rfl]
end effective_complexity_bounds.K
