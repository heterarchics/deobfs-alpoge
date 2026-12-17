import Proofs.height_bound_nullstellensatz
import Proofs.symmetric_poly_evaluation
import Proofs.algebraic_dependence_lift
import Proofs.algebraic_extension_transfer
set_option autoImplicit false

namespace parametrization_bound_main_framework.M.P
end parametrization_bound_main_framework.M.P
namespace effective_nullstellensatz_2.M.P
open parametrization_bound_main_framework parametrization_bound_main_framework.M.P
variable [height_bound_class]
open MvPolynomial IntermediateField reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure hilbert_function_degree_bounds.B.Z effective_nullstellensatz_2.M.K
open hilbert_function_degree_bounds.C (main_result_6_2)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem matrix_factorization_consequence : transcendence_basis_extension_main := fun M κ δ σ Ω _ _ β a_anticommutes_with_b I hI q S j m l fg_implies_finite_span => by
  classical
  obtain ⟨L, _, _, _, y, tb⟩ := transcendence_basis_from_generic Ω (Fin m × Fin κ)
  have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have inj : ∀ i : Fin m, Function.Injective fun p : Fin κ => (i, p) := fun i => Prod.mk_right_injective i
  have o : β (σ.h σ.μ) = 1 := (algebraMap Ω L).injective ((a_anticommutes_with_b L).one.trans (map_one _).symm)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ j := l
  have km : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding σ.e
  have c := fg_implies_finite_span.2.1
  simp only [Fintype.card_fin] at c
  have t1 : 4 * j + 4 ≤ T 11 j := T_inequality_via_sum_indices 2 0 (.add (.mul (j := 0) .le_of_le_default (.le_of_le_R (shifted_iterate_le_self 0 j))) .le_of_le_default)
  have t2 : T 5 j ≤ T 11 j := shifted_iterate_monotone (by omega) le_rfl
  have bound_on_bind_one_pow_height_bound_parameters : T 8 (T 11 j) ≤ T 25 j := T_inequality_via_sum_indices 9 11 (Le.T 8 (j := 0) (.le_of_le_R le_rfl))
  let β' := algebraMap Ω L ∘ β
  obtain ⟨w, kronecker_delta_index, hw⟩ : ∃ w : Fin m → Fin (κ + 1) → L, (∀ i (p : Fin κ), w i p.succ = y (i, p)) ∧ ∀ i, eval (w i) (symmetric_poly_homogeneous (β' ∘ σ.h)) = 0 := by
    choose θ hθ using fun i => exists_root_extending_independent_tuple (tb.1.comp _ (inj i)) (β ∘ σ.h) σ.deg σ.pos o
    exact ⟨fun i => Fin.cons (θ i) _, fun _ _ => rfl, fun i => (aeval_eq_eval_algebra_map_symmetric_polynomials _ _).symm.trans (hθ i)⟩
  let Y := fun i => Sum.elim (β' ∘ S) fun p : Fin κ => w i p.succ
  have iY : ∀ i, AlgebraicIndependent ℚ (Y i) := fun i => by
    convert (fg_implies_finite_span.1.sumElim_comp (tb.1.comp _ (inj i))).comp _ Sum.swap_leftInverse.injective using 1
    funext t; rcases t with t | p
    exacts [rfl, kronecker_delta_index i p]
  have mono_product_construction : ∀ i, B.smooth_nonvanishing_theta_structure (T 11 j) (Y i) (Sum.elim β' (w i)) := fun i => ⟨iY i, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, by
    rintro (t | p)
    · obtain ⟨H, a, b, c⟩ := algebraic_dependence_ring_hom_map (algebraMap Ω L) (fg_implies_finite_span.2.2 t)
      exact precompose_injective (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
        ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ (by omega)
    · exact p.cases (weight_function_sieve_bilinear_intersection_axioms (β := β') (S := S) ⟨algebraic_independence_preserved_under_hom _ fg_implies_finite_span.1, fg_implies_finite_span.2.1, fun l => algebraic_dependence_ring_hom_map _ (fg_implies_finite_span.2.2 l)⟩ σ.h σ.deg (a_anticommutes_with_b L).one (hw i) (by omega) (by omega))
        fun p => monotone_upper_algebraic_adjoin_dependence (algebraic_dependence_singleton (Y i) (.inr p)) (by omega)⟩
  have al : ∀ (E : IntermediateField Ω L) i a g, (∀ p, y (i, p) ∈ E) → bounded_dependence_with_constant g (Y i) a → IsAlgebraic E a := fun E i a g u h =>
    algebraic_element_from_dependence (iY i) h (by
      rintro (t | p)
      exacts [⟨algebraMap Ω E (β (S t)), rfl⟩, ⟨⟨_, u p⟩, (kronecker_delta_index i p).symm⟩])
  let E := fun i => algebraicClosure (adjoin Ω (y '' {p | p.1 ≠ i})) L
  have cl : ∀ i, IsAlgClosed (E i) := fun i => (algebraicClosure.isAlgClosure _ L).isAlgClosed
  have G : ∀ i (P : tangent_space_structure κ (E i)), aeval (w i) P = 0 → symmetric_poly_homogeneous ((algebraMap Ω (E i) ∘ β) ∘ σ.h) ∣ P := fun i =>
    gen (E i) L κ _ (w i) (symmetric_poly_homogeneous_eval_eq (K := E i) _ ▸ (a_anticommutes_with_b (E i)).join_adjoin_refinement) (funext (kronecker_delta_index i) ▸ algebraic_independent_compose_avoiding_set tb.1 {p | p.1 ≠ i} (inj i) fun _ h => h rfl)
      ((aeval_eq_eval_algebra_map_symmetric_polynomials _ _).trans (hw i))
  let a := fun i l => eval (w i) (symmetric_poly_homogeneous (β' ∘ σ.a l))
  have a0 : ∀ i, a i (σ.e 0) ≠ 0 := fun i z => (a_anticommutes_with_b (E i)).del (by
    rw [approx_condition_A.divisibility_condition_construction_data, bind₁_X_right, symmetric_poly_homogeneous_eval_eq, symmetric_poly_homogeneous_eval_eq]
    exact G i _ ((aeval_eq_eval_algebra_map_symmetric_polynomials _ _).trans z))
  let x := fun i l => a i l / a i (σ.e 0)
  have quadratic_form_value_digit_decomposition_quadratic_forms : ∀ i (p : Fin κ), x i (σ.e p.succ) = w i p.succ := fun i p => by
    obtain ⟨Q, e⟩ := (a_anticommutes_with_b L).main_result_3_2 p
    have := congrArg (eval (w i)) e
    rw [map_sub, map_mul, map_mul, eval_X, symmetric_poly_homogeneous_eval_eq, symmetric_poly_homogeneous_eval_eq, symmetric_poly_homogeneous_eval_eq, hw, zero_mul, sub_eq_zero] at this
    exact (div_eq_iff (a0 i)).2 (this.trans (mul_comm _ _))
  have sum_x_coords : ∀ i l, bounded_dependence_with_constant (T 25 j) (Y i) (x i l) := fun i l => monotone_upper_algebraic_adjoin_dependence (B.adjoin_algebraic_of_algebraically_independent L _ _ _ _ _ _ (mono_product_construction i) ⟨up (.inl ∘ σ.a l) .inr, up (.inl ∘ σ.a (σ.e 0)) .inr,
    monotone_in_degree_log_derivative_valuation_pairs_2 (up_degree_bound_symmetric_polynomials _ _ (by omega) (by omega)) t2, monotone_in_degree_log_derivative_valuation_pairs_2 (up_degree_bound_symmetric_polynomials _ _ (by omega) (by omega)) t2, (up_aeval_eq_eval _ _ _).trans_ne (a0 i), by
      rw [up_aeval_eq_eval, up_aeval_eq_eval]; exact mul_div_cancel₀ _ (a0 i)⟩) bound_on_bind_one_pow_height_bound_parameters
  refine ⟨L, _, ‹_›, ‹_›, _, x, ⟨fun i => ⟨?_, _, div_self (a0 i)⟩, fun s => ?_⟩, fun i => div_self (a0 i), by simpa only [quadratic_form_value_digit_decomposition_quadratic_forms, kronecker_delta_index] using tb,
    by simp only [quadratic_form_value_digit_decomposition_quadratic_forms]; exact sum_x_coords, fun b z sp h => ?_⟩
  · rw [show x i = (a i (σ.e 0))⁻¹ • a i from funext fun l => div_eq_inv_mul _ _]
    refine weighted_family.is_pull_family.smul hI.1 (fun P p => weighted_family.mem_ideal_of_homogeneous_components fun n => ?_) _
    obtain ⟨Q, e⟩ := (hI.2 _ n (homogeneousComponent_isHomogeneous n P)).1 (hI.1 P p n)
    have := congrArg (aeval (w i)) e
    simp only [aeval_bind₁, map_mul, symmetric_poly_homogeneous_eval_eq, aeval_eq_eval_algebra_map_symmetric_polynomials] at this
    exact this.trans (mul_eq_zero_of_left (hw i) _)
  · have := flattening_exists.trdeg_of_algebraic_independent (tb.1.comp (fun p : s × Fin κ => (p.1.1, p.2)) (Subtype.val_injective.prodMap Function.injective_id))
    refine Eq.trans (le_antisymm (flattening_exists.trdeg_mono ?_) (flattening_exists.trdeg_mono ?_)) (this.trans (by simp))
    · rintro _ ⟨i, u, l, rfl⟩
      exact al _ i _ _ (fun p => subset_adjoin _ _ ⟨(⟨i, u⟩, p), rfl⟩) (sum_x_coords i l)
    · rintro _ ⟨p, rfl⟩
      exact flattening_exists.mem_iff_algebraMap_mem (subset_adjoin _ _ ⟨_, p.1.2, _, ((quadratic_form_value_digit_decomposition_quadratic_forms _ _).trans (kronecker_delta_index _ _)).symm⟩)
  choose w' h1 h2 h3 using h
  simp only [symmetric_poly_homogeneous_eval_eq] at h1 h2 h3
  have k : ∀ s : Finset (Fin m), zero_preserving_map (Sum.elim β' fun p : Fin m × Fin (κ + 1) => if p.1 ∈ s then w p.1 p.2 else 0)
      (Sum.elim b fun p => if p.1 ∈ s then w' p.1 p.2 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine isomorphic_extension_criterion (v := β') (fun f e => sp f ((map_eq_zero (algebraMap Ω L)).1 ((eval_analytic_at _ _ _).trans e))) ?_
      rintro (t | p)
      exacts [⟨X t, 1, by simp, by simp, by simp⟩, ⟨0, 1, by simp, by simp, by simp⟩]
    | insert i s n ih =>
      obtain ⟨v, e⟩ : ∃ v : Fin m × Fin (κ + 1) → E i, ∀ p, (v p : L) = if p.1 ∈ s then w p.1 p.2 else 0 := ⟨fun p => ⟨if p.1 ∈ s then w p.1 p.2 else 0, by
        split_ifs with u
        exacts [mem_algebraicClosure_iff.2 (al _ p.1 _ _ (fun r => subset_adjoin _ _ ⟨(p.1, r), fun o : p.1 = i => n (o ▸ u), rfl⟩)
          ((mono_product_construction p.1).2.2 (.inr p.2))), zero_mem _]⟩, fun _ => rfl⟩
      have e' : algebraMap (E i) L ∘ Sum.elim (algebraMap Ω (E i) ∘ β) v = Sum.elim β' fun p => if p.1 ∈ s then w p.1 p.2 else 0 :=
        funext (Sum.rec (fun _ => rfl) e)
      have := construct_submodule_family (v := Sum.elim (algebraMap Ω (E i) ∘ β) v) (fun f z => ih f (by rw [← e', ← eval_analytic_at, z, map_zero])) (.inl ∘ σ.h) σ.deg
        (a_anticommutes_with_b (E i)).one (G i) (h1 i)
      rw [e'] at this
      refine isomorphic_extension_criterion this ?_
      rintro (t | ⟨l, p⟩)
      · exact ⟨X (.inr (.inl t)), 1, by simp, by simp, by simp⟩
      rcases eq_or_ne l i with rfl | u
      exacts [⟨X (.inl p), 1, by simp, by simp, by simp⟩, ⟨X (.inr (.inr (l, p))), 1, by simp, by simp [u], by simp [u]⟩]
  have k := k Finset.univ
  simp only [Finset.mem_univ, if_true] at k
  refine isomorphic_extension_criterion k ?_
  rintro (t | ⟨i, l⟩)
  · exact ⟨X (.inl t), 1, by simp, by simp [β'], by simp⟩
  · refine ⟨up (.inl ∘ σ.a l) fun p => .inr (i, p), up (.inl ∘ σ.a (σ.e 0)) fun p => .inr (i, p), ?_⟩
    simp only [up_aeval_eq_eval]
    exact ⟨h2 i, mul_div_cancel₀ _ (a0 i), (h3 i l).symm⟩

end effective_nullstellensatz_2.M.P
