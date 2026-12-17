import Proofs.height_bound_nullstellensatz
import Proofs.main_algebraic_property
import Proofs.homogeneous_poly_height_bound
set_option autoImplicit false

namespace parametrization_bound_main_framework.P
end parametrization_bound_main_framework.P
namespace effective_nullstellensatz_2.P
open parametrization_bound_main_framework parametrization_bound_main_framework.P
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure Sum
open Fintype (card)
noncomputable section
namespace aux_construction
variable {σ K Λ A B : Type} {g : ℕ}
theorem ring_hom_commutes_with_aeval_auxiliary_constructions [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (t : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval t H) = aeval (fun i => φ (t i)) H := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg (eval₂Hom · _ H) (Subsingleton.elim _ _)
theorem value_group_invariant_under_reindexing [Field A] [Fintype σ] [Fintype K] (O : ValuationSubring A) (y : σ → A) (e : K ≃ σ) : value_group_of_family O (fun k => y (e k)) = value_group_of_family O y :=
  le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ _))
    (Finset.sup_le fun i _ => (congrArg (O.valuation <| y ·) (e.apply_symm_apply i)).ge.trans
      (Finset.le_sup (f := fun k => O.valuation (y (e k))) (Finset.mem_univ _)))
variable [Fintype σ] [DecidableEq σ]
def equiv_fin_to_finsupp (μ : σ → Fin (g + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
def aux_mvpoly_construction (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : MvPolynomial (K ⊕ Λ) ℤ := ∑ μ, X (inr (i μ)) * ∏ s, X (inl (e s)) ^ (μ s : ℕ)
theorem aux_poly_aeval_evaluation [CommRing A] [Algebra ℤ A] (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) (w : K → A) (m : Λ → A) :
    aeval (Sum.elim w m) (aux_mvpoly_construction e i) = ∑ μ, m (i μ) * ∏ s, w (e s) ^ (μ s : ℕ) := by simp [aux_mvpoly_construction]
theorem ex [Field A] [CharZero A] {π : MvPolynomial σ ℚ} (h : π.totalDegree ≤ g) (w : σ → A) :
    ∑ μ : σ → Fin (g + 1), (π.coeff (equiv_fin_to_finsupp μ) : A) * ∏ s, w s ^ (μ s : ℕ) = aeval w π := by
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image (equiv_fin_to_finsupp (g := g))) (fun d m => Finset.mem_image.2 ⟨fun i => ⟨d i,
    Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree π i).trans h))⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩) fun d _ n => by rw [notMem_support_iff.1 n, map_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)]
  rfl
theorem card_ge_three_bound (h : card σ ≤ g) : Le 3 (T 0 g) (card (σ → Fin (g + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact ((Le.le_of_le_R (shifted_iterate_le_self 0 g)).add .le_of_le_default).pow (.le_of_le_R (T_lower_bound_via_x 0 h))
theorem property_holds_auxiliary_constructions (h : card σ ≤ g) (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : bounded_height_number_field_conditions (T 4 g) (aux_mvpoly_construction e i) :=
  have x : ∀ o, bounded_height_number_field_conditions 1 (X o : MvPolynomial (K ⊕ Λ) ℤ) := (trace_ball _ σ 0 0 0 0).2.2.1
  (trace_ball _ σ _ _ _ 0).1 (T_inequality_via_sum_indices 4 0 ((Le.add .le_of_le_default ((Le.le_of_le_R (T_lower_bound_via_x 0 h)).mul (.le_of_le_R (shifted_iterate_le_self 0 g)))).add (card_ge_three_bound h)))
    ((trace_ball _ _ (1 + card σ * g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => (trace_ball _ σ _ _ _ _).2.2.2.2.2.2.1 (x _)
      ((trace_ball _ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun s _ => (trace_ball _ σ _ g _ 0).1 ((mul_one _).trans_le (μ s).is_le)
        ((trace_ball _ σ 1 0 _ 0).2.2.2.2.2.2.2.1 (x _) _)).2).1
end aux_construction
open aux_construction
attribute [local irreducible] T W in
theorem helper_prop_in_P (ht : number_theoretic_transfer) : main_theorem_statement_height_bounds := fun L κ B₀ A₁ A₂ ι 𝒜 τ ρ _ _ _ _ _ _ _ _ _ _ _ n g e D w S π₁ π₂ F p q s b dg cr fg_implies_finite_span c e0 d₁ d₂ bind1_commutes_with_map_commutation_under_algebra_map bs hF hq m_theorem => by
  classical
  have c₂ : card (B₀ ⊕ κ) ≤ g := le_of_add_le_right fg_implies_finite_span.2.1
  have c₁ : card B₀ ≤ g := le_of_add_le_left (Fintype.card_sum.ge.trans c₂)
  have monotone_in_exponent_height_place_bounds_3 : ∀ {σ : Type} {a} {P : MvPolynomial σ ℤ}, bounded_height_number_field_conditions a P → a ≤ T 9 g → bounded_height_number_field_conditions (T 9 g) P := fun h l => (trace_ball _ κ _ _ _ 0).1 l h
  let Λ := A₁ × (B₀ → Fin (g + 1)) ⊕ A₂ × (B₀ ⊕ κ → Fin (g + 1))
  let θ : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → MvPolynomial ((B₀ ⊕ κ) ⊕ Λ) ℤ :=
    Sum.elim (fun l => X (inl l)) (Sum.elim (fun a => aux_mvpoly_construction inl fun μ => inl (a, μ)) fun a => aux_mvpoly_construction id fun μ => inr (a, μ))
  have h_convex_comb : ∀ o, bounded_height_number_field_conditions (T 4 g) (θ o) := by
    rintro (l | a | a)
    exacts [(trace_ball _ κ _ _ _ 0).1 (le_trans (by decide) (shifted_iterate_satisfies_predicate 4 g)) ((trace_ball _ κ 0 0 0 0).2.2.1 _), property_holds_auxiliary_constructions c₁ _ _, property_holds_auxiliary_constructions c₂ _ _]
  let lam : Λ → ℚ := Sum.elim (fun a => (π₁ a.1).coeff (equiv_fin_to_finsupp a.2)) fun a => (π₂ a.1).coeff (equiv_fin_to_finsupp a.2)
  have e1 : ∀ o, aeval (Sum.elim w fun l => (lam l : L)) (θ o) =
      Sum.elim w (Sum.elim (fun a => aeval (w ∘ inl) (π₁ a)) fun a => aeval w (π₂ a)) o := by
    rintro (l | a | a)
    exacts [aeval_X _ _, (aux_poly_aeval_evaluation _ _ _ _).trans (ex (d₁ a) (w ∘ inl)), (aux_poly_aeval_evaluation _ _ _ _).trans (ex (d₂ a) w)]
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .le_of_le_R (T_lower_bound_via_x 0 h)
  obtain ⟨mu, h1, h2⟩ := ht L _ Λ ι 𝒜 n (T 9 g) e D w S lam (fun a => aeval θ (F a)) (fun a => card (ρ a)) (fun _ => card τ)
    (fun a i => θ (inr (inr (p a ((Fintype.equivFin _).symm i))))) (θ (inr (inr q))) (fun a k => s a ((Fintype.equivFin τ).symm k)) cr
    ⟨fg_implies_finite_span.1, T_lower_bound_via_x 9 fg_implies_finite_span.2.1, fun l => (fg_implies_finite_span.2.2 l).imp fun _ h => ⟨h.1, monotone_in_exponent_height_place_bounds_3 h.2.1 (shifted_iterate_le_self 9 g), h.2.2⟩⟩ (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, add_assoc _ e]
      exact T_inequality_via_sum_indices 6 0 ((((G 3 (by omega)).mul (card_ge_three_bound c₁)).add ((G 3 (by omega)).mul (card_ge_three_bound c₂))).add (G 5 (by omega)))) e0
    (fun a => monotone_in_exponent_height_place_bounds_3 ((trace_ball _ _ g _ _ 0).2.2.2.2.2.2.2.2.2.2.2.1 (bind1_commutes_with_map_commutation_under_algebra_map a) θ h_convex_comb)
      (T_inequality_via_sum_indices 2 4 ((Le.le_of_le_R (shifted_iterate_le_self 4 g)).add ((Le.le_of_le_R (shifted_iterate_le_self 4 g)).mul (.le_of_le_R le_rfl)))))
    (monotone_in_exponent_height_place_bounds_3 (h_convex_comb _) (shifted_iterate_monotone (by omega) le_rfl)) (fun a => ⟨fun _ => monotone_in_exponent_height_place_bounds_3 (h_convex_comb _) (shifted_iterate_monotone (by omega) le_rfl), fun _ => monotone_in_exponent_height_place_bounds_3 (bs _ _) (shifted_iterate_le_self 9 g)⟩)
    (fun a => by rw [comp_aeval_apply, _root_.funext e1]; exact hF a) ((e1 _).trans_ne hq) fun a i => by
      rw [e1, e1, _root_.funext fun O => value_group_invariant_under_reindexing O (fun k => aeval w (s a k)) (Fintype.equivFin τ).symm]
      exact m_theorem a _
  refine ⟨fun a => ∑ μ, mu (inl (a, μ)) * ∏ t, (b t : dual_algebraic_closure_Q) ^ (μ t : ℕ),
    fun x a => aeval (Sum.elim (fun l => ((Sum.elim b x l : carrier_type) : dual_algebraic_closure_Q)) mu) (θ (inr (inr a))), fun x u hu sp => ?_⟩
  have e2 : ∀ a, aeval (Sum.elim (fun l => ((Sum.elim b x l : carrier_type) : dual_algebraic_closure_Q)) mu) (aeval θ (F a)) = aeval u (F a) := fun a => by
    rw [comp_aeval_apply, hu]
    refine congrArg (aeval · _) (_root_.funext ?_)
    rintro (l | a | a)
    exacts [aeval_X _ _, aux_poly_aeval_evaluation _ _ _ _, rfl]
  subst hu
  refine ⟨fun a => (e2 _).symm.trans (h1 _ sp a), fun H H1 ne hH => ?_⟩
  obtain ⟨h3, h4⟩ := h2 height_bound_class.K (Sum.elim b x) H _ dg H1
    (fun f z => (map_eq_zero (algebraMap carrier_type dual_algebraic_closure_Q)).1 ((ring_hom_commutes_with_aeval_auxiliary_constructions _ _ f).trans (sp f z))) ne fun l =>
    (hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding (algebraMap carrier_type dual_algebraic_closure_Q) _).ge.trans (le_of_eq_of_le (b := weighted_sum_sieve_parameters_and_approximation ![1, ((Sum.elim b x l : carrier_type) : dual_algebraic_closure_Q)])
      (congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap carrier_type dual_algebraic_closure_Q), rfl⟩))) (hH l))
  refine ⟨(e2 _).symm.trans_ne h3, fun a ratio_le_sum_cross => ?_⟩
  have := h4 a (Finset.univ.map .inl) fun O o => (ratio_le_sum_cross O fun l => o _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).imp fun ξ =>
    (value_group_invariant_under_reindexing O (fun k => aeval (Sum.elim b x) (s a k)) (Fintype.equivFin τ).symm).trans
  rw [Finset.card_map] at this
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext fun i => ?_))
    (transcendence_bounded_freeness.embedding_data_multivariate_system_framework.composition_height_bound_birational_change _ (Fintype.equivFin (ρ a)))) e.cast_nonneg) (this.trans (add_le_add ((hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding (algebraMap carrier_type dual_algebraic_closure_Q) _).ge.trans
      (le_of_eq_of_le (congrArg weighted_sum_sieve_parameters_and_approximation (_root_.funext fun i => ring_hom_commutes_with_aeval_auxiliary_constructions _ _ _)) (transcendence_bounded_freeness.embedding_data_multivariate_system_framework.composition_height_bound_birational_change (fun k => aeval (fun l => ((Sum.elim b x l : carrier_type) : dual_algebraic_closure_Q)) (s a k))
        (Fintype.equivFin τ).symm))) le_rfl))
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end effective_nullstellensatz_2.P
