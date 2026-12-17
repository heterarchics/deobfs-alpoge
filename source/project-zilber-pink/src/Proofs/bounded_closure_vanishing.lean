import Proofs.vanishing_set_bounds
import Proofs.bounded_monic_evaluation
import Proofs.ackermann_iterate_monotone
import Proofs.valuation_integral_closure
import Proofs.valuation_subring_properties_3

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift MvPolynomial Set fast_growing_bounds_algebraic.K
open scoped Classical
def bounded_closure_extension_property (F : ℕ → ℕ) : Prop := universal_under_hypothesis fun T m R => ∀ (E : Set T.G) x, m.rational_point_def algebraic_closure_Q_in_C x → 1 ∈ E → (∀ g ∈ E, g⁻¹ ∈ E ∧ quadratic_form_bound_span m R m g) →
  m.Γ ≤ .closure (E ∩ m.Γ) → ∀ j ≤ R, ∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → ∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0
theorem bounded_closure_extension_property.mono : J.subadditive_monotone_function_weight_system_pairing_3 bounded_closure_extension_property := fun _ _ l h T m R a E x b c d e j u f v t z =>
  h T m R a E x b c d e j u f v t fun w s => z w (s.trans (l R))
namespace factorization_of_derivative
theorem nonexpansive {G α : Type} [Group G] {E : Set G} (witt_trunc_lift : ∀ g ∈ E, g⁻¹ ∈ E) (φ : G → α) (h : ∀ a b s, φ a = φ b → φ (a * s) = φ (b * s))
    (Z : Finset α) (z : ∀ g ∈ Subgroup.closure E, φ g ∈ Z) {g} (u : g ∈ Subgroup.closure E) :
    ∃ t : List G, t.length ≤ Z.card ∧ (∀ s ∈ t, s ∈ E) ∧ φ g = φ t.prod := by
  obtain ⟨i, l, e⟩ := lift_matrix_invariance (f := fun i => {a ∈ (Z : Set α) | ¬ ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ a = φ t.prod}) (c := Z.card)
    (fun i a u => ⟨u.1, fun ⟨t, p, q⟩ => u.2 ⟨t, p.trans i.le_succ, q⟩⟩) (Z.finite_toSet.subset (sep_subset _ _))
    ((ncard_le_ncard (sep_subset _ _) Z.finite_toSet).trans (ncard_coe_finset Z).le)
  have k : ∀ a ∈ Subgroup.closure E, ∀ s ∈ E, (∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ a = φ t.prod) →
      ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ (a * s) = φ t.prod := fun a m s n ⟨t, p, q, r⟩ => by_contra fun o =>
    (e ⟨z _ (mul_mem m (Subgroup.subset_closure n)), o⟩).2 ⟨t ++ [s], by simpa using p, List.forall_mem_append.2 ⟨q, by simpa using n⟩,
      by simpa using h _ _ s r⟩
  refine Exists.imp (fun t => And.imp_left (le_trans · l)) ?_
  induction u using Subgroup.closure_induction_right with
  | one => exact ⟨[], i.zero_le, by simp, rfl⟩
  | mul_right a m s n p => exact k a m s n p
  | mul_inv_cancel a m s n p => exact k a m _ (witt_trunc_lift s n) p
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) {E : Set T.G} {g : T.G} {R : ℕ}
theorem aeval_evaluation_formula (x : T.X) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) : aeval (variable_radius_two m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ P).symm
theorem aeval_in_transcendence_vanishing_closure (P : MvPolynomial m.κ algebraic_closure_Q_in_C) : aeval m.z P ∈ T.span_implies m.Γ := (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).ge ⟨P, rfl⟩)
theorem membership_iff_aeval {f} (h : f ∈ T.span_implies m.Γ) : ∃ P : MvPolynomial m.κ algebraic_closure_Q_in_C, aeval m.z P = f :=
  (Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).le ((m.full f).1 h)
theorem gamma_invariant_transcendence_vanishing_closure (h : g ∈ m.Γ) (x : T.X) : variable_radius_two m (g • x) = variable_radius_two m x := funext fun i =>
  (congrArg (T.ev (g • x)) (m.z_in_gamma_invariant i g h)).symm.trans (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g _ x)
theorem ev_rho_action_identity (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [rho_ev_commute, inv_inv]
theorem integrality_transfer_through_injective_map (x : T.X) (f : T.R) : IsAlgebraic (Algebra.adjoin algebraic_closure_Q_in_C (range (variable_radius_two m x))) (T.ev x f) :=
  ((m.all_elements_integral f).map_of_comp_eq (T := Algebra.adjoin algebraic_closure_Q_in_C (range (variable_radius_two m x))) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict
    (Algebra.adjoin algebraic_closure_Q_in_C (range (variable_radius_two m x))) fun a => m.infl_bound_via_A (S := (Algebra.adjoin algebraic_closure_Q_in_C (range (variable_radius_two m x))).toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Algebra.adjoin algebraic_closure_Q_in_C _ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun i => Algebra.subset_adjoin (R := algebraic_closure_Q_in_C) ⟨i, rfl⟩) a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic
variable (E) in
def main_hypothesis_bundle_derivations_valuations_frobenius (w y : m.κ → ℂ) : Prop := ∃ g ∈ E, ∃ a : T.X, w = variable_radius_two m a ∧ y = variable_radius_two m (g • a)
theorem orbit_pair_reflexive (o : 1 ∈ E) (a : T.X) : main_hypothesis_bundle_derivations_valuations_frobenius m E (variable_radius_two m a) (variable_radius_two m a) := ⟨1, o, a, rfl, by rw [one_smul]⟩
theorem matrix_block_embedding (o : 1 ∈ E) : weight_pair_condition algebraic_closure_Q_in_C (main_hypothesis_bundle_derivations_valuations_frobenius m E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact orbit_pair_reflexive m o _
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact rank_monotone_algebraic fun i => (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g (m.z i) a).subst (integrality_transfer_through_injective_map m (g • a) _)
  · rintro w _ ⟨g, -, a, rfl, -⟩ s z
    obtain ⟨c, u, n⟩ := ((m.special_mu_set _).1 ⟨a, rfl⟩).1
    obtain ⟨b, rfl⟩ := (m.special_mu_set w).2 ⟨⟨c, u, fun i t e => n i t ((aeval_X _ i).symm.trans (s _ ((aeval_X _ i).trans e)))⟩, fun P e => z P (by
      rintro _ ⟨-, -, b, rfl, -⟩
      rw [aeval_evaluation_formula, e, map_zero])⟩
    exact orbit_pair_reflexive m o b
  rintro S _ _ h c u ⟨g, e, a, rfl, rfl⟩ z
  obtain ⟨ι, _, γ, ⟨i, q⟩, fx⟩ := m.norm (.X - .C (T.ρ g⁻¹ (aeval m.z h)))
  choose Q hQ using fun n => membership_iff_aeval m (fx n)
  have k : (∏ i, (Polynomial.X - Polynomial.C (T.ρ g⁻¹ (aeval m.z h))).map (T.ρ (γ i) : T.R →+* T.R)).map (T.ev a : T.R →+* ℂ) =
      Polynomial.X ^ Fintype.card ι := Polynomial.ext fun n => by
    have ce : ∀ w : m.κ → ℂ, aeval w (if n = Fintype.card ι then 1 else 0 : MvPolynomial m.κ algebraic_closure_Q_in_C) = (Polynomial.X ^ Fintype.card ι).coeff n :=
      fun w => by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [map_one _, map_zero _]
    have := c.2 (Q n - if n = Fintype.card ι then 1 else 0) fun w t => by
      obtain ⟨-, -, b, rfl, -⟩ := u w t
      have v : ∀ i, T.ev b (T.ρ (γ i) (T.ρ g⁻¹ (aeval m.z h))) = 0 := fun i => by
        rw [rho_ev_commute, ev_rho_action_identity, ← aeval_evaluation_formula]
        exact z _ t _ ⟨g, e, _, (gamma_invariant_transcendence_vanishing_closure m (inv_mem (γ i).2) b).symm, rfl⟩
      rw [map_sub, ce, aeval_evaluation_formula, hQ, sub_eq_zero]
      refine (Polynomial.coeff_map (T.ev b : T.R →+* ℂ) n).symm.trans (congrArg (Polynomial.coeff · n) ?_)
      rw [Polynomial.map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by simpa using v i
    rw [map_sub, ce, aeval_evaluation_formula, hQ, sub_eq_zero] at this
    exact (Polynomial.coeff_map _ n).trans this
  replace k := congrArg (Polynomial.eval (T.ev a (T.ρ g⁻¹ (aeval m.z h)))) k
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q]; simp), Polynomial.eval_pow,
    Polynomial.eval_X, ev_rho_action_identity, ← aeval_evaluation_formula] at k
  exact by_contra fun n => pow_ne_zero _ n k.symm
theorem approximate_function (b : 0 < R) (c : Fintype.card m.κ ≤ R) (witt_trunc_lift : ∀ g ∈ E, g⁻¹ ∈ E) (l : m.Γ ≤ .closure (E ∩ m.Γ)) (s : quadratic_form_bound_span m R m g) {a a' : T.X}
    (e : variable_radius_two m a = variable_radius_two m a') : ∃ t : List T.G, t.length ≤ R ^ R ∧ (∀ s ∈ t, s ∈ E) ∧ variable_radius_two m (g • a') = variable_radius_two m (g • t.prod • a) := by
  obtain ⟨γ, u, rfl⟩ := m.sep _ m.op.1 le_rfl a a' fun f h => by
    obtain ⟨P, rfl⟩ := membership_iff_aeval m h
    exact (aeval_evaluation_formula m a' P).symm.trans (e ▸ aeval_evaluation_formula m a P)
  choose Q q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product using s
  obtain ⟨t, t1, t2, sum_bounded_by_next_growth⟩ := nonexpansive (E := E ∩ m.Γ) (fun g h => ⟨witt_trunc_lift g h.1, inv_mem h.2⟩) (fun γ j => T.ρ γ⁻¹ (T.ρ g⁻¹ (m.z j)))
    (fun a b s h => funext fun j => by rw [mul_inv_rev, mul_inv_rev, rho_mul_graded_algebra_evaluation_complex s⁻¹, rho_mul_graded_algebra_evaluation_complex s⁻¹]; exact congrArg _ (congrFun h j))
    (Fintype.piFinset fun j => (Q j).roots.toFinset) (fun γ h => Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (q_bracket_bound j).ne_zero).2 (by
        have : (Q j).map (T.ρ γ⁻¹ : T.R →+* T.R) = Q j := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (by
          obtain ⟨P, -, p⟩ := ev_negation_identity j i
          rw [p]
          exact aeval_in_transcendence_vanishing_closure m P _ (inv_mem ((Subgroup.closure_le _).2 inter_subset_right h)))
        rw [← this]
        exact (Polynomial.eval_map ..).trans ((Polynomial.eval₂_hom _ _).trans (by rw [four_arg_typed_product, map_zero]))))) (l u)
  refine ⟨t, t1.trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ R fun j _ => (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (pm_identity j))).trans (Nat.pow_le_pow_right b c))), fun s h => (t2 s h).1, funext fun j => ?_⟩
  have := congrArg (T.ev a) (congrFun sum_bounded_by_next_growth j)
  rwa [ev_rho_action_identity, ev_rho_action_identity, ev_rho_action_identity, ev_rho_action_identity] at this
theorem error_bound_for_injective_evaluation (witt_ideal : lie_ideal_nerette_bound) (alternating_form : bounded_equivalence_instance_one) {F : ℕ → ℕ} (G : fast_growing_structure F) (to_onnf_abbrev : evaluation_range_property F) : bounded_closure_extension_property (iterate_99 (one_le_pow_2 (iterate_99 F))) := by
  intro T m R a E x r o s l j right_mul_is_lie_hom f fx dg z g u
  have : Countable algebraic_closure_Q_in_C := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ algebraic_closure_Q_in_C) => mem_algebraicClosure_iff.1 a).to_subtype
  have b := a.1
  have filtration_structure_valuation_eval_degree_root_set := J.infl_le_one_step G R
  have G' := J.g_implies_g (J.g_implies_g_iterated G)
  obtain ⟨P, rfl⟩ := membership_iff_aeval m fx
  rw [derivations_valuations_frobenius.aeval_eq_homogeneous_component_aeval m j P dg] at z ⊢
  have n1 : sc_reaches_class (sc_from_growth G' b) (F R) 1 := ⟨(J.operator_increases_value G R).trans (J.second_operator_increases_value (J.g_implies_g_iterated G) R)⟩
  have shift_two : sc_reaches_class (sc_from_growth G' b) ((A 70)^[F R + 1] (F R + 1)) 3 := ⟨(((J.g_implies_g_iterated G).mono.le_iterate_of_le (fun R => infl_bound_via_A G (by decide) R) _ _).trans
    (J.iterated_ack5_le_ack6 (J.g_implies_g_iterated G) (J.infl_le_one_step (J.g_implies_g_iterated G) _) _)).trans ((G'.mono (count_in_set (sc_from_growth G' b) _ 2)).trans ((sc_from_growth G' b).bounded_succ_instance 2).ge)⟩
  refine (aeval_evaluation_formula m _ _).symm.trans ((bounded_vanishing_extends witt_ideal alternating_form (matrix_block_embedding m o) (B := fun ρ => {w | ∃ t : List T.G, t.length ≤ ρ * (R ^ R + 1) ∧ (∀ s ∈ t, s ∈ E) ∧
    w = variable_radius_two m (t.prod • x)}) (O := {variable_radius_two m (g • x)}) ?_ ?_ ⟨_, [], Nat.zero_le _, by simp, rfl⟩ (R := F R + 1) (b.trans (by omega))
    (a.2.1.trans_lt (by omega)) (K.P.approx_relation_monotone_approximation_and_algebraic_transfer (R := F R) ?_ (Nat.le_succ _)) le_rfl rfl).2 _
      ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans (by omega)) ?_)
  · rintro ρ _ ⟨t, t1, t2, rfl⟩
    refine ⟨orbit_pair_reflexive m o _, ⟨fun i => ⟨_, mem_algebraicClosure_iff.2 ((ev_rho_action_identity _ x _).subst (main_structure_graded_algebra_evaluation_complex.ev_is_algebraic_dense_approximation_module_transfer r _))⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, h, a', e, rfl⟩
    obtain ⟨t', p1, p2, two_pow_le_ack_three⟩ := approximate_function m (K.P.iterate_R_ge_two b) a.2.1 (fun g h => (s g h).1) l (s g h).2 e
    refine ⟨g :: (t' ++ t), by rw [List.length_cons, List.length_append, add_one_mul]; omega,
      List.forall_mem_cons.2 ⟨h, List.forall_mem_append.2 ⟨p2, t2⟩⟩, by rw [two_pow_le_ack_three, List.prod_cons, List.prod_append, mul_smul, mul_smul]⟩
  · rintro Y st ρ _ ⟨t, -, t2, rfl⟩ y _ rfl
    have : ∀ g ∈ Subgroup.closure E, variable_radius_two m (g • t.prod • x) ∈ Y := fun g u => by
      induction u using Subgroup.closure_induction_left with
      | one => rwa [one_smul]
      | mul_left g h g' _ p => exact st _ p _ ⟨g, h, _, rfl, by rw [mul_smul]⟩
      | inv_mul_cancel g h g' _ p => exact st _ p _ ⟨_, (s g h).1, _, rfl, by rw [mul_smul]⟩
    simpa [mul_smul] using this _ (mul_mem u (inv_mem (list_prod_mem fun s h => Subgroup.subset_closure (t2 s h))))
  · rintro _ ⟨_, _⟩ _ p e ⟨g, h, y, rfl, rfl⟩
    obtain ⟨y', rfl⟩ := to_onnf_abbrev T m R a m.κ _ a.2.1 (s g h).2 _ _ _ p e ⟨y, Prod.ext rfl (funext fun i => ev_rho_action_identity g y _)⟩
    exact ⟨g, h, y', rfl, funext fun i => ev_rho_action_identity g y' _⟩
  rintro _ ⟨t, t1, t2, rfl⟩
  exact (aeval_evaluation_formula m _ _).trans (z t (t1.trans (count_in_set (sc_from_growth G' b) _ 99)) t2)

end factorization_of_derivative
end fast_growing_bounds_algebraic.M
