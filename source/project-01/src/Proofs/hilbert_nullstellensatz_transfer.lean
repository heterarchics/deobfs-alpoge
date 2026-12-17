import Proofs.height_bound_nullstellensatz
import Proofs.multivar_poly_construction_2
import Proofs.poly_aeval_degree_bounds
import Proofs.degree_bound_specialization
import Proofs.monotone_valuation_filtration
import Proofs.poly_height_bounds_2
set_option autoImplicit false

namespace parametrization_bound_main_framework.multivariate_poly_aeval_degree
end parametrization_bound_main_framework.multivariate_poly_aeval_degree
namespace effective_nullstellensatz_2.multivariate_poly_aeval_degree
open parametrization_bound_main_framework parametrization_bound_main_framework.multivariate_poly_aeval_degree
variable [height_bound_class]
open MvPolynomial reduction_valuation_roth E291425 hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.option_elimination_reduction effective_nullstellensatz_2.M Sum
open transcendence_bounded_freeness (tangent_space_structure)
open hilbert_function_degree_bounds.C (main_result_6_2)
open hilbert_function_degree_bounds.B.Z (eval_analytic_at monotone_in_degree_log_derivative_valuation_pairs_2 height_of_variable_algebraic_adjoin_dependence box_power height_of_sub rename_log_derivative_valuation_pairs)
open Fintype (card)
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
variable {M κ δ k G : ℕ} {D : diagonal_structure M κ δ}
theorem aeval_shift_identity {K B : Type} [Field K] [CommRing B] [Algebra K B] (z : Fin (κ + 2) → B) (h : z 0 = 1) (P : tangent_space_structure (κ + 1) K) :
    aeval (fun i : Fin (κ + 1) => z i.succ) (polynomial_hom_add_variable P) = aeval z P := by
  rw [polynomial_hom_add_variable, aeval_bind₁]
  exact congrArg (aeval · P) (funext (Fin.cases (by simp [h]) fun i => by simp))
theorem main_result (fr : effective_nullstellensatz_2.M.dense_implies_nonempty_extension) (o : D.density_condition_good_points_density k G) {τ : Type} [Fintype τ] (i : Fin (M + 1)) (f : τ → Fin (M + 1)) : ∃ (ι : Type) (_ : Fintype ι)
    (Y : ι → MvPolynomial ((dual_algebraic_closure_Q ⊕ τ) ⊕ Fin (M + 2)) ℤ), (∀ l, bounded_height_number_field_conditions ((k + 2) ^ (M + 3)) (Y l)) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (a : τ → Ω), fiber_nonempty_noether_lemma_and_nullstellensatz Y (Sum.elim (algebraMap dual_algebraic_closure_Q Ω) a) ↔
        ∃ z : Fin (M + 1) → Ω, (∀ P ∈ D.I, aeval z P = 0) ∧ z i = 1 ∧ z ∘ f = a := by
  obtain ⟨s, s1, s2⟩ := step_indicator_diff_orthogonal_pair_lattice_steps (I := D.I) (S := {P | P ∈ D.I ∧ P.totalDegree ≤ k}) fun x h => o.cut x fun P a b => h P ⟨a, b⟩
  choose u hu using fun P : s => (fr dual_algebraic_closure_Q M k).2.2.1 P (s1 P.2).2
  choose R r1 r2 using fun P : s => hilbert_function_degree_bounds.C.approximation_maps_construction.prime_subgroup.main_result_6_2 (γ := dual_algebraic_closure_Q ⊕ τ) (inl ∘ u P)
  have t : 2 ≤ (k + 2) ^ (M + 3) := le_add_self.trans (Nat.le_self_pow (by omega) _)
  refine ⟨s ⊕ Option (Option τ), inferInstance, Sum.elim (fun P => rename Sum.swap (R P)) fun o => o.elim (X (inr 0) - 1) fun o =>
    o.elim (X (inr i.succ) - 1) fun t => X (inr (f t).succ) - X (inl (inr t)), ?_, fun Ω _ _ a => ?_⟩
  · rintro (P | _ | _ | j)
    exacts [rename_log_derivative_valuation_pairs (r1 P) _, monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_variable_algebraic_adjoin_dependence _) box_power) t, monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_variable_algebraic_adjoin_dependence _) box_power) t, monotone_in_degree_log_derivative_valuation_pairs_2 (height_of_sub (height_of_variable_algebraic_adjoin_dependence _) (height_of_variable_algebraic_adjoin_dependence _)) t]
  have e : ∀ (z : Fin (M + 2) → Ω) (P : s), z 0 = 1 → aeval (Sum.elim (Sum.elim (algebraMap dual_algebraic_closure_Q Ω) a) z) (rename Sum.swap (R P)) =
      aeval (fun i : Fin (M + 1) => z i.succ) P.1 := fun z P h => by
    have := congrArg (eval z) ((((fr dual_algebraic_closure_Q (M + 1) k).1 (u P)).2 Ω (algebraMap dual_algebraic_closure_Q Ω)).trans (r2 P Ω (Sum.elim (algebraMap dual_algebraic_closure_Q Ω) a)))
    rw [eval_map, ← aeval_def, eval_analytic_at] at this
    rw [← hu P, aeval_shift_identity z h, this, aeval_rename]
    exact congrArg (aeval · _) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩))
  constructor
  · rintro ⟨z, h⟩
    have h0 : z 0 = 1 := by simpa [sub_eq_zero] using h (inr none)
    exact ⟨fun i => z i.succ, s2 Ω _ fun P m => (e z ⟨P, m⟩ h0).symm.trans (h (inl ⟨P, m⟩)),
      by simpa [sub_eq_zero] using h (inr (some none)), funext fun t => by simpa [sub_eq_zero] using h (inr (some (some t)))⟩
  · rintro ⟨z, h, h1, rfl⟩
    refine ⟨Fin.cons 1 z, ?_⟩
    rintro (P | _ | _ | j)
    · exact (e _ P rfl).trans (h _ (s1 P.2).1)
    all_goals simp [h1]

theorem aux_mvpoly_construction (fr : effective_nullstellensatz_2.M.dense_implies_nonempty_extension) : existence_with_embedding := fun M κ δ D k G o => by
  obtain ⟨L, _, _, _, ξ, hξ⟩ := reduction_valuation_roth.D.evaluation_2 D.prime
  have m : ∀ P, aeval ξ P = 0 ↔ P ∈ D.I := fun P => hξ ▸ Iff.rfl
  obtain ⟨e, he⟩ := (integrality_gluing (B := L) D.prime D.hom D.dim).1
  have x0 : ξ (e 0) ≠ 0 := fun z => X_ne_zero 0 (he _ ((m _).1 (by rw [rename_X, aeval_X, z])))
  obtain ⟨x, x1, hx⟩ : ∃ x : Fin (M + 1) → L, x (e 0) = 1 ∧ ∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I) :=
    ⟨(ξ (e 0))⁻¹ • ξ, inv_mul_cancel₀ x0, fun P n h => by rw [loc_scale h, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero x0)), m]⟩
  have l := o.le
  have t := D.two
  have c := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin, Fintype.card_fin] at c
  have a : ∀ {b}, b ≤ k + 3 → Le 0 (T 0 k) b := fun h => .le_of_le_R (h.trans ((Nat.add_le_add_left (by norm_num) k).trans (iterate_ge_self_approximation_growth_bounds 0 _)))
  refine ⟨L, inferInstance, inferInstance, x, e, hx, he, x1, algebraicIndependent_iff.2 fun P h => ?_, ?_, fun i => ?_⟩
  · obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := exists_homogeneous_representative (rename Fin.succ P) 0
    have := existence_of_t_and_pi _ (Fin.cons 1 X : Fin (κ + 1) → MvPolynomial (Fin κ) dual_algebraic_closure_Q) rfl
    rw [he Q ((hx _ _ field_extension_valuation_closure.rename_isHomogeneous).1 (by rw [aeval_rename, existence_of_t_and_pi L _ x1, aeval_rename]; exact h)), map_zero, aeval_rename] at this
    exact (aeval_X_left_apply P).symm.trans this.symm
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact T_inequality_via_sum_indices 1 0 ((a (by omega)).add (a (by omega)))
  obtain ⟨ι, _, Y, parameter_y_at_least_one, y2⟩ := main_result fr o (e 0) fun t : Option (Fin κ) => t.elim i fun j => e j.succ
  obtain ⟨Ω, _, _, _, b, hb⟩ := reduction_valuation_roth.D.evaluation_2 (ι := Option (Fin κ)) (k := dual_algebraic_closure_Q) Ideal.isPrime_bot
  have ib : AlgebraicIndependent dual_algebraic_closure_Q b := algebraicIndependent_iff.2 fun P h => hb.le h
  have := hilbert_function_degree_bounds.C.field_extension_of_algebraic_closure_has_char_zero Ω
  have := hilbert_function_degree_bounds.C.field_extension_of_algebraic_closure_has_char_zero L
  obtain ⟨μ, R, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ := hilbert_function_degree_bounds.lifts_to_property _ _ ι Ω _ _ Y (Sum.elim (algebraMap dual_algebraic_closure_Q Ω) b) ((Fintype.card_fin _).trans_le
    ((show M + 2 ≤ k + 2 by omega).trans (Nat.le_self_pow (n := M + 3) (by omega) _))) parameter_y_at_least_one
  have v : ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (w : Option (Fin κ) → F) (r : MvPolynomial (dual_algebraic_closure_Q ⊕ Option (Fin κ)) ℤ),
      aeval w (aeval (Sum.elim C X) r : MvPolynomial (Option (Fin κ)) dual_algebraic_closure_Q) = aeval (Sum.elim (algebraMap dual_algebraic_closure_Q F) w) r := fun F _ _ w r =>
    (eval_analytic_at (aeval w : MvPolynomial (Option (Fin κ)) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] F).toRingHom _ r).trans
      (congrArg (aeval · r) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩)))
  have dg := aeval_totalDegree_le_of_linear (R := ℤ) (K := dual_algebraic_closure_Q) (τ := Option (Fin κ)) (f := Sum.elim C X) (fun r => by
    rw [eq_intCast, ← map_intCast (C : dual_algebraic_closure_Q →+* MvPolynomial (Option (Fin κ)) dual_algebraic_closure_Q), totalDegree_C]) (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩) μ
  refine ⟨aeval (Sum.elim C X) μ, fun z => r2 (by rw [← v, z, map_zero]), dg.trans
      ((r1.1.trans (Nat.sub_le _ _)).trans (T_inequality_via_sum_indices 7 0 (hilbert_function_degree_bounds.C.degree_bound_shift_lemma (((a (by omega)).pow (a (by omega))).add (.le_of_le_x (by norm_num)))))),
    by_contra fun n => ?_⟩
  obtain ⟨z, term_one_x, total_scale, power_p_minus_one_in_closure⟩ := (y2 Ω b).1 ((zmod4_eval_ring_hom L _ (fun z => n ((v L _ μ).trans z)) fun r q => by
    rw [← v, ib.eq_zero_of_aeval_eq_zero _ ((v Ω b r).trans (real_inequality_convexity r q).2), map_zero]).1 ((y2 L _).2 ⟨x, fun P h => by
      rw [← sum_homogeneousComponent P, map_sum]
      exact Finset.sum_eq_zero fun d _ => (hx _ _ (homogeneousComponent_isHomogeneous d P)).2 (D.hom P h d), x1,
        funext fun t => by cases t <;> rfl⟩))
  exact (integrality_gluing D.prime D.hom D.dim).2 (fun t => t.elim (e 0) fun t => t.elim i fun j => e j.succ) z term_one_x total_scale (power_p_minus_one_in_closure ▸ ib)

theorem rel (al : parametrization_bound_main_framework.master_axioms) {L σ : Type} [Field L] [Algebra dual_algebraic_closure_Q L] [Fintype σ] {x : σ → L} {y : Fin κ → L} {g : ℕ} (h : char_zero_reduction_valuation dual_algebraic_closure_Q g y x) :
    ∃ P : MvPolynomial (Option (σ ⊕ Fin κ)) dual_algebraic_closure_Q, P ≠ 0 ∧ P.totalDegree ≤ T 8 (3 * g + 2) ∧
      aeval (fun o : Option (σ ⊕ Fin κ) => o.elim (∑ j, X j * C (x j)) (Sum.elim X (C ∘ y)) : _ → MvPolynomial σ L) P = 0 := by
  obtain ⟨F, _, _, φ, j⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F) (φ : MvPolynomial σ L →ₐ[dual_algebraic_closure_Q] F), Function.Injective φ :=
    ⟨FractionRing (MvPolynomial σ L), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, IsFractionRing.injective _ _⟩
  have c := h.2.1
  obtain ⟨P, p1, p2, main_composite_result_height_bounds⟩ := (al dual_algebraic_closure_Q F (σ ⊕ Fin κ) (σ ⊕ σ) (3 * g + 2) (φ ∘ Sum.elim X (C ∘ y)) (φ ∘ Sum.elim X (C ∘ x))
    ⟨(h.1.sumElim_comp (algebraicIndependent_X σ L)).map' j, by rw [Fintype.card_sum, Fintype.card_sum]; omega, by
      rintro (t | t)
      · exact ⟨X none - X (some (inl t)), X_injective.ne (Option.some_ne_none _).symm ∘ sub_eq_zero.1, (totalDegree_sub _ _).trans (by simp), by simp⟩
      · obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := h.2.2 t
        refine ⟨rename (Option.map inr) Q, (map_ne_zero_iff _ (rename_injective _ (Option.map_injective inr_injective))).2 field_extension_valuation_closure,
          (totalDegree_rename_le _ _).trans (by omega), ?_⟩
        have := congrArg (φ.comp (IsScalarTower.toAlgHom dual_algebraic_closure_Q L _)) ev_negation_identity
        rw [← AlgHom.comp_apply, comp_aeval, map_zero] at this
        rw [aeval_rename, ← this]
        exact congrArg (aeval · Q) (funext fun o => by cases o <;> rfl)⟩).1
    (Polynomial.X - Polynomial.C (∑ t, X (inl t) * X (inr t))) (φ (∑ j, X j * C (x j))) (by rw [Polynomial.natDegree_X_sub_C]; omega)
    (fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
      any_goals simp
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by simp)))
    ((Polynomial.monic_X_sub_C _).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; simp)
  refine ⟨P, p1, p2, j ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval, map_zero, ← main_composite_result_height_bounds]
  exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)

theorem G_base_constant (gp : existence_with_embedding) (al : parametrization_bound_main_framework.master_axioms) (det_nonzero_adjoin : effective_nullstellensatz_2.M.property_extension) (fr : effective_nullstellensatz_2.M.dense_implies_nonempty_extension) : coefficient_nonvanishing := fun M κ δ D k G o => by
  obtain ⟨L, _, _, x, e, hx, he, x1, monotone_in_g_independence_valuation⟩ := gp M κ δ D k G o
  obtain ⟨P, p1, p2, main_composite_result_height_bounds⟩ := rel al monotone_in_g_independence_valuation
  replace p2 : P.totalDegree ≤ T 20 k := p2.trans (tower_le_monotone (T_inequality_via_sum_indices 2 9 (((Le.le_of_le_x (by norm_num)).mul (.le_of_le_R le_rfl)).add (.le_of_le_x (by norm_num))) le_rfl))
  refine ⟨_, le_rfl, e, ?_⟩
  generalize T 20 k = d at p2
  obtain ⟨n, χ, A, c, w, ⟨kronecker_delta_index, period_matrix_col0⟩, n1, c1, c2, matrix_divisibility_implies_subspace_preservation, c0, hA⟩ := exists_factor_nonzero_map x monotone_in_g_independence_valuation.1 p1 p2 rfl (fun _ => rfl) (fun _ => rfl) main_composite_result_height_bounds
  have cons_none_inr_embedding : AlgebraicIndependent dual_algebraic_closure_Q fun j : Fin κ => w j.succ := (funext period_matrix_col0).symm ▸ monotone_in_g_independence_valuation.1
  obtain ⟨u, rfl⟩ := (fr dual_algebraic_closure_Q κ d).2.2.1 χ c2
  choose a ha using fun i => (fr dual_algebraic_closure_Q κ d).2.2.1 (A i) (hA i).1
  obtain ⟨α, a1, a2⟩ := alg_indep_support_variable (v := w) (Fin.succ_injective κ) cons_none_inr_embedding (s := 0) (fun t h => Fin.exists_succ_eq.2 h) c1.ne_zero matrix_divisibility_implies_subspace_preservation
  obtain ⟨μ, m1, rho_inv_mul_eq_one⟩ := ((fr dual_algebraic_closure_Q κ d).2.2.2 u).2.2 α a1
  have v : ∀ R, aeval x (polynomial_hom_rename_and_bind e (fun i => (n i : dual_algebraic_closure_Q)) R) = aeval w (polynomial_hom_add_variable R) := fun R => by
    rw [polynomial_hom_rename_and_bind, polynomial_hom_add_variable, aeval_bind₁, aeval_bind₁]
    exact congrArg (aeval · R) (funext (Fin.cases (by simp [x1]) (Fin.cases (by simp [kronecker_delta_index]) fun j => by simp [period_matrix_col0])))
  have s : (∑ i, C (n i : dual_algebraic_closure_Q) * X i : tangent_space_structure M dual_algebraic_closure_Q).IsHomogeneous 1 := .sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _
  have h : ∀ {R : tangent_space_structure (κ + 1) dual_algebraic_closure_Q} {m}, R.IsHomogeneous m → (polynomial_hom_rename_and_bind e (fun i => (n i : dual_algebraic_closure_Q)) R).IsHomogeneous (1 * m) := fun r =>
    r.aeval _ (Fin.cases (isHomogeneous_X _ (e 0)) (Fin.cases s fun j => isHomogeneous_X _ (e j.succ)))
  have f := fun i => h ((fr dual_algebraic_closure_Q (κ + 1) d).1 (a i)).1
  refine ⟨n, u, a, μ, n1, ⟨he, c1, fun R m r => ?_, fun i => (hx _ _ (((f i).mul (isHomogeneous_X _ _)).sub ((f _).mul (isHomogeneous_X _ _)))).1 ?_,
    fun z => c0 ?_⟩, m1, (rho_inv_mul_eq_one 0).symm.trans_ne a2, ?_⟩
  · rw [← hx _ _ (h r), v]
    exact ⟨det_nonzero_adjoin dual_algebraic_closure_Q L κ _ w c1 cons_none_inr_embedding matrix_divisibility_implies_subspace_preservation _, fun ⟨q, b⟩ => by rw [b, map_mul, matrix_divisibility_implies_subspace_preservation, zero_mul]⟩
  · rw [map_sub, map_mul, map_mul, v, v, ha, ha, (hA _).2, (hA _).2, aeval_X, aeval_X]; ring
  · rwa [← hx _ _ (f _), v, ha, (hA _).2, x1, one_mul] at z
  · rw [← ((fr dual_algebraic_closure_Q κ d).2.2.2 u).2.1 μ m1, show Finsupp.equivFunOnFinite.symm _ = α from Finsupp.ext fun i => (rho_inv_mul_eq_one i).symm]
    exact mem_support_iff.1 a1
end effective_nullstellensatz_2.multivariate_poly_aeval_degree
