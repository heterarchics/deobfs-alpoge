import Proofs.lie_algebra_group_action

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem frac_ring_poly_relation_is_symmetric {κ : Type} {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x :=
  let ⟨s, a, b⟩ := h
  ⟨s⁻¹, inv_ne_zero a, by rw [b, inv_smul_smul₀ a]⟩
theorem subset_X {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.ring_like_structure_on_relation X 𝓕 W) : W ⊆ X :=
  let ⟨_, _, e⟩ := h
  e ▸ Set.sep_subset _ _
theorem F_equivalence_transfer {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {K : Set ℂ} (h : F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) W) {a b : A}
    (ha : a ∈ W) (hb : b ∈ X) (e : valid_params_probabilistic_independence_bounds (θ a) (θ b)) : b ∈ W := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨hb, fun f hf => (relation_at_zero (hT hf) e).2 (ha.2 f hf)⟩

theorem analytic_on_nhd_composition {κ : Type} {f : ℂ → κ → ℂ} (h : smooth_decay_condition f) (i : κ) : AnalyticOnNhd ℂ (f · i) (ball 0 1) :=
  (h i).analyticOnNhd isOpen_ball
theorem mvPoly_eval_analytic {κ : Type} {f : ℂ → κ → ℂ} (h : smooth_decay_condition f) (P : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun t => eval (f t) P) (ball 0 1) := fun t ht => AnalyticAt.aeval_mvPolynomial (analytic_on_nhd_composition h · t ht) P
theorem special_vector_sum_or_zero {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ ρ : ℂ, (∀ t ∈ ball (0 : ℂ) 1, P (ρ * t) ∧ ρ * t ∈ ball (0 : ℂ) 1) ∧
    ∀ Q : ℂ → Prop, (∀ t ∈ ball (0 : ℂ) 1, Q (ρ * t)) → ∀ᶠ t in 𝓝 0, Q t := by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ball_mem_nhds 0 one_pos))
  refine ⟨ε, fun t ht => he _ (by simpa [abs_of_pos e0, e0] using ht), fun Q hQ => Metric.eventually_nhds_iff_ball.2
    ⟨ε, e0, fun t ht => ?_⟩⟩
  rw [← mul_div_cancel₀ t (ofReal_ne_zero.2 e0.ne')]
  exact hQ _ (by simpa [abs_of_pos e0, div_lt_one e0] using ht)
theorem analytic_preserved_under_scaling {κ : Type} {f : ℂ → κ → ℂ} (h : smooth_decay_condition f) {ρ : ℂ} (hρ : ∀ t ∈ ball (0 : ℂ) 1, ρ * t ∈ ball (0 : ℂ) 1) :
    smooth_decay_condition fun t => f (ρ * t) := fun i => (h i).comp (by fun_prop) hρ
theorem analytic_on_ball_from {T : ℂ → triplet_structure (g + r)} (h : analytic_matrix_path_property T) :
    AnalyticOnNhd ℂ (fun t i j => T t i j) (ball 0 1) := fun t ht =>
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analytic_on_nhd_composition h.1 (i, j) t ht
theorem co_preserves_analyticity (b : frobenius_lift_theta_axioms_bundle) {T : ℂ → triplet_structure (g + r)} (h : analytic_matrix_path_property T) (M : ℕ) : smooth_decay_condition fun t => co M (T t) := fun _ t ht =>
  ((((b.hB1 g r).1 _ (h.2 t ht)).2.2.1 _).comp_of_eq (analytic_on_ball_from h t ht) rfl).differentiableAt.differentiableWithinAt
theorem monomial_preserves_analyticity {κ κ' : Type} {f : ℂ → κ → ℂ} (h : smooth_decay_condition f) (α : κ' → κ →₀ ℕ) : smooth_decay_condition fun t => monomial_two_var α (f t) := fun i => by
  simpa [eval_monomial, monomial_two_var] using (mvPoly_eval_analytic h (monomial (α i) 1)).differentiableOn
theorem unit_ball_iff {w : Unit → ℂ} : w ∈ ball (0 : Unit → ℂ) 1 ↔ w () ∈ ball (0 : ℂ) 1 := by
  simp [pi_norm_lt_iff, Unique.forall_iff]
theorem analytic_unit_composition {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (ball 0 1)) : AnalyticOnNhd ℂ (fun w : Unit → ℂ => f (w ())) (ball 0 1) :=
  fun _ hw => (h _ (unit_ball_iff.1 hw)).comp_of_eq (analyticAt_pi_iff.1 analyticAt_id ()) rfl
theorem countable_cover_localization (l : symplectic_orbit_axioms_bundle) {T : ℂ → triplet_structure (g + r)} (h : analytic_matrix_path_property T) {𝒳 : Set (Set (triplet_structure (g + r)))} (h1 : 𝒳.Countable)
    (h2 : ∀ X ∈ 𝒳, ∃ 𝔩 T, compatible_tau_lie 𝔩 T ∧ X = shifted_set 𝔩 T) (h3 : ∀ᶠ t in 𝓝 0, T t ∈ ⋃₀ 𝒳) : ∃ X ∈ 𝒳, ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X :=
  (l.analytic_range_containment_2 g r Unit (ball 0 1) (fun w => T (w ())) 𝒳 isOpen_ball ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos))
    (fun i j => analytic_unit_composition (analytic_on_nhd_composition h.1 (i, j))) h1 h2 (Set.image_subset_iff.2 fun _ hw => h.2 _ (unit_ball_iff.1 hw))
    ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually h3⟩).imp fun _ a =>
      ⟨a.1, fun t ht => a.2 ⟨fun _ => t, unit_ball_iff.2 ht, rfl⟩⟩
theorem lie_orbit_local_to_global (l : symplectic_orbit_axioms_bundle) {T : ℂ → triplet_structure (g + r)} (h : analytic_matrix_path_property T) {𝔩 : Lie (g + r)} {p : triplet_structure (g + r)} (h2 : compatible_tau_lie 𝔩 p)
    (h3 : ∀ᶠ t in 𝓝 0, T t ∈ shifted_set 𝔩 p) : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 p := by
  obtain ⟨_, rfl, a⟩ := countable_cover_localization l h (Set.countable_singleton _) (fun _ e => ⟨𝔩, p, h2, e⟩) (by simpa using h3)
  exact a

def shifted_lattice_map {κ : Type} {n : ℕ} (w : ℂ → κ → ℂ) (T : ℂ → triplet_structure n) (Δ : triplet_structure n) : Prop := ∀ P : MvPolynomial (κ ⊕ grid_pair n) ℂ,
  (∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (eval_grid_pair (T t))) P = 0) →
    deriv (fun e : ℂ => eval (Sum.elim (w 0) (eval_grid_pair (T 0 + e • Δ))) P) 0 = 0
theorem rank_bound_from_vanishing (G : composite_prop_bundle) {κ : Type} [Fintype κ] {n a : ℕ} {w : ℂ → κ → ℂ} {T : ℂ → triplet_structure n} (h1 : smooth_decay_condition w) (h2 : smooth_decay_condition (matrix_eq_entrywise T))
    (h3 : is_algebraically_dependent a w) {U : Submodule ℂ (triplet_structure n)} (h4 : ∀ Δ, shifted_lattice_map w T Δ → Δ ∈ U) : is_algebraically_dependent (a + Module.finrank ℂ U) (matrix_eq_entrywise T) := by
  let e := Fintype.equivFin (grid_pair n)
  let φ : (Fin (Fintype.card (grid_pair n)) → ℂ) ≃ₗ[ℂ] triplet_structure n :=
    ((LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.curry ℂ ℂ _ _)).trans (Matrix.ofLinearEquiv ℂ)
  have := G.f.trans_degree_submodule κ {P // ∀ t ∈ ball (0 : ℂ) 1, eval (Sum.elim (w t) (eval_grid_pair (T t))) P = 0} _ a w (fun t => eval_grid_pair (T t) ∘ e.symm)
    (fun P => rename (Sum.map id e) P.1) (U.map φ.symm.toLinearMap) h1 (fun i => h2 (e.symm i)) h3
    (fun P t ht => by simpa [eval_rename, Sum.elim_comp_map, Function.comp_assoc] using P.2 t ht)
    fun y hy => ⟨φ y, h4 _ fun P hP => by
      refine Eq.trans (congrArg (deriv · 0) (funext fun t => ?_)) (hy ⟨P, hP⟩)
      rw [eval_rename, Sum.elim_comp_map]
      exact congrArg (fun x => eval (Sum.elim (w 0) x) P) (funext fun p => by simp [φ, eval_grid_pair]), φ.symm_apply_apply y⟩
  rw [LinearEquiv.finrank_map_eq] at this
  exact fun j => (this (e ∘ j)).imp fun P a => ⟨a.1, fun t ht => by simpa [eval_grid_pair, matrix_eq_entrywise] using a.2 t ht⟩
theorem perturbation_in_lie_normalizer (l : symplectic_orbit_axioms_bundle) {κ : Type} {w : ℂ → κ → ℂ} {T : ℂ → triplet_structure (g + r)} {Δ : triplet_structure (g + r)} (h : shifted_lattice_map w T Δ) {𝔩 : Lie (g + r)}
    (h1 : compatible_tau_lie 𝔩 (T 0)) (h2 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 (T 0)) : Δ ∈ idempotent_trace_decomposition 𝔩 (T 0) := by
  obtain ⟨𝒬, a, b⟩ := l.tangential_ideal_stmt g r 𝔩 _ h1
  exact b Δ fun P hP => by
    simpa [eval_rename] using h (rename .inr P) fun t ht => by simpa [eval_rename] using a P hP _ (h2 t ht)
theorem difference_in_submodule {n : ℕ} {T T' : ℂ → triplet_structure n} {Δ : triplet_structure n} (h : shifted_lattice_map (matrix_eq_entrywise T) T' Δ) {U : Submodule ℂ (triplet_structure n)}
    (h1 : ∀ t ∈ ball (0 : ℂ) 1, T' t - T t ∈ U) : Δ ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U Δ).1 fun φ hφ => ?_
  have e : ∀ A B : triplet_structure n, eval (Sum.elim (eval_grid_pair A) (eval_grid_pair B)) (∑ p : grid_pair n, (X (.inr p) - X (.inl p)) * C (φ (single p.1 p.2 1))) =
      φ (B - A) := fun A B => by
    conv_rhs => rw [matrix_eq_sum_single (B - A)]
    simp only [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one ((B - A) i j), ← smul_eq_mul _ (1 : ℂ), ← smul_single, map_smul]
    simp [eval_grid_pair]
  have := h _ fun t ht => (e _ _).trans ((Submodule.mem_dualAnnihilator φ).1 hφ _ (h1 t ht))
  rw [show matrix_eq_entrywise T 0 = eval_grid_pair (T 0) from rfl] at this
  simpa [e, add_sub_right_comm] using this
theorem lie_subalgebra_in_normalizer (l : symplectic_orbit_axioms_bundle) (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, is_block_upper_triangular A) : 𝔩 ≤ (pair_well_formed g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.seminorm_axioms_2 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, bound_iterated, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', k_leq_R_bound, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) k_leq_R_bound, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 bound_iterated (by simp [anti_commutes_with_J])).trans (by simp [make_tuple])⟩
theorem centralizer_monotone {n : ℕ} {𝔩 coset_elem : Lie n} (h : 𝔩 ≤ coset_elem) (T : triplet_structure n) : idempotent_trace_decomposition 𝔩 T ≤ idempotent_trace_decomposition coset_elem T := Submodule.span_mono (Set.image_mono h)

theorem algebraic_dependence_polynomial_lie_extension_analytic (k : transcendence_rank_axioms_bundle) {κ : Type} [Fintype κ] {s : ℂ → κ → ℂ} {f : ℂ → ℂ} (hs : smooth_decay_condition s) (hf : smooth_decay_condition fun t (_ : Unit) => f t)
    (h : ∀ t ∈ ball (0 : ℂ) 1, IsAlgebraic (Algebra.adjoin ℚ (Set.range (s t))) (f t)) : ∃ P : Polynomial (MvPolynomial κ ℂ),
      (∃ t ∈ ball (0 : ℂ) 1, P.map (eval (s t)) ≠ 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, (P.map (eval (s t))).eval (f t) = 0 := by
  have : Countable (MvPolynomial κ ℚ) := Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have : Countable (Polynomial (MvPolynomial κ ℚ)) :=
    Cardinal.mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.trans (by simp))
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := k.identity_theorem_countable Unit (ball 0 1) (Set.range fun (Q : Polynomial (MvPolynomial κ ℚ)) w =>
    ((Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ())))).eval (f (w ()))) isOpen_ball
    ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (Set.countable_range _) (Set.forall_mem_range.2 fun Q => by
      generalize Q.map (map (algebraMap ℚ ℂ)) = P
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact analytic_unit_composition (f := fun t => ∑ i ∈ Finset.range (P.natDegree + 1), eval (s t) (P.coeff i) * f t ^ i) fun t ht =>
        Finset.analyticAt_fun_sum _ fun i _ => (mvPoly_eval_analytic hs _ t ht).fun_mul ((analytic_on_nhd_composition hf () t ht).fun_pow i))
  have := h _ (unit_ball_iff.1 w_of_EE_identity)
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨p, p0, p1⟩ := this
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom
    (AlgHom.rangeRestrict_surjective _) p
  have e : (Q.map (map (algebraMap ℚ ℂ))).map (eval (s (w ()))) =
      (Q.map (aeval (R := ℚ) (s (w ()))).rangeRestrict.toRingHom).map (algebraMap _ ℂ) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (RingHom.ext fun q => eval_map _ _ q)
  exact ⟨_, ⟨_, unit_ball_iff.1 w_of_EE_identity, e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0⟩, fun t ht => w_of_WEx_identity _ ⟨Q, rfl⟩
    (by rwa [← Polynomial.eval_map_algebraMap, ← e] at p1) (fun _ => t) (unit_ball_iff.2 ht)⟩
theorem is_algebraic_of_adjoin_range_div {κ : Type} {x : κ → ℂ} {c₀ : κ} (h0 : x c₀ ≠ 0) {y : ℂ} (h : IsAlgebraic (pair_action_identity ⊥ x) y) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun c => x c / x c₀)) y := by
  have le : pair_action_identity ⊥ x ≤ (IntermediateField.adjoin ℚ (Set.range fun c => x c / x c₀)).toSubfield :=
    sup_le bot_le (Subfield.closure_le.2 fun _ ⟨a, b, e⟩ => by
      rw [e, ← div_div_div_cancel_right₀ h0]
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩) (IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩))
  exact IntermediateField.isAlgebraic_adjoin_iff.1 (h.ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ)
    (RingHom.injective _) rfl)

theorem measure_preserving_image_and_measure (G : composite_prop_bundle) (b : frobenius_lift_theta_axioms_bundle) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯) {𝔲 : Sub r}
    (D : cell_lifting_data g r M 𝔲) {γ : multiplicative_submultiplicative (g + r)} (hγ : fixes_low_vectors γ) {W : Set (triplet_structure (g + r))} (hW : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization W) :
    F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization (multiplicative_action_instance γ.1 '' W) ∧ (F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) D.theta_specialization W →
      F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) D.theta_specialization (multiplicative_action_instance γ.1 '' W)) ∧ D.good_dim (multiplicative_action_instance γ.1 '' W) = D.good_dim W := by
  obtain ⟨a1, -, -, a2, a3⟩ := (G.f.lie_algebra_padic _ _ _ _ ((b.transc_rank_props g r M c 𝒯 hg 𝔲 D).2.2 γ hγ)).2 W hW
  rw [show F.g_S_bound (fun T T' => T ∈ extended_siegel_domain g r ∧ T' = multiplicative_action_instance γ.1 T) W = multiplicative_action_instance γ.1 '' W from Set.ext fun T' => exists_congr
    fun T => and_congr_right fun h => (and_iff_right (subset_X hW h)).trans eq_comm] at a1 a2 a3
  exact ⟨a1, a2, congrArg sSup a3⟩
def matrix_block_embedding (K : Type) [Field K] (g r : ℕ) : neighborhood_structure r K →ₗ[K] neighborhood_structure (g + r) K where
  toFun S := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)
  map_add' S S' := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  map_smul' c S := by
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
end N

end theta_series_lie_algebra
