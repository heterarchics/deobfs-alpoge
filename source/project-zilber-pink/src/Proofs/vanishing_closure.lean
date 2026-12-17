import Proofs.analytic_dependence_transfer

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.teichmuller_lifting_and_ramification
open matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.C Filter Topology MvPolynomial
open matrix_quadratic_form_bounds.F (theta_specialization homogeneous_poly_eval_set_irreducible_component_dimension_3 presentation_data_descent_data_frobenius_lifting unit_avoidance_subset proportional_entries_from)
variable {A κ : Type} {X W : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}

def integer_cast_bound_at_level (X : Set A) (θ : A → κ → ℂ) (W : Set A) : Set A := {τ ∈ X | ∀ f ∈ theta_specialization θ, (∀ y ∈ W, f y = 0) → f τ = 0}
theorem finsupp_of_tuple {s : Set ℂ} (h : s.Countable) : Countable (Subfield.closure s) := Cardinal.mk_le_aleph0_iff.1
  ((Subfield.cardinalMk_closure_le_max s).trans (max_le (Cardinal.le_aleph0_iff_set_countable.2 h) le_rfl))
theorem vanishing_closure_subset_of_superset {Z : Set A} (h : F.ring_like_structure_on_relation X (theta_specialization θ) Z) (s : W ⊆ Z) : integer_cast_bound_at_level X θ W ⊆ Z := by
  obtain ⟨T, t, rfl⟩ := h
  exact fun x u => ⟨u.1, fun f a => u.2 f (t a) fun y b => (s b).2 f a⟩
theorem vanishing_closure_equivalence_closed {x y : A} (h : x ∈ integer_cast_bound_at_level X θ W) (m : y ∈ X) (p : valid_params_probabilistic_independence_bounds (θ x) (θ y)) : y ∈ integer_cast_bound_at_level X θ W :=
  ⟨m, fun f a b => (relation_at_zero a p).2 (h.2 f a b)⟩
theorem frac_ring_poly_relation_is_symmetric {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) : valid_params_probabilistic_independence_bounds y x := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero s0, (inv_smul_smul₀ s0 _).symm⟩
theorem nonzero_equivalence {x y : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) {c : κ} (n : y c ≠ 0) : x c ≠ 0 := by
  obtain ⟨s, -, rfl⟩ := h
  exact right_ne_zero_of_mul n
theorem theta_ratio_equality {x y : A} {c : κ} (a : θ x c ≠ 0) (b : θ y c ≠ 0) (e : proportional_entries_from θ c x = proportional_entries_from θ c y) : valid_params_probabilistic_independence_bounds (θ x) (θ y) :=
  ⟨θ y c / θ x c, div_ne_zero b a, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show θ x i / θ x c = θ y i / θ y c from congrFun e i, div_mul_cancel₀ _ b]⟩
theorem mem_ideal_iff_eval_vanishes {c : κ} {P : MvPolynomial κ ℂ} : P ∈ F.affine_substitution θ c W ↔ ∀ y ∈ W, θ y c ≠ 0 → eval (proportional_entries_from θ c y) P = 0 :=
  ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
theorem ideal_invariant_under_enlargement (hW : W ⊆ X) (c : κ) : F.affine_substitution θ c (integer_cast_bound_at_level X θ W) = F.affine_substitution θ c W := Ideal.ext fun P => by
  obtain ⟨n, Q, q_bracket_bound, pm_identity⟩ := homogeneous_decomposition_ratio P c
  exact ⟨fun h => mem_ideal_iff_eval_vanishes.2 fun y a => mem_ideal_iff_eval_vanishes.1 h y ⟨hW a, fun _ _ u => u y a⟩, fun h => mem_ideal_iff_eval_vanishes.2 fun y a =>
    (pm_identity _).1 (a.2 _ ⟨n, Q, q_bracket_bound, fun _ => trivial, rfl⟩ fun z b => (pm_identity _).2 (mem_ideal_iff_eval_vanishes.1 h z b))⟩
theorem quotient_rule_derivative {f f₀ : ℂ → ℂ} {a a₀ : ℂ} (h : HasDerivAt f a 0) (h₀ : HasDerivAt f₀ a₀ 0) (n : f₀ 0 ≠ 0)
    (d : HasDerivAt (fun t => f t / f₀ t) 0 0) : a = a₀ / f₀ 0 * f 0 := by
  have := (h.div h₀ n).unique d
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 n), sub_eq_zero] at this
  rw [div_mul_eq_mul_div, eq_div_iff n, this, mul_comm]
theorem zmod_char_group_homomorphism [TopologicalSpace A] {K : Set A} (s : IsCompact K) (ne : ∀ x ∈ K, θ x ≠ 0) (matrix_entry_bound_conjTranspose : ∀ c, ContinuousOn (θ · c) K)
    {y : κ → ℂ} {c : κ} (ev : ∀ᶠ u in 𝓝 y, ∀ z ∈ W, θ z c ≠ 0 → proportional_entries_from θ c z = u → ∃ p ∈ K, valid_params_probabilistic_independence_bounds (θ p) (θ z))
    (hy : y ∈ closure (proportional_entries_from θ c '' {z ∈ W | θ z c ≠ 0})) : ∃ q ∈ K, θ q c ≠ 0 ∧ proportional_entries_from θ c q = y := by
  have := isCompact_iff_compactSpace.1 s
  have k := fun c => (continuousOn_iff_continuous_restrict.1 (matrix_entry_bound_conjTranspose c)).comp (continuous_snd (X := κ → ℂ))
  have cl := isClosedMap_fst_of_compactSpace {p : (κ → ℂ) × K | θ p.2 = fun i => p.1 i * θ p.2 c}
    (isClosed_eq (continuous_pi k) (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).mul (k c)))
  obtain ⟨⟨_, q⟩, e, rfl⟩ := cl.closure_subset (mem_closure_iff_frequently.2
    (((mem_closure_iff_frequently.1 hy).and_eventually ev).mono (by
      rintro _ ⟨⟨z, hz, rfl⟩, h⟩
      obtain ⟨p, hp, u⟩ := h z hz.1 hz.2 rfl
      exact ⟨(_, ⟨p, hp⟩), funext fun i => (div_mul_cancel₀ _ (nonzero_equivalence u hz.2)).symm.trans
        (congrArg (· * θ p c) (proportional_ratios u c i).symm), rfl⟩)))
  have q0 : θ q c ≠ 0 := fun n => ne q q.2 (e.trans (funext fun i => mul_eq_zero_of_right _ n))
  exact ⟨q, q.2, q0, funext fun i => (div_eq_iff q0).2 (congrFun e i)⟩

variable [Fintype κ] (G : composite_prop_bundle) (k : transcendence_rank_axioms_bundle) (monomial_to_poly : presentation_data_descent_data_frobenius_lifting X θ 𝒯)
include G k monomial_to_poly
theorem rank_bounded_by_card (hW : W ⊆ X) {m : ℕ} {ι : Type} [Countable ι] (P : ι → Set A)
    (hP : ∀ i, ∃ n ≤ m, ∃ (Ω : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → A), P i ⊆ Φ '' Ω ∧
      ∀ w ∈ Ω, ∀ c, AnalyticAt ℂ (fun w => θ (Φ w) c) w)
    (block_to_move_alt : ∀ z ∈ integer_cast_bound_at_level X θ W, ∃ i, ∃ z' ∈ P i, valid_params_probabilistic_independence_bounds (θ z') (θ z)) : ∃ K : Subfield ℂ, Countable K ∧ ∀ z ∈ W, rank_in_subset K (θ z) ≤ m := by
  obtain ⟨s, T, hT, e⟩ := ((G.f.valuation_bounds_3 (κ → ℂ) κ .univ id).1 (integer_cast_bound_at_level .univ id (θ '' W))
    ⟨{f ∈ theta_specialization id | ∀ y ∈ θ '' W, f y = 0}, fun _ h => h.1, Set.ext fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => and_imp.symm⟩).1
  have large_bound_formula := finsupp_of_tuple s.countable_toSet
  choose n le Ω Φ sub analytic using hP
  refine ⟨_, large_bound_formula, fun z hz => ?_⟩
  have n0 := monomial_to_poly.ne z (hW hz)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n0
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (Subfield.closure (s : Set ℂ)) _ _ n0 n0).1 c hc _).1 le_rfl
  refine k.transcendence_degree_bound_2 _ _ m (Set.range fun i => (fun w a => θ (Φ i w) (j a) / θ (Φ i w) c) '' {w ∈ Ω i | θ (Φ i w) c ≠ 0}) large_bound_formula
    (Set.countable_range _) ?_ fun t ht => ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨n i, le i, _, _, fun w h => analyticAt_pi_iff.2 fun a => (analytic i w h.1 _).div (analytic i w h.1 _) h.2, rfl⟩
  obtain ⟨σ, s1, s2⟩ := (G.f.galois_irred_dim _ large_bound_formula).1 _ _ t hj ht
  have mem : (fun c => σ (θ z c)) ∈ integer_cast_bound_at_level .univ id (θ '' W) := e.ge ⟨trivial, fun f hf => by
    have u := (e.le (⟨trivial, fun f _ h => h _ ⟨z, hz, rfl⟩⟩ : θ z ∈ integer_cast_bound_at_level .univ id (θ '' W))).2 _ hf
    obtain ⟨n, Q, -, q, rfl⟩ := hT hf
    have v := congrArg σ u
    simpa only [id, eval_eq', map_sum, map_mul, map_prod, map_pow, map_zero, fun m => s1 _ (q m)] using v⟩
  have mem' : ∀ n (Q : MvPolynomial κ ℂ), Q.IsHomogeneous n → (∀ y ∈ W, eval (θ y) Q = 0) → eval (fun c => σ (θ z c)) Q = 0 :=
    fun n Q q h => mem.2 _ ⟨n, Q, q, fun _ => trivial, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
  have c0 : σ (θ z c) ≠ 0 := (map_ne_zero σ).2 hc
  obtain ⟨z', hz', p⟩ := monomial_to_poly.image (fun c => σ (θ z c)) (fun e => c0 (congrFun e c))
    ((monomial_to_poly.Z_F_family z (hW hz)).imp fun T h => ⟨h.1, by rw [← map_prod]; exact (map_ne_zero σ).2 h.2⟩)
    fun n Q q h => mem' n Q q fun y a => h y (hW a)
  obtain ⟨i, y, hy, p'⟩ := block_to_move_alt z' ⟨hz', by
    rintro _ ⟨n, Q, q, -, rfl⟩ h
    obtain ⟨s, s0, u⟩ := p
    have := mem' n Q q h
    rw [u, hom_preserves_smul q] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ s0)⟩
  obtain ⟨w, hw, rfl⟩ := sub i hy
  exact ⟨_, ⟨i, rfl⟩, w, ⟨hw, nonzero_equivalence p' (nonzero_equivalence p c0)⟩, funext fun a =>
    (proportional_ratios p' _ _).symm.trans ((proportional_ratios p _ _).symm.trans ((map_div₀ σ _ _).symm.trans (s2 a)))⟩
theorem dimension_from_countable_subfield (o : F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) W) : ∃ s : Set ℂ, s.Countable ∧
    ∀ K : Subfield ℂ, s ⊆ K → ∀ p ∈ W, W ⊆ unit_avoidance_subset X θ K p → F.dim X (theta_specialization θ) W = rank_in_subset K (θ p) := by
  have : ∀ q : Σ n : ℕ, κ × (Fin n → κ), ∃ R : MvPolynomial (Fin q.1) ℂ,
      ¬ F.faithful_variable_substitution (F.affine_substitution θ q.2.1 W) q.2.2 → rename q.2.2 R ∈ F.affine_substitution θ q.2.1 W ∧ R ≠ 0 := fun q => by
    by_cases h : F.faithful_variable_substitution (F.affine_substitution θ q.2.1 W) q.2.2
    · exact ⟨0, fun n => (n h).elim⟩
    · obtain ⟨R, u⟩ := not_forall.1 h
      exact ⟨R, fun _ => Classical.not_imp.1 u⟩
  choose R hR using this
  refine ⟨⋃ q, Set.range fun m => (R q).coeff m, Set.countable_iUnion fun _ => Set.countable_range _, fun K s p hp sub => ?_⟩
  have n0 := monomial_to_poly.ne p (sub hp).1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n0
  rw [(G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).2 W c o ⟨p, hp, hc⟩]
  refine eq_of_forall_le_iff fun n => ((G.f.smoothness_lifted_2 _ _ (((G.f.clifford_identities _ _ _ _ _ monomial_to_poly).2 c).1 W o ⟨p, hp, hc⟩).1).1 n).trans
    ((exists_congr fun j => ⟨fun h => alg_indep_iff_poly_vanishes.2 fun P o e => h P (mem_ideal_iff_eval_vanishes.2 fun y a b =>
      (eval_rename j (proportional_entries_from θ c y) P).trans (algebraic_dependence_transfer_generalized (sub a) b j o e)), fun h => by_contra fun u => ?_⟩).trans
      ((k.hRK _ _ K _ _ n0 n0).1 c hc n).symm)
  obtain ⟨u, v⟩ := hR ⟨n, c, j⟩ u
  exact v (alg_indep_iff_poly_vanishes.1 h _ (fun m => s (Set.mem_iUnion.2 ⟨⟨n, c, j⟩, m, rfl⟩))
    ((eval_rename j (proportional_entries_from θ c p) _).symm.trans (mem_ideal_iff_eval_vanishes.1 u p hp hc)))
theorem local_data_update (hW : W ⊆ X) {m : ℕ} {Ω : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → A} (op : IsOpen Ω) (matrix_map_subtype : Convex ℝ Ω) (z : 0 ∈ Ω)
    (im : Φ '' Ω = W) (analytic : ∀ w ∈ Ω, ∀ c, AnalyticAt ℂ (fun w => θ (Φ w) c) w)
    (inj : ∀ w ∈ Ω, ∀ c, θ (Φ w) c ≠ 0 → Function.Injective (fderiv ℂ (fun w => proportional_entries_from θ c (Φ w)) w))
    (cl : ∀ x ∈ X, ∀ c, θ x c ≠ 0 → proportional_entries_from θ c x ∈ closure (proportional_entries_from θ c '' {y ∈ W | θ y c ≠ 0}) → ∃ y ∈ W, valid_params_probabilistic_independence_bounds (θ y) (θ x))
    (K : Subfield ℂ) (large_bound_formula : Countable K) (r1 : ∀ x ∈ W, rank_in_subset K (θ x) ≤ m) : F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (integer_cast_bound_at_level X θ W) ∧
      (∀ x ∈ integer_cast_bound_at_level X θ W, ∃ y ∈ W, valid_params_probabilistic_independence_bounds (θ y) (θ x)) ∧ ∃ p ∈ W, W ⊆ unit_avoidance_subset X θ K p ∧ rank_in_subset K (θ p) = m := by
  classical
  have ratio_sequence : ∀ y ∈ W, ∀ c, θ y c ≠ 0 → ∃ (Ψ : (Fin m → ℂ) → κ → ℂ) (ρ : ℝ), 0 < ρ ∧ Ψ 0 = proportional_entries_from θ c y ∧
      DifferentiableOn ℂ Ψ (Metric.ball 0 ρ) ∧ Function.Injective (fderiv ℂ Ψ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin m → ℂ) ρ, Ψ w ∈ proportional_entries_from θ c '' {x ∈ W | θ x c ≠ 0} := fun y hy c h0 => by
    obtain ⟨w, hw, rfl⟩ := im.ge hy
    obtain ⟨ρ, product_triple_homomorphism, hρ⟩ := Metric.eventually_nhds_iff_ball.1
      (Eventually.and (op.mem_nhds hw) ((analytic w hw c).continuousAt.eventually_ne h0))
    have b := fun u (h : u ∈ Metric.ball (0 : Fin m → ℂ) ρ) => hρ (w + u) (by simpa using h)
    refine ⟨fun u => proportional_entries_from θ c (Φ (w + u)), ρ, product_triple_homomorphism, by simp only [add_zero], fun u a => DifferentiableAt.differentiableWithinAt ?_, ?_,
      fun u a => ⟨_, ⟨im.le ⟨_, (b u a).1, rfl⟩, (b u a).2⟩, rfl⟩⟩
    · exact (differentiableAt_pi.2 fun i => ((analytic _ (b u a).1 i).div (analytic _ (b u a).1 c) (b u a).2).differentiableAt :
        DifferentiableAt ℂ (fun w => proportional_entries_from θ c (Φ w)) (w + u)).comp u (differentiableAt_id.const_add w)
    · rw [fderiv_comp_add_left (f := fun w => proportional_entries_from θ c (Φ w)), add_zero]
      exact inj w hw c h0
  have ae : ∀ P, AnalyticOnNhd ℂ (fun w => eval (θ (Φ w)) P) Ω := fun P w hw => analyticAt_eval_mvPolynomial (analytic w hw) P
  have m0 : Φ 0 ∈ W := im.le ⟨_, z, rfl⟩
  have e2_matrix_product : F.is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (integer_cast_bound_at_level X θ W) := (G.f.clifford_identities _ _ _ _ _ monomial_to_poly).1 W hW ⟨_, m0⟩ (by
    rintro _ ⟨n, Q, -, -, rfl⟩ _ ⟨n', Q', -, -, rfl⟩ h
    refine ((G.f.homogeneous_ideal_membership_2 _ Ω _ op matrix_map_subtype (ae Q).differentiableOn).2 _ (ae Q').differentiableOn fun w hw => h _ (im.le ⟨w, hw, rfl⟩)).imp
      (fun e y a => ?_) fun e y a => ?_ <;> obtain ⟨w, hw, rfl⟩ := im.ge a <;> exact e w hw)
  have : Countable (MvPolynomial κ K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.identity_theorem_countable _ Ω (Set.range fun Q w => eval (θ (Φ w)) (map K.subtype Q)) op
    (matrix_map_subtype.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact ae _)
  have m₀ : Φ w₀ ∈ W := im.le ⟨_, hw₀, rfl⟩
  have sub : W ⊆ unit_avoidance_subset X θ K (Φ w₀) := fun x hx => ⟨hW hx, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := over_subfield_iff_liftable.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := monomial_to_poly.ne _ (hW m₀)
  refine ⟨e2_matrix_product, fun x hx => ?_, _, m₀, sub, (r1 _ m₀).antisymm ?_⟩
  swap
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
    obtain ⟨Ψ, ρ, product_triple_homomorphism, -, d, inj, mem⟩ := ratio_sequence _ m₀ c hc
    obtain ⟨j, hj⟩ := G.f.implicit_function_2 _ _ Ψ ρ product_triple_homomorphism d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c hc _).2 ⟨j, alg_indep_iff_poly_vanishes.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact algebraic_dependence_transfer_generalized (sub hy.1) hy.2 j o e
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (monomial_to_poly.ne x hx.1)
  obtain ⟨U, hU, xU⟩ := monomial_to_poly.Z_F_family x hx.1
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := (G.f.clifford_identities _ _ _ _ _ monomial_to_poly).2 c
  have pr := (matrix_right_inverse _ e2_matrix_product ⟨x, hx, hc⟩).1
  rw [ideal_invariant_under_enlargement hW] at pr
  have hh : ∀ y : κ → ℂ, eval y (∏ i ∈ U, MvPolynomial.X i) = ∏ i ∈ U, y i := fun y => by simp only [map_prod, eval_X]
  obtain ⟨y, hy, e⟩ := G.f.analytic_dense _ _ (∏ i ∈ U, MvPolynomial.X i) m _ pr rfl
    (prime_ideal_aeval_existence pr fun j => by
      by_contra! n
      have c0 : θ (Φ w₀) c ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 (mem_ideal_iff_eval_vanishes.2 fun y a b =>
        ((algebraic_dependence_transfer_symmetric_algebra_coefficients (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c c0 _).2 ⟨j, alg_indep_iff_poly_vanishes.2 fun P o e => by_contra fun p => n P p
        (mem_ideal_iff_eval_vanishes.2 fun y a b => (eval_rename j (proportional_entries_from θ c y) P).trans (algebraic_dependence_transfer_generalized (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨τ, t1, t2, rfl⟩ := (matrix_left_inverse (F.affine_substitution θ c W) fun P h => mem_ideal_iff_eval_vanishes.2 fun y a => mem_ideal_iff_eval_vanishes.1 h y (hW a)).1 y
        (fun P h => closure_minimal (t := {u | eval u P = 0}) (by rintro _ ⟨z, a, rfl⟩; exact mem_ideal_iff_eval_vanishes.1 h z a.1 a.2)
          (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const) hy) ⟨U, hU, hh y ▸ h0⟩
      obtain ⟨y, a, p⟩ := cl τ t1.1 c t2 hy
      exact ⟨y, ⟨a, nonzero_equivalence p t2⟩, funext fun i => (proportional_ratios p c i).symm⟩)
    (by rintro _ ⟨y, hy, rfl⟩ -; exact ratio_sequence y hy.1 c hy.2)
    (proportional_entries_from θ c x) (fun P h => mem_ideal_iff_eval_vanishes.1 ((ideal_invariant_under_enlargement hW c).ge h) x hx hc)
    (hh _ ▸ Finset.prod_ne_zero_iff.2 fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc)
  exact ⟨y, hy.1, theta_ratio_equality hy.2 hc e⟩
end automorphic_transfer_framework.teichmuller_lifting_and_ramification
