import Proofs.growth_function_iteration
import Proofs.ackermann_valuation_transfer
import Proofs.ominimal_definability
import Proofs.seminorm_approximation

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.integral_element_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Matrix Filter Topology
open LinearMap (ker range)
theorem at_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (cm : ∀ v w u, a v w = 0 → a v (a w u) = a w (a v u)) {N : Set E} (o : IsOpen N) (ne : N.Nonempty)
    (sk : ∀ v ∈ N, ∀ u, a v (a v u) = 0 → a v u = 0) : ∃ v₀ ∈ N, ∀ᶠ v in 𝓝 v₀, ∀ w w', a v w = 0 → a v w' = 0 → a w w' = 0 := by
  have nat_log_eval : ∀ v ∈ N, ∀ᶠ v' in 𝓝 v, v' ∈ N ∧ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v m => by
    let φ : E →ₗ[ℝ] (range (a v) →L[ℝ] E) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ a.domRestrict₂ (range (a v))
    have e : ∀ v', Function.Injective (φ v') ↔ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v' => (injective_iff_map_eq_zero _).trans
      ⟨fun h u e => congrArg Subtype.val (h ⟨_, u, rfl⟩ e), by rintro h ⟨_, u, rfl⟩ e; exact Subtype.ext (h u e)⟩
    exact (o.eventually_mem m).and ((φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem ((e v).2 (sk v m)))).mono fun v' => (e v').1)
  obtain ⟨v₀, m, basis_product⟩ := (InvImage.wf (fun v => Module.finrank ℝ (ker (a v))) wellFounded_lt).has_min N ne
  refine ⟨v₀, m, (nat_log_eval v₀ m).mono fun v ⟨m, h⟩ w w' e e' => ?_⟩
  have d := Submodule.finrank_add_finrank_le_of_disjoint (s := range (a v₀)) (t := ker (a v))
    (Submodule.disjoint_def.2 (by rintro _ ⟨u, rfl⟩; exact h u))
  rw [← (a v₀).finrank_range_add_finrank_ker, add_le_add_iff_left] at d
  obtain ⟨ε, ⟨m', h'⟩, e0⟩ := ((((Continuous.tendsto' (f := fun ε : ℝ => v + ε • w) (by fun_prop) 0 v (by simp)).eventually
    (nat_log_eval v m)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have x : ∀ u, a (v + ε • w) u = a v u + ε • a w u := fun u => by rw [map_add, map_smul]; rfl
  have : a (v + ε • w) w' = 0 := (Submodule.eq_of_le_of_finrank_le (S₁ := ker (a (v + ε • w))) (S₂ := ker (a v)) (fun u k => h' u (by
    rw [x, ← cm v w u e, ← map_smul, ← map_add, ← x, show a (v + ε • w) u = 0 from k, map_zero])) (d.trans (not_lt.1 (basis_product _ m')))).ge e'
  rw [x, e', zero_add] at this
  exact (smul_eq_zero.1 this).resolve_left e0
theorem low {n : ℕ} {M : sq_matrix n ℝ} (h : M.PosDef) : ∃ a > 0, ∀ u, ‖u‖ * ‖u‖ * a ≤ u ⬝ᵥ M *ᵥ u := by
  obtain ⟨a, p, k⟩ := (isCompact_sphere (0 : vec_2 n ℝ) 1).exists_forall_le' (f := fun u => u ⬝ᵥ M *ᵥ u) (a := 0) (by fun_prop)
    fun u m => h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere m one_ne_zero)
  refine ⟨a, p, fun u => (norm_nonneg u).eq_or_lt.elim (fun e => by simp [norm_eq_zero.1 e.symm]) fun l => ?_⟩
  have := k (‖u‖⁻¹ • u) (by simp [norm_smul, l.ne'])
  rwa [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos l l)] at this
theorem Z_satisfies_relation {D : data_bundle_almost_complex_lattice_automorphic} {O : Set (vec_2 D.n ℝ)} (o : IsOpen O) (ne : (O ∩ D.X).Nonempty) : (interior {v | (∃ x, x ∈ O ∧ x ∈ D.X ∧ ad D.L ℝ v *ᵥ x = 0) ∧
    ∀ w w', ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ v *ᵥ w' = 0 → ad D.L ℝ w *ᵥ w' = 0}).Nonempty := by
  obtain ⟨y, yo, hy⟩ := ne
  obtain ⟨c, -, Z⟩ := separation_and_homogeneous_bound_structure.weight_ker_subgroup D.n
  obtain ⟨a, p, l⟩ := low (connectedComponentIn_subset _ _ hy).2
  obtain ⟨r, height_zero_real, b⟩ := Metric.isOpen_iff.1 o y yo
  have domination_bound : IsOpen {v | c * matrix_determinant_diophantine_approximation.coercion_difference D y v < min 1 (r * r * a)} := isOpen_lt (by unfold matrix_determinant_diophantine_approximation.coercion_difference matrix_determinant_diophantine_approximation.evaluation_norm_bound; fun_prop) continuous_const
  obtain ⟨v, m, k⟩ := at_4 (toLin'.toLinearMap ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ) (fun v w u (e : ad D.L ℝ v *ᵥ w = 0) => (twisted_discriminant v w u).trans (by
    rw [e, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_add]; rfl)) domination_bound ⟨y, by simp [matrix_determinant_diophantine_approximation.coercion_difference, matrix_determinant_diophantine_approximation.evaluation_norm_bound, height_zero_real, p]⟩ fun v m u (e : ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ u = 0) => by
      obtain ⟨x, hx, -, -, k⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
      refine by_contra fun (c : ad D.L ℝ v *ᵥ u ≠ 0) => ?_
      have := (connectedComponentIn_subset _ _ hx).2.dotProduct_mulVec_pos c
      rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, k _ e, mulVec_zero,
        smul_zero, add_zero, dotProduct_neg, ad_skew_orthogonality, e, mulVec_zero, dotProduct_zero, neg_neg] at this
      exact this.false
  refine ⟨v, mem_interior_iff_mem_nhds.2 (((domination_bound.eventually_mem m).mono fun v m => ?_).and k)⟩
  obtain ⟨x, hx, d, e, -⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
  exact ⟨x, b (mem_ball_iff_norm.2 (lt_of_mul_self_lt_mul_self₀ height_zero_real.le (lt_of_mul_lt_mul_right
    (((l _).trans d).trans_lt (lt_min_iff.1 m).2) p.le))), hx, (e x hx).2 rfl⟩
variable {F G : Sc}
theorem affine_set (h : separable_property F G) : weight_inclusion G := fun D R s =>
  have : K.diophantine_approx_class (K.iterated_ack_right_bound s.1) D 0 := ⟨s⟩
  K.P.approx_relation_monotone_approximation_and_algebraic_transfer (K.valuation_bound_implies_coverage s.1 (h := K.domain_X_membership_definable)) ((a_k_r_le_f_r_small_k h.1 R).trans (h.iterate_le_g_r R 1))
theorem tor (h : separable_property F G) (at_5 : separable_element F) : existence_x G := by
  intro D R O s o d ne
  have : K.diophantine_approx_class (K.iterated_ack_right_bound s.1) D 0 := ⟨s⟩
  have : ∀ (α : Type) [derivation_basis_structure ℝ α] (f : α → vec_2 D.n ℝ) (i : ℕ) [K.function_definable theta_series_sum_theta_series_lie_algebra (K.iterated_ack_right_bound s.1) f i], K.class_bounded_equivalence theta_series_sum_theta_series_lie_algebra (K.iterated_ack_right_bound s.1) (fun _ a => f a ∈ O) (max 5 i + 2) :=
    K.class_bounded_equivalence.compose_single (S := fun _ y => y ∈ O) ⟨K.count_in_set _ _ 5, K.P.approx_relation_monotone_approximation_and_algebraic_transfer d (K.count_in_set _ R 5)⟩
  obtain ⟨q, a, k⟩ := K.holds_free_lattice_evaluation.cocycle_ray_open (Fin D.n) (A 1 R) _ (s.1.trans (tower_exp_and_integral_bounds.bound_A_monotone 1 R)) (K.ackermann_bound_index_leq_A1 s.1 _)
    (K.P.approx_relation_monotone_approximation_and_algebraic_transfer (K.predicate_approximation_truncation (K.iterated_ack_right_bound s.1) 99) (K.iterated_ack_right_bound_bounded_by_A1 s.1 99)) (Z_satisfies_relation o ne)
  obtain ⟨⟨x, option_elim_fun, hx, e⟩, k⟩ := k (int_to_rat_coe q) ((dist_self _).trans_le (by positivity))
  have m : ∀ {z}, z ∈ D.exists_commute (ℚ ∙ q) ↔ ad D.L ℚ q *ᵥ z = 0 := mem_iff_ad_zero.trans ⟨fun h => h q (Submodule.mem_span_singleton_self q), fun h x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, h, smul_zero]⟩
  have c0 : ∀ z ∈ D.exists_commute (ℚ ∙ q), ad D.L ℝ (int_to_rat_coe q) *ᵥ int_to_rat_coe z = 0 := fun z h =>
    (ad_real_mulVec_coe _ _).trans ((congrArg int_to_rat_coe (m.1 h)).trans (funext fun _ => Rat.cast_zero))
  have ad_orthogonality : ∀ x ∈ D.exists_commute (ℚ ∙ q), ∀ z ∈ D.exists_commute (ℚ ∙ q), ad D.L ℚ x *ᵥ z = 0 := fun x a z b =>
    funext fun i => Rat.cast_eq_zero.1 (congrFun ((ad_real_mulVec_coe x z).symm.trans (k _ _ (c0 x a) (c0 z b))) i)
  have adm : D.good_sequence_properties (D.exists_commute (ℚ ∙ q)) x := ⟨hx, fun x a z b => (ad_orthogonality x a z b).symm ▸ zero_mem _, toR_mem_span_toR.2 fun φ => m.2 (by
    rw [← qlinear_map_matrix_vecMul_commute, ← ad_real_commutes_with_coe, e]; exact funext fun _ => φ.map_zero)⟩
  have ce : D.exists_commute (D.exists_commute (ℚ ∙ q)) = D.exists_commute (ℚ ∙ q) :=
    le_antisymm (fun z k => m.2 (mem_iff_ad_zero.1 k q (m.2 (ad_self_zero q)))) fun z k => mem_iff_ad_zero.2 fun x a => ad_orthogonality x a z k
  have sl := (property_iff.1 s).1.mono (r_le_f_r h.1 R)
  have s1 := ((at_5 D _ (ℚ ∙ q) ⊥ sl).2.2.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self q,
    fun i => tower_exp_and_integral_bounds.denominator_monotone (a i) ((Function.iterate_add_apply _ 5 1 R).ge.trans (a_k_r_le_f_r_small_k h.1 R (k := 6)))⟩))).2.1
  exact ⟨x, option_elim_fun, _, adm, ce, s1.mono (h.iterate_le_g_r R 2), (((at_5 D _ _ ⊥ (sl.mono (r_le_f_r h.1 _))).2.2.2 s1).2.2.2.2.1 x adm ce.ge).mono (h.iterate_le_g_r R 3)⟩
end fast_growing_bounds_algebraic.basis_existence_decomposition.integral_element_bounds
