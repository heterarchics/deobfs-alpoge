import Proofs.complex_exp_properties

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem ext_orthogonal_bound (T : triplet_structure (g + r)) : combined_lie_algebra ⊥ T = minimal_sub_object T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem additive_in_weights (τ : triplet_structure g) (v : is_product_function g r ℝ) (s S : triplet_structure r) : scaled_y0 τ v (S + s) = scaled_y0 τ v s + corner_pair g S := by
  ext i j
  simp only [scaled_y0, corner_pair, reindex_apply, submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  ring
theorem proj_left_inverse (τ : triplet_structure g) (v : is_product_function g r ℝ) (s : triplet_structure r) : delta_i (scaled_y0 τ v s) = τ := by ext i j; simp [delta_i, scaled_y0]
theorem symm_from_span_membership {U : Sub r} (h : ∀ S ∈ U, S.IsSymm) {S : triplet_structure r} (m : S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U) : S.IsSymm := by
  induction m using Submodule.span_induction with
  | mem x hx => obtain ⟨A, a, rfl⟩ := hx; exact (h A a).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem zero_is_symplectic : anti_commutes_with_J (0 : matrix_over g ℚ) := by simp [anti_commutes_with_J]
def prod_pow_units (S : triplet_structure r) (o : optional_ordered_pair r) : ℂ := (fun j => (fin_enum_to_poly_ring o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (fin_enum_to_poly_ring o j : ℂ)) / 2
theorem complement_level_set_sup {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (graded_alg_hom_iterated : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) :
    co M T ≠ 0 := fun e => let ⟨c, hc⟩ := (graded_alg_hom_iterated.off T h).2 none; hc (congrFun e _)
theorem coefficient_analytic (bound_iterated : germ_valuation_axioms) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → triplet_structure (g + r)} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (m : Φ w ∈ extended_siegel_domain g r) (M : ℕ) (k : coefficient_sum_type g r M) :
    AnalyticAt ℂ (fun w => co M (Φ w) k) w :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of T') k) (f := fun w i j => Φ w i j)
    (((bound_iterated g r).1 _ m).2.2.1 _) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j)
theorem co_none_eq (bound_iterated : germ_valuation_axioms) {M : ℕ} {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) (c : separating_model_data g M) :
    co M T (none, c) = rational_theta_series M (delta_i T) c := (((bound_iterated g r).1 T h).2.2.2 M (none, c)).2

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle)
include l
theorem shift_by_symmetric_scales_coefficient (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) {S : triplet_structure r} (hS : S.IsSymm) :
    T + corner_pair g S ∈ extended_siegel_domain g r ∧ ∀ M k, co M (T + corner_pair g S) k = ex (prod_pow_units S k.1) * co M T k := by
  obtain ⟨-, a, -, e⟩ := (l.orbit_decomposition_axioms_2 g r).1 T h
  obtain ⟨m, e1, e2, g_inverse_lipschitz, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 (delta_i T) h.2 (abs_ev T) _ (a.add hS)
  rw [e]
  refine ⟨m, fun M k => ?_⟩
  rw [(((bound_iterated g r).1 T h).2.2.2 M k).1, (((bound_iterated g r).1 _ m).2.2.2 M k).1, e1, e2, g_inverse_lipschitz,
    add_mulVec, dotProduct_add, add_div, exp_addition_formula, prod_pow_units]
  ring
theorem iff_decomposition {A : matrix_over (g + r) ℚ} : is_block_upper_triangular A ↔ ∃ c a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ A = submodule_of_sub c a v S :=
  ⟨fun ⟨a, c, h⟩ => ⟨-c, ((l.seminorm_axioms_2 g r).2.1 ℚ A (-c)).1 ⟨a, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => let ⟨a, b⟩ := ((l.seminorm_axioms_2 g r).2.1 ℚ A c).2 h; ⟨a, _, b⟩⟩
theorem block_matrix_property (b : is_product_function g r ℚ) {c : neighborhood_structure r ℚ} (h : c.IsSymm) : stabilizes_low_vectors (six_zero_instance 1 b c) :=
  (((l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem equivariance_of_module_map {α : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    product_height (minimal_sub_object (mobius_transform_matrix_quadratic_form_bounds α T)) (mobius_transform_matrix_quadratic_form_bounds α T) = product_height (minimal_sub_object T) T ∧ ∀ T', good_sequence_properties (minimal_sub_object T) T' → good_sequence_properties (minimal_sub_object (mobius_transform_matrix_quadratic_form_bounds α T)) (mobius_transform_matrix_quadratic_form_bounds α T') := by
  have := ((l.h_symplectic_axioms g r α h).2.2.2 _ _ ((l.h_symplectic_axioms g r α h).2.2.1 ⊥ T hT)).2.2
  rw [ext_orthogonal_bound, ext_orthogonal_bound] at this
  exact ⟨(this T hT).2.2.2, fun T' a => (this T' a.1).2.1 a⟩
include G
theorem spiece_action_decomposition (b : is_product_function g r ℚ) {c : neighborhood_structure r ℚ} (h : c.IsSymm) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (v : is_product_function g r ℝ) {s : triplet_structure r}
    (hs : s.IsSymm) : mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 b c) (scaled_y0 τ v s) = scaled_y0 τ (v + map_to_real_x b) (s + real_cast_bound_at_level (map_to_real_x c + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x b) v)) := by
  rw [((l.orbit_decomposition_axioms_2 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h, ((G.f.gram_det_bounds g).2.2.1 τ).1,
    show toR (1 : matrix_over g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul]
theorem max_distance : ∃ 𝔯 : Lie (g + r), ∀ T ∈ extended_siegel_domain g r, compatible_tau_lie 𝔯 T ∧ (∀ T' ∈ extended_siegel_domain g r, delta_i T' = delta_i T → T' ∈ shifted_set 𝔯 T) ∧
    product_height (𝔯 ⊓ minimal_sub_object T) T + sd (delta_i T) ≤ product_height (minimal_sub_object T) T := by
  obtain ⟨𝔭, hp, h_intro_var_8⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  refine ⟨mk true ⊥ (poly_q_is 𝔭) (p_ne_two_jet_integral_uniqueness 𝔭), fun T hT => ?_⟩
  have am := ((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).1
  have h7 := (l.stabilizer_axioms_2 g r T hT).2.2.1
  obtain ⟨three_way_shifted_sum, -, -, a7⟩ := h7 𝔭 (fun A h => (hp A).1 h)
    (𝔭.le_normalizer ((hp _).2 ((iff_decomposition l).2 ⟨1, 0, 0, 0, zero_is_symplectic, isSymm_zero, rfl⟩)))
  obtain ⟨mem, e0, e1, e2⟩ := (l.seminorm_axioms_2 g r).2.2.2 true ⊥ (poly_q_is 𝔭) (p_ne_two_jet_integral_uniqueness 𝔭)
    ⟨fun A h => (LieSubalgebra.mem_bot A).1 h ▸ zero_is_symplectic, three_way_shifted_sum.2.1,
      fun a h v _ => by rw [(LieSubalgebra.mem_bot a).1 h, Matrix.zero_mul]; exact zero_mem _, three_way_shifted_sum.2.2.2⟩
  generalize mk true ⊥ (poly_q_is 𝔭) (p_ne_two_jet_integral_uniqueness 𝔭) = 𝔯 at *
  have par : ∀ A ∈ 𝔯, is_block_upper_triangular A := fun A h =>
    let ⟨c, _, a, ha, v, _, S, hS, e⟩ := (mem A).1 h
    (iff_decomposition l).2 ⟨c, a, v, S, (LieSubalgebra.mem_bot a).1 ha ▸ zero_is_symplectic, three_way_shifted_sum.2.1 S hS, e⟩
  have top_divides_y0 : minimal_sub_object T ≤ 𝔯.normalizer := fun A h => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, ha, hS, rfl⟩ := (iff_decomposition l).1 (am.2.1 A h)
    obtain ⟨c', -, a', ha', v', -, S', hS', rfl⟩ := (mem B).1 hB
    obtain rfl := (LieSubalgebra.mem_bot a').1 ha'
    obtain ⟨-, -, -, witt_trunc_lift, commutator_x⟩ := (l.seminorm_axioms_2 g r).1 ℚ c c' 0 a 0 v v' S S'
    exact (mem _).2 ⟨0, fun _ => rfl, _, by simp, _,
      Submodule.subset_span ((hp _).2 ((iff_decomposition l).2 ⟨0, 0, _, 0, zero_is_symplectic, isSymm_zero, rfl⟩)), _,
      Submodule.subset_span ((hp _).2 ((iff_decomposition l).2 ⟨0, 0, 0, _, zero_is_symplectic,
        (witt_trunc_lift.add (hS.smul _)).sub ((three_way_shifted_sum.2.1 S' hS').smul _), rfl⟩)), commutator_x ha zero_is_symplectic⟩
  have N := (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.1 𝔯 par).2 top_divides_y0
  have w : central_element g r ∈ 𝔯 := (mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩
  obtain ⟨-, bound_iterated, k_leq_R_bound⟩ := (h7 𝔯 par (𝔯.le_normalizer w)).2.2.2 N
  obtain ⟨N', add⟩ := ((l.orbit_topology g r 𝔯 T N).2.2.2.1 _ (am.top_divides_y0 l)).2.2.2.2 top_divides_y0
  have w' : central_element g r ∈ 𝔯 ⊔ minimal_sub_object T := (le_sup_left : 𝔯 ≤ _) w
  obtain ⟨coordinate_growth_bound, -, successor_index_selector, disjoint_complement_and_subgroup⟩ := h7 _ N'.2.1 (LieSubalgebra.le_normalizer _ w')
  refine ⟨N, fun T' h e => ?_, ?_⟩
  · have := (h_intro_var_8 T hT).2.1.ge h
    rw [(a7 ((h_intro_var_8 T hT).1.top_divides_y0 l)).2.1] at this
    rw [bound_iterated, e1, e2]
    exact ⟨h, ⟨h.2, by rw [e, sub_self]; exact zero_mem _⟩, this.2.2⟩
  · have s := ((G.f.lie_decomp_2 g _).2.1 _ (((l.stabilizer_axioms_2 g r T hT).2.1 _ _ _ coordinate_growth_bound).1.1
      (successor_index_selector w' ▸ am.up le_sup_right N'.2.1)).1).2.2.2.2.1
    have m1 : poly_q_is 𝔯 ≤ poly_q_is (𝔯 ⊔ minimal_sub_object T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have double_poly_map : p_ne_two_jet_integral_uniqueness 𝔯 ≤ p_ne_two_jet_integral_uniqueness (𝔯 ⊔ minimal_sub_object T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have z : matrix_quadratic_form_bounds.product_height (⊥ : Lie g) (delta_i T) = 0 := by
      rw [matrix_quadratic_form_bounds.product_height, show real_span_lie (⊥ : Lie g) = ⊥ by simp [real_span_of_rational_set], bot_inf_eq, finrank_bot]
    have := Submodule.finrank_mono m1
    have := Submodule.finrank_mono double_poly_map
    have := (disjoint_complement_and_subgroup N').2.2
    rw [e0, z] at k_leq_R_bound
    omega

theorem main_result_part1 (k : transcendence_rank_axioms_bundle) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (matrix_conjugate : invariant_preservation_under_sigma) (gc : galois_equivariance_prop) : rank_bound_inequality := by
  intro g r M c 𝒯 hg T hT
  obtain ⟨𝔯, r_in_factors⟩ := max_distance G l (g := g) (r := r)
  have x0 := complement_level_set_sup (graded_alg_hom_iterated g r M c 𝒯 hg) hT
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have large_bound_formula := countable_field_generated_by_ratios F.algebraic_closure_Q_in_C (rational_theta_series M (delta_i T))
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (pair_action_identity F.algebraic_closure_Q_in_C (rational_theta_series M (delta_i T))) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  have le := (r_in_factors T hT).2.2
  let Y : Lie (g + r) × multiplicative_submultiplicative g → Set (triplet_structure (g + r)) := fun p =>
    {x | good_sequence_properties p.1 x ∧ delta_i x = multiplicative_action_instance p.2.1 (delta_i T) ∧ co M x c₀ ≠ 0}
  refine (Nat.le_sub_iff_add_le (by omega)).1 (k.transcendence_degree_bound_2 _ _ _ ((fun p => (fun x i => co M x (j i) / co M x c₀) '' Y p) ''
    {p | ∃ x ∈ Y p, product_height (𝔯 ⊓ p.1) x ≤ product_height (minimal_sub_object T) T - sd (delta_i T)}) large_bound_formula ((Set.to_countable _).image _) ?_ fun t ht => ?_)
  · rintro _ ⟨p, ⟨x, hx, d⟩, rfl⟩
    obtain ⟨n, s, -⟩ := r_in_factors x hx.1.1
    obtain ⟨n', e, -⟩ := (l.orbit_topology g r 𝔯 x n).2.2.2.1 _ (hx.1.top_divides_y0 l)
    obtain ⟨D, Φ, Ξ, h⟩ := l.chart_existence g r _ x n'
    refine ⟨_, d, {w ∈ D | Φ w ∈ Y p}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (coefficient_analytic bound_iterated (fun a b => h.analytic a b w hw.1) hw.2.1.1 M _).div
        (coefficient_analytic bound_iterated (fun a b => h.analytic a b w hw.1) hw.2.1.1 M _) hw.2.2.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.op.2.2.2.2.ge (e.ge ⟨s y hy.1.1 (hy.2.1.trans hx.2.1.symm), hx.1.kernel_membership_iff_stability.2 hy.1⟩)
      exact ⟨w, ⟨hw, hy⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw.2, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.galois_irred_dim _ large_bound_formula).1 _ _ t hj ht
    obtain ⟨x, u, mk, -, hx, par⟩ := gc g r M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem σ (fx _ ((le_sup_left : F.algebraic_closure_Q_in_C ≤ _) (reciprocal_even_square_is_algebraic hg.compatible_structure_canonical_family.1))) T hT
    obtain ⟨γ, -, hγ⟩ := hg.base.sep (delta_i T) hT.2 (delta_i x) hx.2 (relation_trans_bounded_dependence_structure
      (ring_iso_preserves_ratios ((G.f.diff_order_2 g M 𝒯 hg.compatible_structure_canonical_family).2.2.2.1 _ hT.2) fx) (par.imp fun s h => ⟨h.1, funext fun i => by
        rw [← co_none_eq bound_iterated hx, h.2, Pi.smul_apply, Pi.smul_apply, co_none_eq bound_iterated hT]; rfl⟩))
    have m : x ∈ Y (minimal_sub_object x, γ) := ⟨((l.orbit_stabilizer_axioms_2 g r).2.2 x hx).1, hγ, by
      obtain ⟨s, s0, e⟩ := par
      rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)⟩
    have e1 := (matrix_conjugate g r σ T x u ⊥ mk fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).1
    have e2 := (G.conj g σ _ _ _ mk.pure).1
    have g_inverse_lipschitz := (r_in_factors x hx).2.2
    rw [ext_orthogonal_bound, ext_orthogonal_bound] at e1
    exact ⟨_, ⟨_, ⟨x, m, by dsimp only; omega⟩, rfl⟩, x, m, funext fun i => by
      rw [← hσ, map_div₀]; exact proportional_ratios par _ _⟩

theorem main_result_part2 (k : transcendence_rank_axioms_bundle) (bound_iterated : germ_valuation_axioms) (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (height_of_evaluation : rank_bound_inequality) : refinement_existence := by
  intro g r M c 𝒯 hg 𝔥 T a
  obtain ⟨v₀, s₀, witt_trunc_lift, hw⟩ := (l.stabilizer_axioms_2 g r T a.1).1
  obtain ⟨m₁, -, mul⟩ := (l.complex_conjugation_axioms_2 g r T a.1).2.2.2 _ (block_matrix_property l v₀ witt_trunc_lift)
  have pβ := block_matrix_property l (-v₀) witt_trunc_lift.neg
  have e := mul _ pβ
  rw [(((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show six_zero_instance (1 * 1) _ _ = six_zero_instance 1 (0 : is_product_function g r ℚ) 0 by simp [make_tuple],
    ((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.1, ((G.f.gram_det_bounds _).2.2.1 T).1] at e
  generalize mobius_transform_matrix_quadratic_form_bounds (six_zero_instance 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.orbit_stabilizer_axioms_2 g r).2.2 T₁ m₁).1
  obtain ⟨three_way_shifted_sum, -, eq, -⟩ := (l.stabilizer_axioms_2 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨a0, a1, a2⟩ := ((l.stabilizer_axioms_2 g r T₁ m₁).2.1 _ _ _ three_way_shifted_sum).1.1 (eq hw ▸ am)
  have up := (equivariance_of_module_map l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, frobenius_lift_one, -⟩ := (l.orbit_decomposition_axioms_2 g r).1 T₁ m₁
  rw [← e1, spiece_action_decomposition G l _ witt_trunc_lift.neg (τ := delta_i T₁) m₁.2 _ frobenius_lift_one] at e
  have := map_mem_closure (f := fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r =>
      scaled_y0 p.1 (p.2.1 + map_to_real_x (-v₀)) (p.2.2 + real_cast_bound_at_level (map_to_real_x (-s₀) + (2 : ℝ)⁻¹ • make_tuple (map_to_real_x (-v₀)) p.2.1)))
    (t := {T' ∈ shifted_set 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.algebraic_closure_Q_in_C}) (x := (delta_i T₁, abs_ev T₁, at_5 T₁))
    (s := {x ∈ h_omega_set (zeta_eval_pair (minimal_sub_object T₁)) | matrix_entrywise_bounded_analytic x} ×ˢ (map_to_real_x '' poly_q_is (minimal_sub_object T₁)) ×ˢ {s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness (minimal_sub_object T₁)) | ∀ i j, s i j ∈ E_le_A})
    ((l.orbit_decomposition_axioms_2 g r).2.2.2.2.2.1.comp (f := fun p : triplet_structure g × is_product_function g r ℝ × triplet_structure r => (_, _, _))
      (continuous_fst.prodMk (Continuous.prodMk (by fun_prop)
        (continuous_snd.snd.add (Continuous.matrix_map (by unfold make_tuple; fun_prop) continuous_ofReal))))) ?_ ?_
  · rwa [← e] at this
  · rw [closure_prod_eq, closure_prod_eq]
    refine ⟨G.f.special_elem_in_closure g _ _ a0, dense_scalar_closure (Z := map_to_real_x '' poly_q_is (minimal_sub_object T₁)) Rat.denseRange_cast ⟨0, zero_mem _, by ext; simp [map_to_real_x]⟩ ?_ ?_ a1,
      dense_scalar_closure (Z := {s ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (p_ne_two_jet_integral_uniqueness (minimal_sub_object T₁)) | ∀ i j, s i j ∈ E_le_A}) algebraic_closure_dense ⟨zero_mem _, fun i j => by simpa using rat_in_algebraic_closure 0⟩
        (fun x h y h' => ⟨add_mem h.1 h'.1, fun i j => ex_preimage_additive_closure (h.2 i j) (h'.2 i j)⟩) ?_ a2⟩
    · rintro _ ⟨x, h, rfl⟩ _ ⟨y, h', rfl⟩
      exact ⟨x + y, add_mem h h', by ext; simp [map_to_real_x]⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨y, h, rfl⟩
      exact ⟨q • y, Submodule.smul_mem _ q h, by ext; simp [map_to_real_x]⟩
    · rintro z hz _ ⟨y, h, rfl⟩
      exact ⟨Submodule.smul_mem _ z (Submodule.subset_span ⟨y, h, rfl⟩), fun i j =>
        show z * (y i j : ℂ) ∈ E_le_A from mul_comm (y i j : ℂ) z ▸ ex_preimage_rational_scaling _ hz⟩
  rintro ⟨τ, _, s⟩ ⟨⟨hτ, cm⟩, ⟨v, boolean_component_weight, rfl⟩, hs, idempotent_commutes_with_a⟩
  dsimp only at hτ cm hs idempotent_commutes_with_a ⊢
  have symmetric_matrix_from_quadratic_form := symm_from_span_membership three_way_shifted_sum.2.1 hs
  obtain ⟨m₂, -, e2, g_inverse_lipschitz, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 τ cm.1 (map_to_real_x v) s symmetric_matrix_from_quadratic_form
  constructor
  · rw [← spiece_action_decomposition G l _ witt_trunc_lift.neg cm.1 _ symmetric_matrix_from_quadratic_form]
    refine a.kernel_membership_iff_stability.2 ((up _ (eq hw ▸ ((l.stabilizer_axioms_2 g r _ m₂).2.1 _ _ _ three_way_shifted_sum).1.2 ?_)).up (a.point_stabilizer_le_submodule l) a.2.1)
    rw [proj_left_inverse, e2, g_inverse_lipschitz]
    exact ⟨(((G.f.lie_decomp_2 g _).2.1 _ a0).2.2.2.1 τ).1 hτ, Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩, hs⟩
  obtain ⟨m₃, -, eventually_property_c_at_top, bounded_height_and_index_main_implication, -⟩ := (l.orbit_decomposition_axioms_2 g r).2.1 τ cm.1 0 0 isSymm_zero
  have of_bounded_entries := ((G.f.analytic_coord_subalg_2 g).2.2.2.2 τ cm.1).1
  have t0 : principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object τ) (⊥ : Submodule ℚ (is_product_function g r ℚ)) ⊥ := ⟨of_bounded_entries.2.1, by simp, by simp, by simp [make_tuple]⟩
  obtain ⟨mem, f_i_nonzero, f1, f2⟩ := (l.seminorm_axioms_2 g r).2.2.2 true _ _ _ t0
  have a3 := ((l.stabilizer_axioms_2 g r _ m₃).2.1 _ _ _ t0).1.2 (by rw [proj_left_inverse, eventually_property_c_at_top, bounded_height_and_index_main_implication]; exact ⟨of_bounded_entries, zero_mem _, zero_mem _⟩)
  have d := (((l.stabilizer_axioms_2 g r _ m₃).2.2.1 _ a3.2.1 (LieSubalgebra.le_normalizer _
    ((mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2 (a3.top_divides_y0 l)).2.2
  rw [f_i_nonzero, f1, f2, proj_left_inverse, finrank_bot, finrank_bot, show matrix_quadratic_form_bounds.product_height (matrix_quadratic_form_bounds.minimal_sub_object τ) τ = 0 from (G.f.special_elements_2 g).2 τ cm] at d
  have d1 := lie_ideal_monotone (a3.point_stabilizer_le_submodule l) (scaled_y0 τ 0 0)
  have d2 := (equivariance_of_module_map l (block_matrix_property l v isSymm_zero) m₃).1
  rw [spiece_action_decomposition G l _ isSymm_zero cm.1 _ isSymm_zero, zero_add, show 0 + real_cast_bound_at_level _ = 0 by simp [make_tuple, real_cast_bound_at_level, map_to_real_x]] at d2
  have m₄ := ((l.orbit_decomposition_axioms_2 g r).2.1 τ cm.1 (map_to_real_x v) 0 isSymm_zero).1
  have d3 := (equivariance_of_module_map l pβ m₄).1
  have h_closure_3 := ((l.complex_conjugation_axioms_2 g r _ m₄).2.2.2 _ pβ).1
  rw [spiece_action_decomposition G l _ witt_trunc_lift.neg cm.1 _ isSymm_zero, zero_add] at d3 h_closure_3
  have D4_vec_mul_injective := height_of_evaluation g r M c 𝒯 hg _ h_closure_3
  rw [proj_left_inverse, show pair_action_identity F.algebraic_closure_Q_in_C (rational_theta_series M τ) = F.algebraic_closure_Q_in_C from sup_eq_left.2 (Subfield.closure_le.2 (by
    rintro _ ⟨c₀, c, rfl⟩; exact (G.f.valuation_subring_integral_2 g M hg.compatible_structure_canonical_family.1 hg.p_adic_main_theorem).2 τ cm c₀ c))] at D4_vec_mul_injective
  have hc : ∀ o, ex (prod_pow_units s o) ∈ F.algebraic_closure_Q_in_C := fun o => by
    have := ex_preimage_rational_scaling 2⁻¹ (finite_sum_in_algebraic_closure .univ fun i => ex_preimage_rational_scaling (fin_enum_to_poly_ring o i) (finite_sum_in_algebraic_closure .univ fun j => ex_preimage_rational_scaling (fin_enum_to_poly_ring o j) (idempotent_commutes_with_a i j)))
    convert this using 1
    simp only [E_le_A, Set.mem_setOf_eq, prod_pow_units, dotProduct, mulVec, div_eq_inv_mul, mul_comm (s _ _)]
    simp
  intro c₀ i
  rw [additive_in_weights, (shift_by_symmetric_scales_coefficient l bound_iterated h_closure_3 symmetric_matrix_from_quadratic_form).2, (shift_by_symmetric_scales_coefficient l bound_iterated h_closure_3 symmetric_matrix_from_quadratic_form).2, mul_div_mul_comm]
  exact mul_mem (div_mem (hc _) (hc _)) ((valuation_zero_iff_ratios_in_subfield k.hRK (complement_level_set_sup (graded_alg_hom_iterated g r M c 𝒯 hg) h_closure_3)).1 (by omega) _ _)

end theta_series_lie_algebra.C
