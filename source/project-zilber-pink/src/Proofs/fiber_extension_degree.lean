import Mathlib
import Proofs.ideal_power_smoothness

set_option autoImplicit false

namespace approximation_growth_bounds.smooth_fiber_analysis

open bounded_height_finiteness.K bounded_height_finiteness.K.smoothness_algebra bounded_height_finiteness.K.cont_diff_preservation bounded_height_finiteness.K.bounded_function_algebra bounded_height_finiteness.K.approximation_transfer_2 bounded_height_finiteness.K.test_function_smoothness Set Module Function Filter Topology
open zero_count_main (bracket_structure W pull theta_function_properties_trace_identities_and_valuation_bounds)

section
variable {X V Λ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Λ]

theorem fiber_nearby_image_in_image_of_open_dense (hd : finrank ℝ X = finrank ℝ V) {Φ : X → V} (h : ContDiff ℝ 1 Φ) {D : Set X} (h_gamma_bound_8 : IsOpen D)
    (lifted_derivation : Dense D) (Z : Finset X) {y : V} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ x ∈ Z, x ∈ structure_morphism univ Φ ∧ Φ x = y) {O : Set X} (nhds_eventually : IsOpen O)
    (hO : ∀ x ∈ Z, x ∈ O) : ∃ᶠ v in 𝓝 y, v ∈ n_fibering_set (O ∩ D) Φ Z.card := by
  classical
  induction Z using Finset.induction_on generalizing O with
  | empty => exact Frequently.of_forall fun v => ⟨∅, le_rfl, by simp⟩
  | insert x Z hx ih =>
    obtain ⟨A, B, h_a_b_prop, h_nhd_mem, hA, hB, disjoint_complement_and_subgroup⟩ := SeparatedNhds.of_singleton_finset hx
    have m := one_point_weighted_sum_probabilistic_independence_bounds x (Finset.mem_insert_self x Z)
    have e : n_fibering_set (O ∩ A) Φ 1 ∈ 𝓝 y := (n_fibering_set_is_open hd (nhds_eventually.inter h_a_b_prop) h.contDiffOn).mem_nhds ⟨{x}, le_rfl, fun z hz =>
      Finset.mem_singleton.1 hz ▸ ⟨⟨⟨hO x (Finset.mem_insert_self x Z), hA rfl⟩, m.1.2⟩, m.2⟩⟩
    refine frequently_iff.2 fun {T} hT => ?_
    obtain ⟨v, ⟨v1, Y, one_le_y_x, y2⟩, v2⟩ := frequently_iff.1 (ih (fun z hz => one_point_weighted_sum_probabilistic_independence_bounds z (Finset.mem_insert_of_mem hz)) (nhds_eventually.inter h_nhd_mem)
      fun z hz => ⟨hO z (Finset.mem_insert_of_mem hz), hB hz⟩) (inter_mem (interior_mem_nhds.2 hT) e)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 one_le_y_x
    obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity, Y', W_cubed_zero, W_Ex_zero_if_EE_eigen⟩, h_val_eq_max⟩ := lifted_derivation.inter_open_nonempty _ ((immersion_set_is_measurable hd (nhds_eventually.inter h_a_b_prop) h.contDiffOn).1.inter
      (((isOpen_interior (s := T)).inter (n_fibering_set_is_open (N := Z.card) hd ((nhds_eventually.inter h_nhd_mem).inter h_gamma_bound_8) h.contDiffOn)).preimage h.continuous))
      ⟨z, (y2 z hz).1, by rw [mem_preimage, (y2 z hz).2]; exact ⟨v1, v2⟩⟩
    refine ⟨Φ w, interior_subset w_of_WEx_identity, insert w Y', ?_, Finset.forall_mem_insert _ _ _ |>.2
      ⟨⟨⟨⟨w_of_EE_identity.1.1, h_val_eq_max⟩, w_of_EE_identity.2⟩, rfl⟩, fun u hu => ⟨⟨⟨(W_Ex_zero_if_EE_eigen u hu).1.1.1.1, (W_Ex_zero_if_EE_eigen u hu).1.1.2⟩, (W_Ex_zero_if_EE_eigen u hu).1.2⟩, (W_Ex_zero_if_EE_eigen u hu).2⟩⟩⟩
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem fun hw =>
      disjoint_left.1 disjoint_complement_and_subgroup w_of_EE_identity.1.2 (W_Ex_zero_if_EE_eigen w hw).1.1.1.2]
    exact Nat.succ_le_succ W_cubed_zero

theorem posdef_conjugate_kernel_trivial {C : matrix_inverse_data X} {d B N : ℕ} (hC : smooth_homogeneous C) (hU : C.U = univ) (hB : nat_le_mul_bound (C.ext Λ) d B)
    (hd : finrank ℝ X = finrank ℝ V) {r : X → Λ} (hr : Differentiable ℝ r) {p : X × Λ → Λ} (pp : weakly_constructible (C.ext Λ) d p)
    (p0 : ∀ x, p (x, r x) = 0) {F : X × Λ → V} (F_j_maps_into_G : weakly_constructible (C.ext Λ) d F) {D : Set X} {y : V}
    (hD : ∀ x ∈ D, ∀ τ, HasDerivAt (fun t : ℝ => p (x, r x + t • τ)) 0 0 → τ = 0)
    (hy : y ∈ n_fibering_set D (fun x => F (x, r x)) N) : N ≤ B := by
  classical
  obtain ⟨Z, integer_matrix_one, total_scale⟩ := hy
  have m : ∀ q, q ∈ (C.ext Λ).U := fun q => ⟨hU ▸ trivial, trivial⟩
  refine (integer_matrix_one.trans (Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ e => congrArg Prod.fst e).ge).trans
    (hB _ (fun q => (F q - y, p q)) (pair_vector_smoothness (fun l => .congr (fun q _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (F_j_maps_into_G l) (.mono d.zero_le (.const (-l y))))) pp) _ fun q hq => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  have vec_val_fin_to_nat_valued := (smooth_implies_differentiable_smoothness_algebra threshold_at_least_one_lift_frame_transfer (cont_diff_on_ext hC) F_j_maps_into_G (m (x, r x))).hasFDerivAt
  have dp := (smooth_implies_differentiable_smoothness_algebra threshold_at_least_one_lift_frame_transfer (cont_diff_on_ext hC) pp (m (x, r x))).hasFDerivAt
  have height_data_distance := (hasFDerivAt_id x).prodMk (hr x).hasFDerivAt
  refine ⟨m _, Prod.ext (sub_eq_zero.2 (total_scale x hx).2) (p0 x), injective_linear_equiv_bijective (by simp [hd]) ?_⟩
  rw [((vec_val_fin_to_nat_valued.sub_const y).prodMk dp).fderiv, injective_iff_map_eq_zero]
  intro ζ e
  have e1 : fderiv ℝ p (x, r x) (ζ.1, fderiv ℝ r x ζ.1) = 0 := DFunLike.congr_fun ((dp.comp x height_data_distance).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq (Eventually.of_forall p0))) ζ.1
  have e2 := sub_eq_zero.1 (hD x (total_scale x hx).1.1 (ζ.2 - fderiv ℝ r x ζ.1) ((dp.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x).prodMk (((hasDerivAt_id 0).smul_const _).const_add (r x))) (by simp)).congr_deriv (by
      rw [show ((0 : X), (1 : ℝ) • (ζ.2 - fderiv ℝ r x ζ.1)) = ζ - (ζ.1, fderiv ℝ r x ζ.1) from Prod.ext (by simp) (by simp),
        map_sub, e1, sub_zero]
      exact congrArg Prod.snd e)))
  have g_inverse_lipschitz : ζ.1 = 0 := (injective_iff_map_eq_zero _).1 (total_scale x hx).1.2 _ (by
    rw [HasFDerivAt.fderiv (f := fun x => F (x, r x)) (vec_val_fin_to_nat_valued.comp x height_data_distance)]
    exact (congrArg (fderiv ℝ F (x, r x)) (show (ζ.1, fderiv ℝ r x ζ.1) = ζ from Prod.ext rfl e2.symm)).trans
      (congrArg Prod.fst e))
  exact Prod.ext g_inverse_lipschitz (e2.trans (by rw [g_inverse_lipschitz, map_zero]; rfl))

omit [FiniteDimensional ℝ Λ] in
theorem extension_construction_with_vanishing {I κ ν : Type} [Fintype I] [Fintype κ] {n S : ℕ} {L L' : List (bracket_structure I)} {φ : ν → complex_valued_function I} (hE : Ext L φ L')
    (hL : ∀ f ∈ L, theta_function_properties_trace_identities_and_valuation_bounds f) (hφ : ∀ a, smooth_complex_function (φ a)) (e : Fin n × I ↪ κ) (r : (κ → ℝ) → Λ)
    (hr : ∀ i a, ∃ l : Λ →L[ℝ] ℂ, ∀ x, φ a (x ∘ fun j => e (i, j)) = l (r x)) {H : κ → bracket_structure κ} {P : Finset (κ → ℝ)}
    (hH : ∀ i, H i ∈ W (distance_bound_for_approximants_probabilistic_independence_bounds e L') ^ S) (hP : ∀ p ∈ P, (∀ i, H i p = 0) ∧ zero_count_main.structure_morphism H p) :
    ∃ F : (κ → ℝ) × Λ → κ → ℝ, weakly_constructible ((def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)).ext Λ) S F ∧ ContDiff ℝ 1 (fun x => F (x, r x)) ∧
      ∀ x ∈ P, x ∈ structure_morphism univ (fun x => F (x, r x)) ∧ F (x, r x) = 0 := by
  have submatrix_2 := all_smooth_implies (smooth_preserved_under_map e (L := L') fun f hf k => by
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    exacts [hL f u k, Complex.reCLM.contDiff.comp (hφ a k), Complex.imCLM.contDiff.comp (hφ a k)])
  have power_membership := fun i => power_membership_implies S _ (hH i)
  obtain ⟨F, f1, f2⟩ := vector_approx_composition (C := (def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)).ext Λ) (fun x => (x, r x)) 1 (by
    rintro _ (⟨i, rfl⟩ | u)
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩), fun _ _ => rfl⟩
    obtain ⟨i, f, hf, rfl⟩ := mem_map_iff_exists_pull.1 u
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inr (mem_map_iff_exists_pull.2 ⟨i, f, u, rfl⟩), rfl⟩), fun _ _ => rfl⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.reCLM.comp l, rfl⟩), fun x _ => congrArg Complex.re (h x)⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.imCLM.comp l, rfl⟩), fun x _ => congrArg Complex.im (h x)⟩)
    (smooth_family_from_pointwise (F := fun x i => H i x) power_membership)
  refine ⟨F, one_mul S ▸ f1, ?_⟩
  simp only [← f2 _ trivial]
  exact ⟨contDiffOn_univ.1 (vector_bounded_implies_contdiff submatrix_2 (smooth_family_from_pointwise power_membership)), fun x hx =>
    ⟨⟨trivial, (injective_fderiv_iff submatrix_2 power_membership x).1 (hP x hx).2⟩, funext (hP x hx).1⟩⟩
end

theorem list_extension_degree_bound_statement : list_extension_degree_bound := by
  intro I _ _ L L' c b ν _ φ q hb h hL hν hφ hq h0 hD hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := pow_four_le_two_pow (hb.trans h1)
  have s : S * S * 2 + S + S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have submatrix_2 := all_smooth_implies (smooth_preserved_under_map e hL)
  have homogeneous_dynamical_system : ∀ w : Fin n × ν, ContDiff ℝ 1 fun x : κ → ℝ => φ w.2 (x ∘ fun j => e (w.1, j)) := fun w =>
    (hφ w.2 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  obtain ⟨F, f1, f2, l_fixes_vector_c⟩ := extension_construction_with_vanishing hE hL hφ e (fun x (w : Fin n × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  let D : Fin n × ν → Set (κ → ℝ) := fun w => (fun x => x ∘ fun j => e (w.1, j)) ⁻¹'
    {x | ∑ k ∈ Finset.range b, (k + 1) * q w.2 (k + 1) x * φ w.2 x ^ k ≠ 0}
  have h_gamma_bound_8 : ∀ w, IsOpen (D w) := fun w => isOpen_ne_fun (continuous_finset_sum _ fun k _ => (continuous_const.mul
    (contDiffOn_univ.1 (vector_bounded_implies_contdiff submatrix_2 (ideal_pow_map_smooth e w.1 (hq w.2 (k + 1))))).continuous).mul ((homogeneous_dynamical_system w).continuous.pow k))
    continuous_const
  obtain ⟨y, hy⟩ := (fiber_nearby_image_in_image_of_open_dense rfl f2 (isOpen_iInter_of_finite h_gamma_bound_8) (dense_iInter_of_isOpen h_gamma_bound_8 fun w => (hD w.2).preimage
    ((ContinuousLinearMap.pi fun j => (.proj (e (w.1, j)) : (κ → ℝ) →L[ℝ] ℝ)).isOpenMap
      (Injective.surjective_comp_right (e.injective.comp (Prod.mk_right_injective w.1))))) P l_fixes_vector_c isOpen_univ
    fun _ _ => trivial).exists
  have mul := (threshold_at_least_one_lift_frame_transfer _ ((def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)).ext (Fin n × ν → ℂ))).2.2.2.2.2.2
  have nat_poly_bound_growth_bound_predicates : ∀ w k, weakly_constructible ((def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)).ext (Fin n × ν → ℂ)) k fun p => p.2 w ^ k := fun w k => by
    induction k with
    | zero => exact fun l => .congr (fun _ _ => congrArg l (pow_zero _)) (.const (l 1))
    | succ k ih => simpa only [pow_succ] using mul k 1 _ (fun p => p.2 w) ih fun l => .gen (Or.inr ⟨l.comp (.proj w), rfl⟩)
  refine (posdef_conjugate_kernel_trivial submatrix_2 rfl (complexity_bound_mapped_list h hL e h1 h3 (2 ^ S) _ ?_) rfl (differentiable_pi.2 fun w => (homogeneous_dynamical_system w).differentiable one_ne_zero)
    (p := fun p w => ∑ k ∈ Finset.range (b + 1), q w.2 k (p.1 ∘ fun j => e (w.1, j)) * p.2 w ^ k) (fun l => ?_)
    (fun x => funext fun w => h0 _ _) (vector_smoothness_degree_monotone f1 (by omega)) (fun x hx τ u => funext fun w => ?_) hy).trans ?_
  · have := Nat.mul_le_mul h3 (hν.trans h1)
    simp only [finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    omega
  · refine .congr (fun p _ => ?_) (poly_eval_coeff_decomposition Finset.univ fun w => poly_eval_coeff_decomposition Finset.univ fun k : Fin (b + 1) =>
      (mul b k _ _ (fun l => approx_extension_preservation (ideal_pow_map_smooth e w.1 (hq w.2 k) l)) (nat_poly_bound_growth_bound_predicates w k) (l.comp (.single ℝ (fun _ => ℂ) w))).mono (by omega))
    rw [← ContinuousLinearMap.sum_comp_single (L := l)]
    exact Finset.sum_congr rfl fun w _ => (congrArg _ (Finset.sum_range _)).trans (map_sum _ _ _)
  · have v := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (b + 1)) => ((((hasDerivAt_id (0 : ℝ)).smul_const (τ w)).const_add
      (φ w.2 (x ∘ fun j => e (w.1, j)))).fun_pow k).const_mul (q w.2 k (x ∘ fun j => e (w.1, j)))).unique
        (hasDerivAt_pi.1 u w)
    refine (mul_eq_zero.1 (Eq.trans ?_ v)).resolve_left (mem_iInter.1 hx.2 w)
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp [mul_assoc, mul_left_comm]
  · exact (iterated_bound_succ le_rfl (max_le le_rfl (by omega))).trans (map_additivity_witt_vector_filtration_construction c 1 S).le

end approximation_growth_bounds.smooth_fiber_analysis
