import Proofs.transcendence_degree_span
import Proofs.poly_norm_ideal_bound
set_option autoImplicit false

namespace parametrization_bound_main_framework.transcendence_degree_ideals
open MvPolynomial IntermediateField reduction_valuation_roth reduction_valuation_roth.compatible_tau_lie E291425 transcendence_bounded_freeness transcendence_bounded_freeness.reduction_norm_bound hilbert_function_degree_bounds
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

theorem hermitian_norm (ite_2 : homogeneous_extension_property) (cut : fg_intersection_closed) : every_data_has_dense_range := fun M κ δ D k G ok G' hG => by
  obtain ⟨L, _, _, x, hx, h⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra dual_algebraic_closure_Q L) (x : Fin (M + 1) → L),
      witt_ideal dual_algebraic_closure_Q x = D.I ∧ Top dual_algebraic_closure_Q x := by
    obtain ⟨L, _, _, x, hx, -⟩ := surj_units_and_elements D.I D.prime
    exact ⟨_, _, _, _, kernel_up_eq_kernel.trans hx, top_up_generates⟩
  obtain ⟨e, he, Δ, delta_ne_zero, hΔ, cn⟩ := ite_2 M κ δ D k G ok
  replace cn : ∀ a ∈ B dual_algebraic_closure_Q x 1, ∃ A : tangent_space_structure M dual_algebraic_closure_Q, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A := fun a ha =>
    cn L x a hx ((top_iff_adjoin_eq_top.1 h).ge mem_top) fun O hO => (ha O hO).trans_eq (pow_one _)
  have two := D.two
  have le := ok.le
  have n1 : k + k ≤ G := le_trans (T_inequality_via_sum_indices 1 0 ((Le.le_of_le_R (T_lower_bound_via_x 0)).add (Le.le_of_le_R (T_lower_bound_via_x 0)))) hG
  have real_combined_power_bound : ∀ d ≤ G', e + (e + 1) * (d + 1) ≤ G := fun d l => le_trans (T_inequality_via_sum_indices 3 20 ((Le.le_of_le_R (T_monotone_in_both_args he)).add
    (((Le.le_of_le_R (T_monotone_in_both_args he)).add Le.le_of_le_default).mul ((Le.le_of_le_R (T_lower_bound_via_x 20)).add Le.le_of_le_default)))) hG
  have n0 := real_combined_power_bound 0 G'.zero_le
  have hh : Hom (witt_ideal dual_algebraic_closure_Q x) := hx ▸ D.hom
  have hY : ∀ p ∈ D.P G, witt_ideal dual_algebraic_closure_Q x ≤ witt_ideal dual_algebraic_closure_Q p := fun p hp => hx.le.trans hp.2.1
  have fx : ∀ p {l}, p ∈ D.P l → ∀ (τ : dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q) i, τ.toRingHom (p i) = p i := fun p _ hp τ i => rational_iff_galois_invariant.1 (hp.2.2.1 i) τ
  have d0 : aeval x Δ ≠ 0 := fun a => delta_ne_zero (hx.le a)
  have pt : ∀ (b : L) (d n : ℕ) (A : tangent_space_structure M dual_algebraic_closure_Q), b ≠ 0 → A.IsHomogeneous n → e + n ≤ G → aeval x Δ ^ d * b = aeval x A →
      ∃ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ c, (b, c) ∈ set_indicator_representation x p → c ≠ 0 := fun b d n A index_three hA l q => by
    obtain ⟨p, hp, a⟩ := ok.dense (Δ * A) ⟨fun m => (D.prime.mem_or_mem m).elim delta_ne_zero fun m =>
      mul_ne_zero (pow_ne_zero d d0) index_three (q.trans (hx.ge m)), _, l, hΔ.mul hA⟩
    rw [map_mul, mul_ne_zero_iff] at a
    refine ⟨p, ⟨hp, a.1⟩, fun c hc c0 => a.2 ?_⟩
    have : (aeval x Δ ^ d * b, aeval p Δ ^ d * c) ∈ set_indicator_representation x p := mul_mem (pow_mem (ev_multivariate_polynomial blowup_contains_diagonal Δ) d) hc
    rw [q, c0, mul_zero] at this
    exact blowup_second_component_unique (hY p hp) (ev_multivariate_polynomial blowup_contains_diagonal A) this
  have val : ∀ p ∈ {p ∈ D.P G | aeval p Δ ≠ 0}, ∀ b ∈ B dual_algebraic_closure_Q x 1, ∃ c, (b, c) ∈ set_indicator_representation x p := fun p hp b hb =>
    let ⟨A, _, a⟩ := cn b hb; ⟨aeval p A / aeval p Δ, A, Δ, hp.2, a, mul_div_cancel₀ _ hp.2⟩
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := ok.dense Δ ⟨delta_ne_zero, e, by omega, hΔ⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hY p hp ((aeval_X _ l).trans h)))⟩
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have nd : ∀ v : affine_space_over_algebraic_closure_polynomial_degree_height_tower M, witt_ideal dual_algebraic_closure_Q x ≤ witt_ideal dual_algebraic_closure_Q v → primrec_fst_of_tuple D.F v = 0 → v = 0 := fun v a => D.nd v (hx.ge.trans a)
  have dim : Algebra.trdeg dual_algebraic_closure_Q (tangent_space_structure M dual_algebraic_closure_Q ⧸ witt_ideal dual_algebraic_closure_Q x) = (κ + 1 : ℕ) := by rw [hx]; exact D.dim
  have weight_sum_equals_fderiv_ratio := valuation_log_sup hh x0 D.map_field_element nd
  obtain ⟨φ, hφ⟩ := h.top_extend_algebra_hom (y := primrec_fst_of_tuple D.F x) (kernel_ideal_uniqueness (fun i => IsIntegral.of_pow (by omega) (bounded_implies_integral (weight_sum_equals_fderiv_ratio i)))
    (fun P hP => (aeval_bind₁ x D.F P).symm.trans (hx.ge (D.maps P (hx.le hP)))) dim)
  obtain ⟨V, v1, v2, v3⟩ := sigma_tendsto_at_top (B dual_algebraic_closure_Q x 1) φ.toLinearMap δ
  have st : ∀ n (u : Fin n → L), (∀ j, u j ∈ B dual_algebraic_closure_Q x 1) → (∀ j, φ (u j) ∈ Submodule.span dual_algebraic_closure_Q (Set.range u) ^ δ) → ∀ j, u j ∈ V :=
    fun n u a b j => v3 _ (Submodule.span_le.2 (Set.range_subset_iff.2 a)) ((Submodule.map_span_le _ _ _).2 (Set.forall_mem_range.2 b))
      (Submodule.subset_span ⟨j, rfl⟩)
  have xV := st _ x (fun i => span_range_le_B_one (Submodule.subset_span ⟨i, rfl⟩)) fun i => span_power_as_homogeneous_aeval.2 ⟨_, D.map_field_element i, (hφ i).symm⟩
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite dual_algebraic_closure_Q (B dual_algebraic_closure_Q x 1) := Module.Finite.iff_fg.2 (hr _).1
  haveI := Submodule.finiteDimensional_of_le v1
  obtain ⟨N, β, q, hq⟩ := extend_derivations_to_adjoin V (fun p hp b hb => val p hp b (v1 hb)) fun b hb index_three =>
    let ⟨A, a, c⟩ := cn b (v1 hb); pt b 1 _ A index_three a (by omega) (by rw [pow_one, c])
  haveI : Nontrivial V := ⟨⟨⟨_, xV l⟩, 0, fun e => hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, embed_torsion⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have embed_torsion_mem : ∀ j, w j ∈ V := fun j => embed_torsion ▸ (β j).2
  have hw : ∀ j, w j ∈ B dual_algebraic_closure_Q x 1 := fun j => v1 (embed_torsion_mem j)
  have sp : V ≤ Submodule.span dual_algebraic_closure_Q (Set.range w) := by
    rw [embed_torsion, show (Set.range fun j => (β j : L)) = V.subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent dual_algebraic_closure_Q w := embed_torsion ▸ β.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  choose g hg eg using fun j => span_power_as_homogeneous_aeval.1 (pow_le_pow_left' sp δ (v2 ⟨w j, embed_torsion_mem j, rfl⟩))
  replace eg : ∀ j, φ (w j) = primrec_fst_of_tuple g w j := fun j => (eg j).symm
  choose A hA eA using fun j => cn _ (hw j)
  have choice_I2_lower_bound : ∀ i, IsIntegral (Algebra.adjoin dual_algebraic_closure_Q (Set.range w)) (x i) := fun i => subalgebra_member_is_integral (Algebra.span_le_adjoin dual_algebraic_closure_Q _ (sp (xV i)))
  have step : ∀ (v : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) z, witt_ideal dual_algebraic_closure_Q (Sum.elim x w) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim v z) →
      witt_ideal dual_algebraic_closure_Q (Sum.elim x w) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim (primrec_fst_of_tuple D.F v) (primrec_fst_of_tuple g z)) := fun v z ratio_le_sum_cross => by
    convert kernel_transfer_via_polynomials ratio_le_sum_cross φ (Sum.elim (fun i => rename Sum.inl (D.F i)) fun j => rename Sum.inr (g j)) (by
      rintro (i | j) <;> simp [aeval_rename, primrec_fst_of_tuple, hφ, eg]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, primrec_fst_of_tuple, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : affine_space_over_algebraic_closure_polynomial_degree_height_tower M) z (c : dual_algebraic_closure_Q), c ≠ 0 → witt_ideal dual_algebraic_closure_Q (Sum.elim x w) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim v z) →
      witt_ideal dual_algebraic_closure_Q (Sum.elim x w) ≤ witt_ideal dual_algebraic_closure_Q (Sum.elim (c • v) (c ^ 1 • z)) := fun v z c hc ratio_le_sum_cross => by
    obtain ⟨s, s1⟩ := h.loc_scale hh hc
    have s2 := fun j => h.alg_equiv_scales_bounded_element hh hl s ((map_ne_zero _).2 hc) s1 (hw j)
    convert kernel_transfer_via_polynomials ratio_le_sum_cross s (fun i => C c * X i) (by rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := lead_from_matrix fun j => bounded_implies_integral (hw j)
  have hψ : ∀ τ : dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P)) ∧ (∀ j, ψ (w j) = w j) ∧
      ∃ u : dual_algebraic_closure_Q, ∀ j, g j - u • MvPolynomial.map τ.toRingHom (g j) ∈ witt_ideal dual_algebraic_closure_Q w := fun τ => by
    obtain ⟨ψ, box_power⟩ := h.lift ((aeval x : tangent_space_structure M dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] L).toRingHom.comp (MvPolynomial.map τ.toRingHom)) fun P =>
      ⟨fun a => hx.ge (by
        have := implies_4 ok (by omega) τ.symm (P := MvPolynomial.map τ.toRingHom P) (hx.le a)
        rwa [MvPolynomial.map_map, show τ.symm.toRingHom.comp τ.toRingHom = RingHom.id _ from RingHom.ext τ.symm_apply_apply,
          MvPolynomial.map_id] at this), fun a => hx.ge (implies_4 ok (by omega) τ (hx.le a))⟩
    replace box_power : ∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ.toRingHom P) := box_power
    have card_le_two_pow_threshold : ∀ c, ψ (algebraMap dual_algebraic_closure_Q L c) = algebraMap dual_algebraic_closure_Q L (τ.toRingHom c) := fun c => by simpa using box_power (C c)
    have complex_expression_le_bound : ∀ i, ψ (x i) = x i := fun i => by simpa using box_power (X i)
    obtain ⟨u, hu⟩ := scale_lattice_mod_M h hh hl φ _ ψ card_le_two_pow_threshold complex_expression_le_bound (fun i O hO => by rw [hφ]; exact valuation_bound_homogeneous_eval_reduction_valuation_roth O hO x (D.map_field_element i))
      (by rw [funext hφ]; exact weight_sum_equals_fderiv_ratio) fun i i' => by
        have c2 := hx.ge (den ok ((((D.map_field_element i).map τ.toRingHom).mul (D.map_field_element i')).sub (((D.map_field_element i').map τ.toRingHom).mul (D.map_field_element i)))
          (by omega) fun p hp => by
            obtain ⟨c, hc⟩ := ok.stab_u p (D.P_monotone_decreasing G.zero_le hp)
            refine mul_left_cancel₀ ((map_ne_zero τ.toRingHom).2 (left_ne_zero_of_smul hc.1)) ?_
            have two_le_W3_two_pow_2 := fx _ hc τ i
            have complex_sum_le := fx _ hc τ i'
            simp only [map_sub, map_mul, ← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ.toRingHom τ.toRingHom (fun _ => rfl) (fx p hp τ), primrec_fst_of_tuple, Pi.smul_apply,
              smul_eq_mul] at two_le_W3_two_pow_2 complex_sum_le ⊢
            linear_combination aeval p (D.F i') * two_le_W3_two_pow_2 - aeval p (D.F i) * complex_sum_le)
        rw [mem_kernel_iff_aeval_zero, map_sub, map_mul, map_mul, ← box_power, ← box_power, sub_eq_zero] at c2
        rw [hφ, hφ]
        exact c2
    have a2 := st _ (fun j => ψ (w j)) (fun j => by
      have := ring_hom_preserves_bounded_valuation_transfer_blowup_scaling ψ (fun c => ⟨_, card_le_two_pow_threshold c⟩) x0 (hw j)
      rwa [funext complex_expression_le_bound] at this) fun j => by
        rw [hu _ (hw j), eg]
        exact Submodule.smul_mem _ _ (span_power_as_homogeneous_aeval.2 ⟨_, (hg j).map _, (ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling _ ψ card_le_two_pow_threshold (fun _ => rfl) _).symm⟩)
    have box_scalar_multiple : ∀ j, ψ (w j) = w j := fun j => by
      subst embed_torsion
      refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2 j⟩) (y := β j) fun i => ?_)
      refine (blowup_second_component_unique (hY _ (hq i).1.1) ((hq i).2 ⟨_, a2 j⟩) (eval_comp_ring_hom _ ψ box_power (fx _ (hq i).1.1 τ) ((hq i).2 (β j)))).trans ?_
      rw [β.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
    refine ⟨ψ, box_power, box_scalar_multiple, u, fun j => ?_⟩
    have := hu _ (hw j)
    rw [box_scalar_multiple, eg] at this
    rw [mem_kernel_iff_aeval_zero, map_sub, map_smul, ← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling _ ψ card_le_two_pow_threshold box_scalar_multiple, sub_eq_zero]
    exact this
  have hw' := hom_from_bounded_degree_family h hh hl (r := 0) hw
  have mp : ∀ P ∈ witt_ideal dual_algebraic_closure_Q w, bind₁ g P ∈ witt_ideal dual_algebraic_closure_Q w := fun P hP => by
    rw [mem_kernel_iff_aeval_zero, aeval_bind₁, show (fun i => aeval w (g i)) = fun i => φ (w i) from (funext eg).symm, ← comp_aeval_apply,
      mem_kernel_iff_aeval_zero.1 hP, map_zero]
  have bilinear_form_nondegenerate_on_S : ∀ z : affine_space_over_algebraic_closure_polynomial_degree_height_tower N, witt_ideal dual_algebraic_closure_Q w ≤ witt_ideal dual_algebraic_closure_Q z → primrec_fst_of_tuple g z = 0 → z = 0 := fun z hz h0 => by
    obtain ⟨u, u1, rfl⟩ := kernel_extension_algebraically_closed (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [choice_I2_lower_bound i, subalgebra_member_is_integral (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := mem_kernel_iff_aeval_zero.1 (u1 (x := rename Sum.inl P) (mem_kernel_iff_aeval_zero.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1 (sp (xV i))
        have := mem_kernel_iff_aeval_zero.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i)) (mem_kernel_iff_aeval_zero.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : dual_algebraic_closure_Q)).infinite_compl.image (smul_left_injective dual_algebraic_closure_Q a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    have := scale _ _ c hc u1
    rwa [a2, smul_zero, pow_one] at this
  have degree_triple : N + 1 ≤ T 23 k := by
    have := nat_exp_growth_bound (x := x) hA (by
      rw [← funext eA]
      exact li.map' (LinearMap.mulLeft dual_algebraic_closure_Q _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ d0)))
    rw [Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans (T_inequality_via_sum_indices 3 20 ((Le.le_of_le_R (T_lower_bound_via_x 20)).pow ((Le.le_of_le_R he).add Le.le_of_le_default)))
  refine ⟨N, ⟨two, D.pos, witt_ideal dual_algebraic_closure_Q w, RingHom.ker_isPrime _, hw', (le_antisymm (trdeg_quotient_bound fun j => bounded_implies_integral (hw j)) (trdeg_quotient_bound choice_I2_lower_bound)).trans dim,
    g, hg, mp, bilinear_form_nondegenerate_on_S⟩, ⟨T_inequality_via_sum_indices 1 23 ((Le.le_of_le_R (Nat.le_of_succ_le degree_triple)).add (Le.le_of_le_R (T_lower_bound_via_x 23))), fun z hz => ?_, fun z hz => ?_,
    fun H ⟨H0, d, ld, hH⟩ => ?_⟩, fun P hP h1 => ?_, fun L' _ _ y φ' W hy ty hφ' period_matrix_col0 period_matrix_col1 a ha => ?_⟩
  · obtain ⟨I, f⟩ := monotone_in_g_independence_valuation (R := T 23 k) (T_lower_bound_via_x 23) (fun _ m => m.2.trans (shifted_iterate_le_self _ _)) (top ok hx) (fun j => (hA j).totalDegree_le.trans
      (T_inequality_via_sum_indices 1 20 ((Le.le_of_le_R he).add Le.le_of_le_default))) ((Fintype.card_fin _).trans_le (T_lower_bound_via_x 23)) ((Fintype.card_fin _).trans_le degree_triple)
    have u1 := homogeneous_ideal_kernel_containment hw' (fun _ _ h _ => h) (aeval x Δ)
    have primrec_snd_unpair := homogeneous_ideal_kernel_containment (hom_from_bounded_degree_family h hh hl (w := fun j => aeval x (A j)) fun j O hO => valuation_bound_homogeneous_eval_reduction_valuation_roth O hO x (hA j))
      (fun _ _ h _ => h) (aeval x Δ)⁻¹
    rw [funext eA] at u1
    rw [show (fun i => (aeval x Δ)⁻¹ * aeval x (A i)) = w from funext fun j => by rw [← eA, inv_mul_cancel_left₀ d0]] at primrec_snd_unpair
    exact u1.trans (cut dual_algebraic_closure_Q L _ _ _ _ _ f dual_algebraic_closure_Q z fun P m d => hz P (primrec_snd_unpair m) (d.trans (T_monotone_in_both_args (tower_le_monotone (tower_le_monotone le_rfl)))))
  · have a0 : primrec_fst_of_tuple g z ≠ 0 := fun h => hz.1 (bilinear_form_nondegenerate_on_S z hz.2.1 h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 a0
    replace hi : aeval z (g i) ≠ 0 := hi
    refine ⟨_, smul_ne_zero (inv_ne_zero hi) a0, homogeneous_ideal_kernel_containment hw' (fun _ P m _ => (aeval_bind₁ z g P).symm.trans (hz.2.1 (mp P m))) _,
      fun j => rational_iff_galois_invariant.2 fun τ => ?_, quasi_norm_structure.zero_2⟩
    obtain ⟨-, -, -, u, t⟩ := hψ τ
    replace t : ∀ j, aeval z (g j) = u * τ.toRingHom (aeval z (g j)) := fun j => by
      have := mem_kernel_iff_aeval_zero.1 (hz.2.1 (t j))
      rwa [map_sub, map_smul, ← ring_hom_commutes_with_aeval_valuation_transfer_blowup_scaling τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => rational_iff_galois_invariant.1 (hz.2.2.1 i) τ, sub_eq_zero] at this
    show τ.toRingHom ((aeval z (g i))⁻¹ * aeval z (g j)) = (aeval z (g i))⁻¹ * aeval z (g j)
    rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero _).2 hi) hi]
    linear_combination τ.toRingHom (aeval z (g j)) * t i - τ.toRingHom (aeval z (g i)) * t j
  · have hX := hH.mul (isHomogeneous_X dual_algebraic_closure_Q 0)
    obtain ⟨τ, _, c, -, fb⟩ := homogeneous_limit_heights.ef (witt_ideal dual_algebraic_closure_Q (Sum.elim x w)) one_ne_zero scale (fin 0)
    obtain ⟨C, hC⟩ := parametrization_bound_main_framework.G.ideal_restriction_norm_bound (hom_from_bounded_degree_family h hh hl (r := 0) (w := Sum.elim x w) (Sum.rec (fun i O _ => (weighted_family.each_coord_bounded_by_max O x i).trans_eq
      (pow_one _).symm) hw)) Sum.inl fun u m z => by
        rw [← Sum.elim_comp_inl_inr u] at m
        refine funext (Sum.rec (congrFun z) fun j => (map_eq_zero (⊤ : ValuationSubring dual_algebraic_closure_Q).valuation).1 (le_zero_iff.1
          ((fb _ _ m ⊤ j).trans ((pow_one _).trans_le (Finset.sup_le fun p _ => ?_)))))
        rw [z, Pi.zero_apply, mul_zero, map_zero]
    obtain ⟨p, hp, a2⟩ := pt (aeval w (H * X 0)) (d + 1) _ (bind₁ A (H * X 0))
      (by rw [map_mul, aeval_X]; exact mul_ne_zero H0 (li.ne_zero 0)) (hX.aeval A hA) (real_combined_power_bound d ld)
      (by rw [aeval_bind₁, ← funext eA, aeval_homogeneous_scaling_valuation_filtration hX])
    choose z a1 using fun j => val p hp _ (hw j)
    have a_le_t_minus_invR_times_J_with_Q := a2 _ (ev_multivariate_polynomial a1 _)
    rw [map_mul, aeval_X, mul_ne_zero_iff] at a_le_t_minus_invR_times_J_with_Q
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, a_le_t_minus_invR_times_J_with_Q.2⟩, blowup_preserves_rank_inequality (hY p hp.1) a1, fun j => rational_iff_galois_invariant.2 fun τ => ?_, (hp.1.2.2.2.mono ((T_lower_bound_via_x 60).trans hG)).map step
      (fun v z m => (embedding_data_multivariate_system_framework.composition_height_bound_birational_change (Sum.elim v z) Sum.inr).trans (hC _ m)) (blowup_preserves_rank_inequality (hY p hp.1) (by rintro (i | j); exacts [blowup_contains_diagonal i, a1 j]))⟩, a_le_t_minus_invR_times_J_with_Q.1⟩
    obtain ⟨ψ, box_power, box_scalar_multiple, -⟩ := hψ τ
    exact blowup_second_component_unique (hY p hp.1) (box_scalar_multiple j ▸ eval_comp_ring_hom _ ψ box_power (fx p hp.1 τ) (a1 j)) (a1 j)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [mem_kernel_iff_aeval_zero] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (top_iff_adjoin_eq_top.2 ty).top_extend_algebra_hom (y := w) hy.symm
    have residual_vector : y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have cm : ∀ b, ρ (φ' b) = φ (ρ b) := fun b => by
      obtain ⟨P, Q, -, rfl⟩ := top_iff_adjoin_eq_top.2 ty b
      have : ∀ i, ρ (φ' (y i)) = φ (ρ (y i)) := fun i => by
        rw [hρ, eg, show φ' (y i) = aeval y (g i) from congrFun hφ' i, comp_aeval_apply, funext hρ]
        rfl
      simp only [map_div₀, comp_aeval_apply, this]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1 (sp (v3 (W.map ρ.toLinearMap) (by
      rintro _ ⟨b, hb, rfl⟩
      have := ring_hom_preserves_bounded_valuation_transfer_blowup_scaling ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) residual_vector (s := b) (j := 1) fun O h => (period_matrix_col0 b hb O h).trans_eq (pow_one _).symm
      rw [show (fun i => ρ.toRingHom (y i)) = w from funext hρ] at this
      exact bounded_set_power_inclusion hw this) (by
      rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [← Submodule.map_pow]
      exact ⟨φ' b, period_matrix_col1 ⟨b, hb, rfl⟩, cm b⟩) ⟨a, ha, rfl⟩))
    exact (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).2 ⟨c, ρ.toRingHom.injective (by
      show ρ _ = ρ a
      simpa [hρ] using hc)⟩
end parametrization_bound_main_framework.transcendence_degree_ideals
