import Proofs.theta_abelian_heights
import Proofs.integral_closure_analytic
import Proofs.slice_differentiable_analytic
import Proofs.lattice_finite_generation
set_option autoImplicit false

open group_action_lifting.T ring_automorphism_lifting.K MvPolynomial theta_abelian_variety_heights.P.Sub in
theorem theta_abelian_variety_heights.P.sub_2 : theta_abelian_variety_heights.subgroup_from_local_data := by
  intro g G _ e Λ u bs I _ H ϑ y U n fin_measurable ne val inj n0 sp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨k, Λ', f, le, joint_vanishing_ideal⟩ := bs.proj_comp_distrib
  refine eq_top_iff.2 fun z _ => (Submodule.span_le (p := U.restrictScalars ℝ)).2 (preimage_2 bs.lattice_span.1 fun x m => ?_) (bs.lattice_span.2.ge trivial)
  by_contra! no
  have real_combined_power_bound : 2 * n ≠ 0 := by omega
  obtain ⟨z₀, rfl⟩ : ∃ z₀, (2 * n) • z₀ = x := ⟨((2 * n : ℕ) : ℂ)⁻¹ • x, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 real_combined_power_bound)]⟩
  obtain ⟨b, hb⟩ := bs.tor z₀ _ real_combined_power_bound m
  obtain ⟨T, _, t, t1, t2⟩ := mk_word (U := U) bs.lattice_span.1 n0
  obtain ⟨B, cc, hB⟩ := compact_set_of_matrices sp
  have affine_transform : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, ϑ z = c • ϑ w := fun z w h => (fin_measurable.affine_transform _ h).elim fun χ p => ⟨_, (congrArg ϑ (add_sub_cancel w z).symm).trans (p.2 w)⟩
  have family_restrict_to_inl : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, c ≠ 0 ∧ e ∘ y a ≠ 0 ∧ ϑ z = c • e ∘ y a := fun z a h => (val z a h).imp fun c q =>
    ⟨(smul_ne_zero_iff.1 (q ▸ ne z)).1, (smul_ne_zero_iff.1 (q ▸ ne z)).2, q⟩
  have cn : multi_cone_structure (J := Unit) (ι := fun _ => Fin k) Set.univ fun _ (w : U) => f w :=
    ⟨isOpen_univ, isPreconnected_univ, fun _ => analytic_on_nhd_of_differentiable isOpen_univ (joint_vanishing_ideal.diff.comp U.subtypeL.differentiable).differentiableOn, fun w _ _ => joint_vanishing_ideal.ne _,
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => (joint_vanishing_ideal.inj _ _).2 (le h.2)⟩⟩, fun w _ s h => (h ()).elim fun c q =>
        Subtype.ext (joint_vanishing_ideal.injective_linear_preserves_rank w s c ((congrArg (· s) ((joint_vanishing_ideal.diff (U.subtypeL w)).hasFDerivAt.comp w U.subtypeL.hasFDerivAt).fderiv).symm.trans q))⟩
  obtain ⟨c₀, -, index_three, b_prime_decomposition⟩ := family_restrict_to_inl _ _ hb
  have key : ∀ i, ∃ q : MvPolynomial I ℂ, eval (e ∘ y b) q ≠ 0 ∧ ∀ (w : U) (P : I → ℂ) (c s : ℂ), P ≠ 0 → P = c • ϑ (t i + w) → eval (s • P) q = 0 := fun i => by
    obtain ⟨S, hS⟩ := cn.finite_polynomial_characterization_with_compactness (J := Unit) (ι := fun _ => I) (f := fun _ (w : U) => ϑ (t i + w))
      (fun _ => analytic_on_nhd_of_differentiable isOpen_univ (fin_measurable.diff.comp (U.subtypeL.differentiable.const_add (t i))).differentiableOn) (fun w _ _ => ne _)
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => affine_transform _ _ (by rw [add_sub_add_left_eq_sub]; exact h.2), fun _ => (joint_vanishing_ideal.inj _ _).2 (le h.2)⟩⟩
    obtain ⟨c, r, hr, poly_f⟩ : ∃ c : Unit → ℂ, ∃ r ∈ S, eval₂ (RingHom.id ℂ) (fun x => c x.1 * (e ∘ y b) x.2) r ≠ 0 := by
      by_contra! h
      obtain ⟨w, -, h⟩ := (hS (fun _ => e ∘ y b) fun _ => index_three).1 h
      obtain ⟨c, h⟩ := h ()
      refine no _ (add_mem (nsmul_mem (inj z₀ (t i + w) (c₀ * c) (b_prime_decomposition.trans ((congrArg _ h).trans (smul_smul _ _ _)))) n) (t1 i)) ?_
      rw [show (2 * n) • z₀ - 2 • (n • (z₀ - (t i + w)) + n • t i) = (2 * n) • (w : Fin g → ℂ) by module]
      exact nsmul_mem w.2 _
    obtain ⟨q, hq⟩ := scale_gl_by_unit (fun x : Σ _ : Unit, I => x.2) (c ()) r
    refine ⟨q, (hq _).trans_ne poly_f, fun w P c' s P0 h => (hq _).trans ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hS (fun _ => P) fun _ => P0).2 ⟨w, trivial, fun _ => ⟨c', h⟩⟩ (fun _ => c () * s) r hr
  choose q field_extension_valuation_closure existence_of_t_and_pi using key
  obtain ⟨S, s1, s2⟩ := finite_witness_for_vanishing_under_embedding e (∏ i, q i)
  refine Finset.prod_ne_zero_iff.2 (fun i _ => field_extension_valuation_closure i) ((map_prod _ _ _).symm.trans (s1 _ fun p hp => ?_))
  rw [← eval₂_comp, map_eq_zero]
  by_contra p0
  obtain ⟨d, φ, f1, f2⟩ := eval_2 p p0
  refine f1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat b d φ ?_)
  rintro a ⟨z, l, m, hu, hU⟩
  obtain ⟨i, w, h⟩ := t2 z l m hU
  obtain ⟨c, hc⟩ := affine_transform _ _ h
  obtain ⟨c', c0, a0, a_prime_decomposition⟩ := family_restrict_to_inl _ _ hu
  refine f2 _ fun s => s2 (s • y a) ?_ p hp
  rw [map_prod, show (fun j => e ((s • y a) j)) = e s • e ∘ y a from _root_.funext fun j => map_mul e _ _]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (existence_of_t_and_pi i w _ (c'⁻¹ * c) _ a0 (by rw [mul_smul, ← hc, a_prime_decomposition, inv_smul_smul₀ c0]))
