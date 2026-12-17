import Proofs.intertwining_semiconjugacy

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix lie_adjoint_and_bilinear_forms Polynomial
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct cast_to_complex neg_j_times_tau symm_implies)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : ℕ} {y : vec_2 D.n ℝ} {U : nat_le_mul_class D.n} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {τ : triplet_structure g} {i : matrix_over g ℚ}
  {c c₁ c₂ c₃ : compatible_data y U ρ i}

theorem gamma_in_level3_implies_L_property (make_model_from_predicate : uniform_isomorphism_existence) (h : submodule_extension_structure y U ρ τ i) (z : algebraic_conditions U ρ τ i) (c : compatible_data y U ρ i) : ∃ α : trivial_at_other_places U ρ i ≃ₐ[ℚ] trivial_at_other_places U ρ i,
    ∀ x (m : x ∈ U), c.γ.1 * (α ⟨ρ x, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩).1 * c.γ⁻¹.1 = c.ρ' x := by
  obtain ⟨α, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (make_model_from_predicate D g).choose_spec y U ρ τ i h c.ρ' c.τ _ c.re (by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc i, h.im.1, neg_mul, one_mul, mul_neg, Units.mul_inv]) (c.mapped_G_satisfies_condition (submodule_extension_structure.identity_in_set h))
  obtain ⟨_, _, d⟩ := z.dA
  let a := (matrix_conjugation_alg_hom _ _ c.γ.mul_inv c.γ.inv_mul).comp (AlgHom.ofLinearMap (α ∘ₗ (trivial_at_other_places U ρ i).val.toLinearMap) a1
    fun a b => a_le_t_minus_invR_times_J_with_Q _ a.2 _ b.2)
  have e : ∀ x, a x = c.γ⁻¹.1 * α x * c.γ.1 := fun _ => rfl
  have e1 : a ⟨i, Algebra.subset_adjoin (.inl rfl)⟩ = i := by
    simp only [e, a2, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have m : ∀ x, a x ∈ trivial_at_other_places U ρ i := fun x => ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ)).ge.trans (Algebra.adjoin_le
    (S := (trivial_at_other_places U ρ i).comap a) (by
      rintro ⟨j, p⟩ (q | ⟨x, m, rfl⟩)
      · cases show j = i from q
        exact (congrArg (· ∈ trivial_at_other_places U ρ i) e1).mpr p
      change c.γ⁻¹.1 * α (ρ x) * c.γ.1 ∈ trivial_at_other_places U ρ i
      refine d.col_dot_symm fun b q => (mem_lie_iff_algebra_map c.γ c.γ b _ _).1 ?_ |>.symm
      simpa only [a3 x m, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using
        c.mapped_G_satisfies_condition (fun _ p => q _ (Algebra.subset_adjoin p)) x m))) trivial
  have s : Function.Surjective (a.codRestrict _ m) := fun x => by
    let W := Units.map (semiconj_map (ι := fin_g_coproduct g) ℚ_[2]).toMonoidHom c.γ⁻¹ * c.V 2
    have := Algebra.adjoin_le (S := (A_j_is_valid_bound ℚ_[2] a.range).comap (matrix_conjugation_alg_hom _ _ W.inv_mul W.mul_inv)) (Set.image_subset_iff.2 fun _ =>
      adjoin_image_in_subalgebra (by
        refine Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun x m => ?_⟩
        · exact Algebra.subset_adjoin ⟨_, ⟨_, e1⟩, (Units.eq_mul_inv_iff_mul_eq W).2 (z.lift_zero_mem.1 (c.equiv_gamma_in_lie_algebra z).1 _ (submodule_extension_structure.identity_in_set h)).symm⟩
        have p := c.commutation_with_action 2 _ (Submodule.subset_span ⟨x, m, rfl⟩)
        have := action_membership (ρ := c.ρ') (K := ℚ_[2]) (S := (A_j_is_valid_bound ℚ_[2] a.range).toSubmodule.comap (LinearMap.mulLeftRight ℚ_[2]
          (semiconj_map ℚ_[2] c.γ⁻¹.1, semiconj_map ℚ_[2] c.γ.1))) (fun x m => Algebra.subset_adjoin ⟨_, ⟨⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩,
            rfl⟩, show semiconj_map ℚ_[2] (c.γ⁻¹.1 * α (ρ x) * c.γ.1) = semiconj_map _ c.γ⁻¹.1 * semiconj_map ℚ_[2] (c.ρ' x) * semiconj_map _ c.γ.1 by
              rw [a3 x m, map_mul, map_mul]⟩) _ p.1.1
        rw [(Units.eq_mul_inv_iff_mul_eq _).2 p.2.symm, representation_to_matrix_rational] at this
        exact (congrArg (· ∈ A_j_is_valid_bound ℚ_[2] a.range) (show _ * (_ * _ * _) * _ = _ * _ * _ * (_ * _) by
          simp only [mul_assoc]; rfl)).mp this))
      (mul_mem (mul_mem (c.equiv_gamma_in_lie_algebra z).2 (Algebra.subset_adjoin ⟨_, x.2, rfl⟩)) (c.equiv_gamma_in_lie_algebra z).1)
    replace this : W.1 * (W⁻¹.1 * semiconj_map _ x.1 * W.1) * W⁻¹.1 ∈ A_j_is_valid_bound ℚ_[2] a.range := this
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    obtain ⟨f, k⟩ := (Algebra.linearMap ℚ ℚ_[2]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact (span_dual_characterization.1 ((base_change_subalgebra_to_submodule _).le this) f).imp fun _ p => Subtype.ext (p.trans (Matrix.ext fun _ _ => LinearMap.congr_fun k _))
  exact ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective (f := (a.codRestrict _ m).toLinearMap)).2 s, s⟩, fun x p =>
    show _ * (_ * α (ρ x) * _) * _ = _ by
      simp only [a3 x p, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]⟩

theorem finite_fiber_classification_by_units (make_model_from_predicate : uniform_isomorphism_existence) : forall_prime_instances fun {_ g} y U ρ τ i c => submodule_extension_structure y U ρ τ i → algebraic_conditions U ρ τ i → ∃ f : compatible_data y U ρ i → Fin c,
    ∀ c₁ c₂, f c₁ = f c₂ → ∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property c₁ c₂ φ.1 := fun D g => ⟨_, fun y U ρ τ i h z => by
  choose α hα using gamma_in_level3_implies_L_property make_model_from_predicate h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((trivial_at_other_places U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (trivial_at_other_places U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : trivial_at_other_places U ρ i}, x ∈ Subalgebra.center ℚ (trivial_at_other_places U ρ i) ↔ ∀ a ∈ trivial_at_other_places U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := bounded_set_injective_finite_coloring (product_covering_number_bound fun p : fin_g_coproduct g × fin_g_coproduct g => matrix_map_subtype_injective (T := fun x : trivial_at_other_places U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (cons_zero_extend (S := (fun x => semiconj_map ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (fin_g_coproduct g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (semiconj_map ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff embedding_rat_injective] at n
        exact congrArg _ (sub_eq_zero.1 (d.Q_to_B (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((semiconj_map ℂ).toRatAlgHom.comp (trivial_at_other_places U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => semiconj_map ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (embedding_rat_injective e))
  have mem := fun c (p : fin_g_coproduct g × fin_g_coproduct g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (trivial_at_other_places U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (trivial_at_other_places U ρ i).toSubmodule)
    ((trivial_at_other_places U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : trivial_at_other_places U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, shift_two⟩ := d.snoc_extend F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (mem_lie_iff_algebra_map _ _ _ _ _).2 (commutativity_in_opaque_subsets n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (mem_lie_iff_algebra_map _ _ _ _ _).2 ((shift_two _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩

theorem isolated_zero_extension_conclusion (l1 : matrix_quadratic_form_bounds.inverse_sq_list) (height_zero_real : real_representation_relations) (r1 : uniform_algebraic_conditions) (make_model_from_predicate : uniform_isomorphism_existence) : def_conjecture_hypothesis_coercions_4 := fun D g => by
  classical
  obtain ⟨a, h1⟩ := finite_fiber_classification_by_units make_model_from_predicate D g
  refine ⟨a * ((2 + 1) ^ Fintype.card (fin_g_coproduct g) ^ 2 + 1), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (fin_g_coproduct g) ^ 2 + 1)) (R := fun c₁ c₂ : compatible_data y U ρ i => ∀ φ, intertwiner_property c₁ c₂ φ →
      semiconj_map ℝ φ * cast_to_complex c₁.τ = cast_to_complex c₂.τ * semiconj_map ℝ φ) semiconj_equivalence fun o => by
    let T := fun j : matrix_over g ℝ => j * j = -1 ∧ intertwiner_property o o (j - cast_to_complex o.τ) ∧
      ∀ b ∈ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 U ρ i, semiconj_map ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * semiconj_map ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using intertwiner_property.e_is z (submodule_extension_structure.identity_in_set h) ((semiconj_submodule o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := bounded_set_injective_finite_coloring (matrix_map_subtype_injective (T := T) (cons_zero_extend (S := real_to_complex_matrix_algebra_map_integer_matrix_properties '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) real_to_complex_matrix_algebra_map_integer_matrix_properties) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff real_to_complex_matrix_map_injective_integer_matrix_properties] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) real_to_complex_matrix_algebra_map_integer_matrix_properties (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => real_to_complex_matrix_map_injective_integer_matrix_properties e)
    choose! u hu using fun c (p : ∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property o c φ.1) => show ∃ u : (matrix_over g ℝ)ˣ, intertwiner_property o c u.1 from
      p.elim fun φ p => ⟨Units.map (semiconj_map (ι := fin_g_coproduct g) ℝ).toMonoidHom φ, p.semiconj_map ℝ⟩
    have t : ∀ c, (∃ φ : (matrix_over g ℚ)ˣ, intertwiner_property o c φ.1) → T ((u c)⁻¹.1 * cast_to_complex c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).action_preserves_membership.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨intertwining_equiv_over_extension.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (cast_to_complex _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := intertwining_equiv_over_extension.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (height_zero_real _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.ad_real_span_closure c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (height_zero_real _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (block_embed _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * cast_to_complex c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := intertwiner_property.e_is z (submodule_extension_structure.identity_in_set h) (((hu _ q).action_preserves_membership.mul (s.semiconj_map ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (mem_lie_iff_algebra_map (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩

end almost_complex_lattice_automorphic.integer_matrix_properties
