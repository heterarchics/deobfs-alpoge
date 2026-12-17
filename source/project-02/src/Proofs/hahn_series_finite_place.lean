import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open bounded_height_framework.height_bound_conjectures_2 bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

private theorem hahn_series_aut_order_leading_coeff {R : Type} [CommRing R] {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism μ Φ)
    {y : R⸨X⸩} (hy : y ≠ 0) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ ^ y.order : Rˣ) * y.leadingCoeff := by
  obtain ⟨ideal_restriction_norm_bound, hlead⟩ := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have kernel_nonzero : (Φ y).coeff y.order ≠ 0 := by
    rw [hlead]
    intro h
    exact hy (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h))
  have phi_x_none_eq : Φ y ≠ 0 := fun h => kernel_nonzero (by rw [h, HahnSeries.coeff_zero])
  have add_order_eq_n : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero) ?_
    by_contra h
    exact phi_x_none_eq (HahnSeries.coeff_order_eq_zero.1 (ideal_restriction_norm_bound _ (lt_of_not_ge h)))
  refine ⟨add_order_eq_n, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, add_order_eq_n, hlead]

private theorem valuation_le_one_iff_maximal_ideal {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

private theorem algebra_map_laurent_compat {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def hahn_series_algebra_map_hahn_series_finite_place_transfer (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [hahn_algebra_map_single_zero, algebra_map_laurent_compat]
    by_cases h : n = 0 <;> simp [h]

private theorem hahn_series_algebra_map_injective_hahn_series_finite_place_transfer {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Function.Injective (hahn_series_algebra_map_hahn_series_finite_place_transfer R S) := by
  intro y z hyz
  ext n
  apply h
  have := congrArg (fun s : S⸨X⸩ => s.coeff n) hyz
  exact this

private theorem smooth_ring_implies_property {R : Type} [CommRing R] {g : ℕ} (cot : ideal_integral_closure) {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses)
    (hs : Algebra.Smooth R C.ring) : C.discriminant_divisibility_discriminant_fiber_algebra (fun _ : Unit => 1) := by
  intro L _ _ ρ
  exact ⟨fun _ => (cot g).2 R C hC hs L ρ, fun _ => ⟨(), by simp⟩⟩

theorem main_conditional_result : cond_a_f_g_k_q_s := by
  intro height_with_iff normalForm automorphism_ext_field model ideal_integral_closure_2 F _ _ g A hg hA
  obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, add_order_eq_n, hr_intro⟩ := hA
  have h_j_bound_5 : IsUnit (small g : F) := by
    refine IsUnit.mk0 _ ?_
    exact_mod_cast Nat.factorial_ne_zero _
  obtain ⟨C₀, hC₀, h_generalize_c0, h_eval_sum⟩ := (height_with_iff.h_order_valuation F g A).1 add_order_eq_n hr_intro
  obtain ⟨-, ⟨-, C, ⟨⟨-, h_proportionality, -, Φ, hΦ, -⟩, hc_le_n, -⟩, hCe⟩, -⟩ := normalForm F g C₀ hg h_j_bound_5 hC₀ h_generalize_c0
  have hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring := by rw [← h_eval_sum]; exact hΦ.2
  refine ⟨C, Φ, h_proportionality, hCe, hc_le_n, ?_, hΦ.1, hCA, ?_⟩
  · refine smooth_ring_implies_property ideal_integral_closure_2 h_proportionality ?_
    rw [← hCA]
    exact Algebra.Smooth.of_equiv (Φ.subalgebraMap A)
  · intro w hw
    obtain ⟨ι, μ, O, B, ⟨hμ, h_mu_property, h_nat_degree_bound_3⟩, hO, hB, h_deformation, h_cover_3⟩ := hw
    have ordered_pair : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
      ext a
      exact (hO a).trans (valuation_le_one_iff_maximal_ideal w a)
    have : IsDiscreteValuationRing O := ordered_pair ▸ inferInstance
    have : IsFractionRing O F := ordered_pair ▸ inferInstance
    have h_injective_11 : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have h := (h_mu_property f).2
      rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
      have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
      exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
    have order_nonpos : ∀ f ∈ ι.range, f.order ≤ 0 := by
      intro f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(h_mu_property a).1]
      exact add_order_eq_n a.1 a.2
    have h_encard_order_eq : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
      rw [← hr_intro]
      congr 1
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h f hf
        have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
        rwa [(h_mu_property _).1] at this
      · intro h f hf
        obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
        rw [(h_mu_property a).1]
        exact h a.1 a.2
    obtain ⟨C', orbit_separation_bound, -, h_bound_4⟩ := (height_with_iff.h_order_valuation F g ι.range).1 order_nonpos h_encard_order_eq
    have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
    have iota_sum_eq_j_pow : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes, smul_eq_algebraMap_mul]
    have coeff_valuation_bound : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
    have monic_preserved : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, leading_term_at_k j y ∧
        bounded_support_step (algebraMap O F).range y := by
      intro j hj
      obtain ⟨f, hf, hfo, hfl, hfw⟩ := h_nat_degree_bound_3 j hj
      have hfR : f ∈ ι.range := by
        clear hfo hfl hfw
        induction hf using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨a, rfl⟩ := hy
          exact AlgHom.mem_range_self _ _
        | zero => exact Subalgebra.zero_mem _
        | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
        | smul c y _ hy => exact subalgebra_closed_under_smul_from_base _ c hy
      refine ⟨f, h_bound_4 ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
        fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
      rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
    have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
      intro x
      have hx : x ∈ Submodule.span F (B : Set A) := h_deformation ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using coeff_valuation_bound y n hy⟩
      | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha0, imaginary_part_inequality, ha⟩ := hy
        obtain ⟨c, hc0, hc1, hc⟩ := hz
        refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
        · rw [map_mul]
          exact hm1 _ _ imaginary_part_inequality (by positivity) hc1
        · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
            simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
            ring
          rw [he]
          refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
          · exact hm1 _ _ hc1 (by positivity) (ha n)
          · exact hm1 _ _ imaginary_part_inequality (by positivity) (hc n)
      | smul c y _ hy =>
        obtain ⟨a, ha0, imaginary_part_inequality, ha⟩ := hy
        by_cases hc : w c ≤ 1
        · refine ⟨a, ha0, imaginary_part_inequality, fun n => ?_⟩
          have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
            simp only [iota_sum_eq_j_pow, HahnSeries.coeff_smul, smul_eq_mul]
            ring
          rw [he, map_mul]
          exact hm1 _ _ hc (by positivity) (ha n)
        · have hc0 : c ≠ 0 := by
            rintro rfl
            simp at hc
          refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
          · rw [map_mul, map_inv₀]
            exact hm1 _ _ imaginary_part_inequality (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
          · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
              simp only [iota_sum_eq_j_pow, HahnSeries.coeff_smul, smul_eq_mul]
              field_simp
            rw [he]
            exact ha n
    have homogeneous_scaling_identity : ∀ h < 2 * g, ∃ a ≠ (0 : F),
        bounded_support_step (algebraMap O F).range (a • C'.f h) := by
      intro h _
      have hmem : C'.f h ∈ ι.range := h_bound_4 ▸ Algebra.subset_adjoin ⟨h, rfl⟩
      obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
      obtain ⟨a, ha0, -, ha⟩ := hint x
      exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
    obtain ⟨D, h_etale_chart_2, coproduct_pair_prop, -⟩ := model O F g C' hg orbit_separation_bound
      monic_preserved homogeneous_scaling_identity
    have h_eval := (height_with_iff.ring_span_char O g D h_etale_chart_2).2.2.2.2.2.1 F (algebraMap O F)
    have exp_nilpotent_intertiner := (height_with_iff.ring_span_char F g (D.map (algebraMap O F)) h_eval.1).1
    have coeff_in_ring_2 : ∀ z ∈ (hahn_series_algebra_map_hahn_series_finite_place_transfer O F).range, ∀ n, z.coeff n ∈ O := by
      intro z hz n
      obtain ⟨y, rfl⟩ := (AlgHom.mem_range _).1 hz
      exact (y.coeff n).2
    let φ₁ : B →ₐ[O] F⸨X⸩ :=
      { (ι : A →+* F⸨X⸩).comp (B.val : B →+* A) with
        commutes' := fun r => by
          change ι (algebraMap O A r) = algebraMap O F⸨X⸩ r
          rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes, algebra_map_laurent_compat,
            algebra_map_laurent_compat]
          rfl }
    let T : Subalgebra O F⸨X⸩ := Algebra.adjoin O (Set.range (D.map (algebraMap O F)).f)
    have scalar_closure : ∀ (c : O) (s : F⸨X⸩), s ∈ T → (c : F) • s ∈ T := by
      intro c s hs
      have he : algebraMap F F⸨X⸩ (c : F) = algebraMap O F⸨X⸩ c := by
        rw [hahn_algebra_map_single_zero, algebra_map_laurent_compat]
        rfl
      rw [smul_eq_algebraMap_mul, he]
      exact T.mul_mem (T.algebraMap_mem c) hs
    have hφ₂ : ((hahn_series_algebra_map_hahn_series_finite_place_transfer O F).comp D.ring.val).range = T := by
      rw [AlgHom.range_comp, Subalgebra.range_val, step_function_structure_matrix_step_filtration_foundations.ring, AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    have hφ₁ : φ₁.range = T := by
      apply le_antisymm
      · rintro _ ⟨b, rfl⟩
        change ι b.1 ∈ T
        have hz : ι b.1 ∈ (D.map (algebraMap O F)).ring := by
          rw [coproduct_pair_prop, h_bound_4]
          exact AlgHom.mem_range_self ι b.1
        rw [(exp_nilpotent_intertiner _).1 hz]
        refine finsum_induction (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) (fun l => ?_)
        exact scalar_closure ⟨_, (hO _).2 ((hB b.1).1 b.2 _)⟩ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
      · refine Algebra.adjoin_le ?_
        rintro _ ⟨l, rfl⟩
        have hz : (D.map (algebraMap O F)).f l ∈ ι.range := by
          rw [← h_bound_4, ← coproduct_pair_prop]
          exact Algebra.subset_adjoin ⟨l, rfl⟩
        obtain ⟨a, ha⟩ := (AlgHom.mem_range ι).1 hz
        have term_mtllqt : a ∈ B := by
          refine (hB a).2 (fun n => ?_)
          rw [ha]
          exact (hO _).1 ((D.f l).coeff n).2
        exact ⟨⟨a, term_mtllqt⟩, ha⟩
    have h₁ : Function.Injective φ₁ := fun x y h => Subtype.ext (h_injective_11 h)
    have h₂ : Function.Injective ((hahn_series_algebra_map_hahn_series_finite_place_transfer O F).comp D.ring.val) :=
      (hahn_series_algebra_map_injective_hahn_series_finite_place_transfer (IsFractionRing.injective O F)).comp Subtype.val_injective
    have h_smooth_7 : Algebra.Smooth O D.ring :=
      Algebra.Smooth.of_equiv ((AlgEquiv.ofInjective φ₁ h₁).trans
        ((Subalgebra.equivOfEq _ _ (hφ₁.trans hφ₂.symm)).trans (AlgEquiv.ofInjective _ h₂).symm))
    let κ : C.ring →ₐ[F] A := AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
      have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
      obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
      change Φ.symm x ∈ A
      rw [← hax]
      simpa using ha)
    have hκ : ∀ x : C.ring, Φ (κ x : F⸨X⸩) = x := fun x => by simp [κ]
    let μ' : Fˣ := Units.mk0 μ hμ
    obtain ⟨Ψ, hΨ, h_extra_95⟩ := (automorphism_ext_field F g C μ' h_proportionality).2.2 (ι.comp κ) (fun f => by
      by_cases ha : (κ f : F⸨X⸩) = 0
      · have hf : (f : F⸨X⸩) = 0 := by rw [← hκ f, ha, map_zero]
        have ha' : κ f = 0 := Subtype.ext ha
        simp [hf, ha']
      · obtain ⟨ho, hl⟩ := hahn_series_aut_order_leading_coeff hΦ.1 ha
        change (ι (κ f)).order = _ ∧ (ι (κ f)).leadingCoeff = _
        rw [← hκ f, ho, hl, (h_mu_property _).1, (h_mu_property _).2]
        simp [μ'])
    refine ⟨O, D, μ', Ψ, hO, h_etale_chart_2, smooth_ring_implies_property ideal_integral_closure_2 h_etale_chart_2 h_smooth_7, hΨ, ?_⟩
    change C.ring.map (Ψ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map (algebraMap O F)).ring
    rw [coproduct_pair_prop, h_bound_4]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
      exact ⟨κ ⟨x, hx⟩, h_extra_95 ⟨x, hx⟩⟩
    · intro hz
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hz
      have hxa : Φ a.1 ∈ C.ring := by
        rw [← hCA]
        exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
      refine Subalgebra.mem_map.2 ⟨Φ a.1, hxa, ?_⟩
      have h_param_6 : κ ⟨Φ a.1, hxa⟩ = a := Subtype.ext (by simp [κ])
      rw [AlgEquiv.coe_toAlgHom, ← h_extra_95 ⟨_, hxa⟩, AlgHom.comp_apply, h_param_6]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
