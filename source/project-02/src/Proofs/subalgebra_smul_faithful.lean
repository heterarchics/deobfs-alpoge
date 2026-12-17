import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace subalgebra_faithful_smul_2
theorem subalgebra_faithful_smul {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end subalgebra_faithful_smul_2

theorem subalgebra_faithful_smul_2 : implies_multi_hypothesis_c := by
  classical
  intro b sd va F _ _ C x j I hj hI delta_bound_hypothesis
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨residual_vector, h_residual_2, h_residual⟩ := b.has_neg_order_element F C.field C.genus_2 j hgen ht
  set n : ℕ := (-(j residual_vector).order).toNat with hn
  have add_order_eq_n : (j residual_vector).order = -(n : ℤ) := by omega
  have quadratic_form_real_part_nonnegativity : 0 < n := by omega
  obtain ⟨pred_trace, hfin, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := sd F C.field C.genus_2 j hgen ht residual_vector n h_residual_2 add_order_eq_n quadratic_form_real_part_nonnegativity
  have hfd : FiniteDimensional (IntermediateField.adjoin F {residual_vector}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, h_valuation_elem, hden, -⟩ := b.closure F C.field residual_vector pred_trace hfd
  set A := integralClosure (Algebra.adjoin F {residual_vector}) C.field with ha_def_2
  have hA : ∀ f, f ∈ A ↔ Field.field_membership_via_valuation_subring j f := fun f => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat f
  have : IsDedekindDomain A := h_valuation_elem
  have : FaithfulSMul A C.field := subalgebra_faithful_smul_2.subalgebra_faithful_smul A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have hermitian_matrix_eq : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {residual_vector}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, hermitian_matrix_eq⟩, ?_⟩
    change z = c * z / c
    field_simp
  have h_closed_bound := (b.main_hypotheses_bundle F C.field C.genus_2 j hgen ht).1
  have h_ring_hom_inj : Function.Injective j := j.toRingHom.injective
  have aeval_in_ring : ∀ s : A, j s.1 ∈ valuation_adjoin_subalgebra j := fun s => (h_closed_bound _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* valuation_adjoin_subalgebra j :=
    { toFun := fun s => ⟨j s.1, aeval_in_ring s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', f_prime_zero⟩ := (h_closed_bound a.1).1 a.2
    have : f' = f := h_ring_hom_inj (f_prime_zero.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext f_prime_zero⟩
  set J : Ideal A := I.comap φ with def_j_eq
  have j_squared_eq_neg_one : J ≠ ⊥ := by
    intro left_kernel_of_one_minus_eps
    apply hI
    rw [Submodule.eq_bot_iff] at left_kernel_of_one_minus_eps ⊢
    intro a ha
    obtain ⟨f, hf, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := (h_closed_bound a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a bilinear_form_add_left_pointwise_product_bilinear_shift
    have : s ∈ J := by rw [def_j_eq, Ideal.mem_comap, hsa]; exact ha
    rw [left_kernel_of_one_minus_eps s this, map_zero] at hsa
    exact hsa.symm
  have j_is_radical : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [def_j_eq, Ideal.mem_comap] at hm ⊢
    exact delta_bound_hypothesis ⟨m, by simpa [map_pow] using hm⟩
  have h_mem_iff_alg : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v frame_derivative_formula => frame_derivative_formula hs, fun H => j_is_radical ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨h_not_le_3, hp⟩
    have hp0 : p ≠ ⊥ := fun e => j_squared_eq_neg_one (le_bot_iff.1 (e ▸ h_not_le_3))
    exact H ⟨p, hp, hp0⟩ h_not_le_3
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors j_squared_eq_neg_one
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have h_complexity_bound_2 : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have over_field : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact h_complexity_bound_2 v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have w_ne_top : ∀ v, W v ≠ ⊤ := by
    intro v frame_derivative_formula
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have h_derivation_7 : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := frame_derivative_formula ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ h_derivation_7] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.valuation_local_props F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, over_field v⟩
  have hloc : ∀ v, (W v).toSubring = stalk_image_subring (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have h_homogeneous_in_set : ∀ v f, integral_element_at_point (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (w_ne_top v)
  have kernel_nonzero : ∀ v, z v ≠ x.sequence_term := by
    intro v frame_derivative_formula
    have h1 : residual_vector ∈ stalk_image_subring (z v) := by
      rw [← hloc v]
      exact h_complexity_bound_2 v ⟨residual_vector, (hA _).2 h_residual_2⟩
    rw [frame_derivative_formula, ← hj.2] at h1
    omega
  have h_aux_7 : ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, integral_element_at_point y f) := by
    intro f a h
    obtain ⟨s, approximation_bound_transfer, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [def_j_eq, Ideal.mem_comap, hsa]
    rw [key, h_mem_iff_alg, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, h_homogeneous_in_set, ← approximation_bound_transfer]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, h_aux_7⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, frame_derivative_formula⟩ := Finset.mem_image.1 hx
    exact kernel_nonzero v frame_derivative_formula

end bounded_height_framework.smooth_proper_integral_curve
