import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

abbrev residue_field_of_valuation_valuation_residue_field_approximation (w : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField w.valuationSubring

noncomputable def reduction_mod_max_ideal (w : Valuation F ℝ≥0) (f : F) : residue_field_of_valuation_valuation_residue_field_approximation w :=
  if h : w f ≤ 1 then IsLocalRing.residue w.valuationSubring ⟨f, h⟩ else 0

noncomputable def alg_to_valuation_subring (b : Valuation Ω ℝ≥0) (hb : rank_one_valuation_extension L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : L →+* w.valuationSubring :=
  ((algebraMap Ω F).comp (algebraMap L Ω)).codRestrict w.valuationSubring fun c => by
    change w _ ≤ 1
    rw [RingHom.comp_apply, hw]
    exact hb.sum_log_terms_bounded c

noncomputable def alg_residue_field (b : Valuation Ω ℝ≥0) (hb : rank_one_valuation_extension L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : Algebra L (residue_field_of_valuation_valuation_residue_field_approximation w) :=
  ((IsLocalRing.residue w.valuationSubring).comp (alg_to_valuation_subring b hb w hw)).toAlgebra

variable (w : Valuation F ℝ≥0)

theorem residue_map_on_valuation_subring (a : w.valuationSubring) : reduction_mod_max_ideal w a = IsLocalRing.residue _ a := by
  rw [reduction_mod_max_ideal, dif_pos (show w (a : F) ≤ 1 from a.2)]

theorem mem_maximal_ideal_iff_val_lt_one_valuation_residue_field_approximation (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ w a < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact (w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

theorem residue_map_add_valuation_residue_field_approximation {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    reduction_mod_max_ideal w (f + f') = reduction_mod_max_ideal w f + reduction_mod_max_ideal w f' := by
  have h : w (f + f') ≤ 1 := (w.map_add f f').trans (max_le hf hf')
  rw [reduction_mod_max_ideal, reduction_mod_max_ideal, reduction_mod_max_ideal, dif_pos h, dif_pos hf, dif_pos hf', ← map_add]
  rfl

theorem residue_map_mul_valuation_residue_field_approximation {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    reduction_mod_max_ideal w (f * f') = reduction_mod_max_ideal w f * reduction_mod_max_ideal w f' := by
  have h : w (f * f') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hf zero_le hf'
  rw [reduction_mod_max_ideal, reduction_mod_max_ideal, reduction_mod_max_ideal, dif_pos h, dif_pos hf, dif_pos hf', ← map_mul]
  rfl

theorem residue_map_eq_zero_iff_val_lt_one {f : F} (hf : w f ≤ 1) : reduction_mod_max_ideal w f = 0 ↔ w f < 1 := by
  rw [reduction_mod_max_ideal, dif_pos hf, IsLocalRing.residue_eq_zero_iff, mem_maximal_ideal_iff_val_lt_one_valuation_residue_field_approximation]

theorem residue_map_zero_valuation_residue_field_approximation : reduction_mod_max_ideal w 0 = 0 :=
  (residue_map_eq_zero_iff_val_lt_one w (by simp)).mpr (by simp)

theorem residue_map_surjective_valuation_residue_field_approximation (y : residue_field_of_valuation_valuation_residue_field_approximation w) : ∃ f, w f ≤ 1 ∧ reduction_mod_max_ideal w f = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, a.2, residue_map_on_valuation_subring w a⟩

theorem residue_map_algebra_map_eq_residue (b : Valuation Ω ℝ≥0) (hb : rank_one_valuation_extension L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (c : Ω) (l : L) (h : b (c - algebraMap L Ω l) < 1) :
    reduction_mod_max_ideal w (algebraMap Ω F c) = IsLocalRing.residue _ (alg_to_valuation_subring b hb w hw l) := by
  have h1 : w (algebraMap Ω F c) ≤ 1 := by rw [hw]; exact hb.le_of_tendsto_const h
  rw [reduction_mod_max_ideal, dif_pos h1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximal_ideal_iff_val_lt_one_valuation_residue_field_approximation]
  change w (algebraMap Ω F c - algebraMap Ω F (algebraMap L Ω l)) < 1
  rw [← map_sub, hw]
  exact h

theorem residue_map_aeval_eq_eval (b : Valuation Ω ℝ≥0) (hb : rank_one_valuation_extension L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (hP : gauss_valuation_axioms L b) {z : F} (hz : w z ≤ 1) (P : Polynomial Ω) (p' : Polynomial L) (hr : reduction_data_structure_perturbed_var_map_bounds b P p') :
    reduction_mod_max_ideal w (aeval z P) =
      eval₂ ((IsLocalRing.residue _).comp (alg_to_valuation_subring b hb w hw)) (reduction_mod_max_ideal w z) p' := by
  have hc : ∀ k, w (algebraMap Ω F (P.coeff k)) ≤ 1 := fun k => by
    rw [hw]; exact (hP.coeff P k).trans (hP.size P p' hr).1
  have h1 : aeval z P = ((∑ k ∈ Finset.range (P.natDegree + 1),
      (⟨algebraMap Ω F (P.coeff k), hc k⟩ : w.valuationSubring) * (⟨z, hz⟩ : w.valuationSubring) ^ k :
        w.valuationSubring) : F) := by
    rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  have total_coeff_degree : p'.natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    have h0 := hr N
    rw [coeff_eq_zero_of_natDegree_lt hN, zero_sub, Valuation.map_neg] at h0
    by_contra kernel_nonzero
    rw [hb.const _ kernel_nonzero] at h0
    exact lt_irrefl _ h0
  rw [h1, residue_map_on_valuation_subring, map_sum, eval₂_eq_sum_range' _ total_coeff_degree,
    show reduction_mod_max_ideal w z = IsLocalRing.residue _ ⟨z, hz⟩ from residue_map_on_valuation_subring w ⟨z, hz⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, RingHom.comp_apply, ← residue_map_on_valuation_subring w ⟨_, hc k⟩]
  exact congrArg (· * _) (residue_map_algebra_map_eq_residue w b hb hw _ _ (hr k))

variable {b : Valuation Ω ℝ≥0}

theorem integral_implies_val_le_one_valuation_residue_field_approximation {z : F} (hw : valuation_subring_condition_Frame b w z) : w z ≤ 1 := by
  have := (hw 0).2
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le_one] at this
  exact this.le

theorem integral_element_instance_1 (hC : conjecture_bundle_reduced_basis_valuation) (hP : gauss_valuation_axioms L b) (all_evals_vanish : transcendental_rational_approximation) (hb : rank_one_valuation_extension L b) [alg_closed_char_zero_with_transcendental_ext Ω F]
    (z : F) (hw : valuation_subring_condition_Frame b w z) :
    letI := alg_residue_field b hb w (fun c => (hw c).1)
    alg_closed_char_zero_with_transcendental_ext L (residue_field_of_valuation_valuation_residue_field_approximation w) ∧ Transcendental L (reduction_mod_max_ideal w z) := by
  letI := alg_residue_field b hb w (fun c => (hw c).1)
  have group_morphism_eq_of_hom_eq : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hw c).1
  have hz := integral_implies_val_le_one_valuation_residue_field_approximation w hw
  obtain ⟨w_exists_2, h_exists_2, h_witness_6⟩ := all_evals_vanish L Ω F b hb w z hw
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ p' : Polynomial L, aeval (reduction_mod_max_ideal w z) p' =
      eval₂ ((IsLocalRing.residue _).comp (alg_to_valuation_subring b hb w group_morphism_eq_of_hom_eq)) (reduction_mod_max_ideal w z) p' := fun p' => rfl
  have pred_trace : Transcendental L (reduction_mod_max_ideal w z) := by
    intro halg
    obtain ⟨p', h_eq_pair, hp'⟩ := halg
    have hr := hP.lift p'
    have hs := hP.size _ _ hr
    have hg1 : gauss_valuation_poly b (p'.map (algebraMap L Ω)) = 1 :=
      le_antisymm hs.1 (not_lt.mp fun h => h_eq_pair (hs.2.mpr h))
    have h1 := w_exists_2 (p'.map (algebraMap L Ω))
    rw [hg1] at h1
    have h2 := residue_map_aeval_eq_eval w b hb group_morphism_eq_of_hom_eq hP hz _ _ hr
    rw [← implies_hecke_eigenvec_and_sl2_triple_3, hp'] at h2
    have h3 := (residue_map_eq_zero_iff_val_lt_one w h1.le).mp h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := fun c h => h_exists_2 (h ▸ isAlgebraic_algebraMap c)
  haveI hfin : FiniteDimensional Ω⟮z⟯ F := (hC.derivation_negativity_degree Ω F z hnc).1
  have hind : ∀ s : Finset (residue_field_of_valuation_valuation_residue_field_approximation w),
      LinearIndependent L⟮reduction_mod_max_ideal w z⟯ (fun i : s => (i : residue_field_of_valuation_valuation_residue_field_approximation w)) → s.card ≤ finrank Ω⟮z⟯ F := by
    intro s hs
    choose Y h_r_bound_le_qy h_bound_plus_kappa using fun y : s => residue_map_surjective_valuation_residue_field_approximation w (y : residue_field_of_valuation_valuation_residue_field_approximation w)
    suffices hli : LinearIndependent Ω⟮z⟯ Y by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [Fintype.linearIndependent_iff]
    intro g hg ring_int_embedding
    by_contra hj0
    haveI : Nonempty s := ⟨ring_int_embedding⟩
    obtain ⟨p, q, hq, hpq⟩ := h_witness_6 s g
    have hsum : ∑ j, aeval z (p j) * Y j = 0 := by
      have : ∑ j, aeval z (p j) * Y j = aeval z q * ∑ j, g j • Y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hpq j).2, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
      rw [this, hg, mul_zero]
    have hp0 : p ring_int_embedding ≠ 0 := by
      intro h
      apply hj0
      have := (hpq ring_int_embedding).1
      rw [h, (hP.zero 0).mpr rfl] at this
      exact_mod_cast (Valuation.zero_iff w).mp this
    obtain ⟨aeval_ring_hom_transcendence_composite_result, hj1⟩ := Finite.exists_max fun j => gauss_valuation_poly b (p j)
    obtain ⟨k, hk⟩ := hP.is_match_at (p aeval_ring_hom_transcendence_composite_result)
    have hc0 : (p aeval_ring_hom_transcendence_composite_result).coeff k ≠ 0 := by
      intro h0
      apply hp0
      rw [← hP.zero]
      refine le_antisymm ?_ zero_le
      calc gauss_valuation_poly b (p ring_int_embedding) ≤ gauss_valuation_poly b (p aeval_ring_hom_transcendence_composite_result) := hj1 ring_int_embedding
        _ = 0 := by rw [hk, h0, map_zero]
    have hbc : b ((p aeval_ring_hom_transcendence_composite_result).coeff k) ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    let P : s → Polynomial Ω := fun j => C ((p aeval_ring_hom_transcendence_composite_result).coeff k)⁻¹ * p j
    have integer_primitive : ∀ j, gauss_valuation_poly b (P j) = (b ((p aeval_ring_hom_transcendence_composite_result).coeff k))⁻¹ * gauss_valuation_poly b (p j) := fun j => by
      rw [hP.mul, hP.const, map_inv₀]
    have hP1 : ∀ j, gauss_valuation_poly b (P j) ≤ 1 := fun j => by
      rw [integer_primitive]
      calc (b ((p aeval_ring_hom_transcendence_composite_result).coeff k))⁻¹ * gauss_valuation_poly b (p j) ≤ (b ((p aeval_ring_hom_transcendence_composite_result).coeff k))⁻¹ * b ((p aeval_ring_hom_transcendence_composite_result).coeff k) := by
            gcongr; rw [← hk]; exact hj1 j
        _ = 1 := inv_mul_cancel₀ hbc
    have value_group_trivial : gauss_valuation_poly b (P aeval_ring_hom_transcendence_composite_result) = 1 := by rw [integer_primitive, ← hk, inv_mul_cancel₀ (by rwa [hk])]
    choose p' hp' using fun j => hP.red (P j) (hP1 j)
    have p_ne_one : p' aeval_ring_hom_transcendence_composite_result ≠ 0 := fun h => by
      have := (hP.size _ _ (hp' aeval_ring_hom_transcendence_composite_result)).2.mp h
      rw [value_group_trivial] at this
      exact lt_irrefl _ this
    have hsum' : ∑ j, aeval z (P j) * Y j = 0 := by
      have : ∀ j, aeval z (P j) * Y j = algebraMap Ω F ((p aeval_ring_hom_transcendence_composite_result).coeff k)⁻¹ * (aeval z (p j) * Y j) :=
        fun j => by simp only [P, map_mul, aeval_C]; ring
      simp_rw [this, ← Finset.mul_sum, hsum, mul_zero]
    have hwP : ∀ j, w (aeval z (P j)) ≤ 1 := fun j => by rw [w_exists_2]; exact hP1 j
    have h_main_bound_4 : ∑ j, eval₂ ((IsLocalRing.residue _).comp (alg_to_valuation_subring b hb w group_morphism_eq_of_hom_eq)) (reduction_mod_max_ideal w z) (p' j) *
        (j : residue_field_of_valuation_valuation_residue_field_approximation w) = 0 := by
      have e1 : ∑ j, aeval z (P j) * Y j = ((∑ j, (⟨aeval z (P j), hwP j⟩ : w.valuationSubring) *
          (⟨Y j, h_r_bound_le_qy j⟩ : w.valuationSubring) : w.valuationSubring) : F) := by simp
      have e2 := congrArg (reduction_mod_max_ideal w) hsum'
      rw [e1, residue_map_on_valuation_subring, map_sum, residue_map_zero_valuation_residue_field_approximation] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← residue_map_on_valuation_subring w ⟨aeval z (P j), hwP j⟩, ← residue_map_on_valuation_subring w ⟨Y j, h_r_bound_le_qy j⟩]
      exact congrArg₂ (· * ·) (residue_map_aeval_eq_eval w b hb group_morphism_eq_of_hom_eq hP hz _ _ (hp' j)).symm (h_bound_plus_kappa j).symm
    rw [Fintype.linearIndependent_iff] at hs
    have h0 := hs (fun j => aeval (AdjoinSimple.gen L (reduction_mod_max_ideal w z)) (p' j)) (by
      rw [← h_main_bound_4]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      rfl) aeval_ring_hom_transcendence_composite_result
    apply pred_trace
    refine ⟨p' aeval_ring_hom_transcendence_composite_result, p_ne_one, ?_⟩
    have := congrArg (algebraMap L⟮reduction_mod_max_ideal w z⟯ (residue_field_of_valuation_valuation_residue_field_approximation w)) h0
    rwa [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  have hrank : Module.rank L⟮reduction_mod_max_ideal w z⟯ (residue_field_of_valuation_valuation_residue_field_approximation w) ≤ finrank Ω⟮z⟯ F := rank_le hind
  haveI : FiniteDimensional L⟮reduction_mod_max_ideal w z⟯ (residue_field_of_valuation_valuation_residue_field_approximation w) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨hb.l_alg_closed, hb.char, ⟨_, pred_trace, inferInstance⟩⟩, pred_trace⟩

theorem integral_element_instance_2 (hC : conjecture_bundle_reduced_basis_valuation) (hP : gauss_valuation_axioms L b) (all_evals_vanish : transcendental_rational_approximation) (hb : rank_one_valuation_extension L b) [alg_closed_char_zero_with_transcendental_ext Ω F]
    (z : F) (hw : valuation_subring_condition_Frame b w z) :
    letI := alg_residue_field b hb w (fun c => (hw c).1)
    ∃ D : Derivation L (residue_field_of_valuation_valuation_residue_field_approximation w) (residue_field_of_valuation_valuation_residue_field_approximation w), D (reduction_mod_max_ideal w z) = 1 := by
  letI := alg_residue_field b hb w (fun c => (hw c).1)
  obtain ⟨h_hom_bound, pred_trace⟩ := integral_element_instance_1 w hC hP all_evals_vanish hb z hw
  exact hC.exists_derivation_unit L (residue_field_of_valuation_valuation_residue_field_approximation w) (reduction_mod_max_ideal w z) fun c h => pred_trace (h ▸ isAlgebraic_algebraMap c)

noncomputable def frame_of_integral_element (hC : conjecture_bundle_reduced_basis_valuation) (hP : gauss_valuation_axioms L b) (all_evals_vanish : transcendental_rational_approximation) (hb : rank_one_valuation_extension L b) [alg_closed_char_zero_with_transcendental_ext Ω F]
    (z : F) (hw : valuation_subring_condition_Frame b w z) : @Frame L (residue_field_of_valuation_valuation_residue_field_approximation w) _ _ (alg_residue_field b hb w (fun c => (hw c).1)) :=
  letI := alg_residue_field b hb w (fun c => (hw c).1)
  ⟨reduction_mod_max_ideal w z, Classical.choose (integral_element_instance_2 w hC hP all_evals_vanish hb z hw),
    Classical.choose_spec (integral_element_instance_2 w hC hP all_evals_vanish hb z hw)⟩

end

theorem main_result_lattice_approximation_implication : configuration_from_hypotheses := by
  intro hC hP h_g_in_i all_evals_vanish L Ω F _ _ _ _ _ b hb _ ι _ _ v z hinj hg
  have hPK := hP L Ω b hb
  have group_morphism_eq_of_hom_eq : ∀ i c, v i (algebraMap Ω F c) = b c := fun i c => (hg i c).1
  let S : galois_frame_structure L :=
    { ι := ι
      K := fun i => residue_field_of_valuation_valuation_residue_field_approximation (v i)
      alg := fun i => alg_residue_field b hb (v i) (fun c => (hg i c).1)
      def_X := fun i => (integral_element_instance_1 (v i) hC hPK all_evals_vanish hb (z i) (hg i)).1
      X := fun i => frame_of_integral_element (v i) hC hPK all_evals_vanish hb (z i) (hg i)
      H_dominates_image := id
      pos := inferInstance
      involution_is_identity := fun _ => rfl
      fin := by simp
      other := fun β h => (h rfl).elim }
  refine ⟨S, ⟨v, fun i => reduction_mod_max_ideal (v i), z⟩, Equiv.refl ι, ?_, fun i => ⟨rfl, rfl⟩⟩
  exact
    { ext := group_morphism_eq_of_hom_eq
      inj := hinj
      cast_zmod_add := fun i f f' hf hf' => residue_map_add_valuation_residue_field_approximation (v i) hf hf'
      cast_zmod_mul := fun i f f' hf hf' => residue_map_mul_valuation_residue_field_approximation (v i) hf hf'
      extend_valuation_algebra_map := fun i c => residue_map_on_valuation_subring (v i) (alg_to_valuation_subring b hb (v i) (group_morphism_eq_of_hom_eq i) c)
      extend_valuation_zero := fun i f hf => residue_map_eq_zero_iff_val_lt_one (v i) hf
      reduced_surjective := fun i y => residue_map_surjective_valuation_residue_field_approximation (v i) y
      frame := fun i => ⟨integral_implies_val_le_one_valuation_residue_field_approximation (v i) (hg i), rfl⟩ }

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
