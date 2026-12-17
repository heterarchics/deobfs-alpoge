import Mathlib
import Proofs.ae_level_set_membership
import Proofs.volume_bound_estimate

set_option autoImplicit false

namespace approximation_growth_bounds.smooth_fiber_analysis

open bounded_height_finiteness.K bounded_height_finiteness.K.smoothness_algebra bounded_height_finiteness.K.bounded_function_algebra bounded_height_finiteness.K.approximation_transfer_2 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ kappa_witness μ ι : Type} [Fintype κ] [Fintype kappa_witness] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : matrix_inverse_data X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem volume_bound_measure [DecidableEq kappa_witness] (hB : IsOpen B) (hd : finrank ℝ X = finrank ℝ (kappa_witness ⊕ μ → ℝ)) {g : (μ → ℝ) → kappa_witness → ℝ}
    (hg : Continuous g) (S : Finset kappa_witness) {b : ℕ → ℕ} (graded_alg_hom_iterated : Monotone b) (hC : equidistribution_structure C M ξ) (hb : uniform_zero_bound C b)
    (h : triple_complementary_flag C M ξ l B ψ K) (h2 : 2 ≤ M) (hM : finrank ℝ X ≤ M) {H : X → kappa_witness → ℝ} (hH : ∀ i, hermitian_complex_structure C M fun x => H x i)
    (s : kappa_witness → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim (S.piecewise (g n) s) n ∈ n_fibering_set C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b ((4 * finrank ℝ X + 4) ^ S.card * M) : ℕ) := by
  classical
  induction S using Finset.induction_on generalizing C M b H s with
  | empty =>
    simpa only [Finset.piecewise_empty, Finset.card_empty, pow_zero, one_mul] using
      volume_bound_estimate hC.smooth (approx_rate_to_order hC.smooth hb M hM) h hB hd hH s
  | insert a S ha ih =>
  obtain ⟨m, m1, double_poly_map⟩ := h.proper_subgroup_existence
  have cH := vector_bounded_implies_contdiff hC.smooth (smooth_family_from_pointwise hH)
  have c1 := cont_diff_sum_elim cH h.cd
  have hd' : finrank ℝ X = finrank ℝ ((kappa_witness → ℝ) × (μ → ℝ)) := by simp [hd]
  obtain ⟨J, delta_x_expansion_sum, delta_eq_difference⟩ := ((threshold_at_least_one_lift_frame_transfer X C).2.2.1 _ (M + M) (fun x => ((fderiv ℝ H x).prod
    ((m x).comp (fderiv ℝ l x))).comp (ξ x)) fun e => pair_vector_smoothness (deriv_composition_smoothness threshold_at_least_one_lift_frame_transfer hC (smooth_family_from_pointwise hH) e)
      (vector_smoothness_degree_monotone (double_poly_map e) (M.le_add_right M))).1 hd'.symm
  have S_maps_basis_into_U : (C.unit_avoidance_subset J).U = structure_morphism C.U fun x => Sum.elim (H x) (l x) := Set.ext fun x => and_congr_right fun hx => by
    have e := fderiv_sum_elim ((cH.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
      ((h.cd.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
    rw [delta_eq_difference, ContinuousLinearMap.coe_comp', Bijective.of_comp_iff _ (hC.bij x hx)]
    refine ⟨fun u ζ η v => u.1 ?_, fun u => injective_linear_equiv_bijective hd' fun ζ η v => u ?_⟩
    · rw [e, e, Sum.elim_eq_iff] at v
      exact Prod.ext v.1 (congrArg (m x) v.2)
    · rw [e, e]
      exact congrArg₂ Sum.elim (congrArg Prod.fst v) (m1 x hx (congrArg Prod.snd v))
  have hN := taylor_shift_preserves_approximation hC delta_x_expansion_sum
  have le : M ≤ M + finrank ℝ X * (M + M) + 2 := by omega
  obtain ⟨ρ, p1, -, p2⟩ := hN.coannihilator_map_to_series
  have bounded_implies_contdiff_2 := bounded_implies_contdiff hN.smooth p1
  have hL := S_maps_basis_into_U ▸ immersion_set_is_measurable hd hC.smooth.1 c1
  have h_apply_11 : ∀ i, hermitian_complex_structure (C.unit_avoidance_subset J) (M + finrank ℝ X * (M + M) + 2) fun x => update (H x) a (ρ x) i := fun i => by
    by_cases e : i = a
    · simpa only [e, update_self] using p1
    · simpa only [update_of_ne e] using (scalar_mult_preserves_smoothness J (hH i)).mono le
  have cl := h.cd.mono (show (C.unit_avoidance_subset J).U ⊆ C.U from fun _ h => h.1)
  have matrix_map_subtype : Continuous fun n => Sum.elim ((insert a S).piecewise (g n) s) n := continuous_pi (by
    rintro (i | i)
    · simp only [Sum.elim_inl, Finset.piecewise]
      split_ifs <;> fun_prop
    · exact continuous_apply i)
  let G : ℕ → Set (μ → ℝ) := fun k => B ∩ (fun n => Sum.elim ((insert a S).piecewise (g n) s) n) ⁻¹'
    n_fibering_set ((C.unit_avoidance_subset J).U ∩ ρ ⁻¹' Iio k) (fun x => Sum.elim (H x) (l x)) N
  have mG : Monotone G := fun k k' u n ⟨v, Z, integer_matrix_one, total_scale⟩ => ⟨v, Z, integer_matrix_one, fun x hx => ⟨⟨⟨(total_scale x hx).1.1.1,
    preimage_mono (Iio_subset_Iio (Nat.cast_le.2 u)) (total_scale x hx).1.1.2⟩, (total_scale x hx).1.2⟩, (total_scale x hx).2⟩⟩
  refine (mul_le_mul_right (measure_mono (t := ⋃ k, G k) fun n hn => ?_) _).trans ?_
  · obtain ⟨v, Z, integer_matrix_one, total_scale⟩ := hn
    obtain ⟨c, hc⟩ := (Z.finite_toSet.image ρ).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k, v, Z, integer_matrix_one, fun x hx => ⟨⟨⟨S_maps_basis_into_U.ge (total_scale x hx).1, (hc ⟨x, hx, rfl⟩).trans_lt hk⟩, (total_scale x hx).1.2⟩,
      (total_scale x hx).2⟩⟩
  rw [mG.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have h_coeff_bound_5 : IsOpen (G k) := hB.inter ((n_fibering_set_is_open hd (bounded_implies_contdiff_2.continuousOn.isOpen_inter_preimage hL.1 isOpen_Iio)
    (hL.2.1.mono inter_subset_left)).preimage matrix_map_subtype)
  obtain ⟨R, r1, r2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (k : ℝ) (k + 1)) (by simp)
    (ae_restrict_of_ae ((Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun n R => n ∈ G k → R ∈ Ioo (k : ℝ) (k + 1) →
      update (Sum.elim ((insert a S).piecewise (g n) s) n) (.inl a) R ∈ n_fibering_set (C.unit_avoidance_subset J).U
        (fun x => Sum.elim (update (H x) a (ρ x)) (l x)) N)
      ((h_coeff_bound_5.preimage continuous_fst).measurableSet.imp ((isOpen_Ioo.preimage continuous_snd).measurableSet.imp
        ((n_fibering_set_is_open hd hL.1 (cont_diff_sum_elim (vector_bounded_implies_contdiff hN.smooth (smooth_family_from_pointwise h_apply_11)) cl)).preimage
          ((matrix_map_subtype.comp continuous_fst).update _ continuous_snd)).measurableSet))).1
      (Eventually.of_forall fun n => eventually_imp_distrib_left.2 fun hn => by
        simpa only [Sum.update_elim_inl] using ae_level_set_membership hL bounded_implies_contdiff_2 p2 (.inl a) hn.2)))
  refine le_trans (mul_le_mul_right (measure_mono_ae (r2.mono fun n u hn => ?_)) _)
    ((ih (b := fun M' => b (M' + finrank ℝ X * (M + M) + 3)) (fun _ _ u => graded_alg_hom_iterated (by omega)) hN (real_reparam_preserves_growth_bound hC.smooth delta_x_expansion_sum hb)
      ⟨cl, ⟨m, fun x hx => m1 x hx.1, fun e φ => (scalar_mult_preserves_smoothness J (double_poly_map e φ)).mono le⟩, fun j => (scalar_mult_preserves_smoothness J (h.to_mvpolynomial j)).mono le,
        fun x hx => h.extract_witness_from_existential_bounded_field_degree_framework x hx.1⟩ (h2.trans le) (hM.trans le) h_apply_11 (update s a R)).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (graded_alg_hom_iterated ?_))))
  · have := u hn r1
    refine ⟨hn.1, ?_⟩
    rwa [Sum.update_elim_inl, Finset.piecewise_insert, update_idem, Finset.update_piecewise_of_notMem _ _ _ ha] at this
  · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have : 1 ≤ (4 * finrank ℝ X + 4) ^ S.card := Nat.one_le_pow _ _ (by omega)
    generalize (4 * finrank ℝ X + 4) ^ S.card = w at *
    calc _ ≤ w * (M + finrank ℝ X * (M + M) + 2) + w * (finrank ℝ X * (M + M) + 3) :=
          (add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ this) _)
      _ ≤ _ := (mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ (by nlinarith))

end approximation_growth_bounds.smooth_fiber_analysis
