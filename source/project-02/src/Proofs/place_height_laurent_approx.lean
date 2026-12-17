import Proofs.bivariate_transcendence
import Proofs.genus_bound_instances
import Proofs.power_series_order

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.admissible_growth
open height_bound_conjectures_2 Module NumberField resolution_approximation_system.divisor_chart_data smooth_proper_integral_curve.extended_curve_data prop_chain_b_final_result
open LaurentSeries (derivative)
open scoped LaurentSeries

private theorem height_bound_with_place_contributions {F : Type} [Field F] [NumberField F] {g n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h c : ℝ} (hh : height_bound_property_height_bound_conjectures_3_3 g χ h) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hinf : ∀ (E : Type) [Field E] [Algebra F E] (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E),
      approximation_property_height_bound_conjectures_3 g χ (InfinitePlace.mk σ).1 ι μ →
        ‖σ (μ ^ m * algebraMap F E (a (InfinitePlace.mk (σ.comp (algebraMap F E)))))‖ ≤ c)
    (hfin : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : FinitePlace F) (w : FinitePlace E)
      (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → approximation_property_height_bound_conjectures_3 g χ w.1 ι μ →
        w (μ ^ m * algebraMap F E (a' v)) ≤ 1)
    (h_eta_theta : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤
      m * h + finrank ℚ F * Real.log c := by
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_measure_bound_6, hsum⟩ := hh
  obtain ⟨infinite_place_sum, r, hr, h_partition_bound⟩ := differential_operator_structure.valuation_ideal_quotient_finite F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤ w.mult * (Real.log c - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : approximation_property_height_bound_conjectures_3 g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf E w.embedding ι (μ w) hdisc
    rw [hσ, map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a (w.comap (algebraMap F E)))) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha _))
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤ -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin E (r w) w ι (ν w) (fun x => hr w x) hι
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a' (r w))) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha' _))
    have hb' : w (ν w) ^ m * w (algebraMap F E (a' (r w))) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := h_partition_bound a' h_eta_theta
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have h_sum_log : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ h_measure_bound_6 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have h_sum_log_2 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤
      Real.log c * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h_log_val := infinite_place_sum fun v => Real.log (v (a v))
  have total_coeff_degree : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have h_house_bound_m : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  rw [total_coeff_degree] at h_sum_log_2
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

theorem implies_hahn_series_laurent_diophantine_approximation : verification_structure_A → valuation_order_extension_property → lindelof_absolute_value_equivalence → valuation_characterization_via_embeddings → algebraic_embedding_coefficient_bound → global_height_bound_conjecture := by
  intro hK hE h_finrank_le_s h_weighted_homog_sum affine_ratio_map g n hg m M N hm
  have hG := hK.tomain_structure
  obtain ⟨c, -, hc⟩ := affine_ratio_map g m M N hg
  refine ⟨Real.log c, fun F₀ F _ _ _ _ _ P σ h hgen hh => ?_⟩
  obtain ⟨j₀, hj⟩ := (hG.valuation_subring_coatom_2 F₀ P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.pair_existence_statement_theorem F₀ P j₀ hj
  have := resolution_approximation_system.divisor_data.quotient_finite_dim_over_base hG.cells F₀ _ _ I hA h0
  obtain ⟨i, j, L, χ, -, hχ, hk⟩ := injective_lift_with_vanishing hG hE σ hj hI
  have sieve_nonzero_cond : differential_operator_structure.order_gap_property g (valuation_adjoin_subalgebra j) := by
    rw [L.ring, ← hgen]
    exact (seq_elem.alg_implication hG.cells differential_operator_structure.valuation_ideal_quotient_finite F₀ F _ 0 _ Fin.elim0 hA.2).1
  have weighted_indicator_product := approximation_bound_with_base_extension differential_operator_structure.valuation_ideal_quotient_finite L.ring hA.2.1 hk (hh.2 j₀ I (hgen ▸ hg) hj hI)
  rw [hgen] at weighted_indicator_product
  have computable_pred_finite_forall_computable_function_closure_5 : finite_place_bound_coefficient := seq_elem.finite_place_implication (differential_operator_structure.theorem_chain_1_holds integral_covering_and_lifting.coefficient_bundle.canonical_chain) differential_operator_structure.number_field_subalgebra_existence_subalgebra_extension_existence_3
    seq_elem.inverse_integral_elem seq_elem.clear
  rw [σ.divisor]
  have h_le_hi : purely_transcendental F σ.C.field := (hG.words' F σ.C).1
  obtain ⟨-, e, coroot_commutes_with_other_e⟩ := hG.valuation_local_props F σ.C
  have he : ∀ x, (e x).1.toSubring = stalk_image_subring x := fun x => (coroot_commutes_with_other_e x).1
  have hPx := hG.order_coeff_char F σ.C σ.x j L.above
  let Q : Fin n → ValuationSubring σ.C.field := fun i => (e (σ.y i).sequence_term).1
  have hPc : ∀ i, Over F (Q i) ∧ ∀ f (c : valuation_adjoin_subalgebra j), j f = c.1 →
      (Q i).valuation (f - algebraMap F σ.C.field (χ i c)) < 1 := fun i =>
    ⟨(e (σ.y i).sequence_term).2, fun f c hf => valuation_lt_one_from_condition e he _ (hχ i f c hf)⟩
  have intertwining_structured_decomposition_partition_3 := valuation_subring_membership_equiv e he (fun i => (σ.y i).sequence_term) m
  intro t s a s' a' ht hs hs' hfin
  have height_eq_one_when_in_ring := (hPx.1 t).1 ht
  obtain ⟨hw0, hw, hwc, hc0⟩ := derivative_power_order_one (F := F) height_eq_one_when_in_ring m
  have h_norm_sq_nonneg : Transcendental F t := by
    intro halg
    obtain ⟨b, rfl⟩ := h_le_hi.2 t halg
    have := sieve_nonzero_cond.1 _ ((valuation_adjoin_subalgebra j).algebraMap_mem b)
    rw [AlgHom.commutes] at height_eq_one_when_in_ring
    omega
  have h_main_bound := h_weighted_homog_sum F σ.C.field h_le_hi j t m ⟨t, height_eq_one_when_in_ring⟩ h_norm_sq_nonneg hm n χ Q hPc
  have h_result_40 := h_finrank_le_s F σ.C.field h_le_hi j t m ⟨t, height_eq_one_when_in_ring⟩ h_norm_sq_nonneg hm
  have key : ∀ (g : σ.C.field) (b : F), integral_element_at_point σ.x.sequence_term (g - algebraMap F _ b) →
      (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
    intro g b frame_derivative_formula
    obtain ⟨h1, h2⟩ := (hPx.2 g b).1 frame_derivative_formula
    rw [(product_order_zero_coeff hw0 hw h1).2, hwc, h2]
  have hle := height_bound_with_place_contributions (m := m) (c := c) weighted_indicator_product (fun v => a v * (j t).coeff 1 ^ m) (fun v => a' v * (j t).coeff 1 ^ m)
    (fun v => mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc0)) (fun v => mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc0))
    (fun E _ _ ρ ι μ hd => by
      rw [← key _ _ (hs _).1.2.1]
      exact hc F _ h_le_hi E j n χ ρ ι μ _ t height_eq_one_when_in_ring sieve_nonzero_cond hd ((h_main_bound _).2 ⟨_, rfl, (intertwining_structured_decomposition_partition_3 _).1 (hs _).1.1⟩) ((hs _).2 _ rfl))
    (fun E _ _ _ v w ι μ hvw hd => by
      rw [← key _ _ (hs' v).1.2.1]
      exact computable_pred_finite_forall_computable_function_closure_5 F E g n m _ χ v.1 w ι μ _ hg hm sieve_nonzero_cond hvw hd ((h_main_bound _).2 ⟨_, rfl, (intertwining_structured_decomposition_partition_3 _).1 (hs' v).1.1⟩)
        ((h_result_40 v.1 (s' v)).2 (hs' v).2))
    ((finite_set_finite_place_equiv hc0 m a').2 hfin)
  rw [product_formula_invariance hc0 m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle
  refine hle.trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F₀ F, Nat.cast_mul]
  ring

end bounded_height_framework.smooth_proper_integral_curve.admissible_growth
