import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_implication_4

open Polynomial

theorem subfield_closure_le_image {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ convex_closure R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem f_in_valuation_set {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ convex_closure R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem valuation_lt_one_iff_in_span_of_pi {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem valuation_unit_has_val_one {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem prime_spectrum_from_valuation {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem valuation_order_inv {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end main_implication_4

open main_implication_4 in
theorem main_implication_4 : implies_multi_hypothesis_a_field_extension_valuation_3 := by
  intro hB h_weighted_bound_6 k_subset_s h_ring hV h_comap_aeval all_evals_vanish hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, left_kernel_of_one_minus_eps, hfin, hunr⟩ := hW
  obtain ⟨h_weyl_norm, hoff, add_order_eq_n⟩ := hfoc
  have feasible_set_cond := hB.words' F P.C
  have hgen : transcendental_growth_condition F P.C.field P.C.genus_2 := feasible_set_cond.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have phi_bound : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at add_order_eq_n; exact lt_irrefl _ add_order_eq_n
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨pred_trace, -, pred_trace_result⟩ := h_weighted_bound_6 F P.C.field P.C.genus_2 j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.dual_basis_matrix (↥O) P.C.field φ phi_bound
  have homomorphism_lift_via_surjection := k_subset_s F P.C.field P.C.genus_2 w O j hO hgen ht V φ h_weyl_norm
  obtain ⟨hpr, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hB.valuative_lift (↥O) P.C.field φ G phi_bound
  have h_proper := hpr fun ψ h => (homomorphism_lift_via_surjection ψ h).2
  have h_tau_8 := aeval_homogeneous_scaling_span_integrality_transcendence fun ψ h => (homomorphism_lift_via_surjection ψ h).1
  obtain ⟨i, hpb, hgi⟩ := h_comap_aeval F P.C O φ G pred_trace
  obtain ⟨h_bound_51, -, homogeneous_scaling_identity, s, hs⟩ :=
    h_ring F P.C.field P.C.genus_2 w O j hO hgen ht V φ ⟨h_weyl_norm, hoff, add_order_eq_n⟩
  obtain ⟨prime_spec_base_iff, e, he⟩ := hB.valuation_local_props F P.C
  have term_gydzxv : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = stalk_image_subring y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => valuation_unit_has_val_one _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (convex_closure O (φ : P.C.field) ⧸ J) := by
    have h_g_d_c : Submodule.torsion O (convex_closure O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, left_kernel_of_one_minus_eps]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [left_kernel_of_one_minus_eps] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [term_gydzxv y Q hy] at h ⊢
      have h2 : ((a • b : convex_closure O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (convex_closure O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr h_g_d_c
    have : Module.Free O (convex_closure O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (convex_closure O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : convex_closure O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [valuation_order_inv j phi_bound]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, morphism_evaluation_at_points⟩ := hGE O P.C.field φ G J s phi_bound hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, h_tau_8, h_proper, hpb, hz, hzt, ?_⟩
  set K := P.C.field with h_k_def_2
  have hx : ∀ f, f ∈ (e P.x.sequence_term).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.sequence_term).1]; exact Iff.rfl)).symm
  have valuation_char : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have h_closed_bound := hB.main_hypotheses_bundle F K P.C.genus_2 j hgen ht
  have theta_diff_eq : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.sequence_term := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact h_closed_bound.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have cont_diff_at_two : ∀ y : P.C.X, y ≠ P.x.sequence_term → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (theta_diff_eq y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [morphism_evaluation_at_points]
  have hgp := all_evals_vanish F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, h_not_le_3, hyp⟩ | ⟨p, homogeneous_submodule_as_span, hyp⟩)
    · right
      obtain ⟨h_image_in_nhds, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (convex_closure O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := prime_spectrum_from_valuation _ _
          (fun f hf => subfield_closure_le_image _ (valuation_char y') (cont_diff_at_two y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ h_not_le_3
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [left_kernel_of_one_minus_eps]
        rintro Q ⟨y', hy', hQ⟩
        rw [term_gydzxv y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.sequence_term := fun h => P.off (h ▸ hy')
      have hφ' := cont_diff_at_two y' hne'
      have hfd := (hB.conjecture_main_props F K prime_spec_base_iff).1 φ pred_trace
      obtain ⟨-, h_closure_3, hden, -, -⟩ := hB.closure F K φ pred_trace hfd
      have is_dedekind_domain : IsDedekindDomain (convex_closure F (φ : K)).toSubring := h_closure_3
      have h_intro_44 : IsFractionRing (convex_closure F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have hermitian_matrix_eq : c ∈ convex_closure F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, hermitian_matrix_eq⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have h_subring_bound_2 := (hB.valuation_props K (convex_closure F (φ : K)).toSubring is_dedekind_domain h_intro_44).2.2
      have h_w_bound_2 : ((convex_closure F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => subfield_closure_le_image _ (e y).2 h_image_in_nhds hf
      have h_convex_closure_subset : ((convex_closure F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => subfield_closure_le_image _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, height_eq_one_when_in_ring, htf⟩ := (h_subring_bound_2 (e y).1 h_w_bound_2).1 f hf
        obtain ⟨a, ha0, hat⟩ := homogeneous_scaling_identity t htA
        have a_ne_zero_2 : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [eval2_homogeneous_scaling_compatible_embedding_lifting, map_mul, hvc y _ a_ne_zero_2, one_mul, height_eq_one_when_in_ring] at h3
          exact lt_irrefl _ h3
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting, map_mul, hvc y' _ a_ne_zero_2, one_mul] at hnot
        have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; simp at height_eq_one_when_in_ring
        have h_t_in_component : t ∈ (e y').1 := h_convex_closure_subset htA
        have val_eq_one_x : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr h_t_in_component) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, val_eq_one_x, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact h_convex_closure_subset htf
      have edge_ne_top : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have term_agszgt : (e y).1 ≠ ⊤ := fun h => edge_ne_top (top_le_iff.mp (h ▸ hle))
      have co_intertwining := ((h_subring_bound_2 (e y).1 h_w_bound_2).2 term_agszgt).2
      have h_w_prime_times_w : (e y).1 = (e y').1 := by
        by_contra hneq
        exact edge_ne_top (co_intertwining.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext h_w_prime_times_w)]
      exact hy'
    · left
      obtain ⟨h_image_in_nhds, hpW⟩ := (hgp.2 p).mp hyp
      by_contra kernel_nonzero
      have hb : (φ : K)⁻¹ ∈ convex_closure O (φ : K)⁻¹ := f_in_valuation_set _
      have h1 := (hpW ⟨_, hb⟩).mp (homogeneous_submodule_as_span (hs0 ⟨_, hb⟩ rfl))
      rw [valuation_lt_one_iff_in_span_of_pi _ (inv_ne_zero phi_bound), inv_inv] at h1
      exact h1 (cont_diff_at_two y kernel_nonzero)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.sequence_term).1 := by
        rw [hx, valuation_order_inv j phi_bound]; omega
      obtain ⟨p, hp⟩ := prime_spectrum_from_valuation _ _ (fun f hf => subfield_closure_le_image _ (valuation_char _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases corollary_Q : (b : K) = 0
      · rw [corollary_Q, map_zero]; exact zero_lt_one
      rw [valuation_lt_one_iff_in_span_of_pi _ corollary_Q, hx, valuation_order_inv j corollary_Q, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h_j_eq_comp : j b ≠ 0 := (map_ne_zero j).mpr corollary_Q
        apply h_j_eq_comp
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have kernel_nonzero : y ≠ P.x.sequence_term := fun h => P.off (h ▸ hy)
      have h_image_in_nhds := cont_diff_at_two y kernel_nonzero
      obtain ⟨p, hp⟩ := prime_spectrum_from_valuation _ _ (fun f hf => subfield_closure_le_image _ (valuation_char y) h_image_in_nhds hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨h_image_in_nhds, hp⟩⟩
      intro f hf
      rw [hp]
      exact (left_kernel_of_one_minus_eps f).mp hf _ ⟨y, hy, (he y).1⟩


end bounded_height_framework.smooth_proper_integral_curve
