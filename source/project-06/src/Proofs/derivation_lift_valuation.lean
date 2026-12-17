module
public import Proofs.wronskian_valuation_extension
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry NumberField Module IsLocalRing bounded_height_framework.V.extended_scheme_height_properties smooth_proper_scheme_over_field

namespace main_theorem_full

private theorem lift_derivation_along_injective_ring_map {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem derivation_list_commutes_with_ring_map {S S' A K ι : Type} [CommRing S] [CommRing S'] [CommRing A]
    [CommRing K] [Algebra S A] [Algebra S' K] (ρ : A →+* K) (δ' : ι → Derivation S A A)
    (δ : ι → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (L : List ι) (h : A) :
    ρ (iterated_derivation δ' L h) = iterated_derivation δ L (ρ h) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [iterated_derivation, List.foldr_cons] at ih ⊢
    rw [hδ, ih]

private theorem derivation_fin_commutes_with_ring_map {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (wronskian_determinant_valuation_wronskian_derivation_main δ' u) = wronskian_determinant_valuation_wronskian_derivation_main δ fun i => ρ (u i) := by
  unfold wronskian_determinant_valuation_wronskian_derivation_main
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem valuation_monotone_on_subring {K : Type} [Field K] {O' O : ValuationSubring K}
    (hle : O' ≤ O) {f : K} (hf : 1 ≤ O'.valuation f) : 1 ≤ O.valuation f := by
  by_contra hlt
  push Not at hlt
  have hf' : f ∈ O'.nonunits :=
    ValuationSubring.nonunits_le_nonunits.2 hle ((ValuationSubring.mem_nonunits_iff _).2 hlt)
  exact not_le.2 ((ValuationSubring.mem_nonunits_iff _).1 hf') hf

private theorem algebraMap_into_valuation_subring {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, hpc⟩ := (Algebra.IsIntegral.isIntegral c : IsIntegral ℚ c)
  let φ : ℚ →+* O := (Rat.castHom K).codRestrict O fun q => hO q
  have hint : IsIntegral O (algebraMap k K c) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap O K).comp φ = (algebraMap k K).comp (algebraMap ℚ k) :=
      Subsingleton.elim _ _
    rw [h1, ← Polynomial.hom_eval₂, hpc, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
  rw [← hy]
  exact y.2

private theorem unit_times_adic_condition_preserved {A : Type} [CommRing A] [IsLocalRing A] {e h : A}
    (he : IsUnit e) (hh : formally_smooth_adic_condition h) : formally_smooth_adic_condition (e * h) := by
  obtain ⟨R, _, _, _, _, hfl, aeval_homogeneous_scaling_span_integrality_transcendence, hm, r, z, hz, ha⟩ := hh
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, hfl, aeval_homogeneous_scaling_span_integrality_transcendence, hm, r, z, hz,
    ?_⟩
  rw [map_mul, map_mul]
  exact (associated_unit_mul_left _ _ ((he.map _).map _)).trans ha

end main_theorem_full

open main_theorem_full

theorem main_theorem_proved : main_theorem_full := by
  unfold main_theorem_full derivation_basis_and_valuation_bound
  intro h_integrality_bounds h_decomp_5 h_phi_2 h_fourth_intro kahler_diff_rank weight_decomposition_proximity_2 k _ _ V U s t bool_prod_fin_succ2 D ω κ h O hU ht w_decomposition_arg hκ hD hh hO
  have h_valuation_le_one : ∀ c : k, algebraMap k V.K c ∈ O := algebraMap_into_valuation_subring O hO.1
  have h_formally_rational_3 : ∀ f, (∀ x ∈ U.1, is_function_field_element x f) → f ∈ O := by
    intro f hf
    have hf' := (ht f).1 hf
    clear hf
    induction hf' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hO.2 j
    | algebraMap r => exact h_valuation_le_one r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨x, hxU, h_contain, O', h_obtained_7, hdom⟩ := h_decomp_5 k V U O hU h_formally_rational_3
  obtain ⟨I, hli, hypothesis_name⟩ := h_phi_2 k V U s t x ht hxU
  obtain ⟨p, h_obtain_3, h_third_3⟩ := h_fourth_intro k V x h_contain
  obtain ⟨hx0, x_in_d, h_remainder_12⟩ := hD x h_contain
  set ρ := algebraMap (V.X.presheaf.stalk x) V.K with h_rho_def_2
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x) V.K
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq (kahler_diff_rank k V)
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat (kahler_diff_rank k V)
  have h_deformation : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (t (I l))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli h_deformation.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (t (I l)) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  have hdt : ∀ i l, d l (t (I i)) = if i = l then 1 else 0 := by
    intro i l
    rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  have hdc : ∀ (c : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
      ∑ l, c l • KaehlerDifferential.D k V.K (t (I l)) → ∀ l, d l f = c l := by
    intro c f hf l
    rw [hd, hf]
    simp [← hb, Finsupp.single_apply]
  have hreg : ∀ l (a : V.X.presheaf.stalk x), ∃ a', ρ a' = d l (ρ a) := by
    intro l a
    obtain ⟨c, hc, hca⟩ := hypothesis_name (ρ a) ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (hc l : ∃ a', ρ a' = c l)
    exact ⟨a', by rw [ha', hdc c _ hca l]⟩
  choose d' hd' using fun l => lift_derivation_along_injective_ring_map ρ hρ (d l) (hreg l)
  have h_formally_rational_2 : ∀ j, ∃ a, ρ a = t j := fun j => (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun i => h_formally_rational_2 (I i)
  have h_directed : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt]
    split_ifs <;> simp
  have hunit : IsUnit (wronskian_determinant_valuation_wronskian_derivation_main d' p) := by
    choose e he hed using fun i => h_third_3 (t (I i)) (h_formally_rational_2 (I i))
    choose e' coroot_commutes_with_other_e using fun i l => (he i l : ∃ a, ρ a = e i l)
    have height_bound_bilinear : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt i j]
      simp only [hd]
      rw [hed i]
      simp
    have h_e_le_m_2 : ρ ((Matrix.of e').det * wronskian_determinant_valuation_wronskian_derivation_main d' p) = 1 := by
      unfold wronskian_determinant_valuation_wronskian_derivation_main
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← coroot_commutes_with_other_e] at height_bound_bilinear
      exact height_bound_bilinear i j
    have h1 := hρ (h_e_le_m_2.trans (map_one ρ).symm)
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨kernel_nonzero, ⟨e, he⟩, ⟨e', coroot_commutes_with_other_e⟩⟩ := hh x hxU
  obtain ⟨h_nonvanishing_4, div_ne_zero_pair⟩ := div_ne_zero_iff.1 kernel_nonzero
  have h_is_unit : IsUnit e := by
    refine IsUnit.of_mul_eq_one e' (hρ ?_)
    rw [map_mul, he, coroot_commutes_with_other_e, mul_inv_cancel₀ kernel_nonzero, map_one]
  have h_main_hyp : ρ (e * hx0) = h := by
    rw [map_mul, he, x_in_d, div_mul_cancel₀ _ div_ne_zero_pair]
  obtain ⟨u, hu, det_ratio_eq, complex_sign_to_zmod2⟩ := h_integrality_bounds (V.X.presheaf.stalk x) V.K ρ O' V.dim d' y p (e * hx0)
    hdom h_directed h_obtain_3 hunit (by rw [h_main_hyp]; exact h_nonvanishing_4) (unit_times_adic_condition_preserved h_is_unit h_remainder_12)
  have rho_wronskian_comm : ρ (wronskian_determinant_valuation_wronskian_derivation_main d' u) = wronskian_determinant_valuation_wronskian_derivation_main d fun i => ρ (u i) := derivation_fin_commutes_with_ring_map ρ d' d hd' u
  refine ⟨I, d, fun i => ρ (u i), hdt, ?_, ?_, ?_⟩
  ·
    obtain ⟨_, -, kappa_bound⟩ := hκ x hxU
    have group_convolution_form : has_exterior_form x (κ⁻¹ • ω) :=
      (w_decomposition_arg.2 x κ⁻¹).2 (by rw [inv_mul_eq_div, ← inv_div]; exact kappa_bound)
    obtain ⟨T, c, z, hc, hz, convolution_form_tail⟩ := group_convolution_form
    choose c' hc' using fun a => (hc a : ∃ a', ρ a' = c a)
    choose z' hz' using fun a i => (hz a i : ∃ a', ρ a' = z a i)
    have hgen : ∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (ρ a) =
          ∑ i, ρ (c i) • KaehlerDifferential.D k V.K (ρ (y i)) := by
      intro a
      obtain ⟨c, hc, hca⟩ := hypothesis_name (ρ a) ⟨a, rfl⟩
      choose c' hc' using fun l => (hc l : ∃ a', ρ a' = c l)
      simp only [← hc'] at hca
      exact ⟨c', by simp only [hy]; exact hca⟩
    obtain ⟨s0, hs0⟩ := weight_decomposition_proximity_2 k V.K (V.X.presheaf.stalk x) V.dim y hgen T c' z'
    refine ⟨ρ s0, h_obtained_7 (hdom.1 s0), ?_⟩
    rw [← h_rho_def_2] at hs0
    simp only [hy] at hs0
    rw [convolution_form_tail]
    have h_z_eq_2 : ∀ a, z a = fun i => ρ (z' a i) := fun a => funext fun i => (hz' a i).symm
    simp only [← hc', h_z_eq_2, max_minors_matrix, Function.comp_apply]
    exact hs0
  · intro i
    rcases hu i with ⟨l, hl⟩ | ⟨L, hL, hl⟩
    · exact Or.inl ⟨I l, by change ρ (u i) = _; rw [hl, hy]⟩
    · exact Or.inr ⟨L, hL, by change ρ (u i) = _; rw [hl, derivation_list_commutes_with_ring_map ρ d' d hd', h_main_hyp]⟩
  · apply valuation_monotone_on_subring h_obtained_7
    rw [rho_wronskian_comm] at det_ratio_eq complex_sign_to_zmod2
    rw [h_main_hyp] at complex_sign_to_zmod2
    have hu0 : ∀ i, ρ (u i) ≠ 0 := by
      intro i h0
      apply det_ratio_eq
      unfold wronskian_determinant_valuation_wronskian_derivation_main
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hP : ∏ i, O'.valuation (ρ (u i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hu0 i
    rw [map_div₀, map_mul, map_prod]
    calc (1 : O'.ValueGroup) = (∏ i, O'.valuation (ρ (u i))) * (∏ i, O'.valuation (ρ (u i)))⁻¹ :=
          (mul_inv_cancel₀ hP).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
end bounded_height_framework.distance_completeness
