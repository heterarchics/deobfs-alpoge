import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

section
open Polynomial

theorem monic_polynomial_divisibility {V K K' : Type} [CommRing V] [IsDomain V] [Field K] [Field K']
    (s : V →+* K) (hs : Function.Injective s) (hV : V[X]) (hm : hV.Monic) (hK : K[X])
    (contrapositive_vanishing_witt_vector : hV.map s = hK) (i : AdjoinRoot hK ≃+* K') (g : V[X])
    (hg : g.eval₂ ((i : AdjoinRoot hK →+* K').comp ((AdjoinRoot.of hK).comp s))
      (i (AdjoinRoot.root hK)) = 0) : hV ∣ g := by
  have key : ∀ r : V[X], r.eval₂ ((i : AdjoinRoot hK →+* K').comp ((AdjoinRoot.of hK).comp s))
      (i (AdjoinRoot.root hK)) = i (AdjoinRoot.mk hK (r.map s)) := by
    intro r
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ r ((algebraMap K (AdjoinRoot hK)).comp s)
      (i : AdjoinRoot hK →+* K') (AdjoinRoot.root hK)).symm
  have homogeneous_component_id : i (AdjoinRoot.mk hK (hV.map s)) = 0 := by
    rw [contrapositive_vanishing_witt_vector, AdjoinRoot.mk_self, map_zero]
  have hr : i (AdjoinRoot.mk hK ((g %ₘ hV).map s)) = 0 := by
    rw [← key]
    have h2 := Polynomial.modByMonic_add_div g hV
    have h3 : g %ₘ hV = g - hV * (g /ₘ hV) := eq_sub_of_add_eq h2
    rw [h3, Polynomial.eval₂_sub, Polynomial.eval₂_mul, hg, key hV, homogeneous_component_id, zero_mul, sub_zero]
  have hdvd : hK ∣ (g %ₘ hV).map s := by
    rw [← AdjoinRoot.mk_eq_zero]
    exact (map_eq_zero_iff i i.injective).mp hr
  have hlt : ((g %ₘ hV).map s).degree < hK.degree := by
    rw [← contrapositive_vanishing_witt_vector, Polynomial.degree_map_eq_of_injective hs, Polynomial.degree_map_eq_of_injective hs]
    exact Polynomial.degree_modByMonic_lt g hm
  have h0 : g %ₘ hV = 0 := by
    have := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt
    exact (Polynomial.map_eq_zero_iff hs).mp this
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hm).mp h0

theorem algebraic_element_in_image_field_extension_valuation (hC : valuation_ring_homomorphism_property) (hE : valuation_subring_uniqueness_from_adjoin_root) (M : auxiliary_polynomial_system_height_bound_transcendence)
    (Γ : matrix_filtration_data M) (x : Γ.L) (hx : IsAlgebraic M.residue_field_field_extension_valuation x) : ∃ c : M.residue_field_field_extension_valuation, algebraMap M.residue_field_field_extension_valuation Γ.L c = x := by
  by_contra kernel_nonzero
  simp only [not_exists] at kernel_nonzero
  have hint : IsIntegral M.residue_field_field_extension_valuation x := hx.isIntegral
  have hirr : Irreducible (minpoly M.residue_field_field_extension_valuation x) := minpoly.irreducible hint
  have h_nat_degree_bound_3 : (minpoly M.residue_field_field_extension_valuation x).Monic := minpoly.monic hint
  have hsep : (minpoly M.residue_field_field_extension_valuation x).Separable := PerfectField.separable_of_irreducible hirr
  have total_coeff_degree : 2 ≤ (minpoly M.residue_field_field_extension_valuation x).natDegree := by
    have h1 : (minpoly M.residue_field_field_extension_valuation x).natDegree ≠ 1 := fun h => by
      obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
      exact kernel_nonzero c hc
    have h0 : 0 < (minpoly M.residue_field_field_extension_valuation x).natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨h, hh, -, monic_proof⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2
      (Polynomial.map_surjective _ IsLocalRing.residue_surjective (minpoly M.residue_field_field_extension_valuation x))) h_nat_degree_bound_3
  obtain ⟨K', _, i, huniq⟩ := hE M Γ h monic_proof (by rw [hh]; exact hirr)
  have hcomp := (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_cover).1
  let s : Γ.V →+* M.K := Γ.V.subtype
  let β : M.O →+* Γ.V := (algebraMap M.O M.K).codRestrict Γ.V Γ.base
  have support_subset_s : s.comp β = algebraMap M.O M.K := RingHom.ext fun _ => rfl
  have h_rho_comp : Γ.ρ.comp β = (algebraMap M.residue_field_field_extension_valuation Γ.L).comp (IsLocalRing.residue M.O) :=
    RingHom.ext fun a => Γ.const a
  have h_finite_dim_sub : (h.map β).Monic := monic_proof.map β
  have contrapositive_vanishing_witt_vector : (h.map β).map s = h.map (algebraMap M.O M.K) := by rw [Polynomial.map_map, support_subset_s]
  have h_minpoly_map_eq : (h.map β).map Γ.ρ = (minpoly M.residue_field_field_extension_valuation x).map (algebraMap M.residue_field_field_extension_valuation Γ.L) := by
    rw [Polynomial.map_map, h_rho_comp, ← Polynomial.map_map, hh]
  let ev : Γ.V[X] →+* K' := Polynomial.eval₂RingHom
    ((i : AdjoinRoot (h.map (algebraMap M.O M.K)) →+* K').comp ((AdjoinRoot.of _).comp s))
    (i (AdjoinRoot.root _))
  have ker_divides : ∀ g ∈ RingHom.ker ev, h.map β ∣ g := fun g hg =>
    monic_polynomial_divisibility s Subtype.val_injective _ h_finite_dim_sub _ contrapositive_vanishing_witt_vector i g hg
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ v : Γ.V, ev (C v) = i (AdjoinRoot.of _ v.1) := fun v => by
    show Polynomial.eval₂ _ _ (C v) = _
    rw [Polynomial.eval₂_C]
    rfl
  have bounded_integral_power_and_root : ((minpoly M.residue_field_field_extension_valuation x).map (algebraMap M.residue_field_field_extension_valuation Γ.L)).IsRoot x := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨q, hq⟩ : ∃ q,
      q = (minpoly M.residue_field_field_extension_valuation x).map (algebraMap M.residue_field_field_extension_valuation Γ.L) /ₘ (Polynomial.X - Polynomial.C x) :=
    ⟨_, rfl⟩
  have hpq : (Polynomial.X - Polynomial.C x) * q = (minpoly M.residue_field_field_extension_valuation x).map (algebraMap M.residue_field_field_extension_valuation Γ.L) := by
    rw [hq]; exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr bounded_integral_power_and_root
  have q_pair : q.eval x ≠ 0 := by
    have h0 : Polynomial.eval₂ (algebraMap M.residue_field_field_extension_valuation Γ.L) x (minpoly M.residue_field_field_extension_valuation x) = 0 := by
      rw [← Polynomial.aeval_def]; exact minpoly.aeval M.residue_field_field_extension_valuation x
    have h1 := hsep.eval₂_derivative_ne_zero (algebraMap M.residue_field_field_extension_valuation Γ.L) h0
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, ← hpq] at h1
    simpa [Polynomial.derivative_mul] using h1
  have hq_bound_2 : 1 ≤ q.natDegree := by
    rw [hq, Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C x),
      Polynomial.natDegree_map, Polynomial.natDegree_X_sub_C]
    omega
  let φ : Γ.V[X] →+* Γ.L[X] := Polynomial.mapRingHom Γ.ρ
  have phi_eq_f : ∀ v : Γ.V, Γ.ρ v = 0 → φ (C v) = 0 := fun v boolean_component_weight => by
    simp [φ, boolean_component_weight]
  have h_ker_factorization : ∀ g ∈ RingHom.ker ev, ∃ t, φ g = (minpoly M.residue_field_field_extension_valuation x).map (algebraMap M.residue_field_field_extension_valuation Γ.L) * t :=
    fun g hg => by
      obtain ⟨t, rfl⟩ := ker_divides g hg
      exact ⟨φ t, by rw [map_mul]; exact congrArg (· * φ t) h_minpoly_map_eq⟩
  let J₁ : Ideal Γ.V[X] := RingHom.ker ((Polynomial.evalRingHom x).comp φ)
  let J₂ : Ideal Γ.V[X] := Ideal.comap φ (Ideal.span {q})
  have hW : ∀ J : Ideal Γ.V[X], RingHom.ker ev ≤ J → (1 : Γ.V[X]) ∉ J →
      (∀ v : Γ.V, Γ.ρ v = 0 → C v ∈ J) → ∃ W : ValuationSubring K',
        (∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) ∧ ∀ g ∈ J, ev g ∈ W.nonunits := by
    intro J left_kernel_of_one_minus_eps h1 h_nonneg_prod_3
    have hI : Ideal.map ev.rangeRestrict J ≠ ⊤ := by
      intro htop
      apply h1
      have hc := Ideal.comap_map_of_surjective' ev.rangeRestrict ev.rangeRestrict_surjective J
      rw [htop, Ideal.comap_top, RingHom.ker_rangeRestrict, sup_eq_left.mpr left_kernel_of_one_minus_eps] at hc
      rw [← hc]
      exact Submodule.mem_top
    obtain ⟨W, h_intro_var_33, h_w_none_eq⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
    have hmem : ∀ g ∈ J, ev g ∈ W.nonunits := fun g hg =>
      h_w_none_eq ⟨ev.rangeRestrict g, Ideal.mem_map_of_mem _ hg, rfl⟩
    refine ⟨W, fun f => ⟨fun hf => ?_, fun hf => ?_⟩, hmem⟩
    · by_contra h_f_property
      have hn : f⁻¹ ∈ Γ.V.nonunits := Γ.V.inv_mem_nonunits_iff.mpr (Or.inr h_f_property)
      have hinv : f⁻¹ ∈ Γ.V := Γ.V.mem_of_valuation_le_one _ (Γ.V.mem_nonunits_iff.mp hn).le
      have h_delta_bound_4 : Γ.ρ ⟨f⁻¹, hinv⟩ = 0 := (hcomp _).mpr (Γ.V.mem_nonunits_iff.mp hn)
      have h2 := hmem _ (h_nonneg_prod_3 _ h_delta_bound_4)
      rw [homogeneous_form_eval_diophantine_approximation_main_2] at h2
      have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h0 => h_f_property (h0 ▸ Γ.V.zero_mem)
      have hmul : i (AdjoinRoot.of _ f) * i (AdjoinRoot.of _ f⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ rational_in_zmultiples_implies_zero, map_one, map_one]
      have hinv' : i (AdjoinRoot.of _ f⁻¹) = (i (AdjoinRoot.of _ f))⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [hinv', W.inv_mem_nonunits_iff] at h2
      rcases h2 with h2 | h2
      · rw [h2, zero_mul] at hmul
        exact zero_ne_one hmul
      · exact h2 hf
    · have h3 : ev (C ⟨f, hf⟩) ∈ W := h_intro_var_33 ⟨C ⟨f, hf⟩, rfl⟩
      rwa [homogeneous_form_eval_diophantine_approximation_main_2] at h3
  have hJ₁ : RingHom.ker ev ≤ J₁ := fun g hg => by
    obtain ⟨t, ht⟩ := h_ker_factorization g hg
    show Polynomial.eval x (φ g) = 0
    rw [ht, Polynomial.eval_mul, bounded_integral_power_and_root.eq_zero, zero_mul]
  have h_compat_3 : RingHom.ker ev ≤ J₂ := fun g hg => by
    obtain ⟨t, ht⟩ := h_ker_factorization g hg
    show φ g ∈ Ideal.span {q}
    rw [ht, Ideal.mem_span_singleton, ← hpq]
    exact ⟨(Polynomial.X - Polynomial.C x) * t, by ring⟩
  obtain ⟨b, hb⟩ := Polynomial.map_surjective Γ.ρ Γ.surjective_cover (C (q.eval x)⁻¹ * q)
  have hb₂ : b ∈ J₂ := by
    show φ b ∈ Ideal.span {q}
    rw [Ideal.mem_span_singleton]
    exact Dvd.intro_left _ hb.symm
  have hb₁ : 1 - b ∈ J₁ := by
    show Polynomial.eval x (φ (1 - b)) = 0
    rw [map_sub, map_one]
    show Polynomial.eval x (1 - b.map Γ.ρ) = 0
    rw [hb, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ q_pair, sub_self]
  obtain ⟨W₁, hW₁, hn₁⟩ := hW J₁ hJ₁ (by
    show Polynomial.eval x (φ 1) ≠ 0
    rw [map_one, Polynomial.eval_one]
    exact one_ne_zero) (fun v boolean_component_weight => by
      show Polynomial.eval x (φ (C v)) = 0
      rw [phi_eq_f v boolean_component_weight, Polynomial.eval_zero])
  obtain ⟨W₂, hW₂, hn₂⟩ := hW J₂ h_compat_3 (by
    show φ 1 ∉ Ideal.span {q}
    rw [map_one, Ideal.mem_span_singleton]
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hu)
    omega) (fun v boolean_component_weight => by
      show φ (C v) ∈ Ideal.span {q}
      rw [phi_eq_f v boolean_component_weight]
      exact Ideal.zero_mem _)
  obtain rfl := huniq W₁ W₂ hW₁ hW₂
  have hsum := W₁.nonunits.add_mem (hn₁ _ hb₁) (hn₂ _ hb₂)
  rw [← map_add, sub_add_cancel, map_one, ValuationSubring.mem_nonunits_iff, map_one] at hsum
  exact lt_irrefl _ hsum

end

theorem opaque_implication_chain_a_field_extension_valuation : prop_configuration_lattice_well_founded := by
  intro hC hG hE M Γ
  exact ⟨(hG M Γ).2.1, fun x hx => algebraic_element_in_image_field_extension_valuation hC hE M Γ x hx⟩

end bounded_height_framework.smooth_proper_integral_curve
