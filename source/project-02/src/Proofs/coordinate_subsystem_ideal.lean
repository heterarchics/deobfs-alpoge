import Proofs.valuation_wronskian_implications


noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.schneider_transcendence_height.coordinate_subsystem_ideal_vanishing

theorem aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {H : MvPolynomial σ R} {d : ℕ} (hH : H.IsHomogeneous d) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) H = c ^ d * aeval v H := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hH (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def trivial_valuation_data (Y : auxiliary_polynomial_system_height_bound_transcendence k K) : delta_structure Y where
  count := 0
  size := 0
  eqn := fun j => j.elim0
  deg := fun j => j.elim0
  level := 1
  weight := fun j => j.elim0
  system_positive_at_index := one_pos
  homogeneous := fun j => j.elim0
  proper := fun j => j.elim0

theorem unit_normalization_kahler_differential (O : ValuationSubring K) {z : K} (hz : z ∈ O) :
    ∃ u : K, O.valuation u = 1 ∧ KaehlerDifferential.D k K u = KaehlerDifferential.D k K z := by
  by_cases h : O.valuation z = 1
  · exact ⟨z, h, rfl⟩
  · refine ⟨1 + z, O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff z).2 hz) h), ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem trivial_datum_satisfies_condition (Y : auxiliary_polynomial_system_height_bound_transcendence k K) (O : ValuationSubring K) {p m : ℕ}
    {ω : tensor_exterior_power k K p m} (h : is_expressible_over_set k p m (O : Set K) ω) : (trivial_valuation_data Y).is_integral_over_adjoin O ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := h
  choose u hu hD using fun a e i => unit_normalization_kahler_differential (k := k) O (hz a e i)
  have hu0 : ∀ a, ∏ e, ∏ i, u a e i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => by
      intro h0; simpa [h0] using hu a e i
  have hw : ∀ a e, kaehler_differential_wedge k p (u a e) = kaehler_differential_wedge k p (z a e) := fun a e => by
    simp only [kaehler_differential_wedge, hD]
  refine ⟨t, fun a => c a * ∏ e, ∏ i, u a e i, u, fun _ _ _ => none, fun a e i => hu a e i, fun a => ?_, ?_⟩
  · have hmem : c a * ∏ e, ∏ i, u a e i ∈ O := mul_mem (hc a) (prod_mem fun e _ =>
      prod_mem fun i _ => (O.valuation_le_one_iff _).1 (hu a e i).le)
    simpa [trivial_valuation_data] using (O.valuation_le_one_iff _).2 hmem
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hu0 a)]
    simp only [hw]

section proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] (V : projective_scheme_data k)

theorem aeval_X_eq_coeff (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.mv_polynomial_var_image P = algebraMap _ V.homogeneous_fraction_ring (Ideal.Quotient.mk V.ideal P) := by
  have h : (aeval V.mv_polynomial_var_image : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.homogeneous_fraction_ring) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.homogeneous_fraction_ring).comp
        (Ideal.Quotient.mkₐ k V.ideal) :=
    algHom_ext fun i => by simp [projective_scheme_data.mv_polynomial_var_image]
  exact congrArg (· P) h

theorem aeval_vanishes_iff_ideal_membership (P : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.mv_polynomial_var_image P = 0 ↔ P ∈ V.ideal := by
  rw [aeval_X_eq_coeff, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem variable_vanishes_iff_in_ideal (i : Fin (V.M + 1)) : V.mv_polynomial_var_image i = 0 ↔ X i ∈ V.ideal := by
  rw [← aeval_vanishes_iff_ideal_membership, aeval_X]

theorem core_extension_existence : ∃ (Y : auxiliary_polynomial_system_height_bound_transcendence k V.adjoin_y_gamma) (ι : Fin (Y.M + 1) → Fin (V.M + 1)),
    (∀ j, (Y.x j : V.homogeneous_fraction_ring) = V.mv_polynomial_var_image (ι j) / V.mv_polynomial_var_image (ι 0)) ∧ (∀ j, X (ι j) ∉ V.ideal) ∧
      ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := by
  classical
  obtain ⟨b, hb⟩ := V.relevant
  let S := {i : Fin (V.M + 1) // X i ∉ V.ideal}
  have hcard : Fintype.card S = Fintype.card S - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨b, hb⟩⟩)).symm
  let e : Fin (Fintype.card S - 1 + 1) ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let ι : Fin (Fintype.card S - 1 + 1) → Fin (V.M + 1) := fun j => (e j).1
  have hι : ∀ j, X (ι j) ∉ V.ideal := fun j => (e j).2
  have hsurj : ∀ i, X i ∉ V.ideal → ∃ j, ι j = i := fun i hi => ⟨e.symm ⟨i, hi⟩, by simp [ι]⟩
  have hc : ∀ j, V.mv_polynomial_var_image (ι j) ≠ 0 := fun j => (variable_vanishes_iff_in_ideal V _).not.2 (hι j)
  have hmem : ∀ j, V.mv_polynomial_var_image (ι j) / V.mv_polynomial_var_image (ι 0) ∈ V.adjoin_y_gamma := fun j =>
    IntermediateField.subset_adjoin _ _ ⟨ι j, ι 0, hι 0, rfl⟩
  let x : Fin (Fintype.card S - 1 + 1) → V.adjoin_y_gamma := fun j => ⟨_, hmem j⟩
  refine ⟨{ M := Fintype.card S - 1, x := x, x_zero := ?_, x_ne := ?_, adjoin_eq_top_4 := ?_ }, ι,
    fun j => rfl, hι, hsurj⟩
  · exact Subtype.ext (div_self (hc 0))
  · intro j h
    exact div_ne_zero (hc j) (hc 0) (congrArg Subtype.val h)
  · rw [eq_top_iff]
    rintro y -
    have hle : V.adjoin_y_gamma ≤ IntermediateField.adjoin k (V.adjoin_y_gamma.val '' Set.range x) := by
      change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.mv_polynomial_var_image i / V.mv_polynomial_var_image j} ≤ _
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, j, hj, rfl⟩
      by_cases hi : X i ∈ V.ideal
      · rw [(variable_vanishes_iff_in_ideal V i).2 hi, zero_div]
        exact zero_mem _
      · obtain ⟨a, rfl⟩ := hsurj i hi
        obtain ⟨a', rfl⟩ := hsurj j hj
        have h : V.mv_polynomial_var_image (ι a) / V.mv_polynomial_var_image (ι a') = (x a : V.homogeneous_fraction_ring) / x a' := by
          simp only [x, div_div_div_cancel_right₀ (hc 0)]
        rw [h]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨x a, ⟨a, rfl⟩, rfl⟩)
          (IntermediateField.subset_adjoin _ _ ⟨x a', ⟨a', rfl⟩, rfl⟩)
    have hy : (y : V.homogeneous_fraction_ring) ∈ (IntermediateField.adjoin k (Set.range x)).map V.adjoin_y_gamma.val := by
      rw [IntermediateField.adjoin_map]
      exact hle y.2
    obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
    rwa [show z = y from Subtype.ext hzy] at hz

theorem aeval_vanishes_iff_rename_in_ideal (Y : auxiliary_polynomial_system_height_bound_transcendence k V.adjoin_y_gamma) (ι : Fin (Y.M + 1) → Fin (V.M + 1))
    (hx : ∀ j, (Y.x j : V.homogeneous_fraction_ring) = V.mv_polynomial_var_image (ι j) / V.mv_polynomial_var_image (ι 0)) (hc : V.mv_polynomial_var_image (ι 0) ≠ 0)
    {H : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ} (hH : H.IsHomogeneous d) :
    aeval Y.x H = 0 ↔ rename ι H ∈ V.ideal := by
  have h : ((aeval Y.x H : V.adjoin_y_gamma) : V.homogeneous_fraction_ring) =
      (V.mv_polynomial_var_image (ι 0))⁻¹ ^ d * aeval V.mv_polynomial_var_image (rename ι H) := by
    have h2 : (fun i => V.adjoin_y_gamma.val (Y.x i)) = fun i => (V.mv_polynomial_var_image (ι 0))⁻¹ * V.mv_polynomial_var_image (ι i) :=
      funext fun i => by
        change (Y.x i : V.homogeneous_fraction_ring) = _
        rw [hx, div_eq_inv_mul]
    calc ((aeval Y.x H : V.adjoin_y_gamma) : V.homogeneous_fraction_ring) = V.adjoin_y_gamma.val (aeval Y.x H) := rfl
      _ = aeval (fun i => V.adjoin_y_gamma.val (Y.x i)) H := comp_aeval_apply _ _ _
      _ = aeval (fun i => (V.mv_polynomial_var_image (ι 0))⁻¹ * V.mv_polynomial_var_image (ι i)) H := by rw [h2]
      _ = (V.mv_polynomial_var_image (ι 0))⁻¹ ^ d * aeval (V.mv_polynomial_var_image ∘ ι) H := aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hH _ _
      _ = _ := by rw [aeval_rename]
  rw [← aeval_vanishes_iff_ideal_membership, ← ZeroMemClass.coe_eq_zero, h]
  simp [hc]

end proper_integral_group_object_etale_derivations_galois_spectrum

end bounded_height_framework.schneider_transcendence_height.coordinate_subsystem_ideal_vanishing

namespace bounded_height_framework.schneider_transcendence_height

open coordinate_subsystem_ideal_vanishing in
theorem main_result_232 : implies_schneider_transcendence_height_4 := by
  intro h_index_3 k _ _ V F _ _ _ h_second_component_17 hspec
  apply h_second_component_17
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := core_extension_existence V
  have hc : V.mv_polynomial_var_image (ι 0) ≠ 0 := (variable_vanishes_iff_in_ideal V _).not.2 (hι 0)
  have last_component_3 : (trivial_valuation_data Y).delta_solution_property m τ f :=
    ⟨hp, hind, fun i O hO => trivial_datum_satisfies_condition Y O (hreg i O hO)⟩
  obtain ⟨G, g, hG, scaled_denominator_result, h_g_exists_2⟩ := h_index_3 k V.adjoin_y_gamma Y (trivial_valuation_data Y) p m τ f last_component_3 F ∅
  refine ⟨rename ι G, g, hG.rename_isHomogeneous,
    fun hmem => scaled_denominator_result ((aeval_vanishes_iff_rename_in_ideal V Y ι hx hc hG).2 hmem), fun y hy => ?_⟩
  have existence_special_eigenvector : is_special_point_height_valuation_transfer Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun H e hH h_remaining_21 => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_not_in_ideal_3 : X i ∉ V.ideal := fun h_not_in_ideal_3 => hi (by simpa using hy.2 _ h_not_in_ideal_3)
      obtain ⟨j, rfl⟩ := hsurj i h_not_in_ideal_3
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((aeval_vanishes_iff_rename_in_ideal V Y ι hx hc hH).1 h_remaining_21)
  have h := h_g_exists_2 (y ∘ ι) existence_special_eigenvector fun w ⟨j, _⟩ => j.elim0
  rwa [← aeval_rename] at h

end bounded_height_framework.schneider_transcendence_height
