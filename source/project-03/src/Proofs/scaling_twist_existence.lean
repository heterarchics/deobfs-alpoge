module
public import Proofs.diagram_isomorphism_measure

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

private theorem derivation_commutes_with_int_pow_two {B K : Type} [CommRing B] [Field K] [CharZero K] [Algebra B K]
    (D : Derivation B K K) (d : ℤ) (v : K) : D (2 ^ d * v) = 2 ^ d * D v := by
  simpa using map_ratCast_smul D K K ((2 : ℚ) ^ d) v

private theorem scale_at_zero_exponent {R K B : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}
    {F : geometric_data_bundle R K g} [CommRing B] [Algebra B K] (a : F.base_type) :
    F.scale ((ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a : normalized_weyl_element B F.coord) : K) =
      2 ^ (0 : ℤ) * ((ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a : normalized_weyl_element B F.coord) : K) := by
  simp [ratio_is_unit, F.scale_coord_eq]

private theorem scale_of_differentiated_coordinate {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    {g : ℕ} {F : geometric_data_bundle R K g} {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (hL : scale_power_two_conditions) {π : framed_variety_data F B}
    {𝒟 : base_changed_data_type F B T} (hs : π.canonical_base_change_spec 𝒟) (i : Fin g) {d : ℤ} {v : normalized_weyl_element B F.coord}
    (boolean_component_weight : F.scale v = 2 ^ d * (v : K)) :
    F.scale (𝒟.derivation_family i v : K) = 2 ^ (d + cyclic_index_weight F i) * (𝒟.derivation_family i v : K) := by
  obtain ⟨hm, hf⟩ := hL R K g F B π
  have hg : 1 ≤ g := i.pos
  have key : F.scale (algebraMap B K (π.action_2 i)) * F.scale (𝒟.derivation_family i v : K) =
      2 ^ (((F.degree_field + (g - 1) * F.natural_number_field : ℕ) : ℤ) + d) *
        (algebraMap B K (π.action_2 i) * 𝒟.derivation_family i v) := by
    rw [← map_mul, hs.2.2.2.2.2.2, hf, boolean_component_weight, derivation_commutes_with_int_pow_two, ← hs.2.2.2.2.2.2,
      zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  by_cases h0 : (i : ℕ) = 0
  · have hw : π.action_2 i = 1 := by simp [framed_variety_data.action_2, first_entry_indicator, h0]
    rw [hw, map_one, map_one, one_mul, one_mul] at key
    rw [key]
    simp only [cyclic_index_weight, h0, ↓reduceIte]
    congr 2
    push_cast [Nat.cast_sub hg]
    ring
  · have hw : π.action_2 i = π.graded_localization.minor π.base := by simp [framed_variety_data.action_2, first_entry_indicator, h0]
    have kernel_nonzero : algebraMap B K (π.action_2 i) ≠ 0 := hw ▸ (π.h_minor_is_unit.map _).ne_zero
    have hw' : algebraMap B K (π.action_2 i) = algebraMap R K (F.minor π.base) := by
      rw [hw, π.as_determinant, ← IsScalarTower.algebraMap_apply]
    rw [hw', hm] at key
    rw [hw'] at kernel_nonzero
    refine mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero (F.degree_field + g * F.natural_number_field) two_ne_zero) kernel_nonzero) ?_
    have e : ((F.degree_field + (g - 1) * F.natural_number_field :          ℕ) : ℤ) + d =
        ((F.degree_field + g * F.natural_number_field : ℕ) : ℤ) + (d        + cyclic_index_weight F i) := by
      simp only [cyclic_index_weight, h0, ↓reduceIte]
      push_cast [Nat.cast_sub hg]
      ring
    rw [key, e, zpow_add₀ two_ne_zero, zpow_natCast]
    ring

theorem scaling_implies_twist_existence_valuation_ring_division_transfer_3 : scaling_implies_twist_existence_valuation_ring_division_transfer_2 := by
  intro hL hT R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ Γ t σ hs hΓ hσ
  obtain ⟨γ, hγ⟩ := Γ.twist _ (Algebra.TensorProduct.includeRight (R := B) (A := T)).toRingHom
    (Units.map (algebraMap T (T ⊗[B] normalized_weyl_element B F.coord)).toMonoidHom t)
  have hγ' (d : ℤ) (v : normalized_weyl_element B F.coord) (boolean_component_weight : F.scale v = 2 ^ d * (v : K)) :
      γ v = ((t ^ d : Tˣ) : T) ⊗ₜ[B] v := by
    rw [hγ d v ((hΓ.2 d v).2 boolean_component_weight), ← map_zpow, Units.coe_map]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h_step : ((algebraMap T (T ⊗[B] normalized_weyl_element B F.coord)).comp σ).comp (algebraMap B T) =
      γ.comp (algebraMap B (normalized_weyl_element B F.coord)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => ?_)
    obtain ⟨D, c, hc, rfl⟩ := F.exists_sum r
    simp only [RingHom.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : ((algebraMap B (normalized_weyl_element B F.coord) (algebraMap R B (c d)) : normalized_weyl_element B F.coord) :
        K) = algebraMap R K (c d) := (IsScalarTower.algebraMap_apply R B K (c d)).symm
    rw [hσ d (c d) (hc d), hγ' d _ (by rw [hx, zpow_natCast]; exact hc d),
      Algebra.algebraMap_eq_smul_one (A := normalized_weyl_element B F.coord), tmul_smul,
      smul_tmul', Algebra.smul_def, zpow_natCast]
    simp [Algebra.TensorProduct.algebraMap_apply, mul_comm]
  obtain ⟨ψ, hψ⟩ := hT B T (normalized_weyl_element B F.coord) _
    ((algebraMap T _).comp σ) γ fun b => RingHom.congr_fun h_step b
  have homogeneous_scaling_identity (d : ℤ) (r : T) (v : normalized_weyl_element B F.coord) (boolean_component_weight : F.scale v = 2 ^ d * (v : K)) :
      ψ (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * σ r) ⊗ₜ v := by
    simp [hψ, hγ' d v boolean_component_weight, Algebra.TensorProduct.algebraMap_apply, mul_comm]
  have hu (u : (T ⊗[B] normalized_weyl_element B F.coord)ˣ) : ψ u = (Units.map ψ.toMonoidHom u : _) := rfl
  have hfix (a : F.base_type) : Units.map ψ.toMonoidHom (base_change_pole_unit F B T a) = base_change_pole_unit F B T a :=
    Units.ext <| by
      change ψ (1 ⊗ₜ[B] (ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a : normalized_weyl_element B F.coord)) = 1 ⊗ₜ[B] _
      rw [homogeneous_scaling_identity 0 1 _ (scale_at_zero_exponent a)]
      simp
  have halg (r : T) : ψ (algebraMap T _ r) = algebraMap T _ (σ r) := by
    simpa [Algebra.TensorProduct.algebraMap_apply] using homogeneous_scaling_identity 0 r 1 (by simp)
  have subfield_membership_2 (i : Fin g) (s : T) (v : normalized_weyl_element B F.coord) :
      𝒟.field i (s ⊗ₜ v) = s ⊗ₜ 𝒟.derivation_family i v := by
    have e (w : normalized_weyl_element B F.coord) : s ⊗ₜ[B] w = s • 𝒟.red w := by
      rw [hs.2.1, smul_tmul', smul_eq_mul, mul_one]
    rw [e, Derivation.map_smul, 𝒟.field_red_commutes, ← e]
  refine ⟨{ map_coeff_addHom := σ
            onFun := ψ
            matrix := Matrix.diagonal fun i => ((t ^ (-cyclic_index_weight F i) : Tˣ) : T)
            map_alg_hom_2 := halg
            maps_tpp := fun c z hz => ?_
            pole_map_eq := fun c => by rw [hs.2.2.2.2.1 c, hu, map_inv, hfix]
            field_action_eq := fun i z => ?_ }, rfl, homogeneous_scaling_identity, rfl⟩
  · rw [hs.2.2.2.1] at hz ⊢
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hu, map_mul, map_inv, hfix, hfix]
      exact Algebra.subset_adjoin ⟨a, rfl⟩
    | algebraMap r => exact halg r ▸ Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact (map_add ψ x y).symm ▸ add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul ψ x y).symm ▸ mul_mem hx hy
  · simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul r v =>
      have boolean_component_weight : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := Γ.degrees_span ▸ trivial
      induction boolean_component_weight using AddSubgroup.closure_induction with
      | mem v boolean_component_weight =>
        obtain ⟨d, hd⟩ := Set.mem_iUnion.1 boolean_component_weight
        have hd' := (hΓ.2 d v).1 hd
        rw [homogeneous_scaling_identity d r v hd', subfield_membership_2, subfield_membership_2, homogeneous_scaling_identity _ r _ (scale_of_differentiated_coordinate hL hs i hd'),
          smul_tmul', smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
          neg_add_cancel_comm_assoc]
      | zero => simp
      | add v w _ _ boolean_component_weight hw => simp only [tmul_add, map_add, smul_add, boolean_component_weight, hw]
      | neg v _ boolean_component_weight => simp only [tmul_neg, map_neg, smul_neg, boolean_component_weight]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
