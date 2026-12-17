import Proofs.valuation_deriv_axioms
import Proofs.valuation_reduction_map_2

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace conjugate_derivation_transform

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def conj (j : F ≃+* F) (a : Derivation ℤ F F) : Derivation ℤ F F :=
  Derivation.mk'
    { toFun := fun f => j (a (j.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by simp only [map_zsmul, RingHom.id_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

theorem conj_apply_conjugate_derivation_transform (j : F ≃+* F) (a : Derivation ℤ F F) (f : F) : conj j a f = j (a (j.symm f)) := rfl

def conjugate_derivation_general (j : FieldIsomorphism k F F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk'
    { toFun := fun f => j.σ (D (j.σ.symm f))
      map_add' := fun f g => by simp only [map_add]
      map_smul' := fun c f => by
        have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
        simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, j.comm, RingEquiv.apply_symm_apply] }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply]

variable [alg_closed_char_zero_with_transcendental_ext k F]

theorem map_is_root_iff (hT : frame_place_compatibility) (j : FieldIsomorphism k F F) (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) (f : F) :
    (P.map_3 j).upper_tail_sup n (j.σ f) ↔ P.upper_tail_sup n f := by
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
  rw [(hT k F F j P f).1, map_eq_zero_iff _ j.σ.injective]

theorem transformed_operation_commutes (hT : frame_place_compatibility) (j : FieldIsomorphism k F F) (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) (m : ℕ) :
    (P.map_3 j).reduced_power (j.σ z) (j.σ f) m = j.σ (P.reduced_power z f m) := by
  induction m with
  | zero => simp only [valuation_subring_data_reduced_basis_valuation.reduced_power, map_mul, map_zpow₀, (hT k F F j P f).1]
  | succ m ih =>
    simp only [valuation_subring_data_reduced_basis_valuation.reduced_power, ih, map_div₀, map_sub, j.comm, (hT k F F j P _).2]

theorem transformed_derivative_commutes (hT : frame_place_compatibility) (j : FieldIsomorphism k F F) (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) (i : ℤ) :
    (P.map_3 j).basis_enum (j.σ z) i (j.σ f) = j.τ (P.basis_enum z i f) := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum
  rw [(hT k F F j P f).1]
  split_ifs
  · simp
  · rw [transformed_operation_commutes hT, (hT k F F j P _).2]

end conjugate_derivation_transform

open conjugate_derivation_transform

theorem main_result_prop_d_lattice_reduction_core : prop_d_lattice_reduction_core := by
  intro hC _ hL hS k F _ _ _ _ X j d d' a iterated_deriv_eq ha
  have hT := hC.frame_place_compat
  have h_one_le_prod := hC.h_val_surjective
  obtain ⟨⟨D, N, hP⟩, add_order_eq_n⟩ := hL k F X d a ha
  set a' := conj j.σ a with a'_def
  have ha' : good_element_condition_growth_sequence_moments d' a' := fun c => by
    have hs : j.σ.symm (algebraMap k F c) = algebraMap k F (j.τ.symm c) := j.symm.comm c
    rw [a'_def, conj_apply_conjugate_derivation_transform, hs, ha, j.comm, ← iterated_deriv_eq, RingEquiv.apply_symm_apply]
  have h_deriv_bound_5 : X.D (j.σ X.x) ≠ 0 ∧ ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := by
    have h1 : conjugate_derivation_general j X.D (j.σ X.x) = 1 := by
      simp [conjugate_derivation_general, X.hD]
    have h2 := hC.derivation_scaling_value k F (conjugate_derivation_general j X.D) X.D (j.σ X.x) h1
    have h3 : ∀ w, X.D (j.σ w) = X.D (j.σ X.x) * j.σ (X.D w) := fun w => by
      conv_lhs => rw [h2]
      simp [conjugate_derivation_general]
    refine ⟨fun h0 => ?_, h3⟩
    have := congrArg (fun D : Derivation k F F => D X.x) h2
    simp [h0, X.hD] at this
  obtain ⟨hD0, h_denominator_bound⟩ := h_deriv_bound_5
  set D' := D.image (valuation_subring_data_reduced_basis_valuation.map_3 j) with hd'_def
  set z' : valuation_subring_data_reduced_basis_valuation k F → F := fun P' => j.σ (P'.map_3 j.symm).frame_K_of_other_place with hz_def
  have hinj : Set.InjOn (valuation_subring_data_reduced_basis_valuation.map_3 j) (D : Set (valuation_subring_data_reduced_basis_valuation k F)) :=
    fun P _ Q _ h => (valuation_subring_data_reduced_basis_valuation.valuation_map_bijective_reduced_basis_valuation j).1 h
  have hP' : valuation_height_bounds_2 a' D' z' N := by
    refine ⟨fun P' h_prop_14 => ?_, fun P' h_prop_14 => ?_⟩
    · obtain ⟨P, h_product_bound_6, rfl⟩ := Finset.mem_image.mp h_prop_14
      simp only [hz_def, valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id, a'_def, conj_apply_conjugate_derivation_transform, RingEquiv.symm_apply_apply]
      refine ⟨?_, (map_is_root_iff hT j P _ _).2 (hP.1 P h_product_bound_6).2⟩
      rw [(hT k F F j P _).1]
      exact (hP.1 P h_product_bound_6).1
    · set P₀ := P'.map_3 j.symm with hP₀
      have h_p_nonzero : P₀ ∉ D := fun h => h_prop_14 (Finset.mem_image.mpr ⟨P₀, h, valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id_rev j P'⟩)
      have hw : P₀.to_fin_conversion (j.σ.symm P'.frame_K_of_other_place) = 1 := by
        rw [hP₀]
        exact (hT k F F j.symm P' P'.frame_K_of_other_place).1.trans (P'.valuation_uniformizer_val h_one_le_prod)
      have hw0 : P₀.upper_tail_sup 0 (j.σ.symm P'.frame_K_of_other_place) := Or.inr (by rw [hw]; norm_num)
      have hA := ((add_order_eq_n P₀ P₀.frame_K_of_other_place (P₀.valuation_uniformizer_val h_one_le_prod)).2.1 (hP.2 P₀ h_p_nonzero) _).1 hw0
      have h := (map_is_root_iff hT j P₀ 0 _).2 hA
      rw [hP₀, valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id_rev] at h
      exact h
  refine ⟨a', ha', fun q hq hq' => ?_⟩
  rw [hS k F X d' a' D' z' N ha' hP' _ hq', hS k F X d a D (fun P => P.frame_K_of_other_place) N ha hP q hq, map_sum,
    hd'_def, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [hz_def, valuation_subring_data_reduced_basis_valuation.valuation_map_map_symm_id, a'_def, conj_apply_conjugate_derivation_transform, RingEquiv.symm_apply_apply]
  rw [h_denominator_bound P.frame_K_of_other_place, ← transformed_derivative_commutes hT j P]
  congr 1
  rw [map_mul, map_div₀, map_pow, mul_pow, mul_comm (X.D (j.σ X.x) ^ 2) (j.σ (X.D P.frame_K_of_other_place) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero 2 hD0)]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
