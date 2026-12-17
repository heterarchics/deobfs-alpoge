module
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer

theorem scaled_approximation_preservation (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a)
    {matrix_transform_vanishing : S.G.pointed_stalk_hom Ω} {ξ : Fin (S.r + 1) → Ω} (h_in_or_inv : ∀ l, ξ l ∈ A) (h_meromorphic_entries : matrix_transform_vanishing.compatibility_condition_extension_data_boundedness ξ) {P : S.G.pointed_stalk_hom S.E}
    (hP : P.compatibility_condition_extension_data_boundedness fun l => φ ⟨ξ l, h_in_or_inv l⟩) (R : ℕ) {o' : Fin (S.r + 1)} {index_map_2 : Fin (S.r + 1) → Ω}
    (neg_varpi_le_xi : (R • matrix_transform_vanishing).compatibility_condition_extension_data_boundedness index_map_2) (ho' : index_map_2 o' = 1)
    (h_subsolution : ∀ (a : A) (l : Fin (S.r + 1)), (a : Ω) * index_map_2 l = 1 → φ a ≠ 0) :
    ∃ scaled_approx_pair : ∀ l, index_map_2 l ∈ A, (R • P).compatibility_condition_extension_data_boundedness fun l => φ ⟨index_map_2 l, scaled_approx_pair l⟩ := by
  classical
  obtain ⟨J, left_kernel_of_one_minus_eps, -⟩ := S.nonvanishing_extension_lemma A.val Subtype.val_injective φ
  have hmem : (matrix_transform_vanishing, P) ∈ J := (left_kernel_of_one_minus_eps matrix_transform_vanishing P).2 ⟨fun l => ⟨ξ l, h_in_or_inv l⟩, h_meromorphic_entries, hP⟩
  have h_aux_result_3 : (R • matrix_transform_vanishing, R • P) ∈ J := by simpa using J.nsmul_mem hmem R
  obtain ⟨z, h_witness_85, element_in_b⟩ := (left_kernel_of_one_minus_eps _ _).1 h_aux_result_3
  obtain ⟨u, -, hu⟩ := h_witness_85.kernel_eq_image_pi_smul neg_varpi_le_xi
  have h_specializes : ∀ l, index_map_2 l = u * (z l : Ω) := fun l => by simp [hu]
  obtain ⟨valuation_scalar_bound, maximal_ideal_to_height_one_spectrum⟩ : ∃ valuation_scalar_bound, φ (z valuation_scalar_bound) ≠ 0 := by
    by_contra h
    push Not at h
    exact element_in_b.ne_zero_of_equiv (funext h)
  obtain ⟨v, boolean_component_weight⟩ := hunit _ maximal_ideal_to_height_one_spectrum
  have h_cross_block : φ (z o') ≠ 0 := by
    have h1 : ((z o' * ↑v⁻¹ : A) : Ω) * index_map_2 valuation_scalar_bound = 1 := by
      have h_mul_self_sqrt : ((v : A) : Ω) * ((↑v⁻¹ : A) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [h_specializes, Subalgebra.coe_mul, ← boolean_component_weight]
      calc (z o' : Ω) * ((↑v⁻¹ : A) : Ω) * (u * ((v : A) : Ω)) = u * (z o' : Ω) * (((v : A) : Ω) * ((↑v⁻¹ : A) : Ω)) := by ring
        _ = 1 := by rw [h_mul_self_sqrt, mul_one, ← h_specializes, ho']
    have h2 := h_subsolution _ valuation_scalar_bound h1
    rw [map_mul] at h2
    exact left_ne_zero_of_mul h2
  obtain ⟨w, hw⟩ := hunit _ h_cross_block
  have hwu : (((w⁻¹ : Aˣ) : A) : Ω) = u := by
    have h1 : u * (z o' : Ω) = 1 := by rw [← h_specializes, ho']
    have h2 : (((w⁻¹ : Aˣ) : A) : Ω) * (z o' : Ω) = 1 := by
      rw [← hw, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have norm_nonneg_z : (z o' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ norm_nonneg_z (h2.trans h1.symm)
  have mem_adjoin : ∀ l, index_map_2 l ∈ A := fun l => by
    rw [h_specializes, ← hwu]
    exact A.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  refine ⟨mem_adjoin, ?_⟩
  have h_sum_elim_eq_2 : (fun l => φ ⟨index_map_2 l, mem_adjoin l⟩) = φ ((w⁻¹ : Aˣ) : A) • fun l => φ (z l) := by
    funext l
    have : (⟨index_map_2 l, mem_adjoin l⟩ : A) = ((w⁻¹ : Aˣ) : A) * z l := Subtype.ext (by simp [h_specializes, hwu])
    simp [this, map_mul]
  rw [h_sum_elim_eq_2]
  refine element_in_b.smul ?_
  exact ((w⁻¹).isUnit.map φ).ne_zero

end valuation_height_bounds_4.derivation_height_main.schuel_schanuel_height_transfer
