module
public import Proofs.cone_lift_realizability
public import Proofs.formal_smoothness_char_two

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting.polynomial_formal_smoothness

open MvPolynomial

noncomputable abbrev trivial_cone_instance : Cone where
  θ := Unit
  η := Empty
  Φ := Unit
  A := Unit
  wt := Empty.elim
  I := ⊥
  adjusted_value _ hG _ := by rw [Ideal.mem_bot.1 hG, map_zero]; exact zero_mem _
  integral y := y.elim
  k₁ := 0
  W _ := 1
  is_weighted_homogeneous_2 _ := isWeightedHomogeneous_one _ _
  bound _ := ∅
  eqn _ _ := 0
  in_ring _ _ := zero_mem _
  Δ _ := 1
  weighted_homogeneous _ := ⟨0, isWeightedHomogeneous_one _ _⟩
  det_divides_delta _ := by simp
  span _ _ hG := by rw [Ideal.mem_bot.1 hG, mul_zero]; exact zero_mem _

variable (k : Type) [Field k] [CharP k 2]

noncomputable def trivial_cone_ring_equiv_extension : trivial_cone_instance.cone_lift_structure (trivial_frame_full_instance k) where
  toBase := (renameEquiv ℤ (Equiv.sumEmpty Unit Empty)).toRingEquiv.toRingHom
  alg_hom := (renameEquiv k (Equiv.sumEmpty Unit Empty)).toAlgHom
  frame_integral_ring_hom_surjective := (renameEquiv ℤ _).surjective
  surjective_lift_x := (renameEquiv k _).surjective
  ker_eq_ideal := (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv ℤ _).injective
  kernel_eq_ideal_map := by
    rw [Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv k _).injective
  red_map_eq G := map_rename _ _ G
  zmodq_module_extension d c hc := by
    refine ⟨rename Sum.inl c, ?_, ?_⟩
    · have h : trivial_cone_instance.action_2 = 1 := by
        funext l
        rcases l with _ | l
        exacts [rfl, l.elim]
      rw [h]
      exact IsHomogeneous.rename_isHomogeneous hc
    · exact (rename_rename _ _ c).trans (rename_id_apply c)
  index := Function.Embedding.refl _
  good_pair_to_element _ _ := ()
  frame_eq _ _ := by simp
  jacobian_of_up_G_h _ := (map_one _).symm
  cone_weight_vanish φ h := (h ⟨φ, rfl⟩).elim
  covers _ _ x _ _ := mv_polynomial_unit_ring_hom_comm_ring k x
  regular x _ _ := ⟨mv_polynomial_unit_ring_hom_field k _, (), by simp⟩

end bounded_height_framework_2.gaussian_theta_transformations.descent_data_frobenius_lifting.polynomial_formal_smoothness
