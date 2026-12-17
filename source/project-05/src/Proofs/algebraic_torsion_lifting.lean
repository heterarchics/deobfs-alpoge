module
public import Proofs.transcendence_setup
public import Proofs.specialization_transcendence
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding gluing_data_structure_derivation_height_main

variable (S : number_field_setup) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E
    Ω]

private theorem aeval_composition_law_homogeneous_vanishing_and_relations {ι L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (v : ι → L) (a : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial ι S.E)
    (f : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval v (aeval a f) = aeval (fun i => aeval v (a i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem difference_representation_lift {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : def_specialization S.E ξ y) {P Q :
    S.G.pointed_stalk_hom Ω}
    {p q : S.G.pointed_stalk_hom S.E} {a b : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.compatibility_condition_extension_data_boundedness fun l => aeval ξ (a
        l))
    (hQ : Q.compatibility_condition_extension_data_boundedness fun l => aeval ξ (b l)) (hp : p.compatibility_condition_extension_data_boundedness fun l => aeval y (a l)) (hq : q.compatibility_condition_extension_data_boundedness fun l =>
        aeval y (b l)) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (P - Q).compatibility_condition_extension_data_boundedness (fun l => aeval ξ (c l)) ∧ (p - q).compatibility_condition_extension_data_boundedness fun l => aeval y (c l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E p q _ _ hp hq
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (v : ι
      → L) l,
      aeval v (aeval (Sum.elim a b) (S.G.law j l)) =
        aeval (Sum.elim (fun l => aeval v (a l)) fun l => aeval v (b l)) (S.G.law j l) := by
    intro L _ _ _ _ v l
    rw [aeval_composition_law_homogeneous_vanishing_and_relations]
    exact congrArg (fun w => aeval w (S.G.law j l)) (funext fun i => by rcases i with i | i <;> rfl)
  have hy0 : aeval y (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := by rw [homogeneous_form_eval_diophantine_approximation_main_2]; exact hj
  have xi_ne_zero : aeval ξ (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := fun h => hy0 (hs _ h)
  refine ⟨fun l => aeval (Sum.elim a b) (S.G.law j l), ?_, ?_⟩
  · have h := S.G.sound Ω P Q _ _ hP hQ j l₀ (by rw [← homogeneous_form_eval_diophantine_approximation_main_2]; exact xi_ne_zero)
    simp only [← homogeneous_form_eval_diophantine_approximation_main_2] at h
    exact h
  · have h := S.G.sound S.E p q _ _ hp hq j l₀ hj
    simp only [← homogeneous_form_eval_diophantine_approximation_main_2] at h
    exact h

theorem scalar_multiple_representation_lift {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : def_specialization S.E ξ y) {P :
    S.G.pointed_stalk_hom Ω}
    {p : S.G.pointed_stalk_hom S.E} {a : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.compatibility_condition_extension_data_boundedness fun l => aeval ξ (a l))
    (hp : p.compatibility_condition_extension_data_boundedness fun l => aeval y (a l)) (n : ℕ) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (n • P).compatibility_condition_extension_data_boundedness (fun l => aeval ξ (c l)) ∧ (n • p).compatibility_condition_extension_data_boundedness fun l => aeval y (c l) := by
  obtain ⟨z, hz, hz'⟩ := difference_representation_lift S hs hP hP hp hp
  rw [sub_self] at hz hz'
  induction n with
  | zero => exact ⟨z, by simpa using hz, by simpa using hz'⟩
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := difference_representation_lift S hs hz hc hz' hc'
    obtain ⟨e, he, coroot_commutes_with_other_e⟩ := difference_representation_lift S hs hP hd hp hd'
    refine ⟨e, ?_, ?_⟩
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at he
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at coroot_commutes_with_other_e

theorem unit_vector_lifting {x : Fin (S.r + 1) → Ω} {o : Fin (S.r + 1)} (hx : (0 : S.G.pointed_stalk_hom
    Ω).compatibility_condition_extension_data_boundedness x)
    (ho : x o = 1) : ∃ e : Fin (S.r + 1) → S.E, ∀ l, algebraMap S.E Ω (e l) = x l := by
  obtain ⟨-, e, -, he⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (0 : S.G.pointed_stalk_hom S.E)
  have h0 : (0 : S.G.pointed_stalk_hom Ω).compatibility_condition_extension_data_boundedness fun l => algebraMap S.E Ω (e l) := by
    have h := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) he
    rw [map_zero] at h
    exact h
  obtain ⟨u, hu, h_tendsto_sum⟩ := hx.kernel_eq_image_pi_smul h0
  have h_support_finite_9 : algebraMap S.E Ω (e o) = u := by simpa [ho] using congrFun h_tendsto_sum o
  have h_place_height : e o ≠ 0 := fun h => hu (by rw [← h_support_finite_9, h, map_zero])
  refine ⟨fun l => e l / e o, fun l => ?_⟩
  have hl : algebraMap S.E Ω (e l) = u * x l := by simpa using congrFun h_tendsto_sum l
  rw [map_div₀, hl, h_support_finite_9]
  field_simp

theorem triviality_from_base_field {η : S.G.pointed_stalk_hom Ω} (h : (0 : S.G.pointed_stalk_hom Ω).structure_equivalence_under_substitution S.E η) : η = 0
    := by
  obtain ⟨o, x, hx, h_nonvanishing_14⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous η
  obtain ⟨-, c, -, h_taylor_error⟩ := pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (0 : S.G.pointed_stalk_hom Ω)
  have hc0 : c o ≠ 0 := pointed_stalk_hom.structure_equivalence_under_substitution.ne_zero_of_equiv h h_taylor_error h_nonvanishing_14 (by rw [hx.2.1]; exact one_ne_zero)
  have h_compat_7 : (0 : S.G.pointed_stalk_hom Ω).compatibility_condition_extension_data_boundedness ((c o)⁻¹ • c) := h_taylor_error.smul (inv_ne_zero hc0)
  have inverse_smul_eq_one : ((c o)⁻¹ • c) o = 1 := by simp [hc0]
  obtain ⟨e, he⟩ := unit_vector_lifting S h_compat_7 inverse_smul_eq_one
  have homogeneous_submodule_as_span := (pointed_stalk_hom.base_change_iff_aeval_vanishing h_compat_7 h_nonvanishing_14 inverse_smul_eq_one hx.2.1).1 h
  have hxe : x = (c o)⁻¹ • c := funext fun l => by
    have h1 := homogeneous_submodule_as_span (X l - C (e l)) (by simp [he])
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, he] at h1
    exact h1
  rw [hxe] at h_nonvanishing_14
  exact h_nonvanishing_14.ext h_compat_7

theorem zero_in_image : (0 : S.G.pointed_stalk_hom S.E) ∈ S.frobenius_twisted_vector (0 : S.G.pointed_stalk_hom Ω) := by
  have h := S.degree_invariant_under_map (Algebra.ofId S.E Ω) (0 : S.G.pointed_stalk_hom S.E)
  rw [map_zero] at h
  rw [h]
  exact fun _ _ _ h0 => h0

theorem algebraic_element_from_torsion [CharZero Ω] {P : S.G.pointed_stalk_hom Ω} {o : Fin (S.r + 1)} {ξ : Fin
    (S.r + 1) → Ω}
    (hP : P.compatibility_condition_extension_data_boundedness ξ) (hIn : S.ω.base_point_condition o ξ) {n : ℕ} (hn : n ≠ 0) (h_remaining_assumption : n • P = 0) (l : Fin (S.r +
        1)) :
    IsAlgebraic S.E (ξ l) := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish fun D => ?_
  have complex_sign_to_zmod2 : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o ξ (D.restrictScalars S.k) = 0 := by
    intro a
    have h2 : S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) (n • P) =
        n • S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) P := map_nsmul _ _ _
    rw [h_remaining_assumption, map_zero] at h2
    rw [← S.G.p_map_decomposition S.homogeneous a _ hP hIn]
    have h3 : (n : Ω) * S.G.submodule_x S.homogeneous a (D.restrictScalars S.k) P = 0 := by
      rw [← nsmul_eq_mul]; exact h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hn)
  exact S.spanning Ω o ξ hIn (D.restrictScalars S.k) complex_sign_to_zmod2 l

end valuation_height_bounds_4.derivation_height_main.transitive_implication
