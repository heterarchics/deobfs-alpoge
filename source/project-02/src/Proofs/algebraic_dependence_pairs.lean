module
public import Mathlib.RingTheory.Nullstellensatz
public import Proofs.ramification_galois_descent
public import Proofs.specialization_transcendence

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.derivation_extension_and_dependence
open MvPolynomial gluing_data_structure_derivation_height_main


section Regular
variable {n E K : Type} [Field E] [Field K] [Algebra E K]

private def algebraic_dependence_pair (ξ : n → K) (y : n → E) (w : K) (v : E) : Prop :=
  ∃ a h : MvPolynomial n E, aeval y h ≠ 0 ∧ w * aeval ξ h = aeval ξ a ∧ v * aeval y h = aeval y a

private theorem poly_eval_is_dependent_pair (ξ : n → K) (y : n → E) (q : MvPolynomial n E) :
    algebraic_dependence_pair ξ y (aeval ξ q) (aeval y q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

private theorem algebraic_dependence_pair.add {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : algebraic_dependence_pair ξ y w₁ v₁)
    (h₂ : algebraic_dependence_pair ξ y w₂ v₂) : algebraic_dependence_pair ξ y (w₁ + w₂) (v₁ + v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination aeval ξ d₂ * e₁ + aeval ξ d₁ * e₂
  · simp only [map_add, map_mul]
    linear_combination aeval y d₂ * f₁ + aeval y d₁ * f₂

private theorem algebraic_dependence_pair.neg_mem_2 {ξ : n → K} {y : n → E} {w : K} {v : E} (h : algebraic_dependence_pair ξ y w v) :
    algebraic_dependence_pair ξ y (-w) (-v) := by
  obtain ⟨a, d, hd, e, f⟩ := h
  exact ⟨-a, d, hd, by rw [map_neg, neg_mul, e], by rw [map_neg, neg_mul, f]⟩

private theorem algebraic_dependence_pair.mul {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : algebraic_dependence_pair ξ y w₁ v₁)
    (h₂ : algebraic_dependence_pair ξ y w₂ v₂) : algebraic_dependence_pair ξ y (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * a₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination w₂ * aeval ξ d₂ * e₁ + aeval ξ a₁ * e₂
  · simp only [map_mul]
    linear_combination v₂ * aeval y d₂ * f₁ + aeval y a₁ * f₂

private theorem algebraic_dependence_pair.one_inv_x {ξ : n → K} {y : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    {w : K} {v : E} (h : algebraic_dependence_pair ξ y w v) (frame_derivative_formula : v ≠ 0) : algebraic_dependence_pair ξ y w⁻¹ v⁻¹ := by
  obtain ⟨a, d, hd, e, f⟩ := h
  have ha : aeval y a ≠ 0 := by rw [← f]; exact mul_ne_zero frame_derivative_formula hd
  have haK : aeval ξ a ≠ 0 := fun h0 => ha (hy a h0)
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact haK e.symm
  exact ⟨d, a, ha, by rw [← e, inv_mul_cancel_left₀ hw], by rw [← f, inv_mul_cancel_left₀ frame_derivative_formula]⟩

private theorem dependent_pair_poly_composition {ξ : n → K} {y : n → E} {g : n → K} {u : n → E}
    (hg : ∀ m, algebraic_dependence_pair ξ y (g m) (u m)) (q : MvPolynomial n E) : algebraic_dependence_pair ξ y (aeval g q) (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨C t, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p m hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact hp.mul (hg m)

private theorem derivation_preserves_dependent_pair {ξ : n → K} {y : n → E} (D : Derivation E K K)
    (hD : ∀ m, ∃ v, algebraic_dependence_pair ξ y (D (ξ m)) v) (q : MvPolynomial n E) : ∃ v, algebraic_dependence_pair ξ y (D (aeval ξ q)) v := by
  induction q using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, ?_⟩
    rw [aeval_C, D.map_algebraMap]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hq
    exact ⟨v₁ + v₂, by rw [map_add, map_add]; exact h₁.add h₂⟩
  | mul_X p m hp =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hD m
    have hX : algebraic_dependence_pair ξ y (ξ m) (y m) := by simpa using poly_eval_is_dependent_pair ξ y (X m)
    refine ⟨aeval y p * v₂ + y m * v₁, ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((poly_eval_is_dependent_pair ξ y p).mul h₂).add (hX.mul h₁)

private theorem algebraic_dependence_pair.map {ξ : n → K} {y z : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    (hz : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval z q = 0) (σ : K →ₐ[E] K)
    (hσ : ∀ m, algebraic_dependence_pair ξ y (σ (ξ m)) (z m)) {w : K} {v : E} (hw : algebraic_dependence_pair ξ z w v) :
    ∃ v', algebraic_dependence_pair ξ y (σ w) v' := by
  obtain ⟨a, d, hd, e, -⟩ := hw
  have sigma_threshold : σ (aeval ξ d) ≠ 0 := (map_ne_zero σ).2 fun h0 => hd (hz d h0)
  have hw' : σ w = σ (aeval ξ a) * (σ (aeval ξ d))⁻¹ := by rw [← e, map_mul, mul_inv_cancel_right₀ sigma_threshold]
  rw [hw', comp_aeval_apply, comp_aeval_apply]
  exact ⟨_, (dependent_pair_poly_composition hσ a).mul ((dependent_pair_poly_composition hσ d).one_inv_x hy hd)⟩

private theorem nonzero_member_implies_nonzero_element [Finite n] [IsAlgClosed E] {ξ : n → K} {h : MvPolynomial n E} (hh : aeval ξ h ≠ 0) :
    ∃ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) ∧ aeval y h ≠ 0 := by
  by_contra! H
  apply hh
  have hmem : h ∈ vanishingIdeal E (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial n E →ₐ[E] K))) :=
    fun y hy => H y fun q hq => hy q (RingHom.mem_ker.2 hq)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical] at hmem
  exact RingHom.mem_ker.1 hmem

private theorem range_membership_from_vanishing [Finite n] [IsAlgClosed E] {ξ : n → K} {f : K}
    (hf : ∀ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) → ∃ v, algebraic_dependence_pair ξ y f v) :
    f ∈ (aeval ξ : MvPolynomial n E →ₐ[E] K).range := by
  let J : Ideal (MvPolynomial n E) :=
    { carrier := {q | ∃ a, aeval ξ q * f = aeval ξ a}
      add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {q} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases left_kernel_of_one_minus_eps : J = ⊤
  · obtain ⟨a, ha⟩ : (1 : MvPolynomial n E) ∈ J := left_kernel_of_one_minus_eps ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨y, hy⟩ : ∃ y : n → E, ∀ q ∈ J, aeval y q = 0 := by
      by_contra! H
      apply left_kernel_of_one_minus_eps
      have h1 : (1 : MvPolynomial n E) ∈ vanishingIdeal E (zeroLocus E J) := fun y hy' => by
        obtain ⟨q, hq, zero_character_bounded_denominator⟩ := H y
        exact absurd (hy' q hq) zero_character_bounded_denominator
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      exact Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨-, a, d, hd, e, -⟩ := hf y fun q hq => hy q ⟨0, by rw [hq, zero_mul, map_zero]⟩
    exact absurd (hy d ⟨a, by rw [mul_comm]; exact e⟩) hd

end Regular

variable (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem const_is_identity (c : S.G.pointed_stalk_hom S.E) : S.const S.E c = c := by
  have := S.G.base_change_map_ideal_hom_spec S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (pointed_stalk_hom.representative_satisfies_representative_relation c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext this (pointed_stalk_hom.representative_satisfies_representative_relation c)

private theorem derivation_conjugation_existence (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem derivation_action_commutes_with_automorphism {P : S.G.pointed_stalk_hom K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.base_point_condition o ξ)
    (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) {b : S.G.pointed_stalk_hom S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.gen_element_of_index_schanuel_main_existence a o ξ D' = τ (S.ω.gen_element_of_index_schanuel_main_existence a o ξ D) := by
  have h1 := S.G.monic_preserved_under_field_map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.derivation_const_is_zero_transcendence_setup D' b) a
  change S.G.submodule_2 S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.p_map_decomposition S.homogeneous a (D'.restrictScalars S.k) h_boundedness_2 h
  have e2 := S.G.p_map_decomposition S.homogeneous a (D.restrictScalars S.k) h_boundedness_2 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

private theorem derivation_commutes_with_automorphism_derivation_extension_and_dependence {P : S.G.pointed_stalk_hom K} {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (opaque_X_property_from_group_data : S.ω.base_point_condition b ξ) (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (D : Derivation S.E K K) (v : Fin S.ω.g → S.E) (hD : S.derivation_component D P = fun a => algebraMap S.E K (v a))
    {c : S.G.pointed_stalk_hom S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K c) (w : K) :
    D (τ w) = τ (D w) := by
  obtain ⟨D', hD'⟩ := derivation_conjugation_existence S τ D
  have complex_sign_to_zmod2 : ∀ a, S.ω.gen_element_of_index_schanuel_main_existence a b ξ D' = S.ω.gen_element_of_index_schanuel_main_existence a b ξ D := by
    intro a
    have h1 : S.ω.gen_element_of_index_schanuel_main_existence a b ξ D = algebraMap S.E K (v a) := by
      rw [← congrFun hD a]
      exact (S.G.p_map_decomposition S.homogeneous a (D.restrictScalars S.k) h_boundedness_2 opaque_X_property_from_group_data).symm
    rw [derivation_action_commutes_with_automorphism S opaque_X_property_from_group_data h_boundedness_2 τ hτ D D' hD' a, h1, AlgEquiv.commutes]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ m, (D' - D) (ξ m) = 0 := by
    intro m
    refine S.spanning K b ξ opaque_X_property_from_group_data ((D' - D).restrictScalars S.k) (fun a => ?_) m
    have := complex_sign_to_zmod2 a
    simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Derivation.coe_restrictScalars, Derivation.coe_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  have cubic_diophantine_bound_for_helper_fn : ∀ t, (D' - D) t = 0 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D' - D) (S := Set.range ξ)
      (by rintro _ ⟨m, rfl⟩; exact house_zero_eq_zero_house_function_and_theta_polynomials m)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have := cubic_diophantine_bound_for_helper_fn (τ w)
  rw [Derivation.sub_apply, sub_eq_zero, hD'] at this
  exact this.symm

private theorem chart_hom_existence {P : S.G.pointed_stalk_hom K} {ξ : Fin (S.r + 1) → K} (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) {b : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (tail_in_ball : ξ b = 1) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ p : S.G.pointed_stalk_hom S.E, p.compatibility_condition_extension_data_boundedness y ∧ y b = 1 ∧ p ∈ S.lifted_data_construction P := by
  have hyb : y b = 1 := by
    have h := hy (X b - 1) (by simp [tail_in_ball])
    simpa [sub_eq_zero] using h
  have hρ : ∀ i, aeval y (S.ρ i) = 0 := fun i => by
    have h := hy (map (algebraMap S.k S.E) (S.ρ i))
      (by rw [aeval_map_algebraMap]; exact h_boundedness_2.system_aeval_vanishing S.homogeneous i)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨p, hp⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hρ ⟨b, hb, by rw [hyb]; exact one_ne_zero⟩
  exact ⟨p, hp, hyb, (gluing_data_structure_derivation_height_main.pointed_stalk_hom.base_change_iff_aeval_vanishing h_boundedness_2 hp tail_in_ball hyb).2 hy⟩

private theorem lift_polynomial_pair_with_constant {P : S.G.pointed_stalk_hom K} {ξ : Fin (S.r + 1) → K} (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) {a : S.G.pointed_stalk_hom S.E}
    {α : Fin (S.r + 1) → S.E} (ha : a.compatibility_condition_extension_data_boundedness α)
    (hα : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval α q = 0) (c : S.G.pointed_stalk_hom S.E) :
    ∃ L : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (P + S.const K c).compatibility_condition_extension_data_boundedness (fun m => aeval ξ (L m)) ∧ (a + c).compatibility_condition_extension_data_boundedness fun m => aeval α (L m) := by
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := tensor_product_transcendence_degree.algebraic_dependence_implies_homomorphism (E := S.E) ξ α hα
  obtain ⟨J, left_kernel_of_one_minus_eps, hc⟩ := S.nonvanishing_extension_lemma A.val Subtype.val_injective φ
  let xi_in_closure : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_phi_eq_alpha : (fun l => φ (xi_in_closure l)) = α := funext hφ
  have hPa : (P, a) ∈ J := (left_kernel_of_one_minus_eps P a).2 ⟨xi_in_closure, h_boundedness_2, by rw [h_phi_eq_alpha]; exact ha⟩
  have hsum : (P + S.const K c, a + c) ∈ J := by
    have h := J.add_mem hPa (hc c)
    rwa [Prod.mk_add_mk, const_is_identity] at h
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ := (left_kernel_of_one_minus_eps _ _).1 hsum
  choose L hL using fun m => (z m).2
  have z_not_in_lattice : ∀ m, z m = aeval xi_in_closure (L m) := fun m =>
    Subtype.ext (by rw [← hL m]; exact (comp_aeval_apply xi_in_closure A.val (L m)).symm)
  refine ⟨L, ?_, ?_⟩
  · have e : (fun m => aeval ξ (L m)) = fun l => A.val (z l) := funext fun m => hL m
    rw [e]
    exact coordinate_satisfies_H
  · have e : (fun m => aeval α (L m)) = fun l => φ (z l) := funext fun m => by
      rw [z_not_in_lattice m, comp_aeval_apply, h_phi_eq_alpha]
    rw [e]
    exact hz2

private theorem derivation_preserves_vanishing_relation {P : S.G.pointed_stalk_hom K} (hP : S.is_denominator P) (H : AddSubgroup (S.G.pointed_stalk_hom S.E))
    (hH : S.lifted_data_construction P = (H : Set (S.G.pointed_stalk_hom S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.derivation_component D P = fun a => algebraMap S.E K (v a)) {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (opaque_X_property_from_group_data : S.ω.base_point_condition b ξ) (h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (l : Fin (S.r + 1)) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ v', algebraic_dependence_pair ξ y (D (ξ l)) v' := by
  classical
  obtain ⟨p, hp, hyb, p_le_h⟩ := chart_hom_existence S h_boundedness_2 opaque_X_property_from_group_data.1 opaque_X_property_from_group_data.2.1 hy
  have hK : ∀ w : K, ∃ a d : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ d ≠ 0 ∧ w * aeval ξ d = aeval ξ a := by
    intro w
    have hw : w ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    obtain ⟨a, d, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ w).1 hw
    by_cases hd : aeval ξ d = 0
    · exact ⟨0, 1, by simp, by simp [hd]⟩
    · exact ⟨a, d, hd, div_mul_cancel₀ _ hd⟩
  choose le_add_dup derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden hda h_add_dup using fun m => hK (D (ξ m))
  obtain ⟨z, hz, norm_nonneg_z⟩ := nonzero_member_implies_nonzero_element (ξ := ξ) (h := ∏ m, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden m) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hda m)
  rw [map_prod, Finset.prod_ne_zero_iff] at norm_nonneg_z
  obtain ⟨g, hg, hzb, g_le_poly_bound⟩ := chart_hom_existence S h_boundedness_2 opaque_X_property_from_group_data.1 opaque_X_property_from_group_data.2.1 hz
  have hDz : ∀ m, ∃ v', algebraic_dependence_pair ξ z (D (ξ m)) v' := fun m =>
    ⟨aeval z (le_add_dup m) / aeval z (derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden m), le_add_dup m, derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden m, norm_nonneg_z m (Finset.mem_univ m), h_add_dup m,
      div_mul_cancel₀ _ (norm_nonneg_z m (Finset.mem_univ m))⟩
  have hc : p - g ∈ S.stabilizer_subgroup_transcendence_setup P := by
    rw [S.mem_iff_shift]
    intro q hq
    rw [hH] at hq p_le_h g_le_poly_bound ⊢
    exact H.add_mem hq (H.sub_mem p_le_h g_le_poly_bound)
  obtain ⟨T, hT⟩ := number_field_setup.is_denominator.exists_aut_translating S hP
  let c : S.stabilizer_subgroup_transcendence_setup P := ⟨p - g, hc⟩
  let τ := T (.ofAdd c)
  let σ := T (.ofAdd (-c))
  have hστ : ∀ w, σ (τ w) = w := by
    intro w
    have h1 : σ * τ = 1 := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rw [← AlgEquiv.mul_apply, h1, AlgEquiv.one_apply]
  have t_in_weight_le : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (p - g) := hT c
  have h_pow_bound_10 : S.G.map S.homogeneous ((σ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (-(p - g)) :=
    hT (-c)
  obtain ⟨L, complexification_tensor_lift, hL2⟩ := lift_polynomial_pair_with_constant S h_boundedness_2 hg hz (p - g)
  rw [show g + (p - g) = p by abel] at hL2
  obtain ⟨u, hu, h_lo⟩ := hp.kernel_eq_image_pi_smul hL2
  have h_good_structure_bound : aeval z (L b) ≠ 0 := by
    have h := congrFun h_lo b
    simp only [Pi.smul_apply, smul_eq_mul, hyb, mul_one] at h
    rw [h]
    exact hu
  have h_boundedness : (P + S.const K (p - g)).compatibility_condition_extension_data_boundedness fun m => τ (ξ m) := by
    rw [← t_in_weight_le]
    exact S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_boundedness_2
  obtain ⟨w, -, hwe⟩ := complexification_tensor_lift.kernel_eq_image_pi_smul h_boundedness
  have hwb : w * aeval ξ (L b) = 1 := by
    have h := congrFun hwe b
    simp only [Pi.smul_apply, smul_eq_mul, opaque_X_property_from_group_data.2.1, map_one] at h
    exact h.symm
  have equiv_witness : τ (ξ l) = aeval ξ (L l) * (aeval ξ (L b))⁻¹ := by
    have h := congrFun hwe l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, eq_inv_of_mul_eq_one_left hwb, mul_comm]
  have h_third_component_6 : ∃ v', algebraic_dependence_pair ξ z (τ (D (ξ l))) v' := by
    rw [← derivation_commutes_with_automorphism_derivation_extension_and_dependence S opaque_X_property_from_group_data h_boundedness_2 hgen D v hD τ t_in_weight_le, equiv_witness, Derivation.leibniz, Derivation.leibniz_inv]
    obtain ⟨v₁, h₁⟩ := derivation_preserves_dependent_pair D hDz (L l)
    obtain ⟨v₂, h₂⟩ := derivation_preserves_dependent_pair D hDz (L b)
    have hi := (poly_eval_is_dependent_pair ξ z (L b)).one_inv_x hz h_good_structure_bound
    simp only [smul_eq_mul, pow_two]
    exact ⟨_, ((poly_eval_is_dependent_pair ξ z (L l)).mul ((hi.mul hi).neg_mem_2.mul h₂)).add (hi.mul h₁)⟩
  obtain ⟨M, hM1, hM2⟩ := lift_polynomial_pair_with_constant S h_boundedness_2 hp hy (-(p - g))
  rw [show p + -(p - g) = g by abel] at hM2
  obtain ⟨u', hu', h_mul_vec_zero⟩ := hg.kernel_eq_image_pi_smul hM2
  have h_eval_property : ∀ m, aeval y (M m) = u' * z m := fun m => by
    have h := congrFun h_mul_vec_zero m
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have h_is_pull_family_4 : (P + S.const K (-(p - g))).compatibility_condition_extension_data_boundedness fun m => σ (ξ m) := by
    rw [← h_pow_bound_10]
    exact S.G.base_change_map_ideal_hom_spec S.homogeneous _ h_boundedness_2
  obtain ⟨w', -, kernel_eq_image⟩ := hM1.kernel_eq_image_pi_smul h_is_pull_family_4
  have h_mul_aeval_eq_one : w' * aeval ξ (M b) = 1 := by
    have h := congrFun kernel_eq_image b
    simp only [Pi.smul_apply, smul_eq_mul, opaque_X_property_from_group_data.2.1, map_one] at h
    exact h.symm
  have h_sigma_pow : ∀ m, algebraic_dependence_pair ξ y ((σ : K →ₐ[S.E] K) (ξ m)) (z m) := by
    intro m
    have h := congrFun kernel_eq_image m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hMb : aeval y (M b) ≠ 0 := by rw [h_eval_property, hzb, mul_one]; exact hu'
    have eval_one_neg_three_sum_twelve : z m = aeval y (M m) * (aeval y (M b))⁻¹ := by
      rw [h_eval_property, h_eval_property, hzb, mul_one, mul_comm u', mul_inv_cancel_right₀ hu']
    show algebraic_dependence_pair ξ y (σ (ξ m)) (z m)
    rw [h, eq_inv_of_mul_eq_one_left h_mul_aeval_eq_one, mul_comm, eval_one_neg_three_sum_twelve]
    exact (poly_eval_is_dependent_pair ξ y (M m)).mul ((poly_eval_is_dependent_pair ξ y (M b)).one_inv_x hy hMb)
  obtain ⟨v₀, h₀⟩ := h_third_component_6
  obtain ⟨v', h'⟩ := h₀.map hy hz (σ : K →ₐ[S.E] K) h_sigma_pow
  exact ⟨v', by simpa only [AlgEquiv.coe_algHom, hστ] using h'⟩

theorem derivation_of_quotient_in_adjoin {P : S.G.pointed_stalk_hom K} (hP : S.is_denominator P) (H : AddSubgroup (S.G.pointed_stalk_hom S.E))
    (hH : S.lifted_data_construction P = (H : Set (S.G.pointed_stalk_hom S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.derivation_component D P = fun a => algebraMap S.E K (v a)) {x : Fin (S.r + 1) → K} (hx : P.compatibility_condition_extension_data_boundedness x)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hxb : x b ≠ 0) (l : Fin (S.r + 1)) :
    D (x l / x b) ∈ Algebra.adjoin S.E (Set.range fun j => x j / x b) := by
  set ξ : Fin (S.r + 1) → K := fun j => x j / x b
  have h_boundedness_2 : P.compatibility_condition_extension_data_boundedness ξ := by
    have h := hx.smul (inv_ne_zero hxb)
    convert h using 1
    funext j
    simp [ξ, div_eq_inv_mul]
  have tail_in_ball : ξ b = 1 := div_self hxb
  have opaque_X_property_from_group_data : S.ω.base_point_condition b ξ := ⟨hb, tail_in_ball, fun i => h_boundedness_2.system_aeval_vanishing S.homogeneous i⟩
  have hgen := number_field_setup.is_denominator.adjoin_theta_is_top S hP h_boundedness_2 tail_in_ball
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact range_membership_from_vanishing fun y hy => derivation_preserves_vanishing_relation S hP H hH D v hD opaque_X_property_from_group_data h_boundedness_2 hgen l hy

end valuation_height_bounds_3.derivation_height_main.derivation_extension_and_dependence
