import Proofs.subring_quasi_equality

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.derivation_quasi_equality_stalk
open valuation_derivation_degree.V smooth_proper_integral_curve CategoryTheory AlgebraicGeometry KaehlerDifferential derivation_interpolation_data

section
variable {F : Type} [Field F] {M : proper_integral_group_object_etale_derivations_galois_spectrum F} {U : M.X.Opens} {A : Subring F}

theorem scaled_eval_in_image (h : M.good_parametrization_structure U A) (a : Γ(M.X, U)) : M.ι (M.X.presheaf.germ U _ h.2.1 a) ∈ A :=
  h.2.2.1.subset ⟨_, ⟨h.2.1, a, rfl⟩, rfl⟩

theorem sections_isomorphic_to_algebra (h : M.good_parametrization_structure U A) :
    ∃ e : Γ(M.X, U) ≃+* A, ∀ a, (e a : F) = M.ι (M.X.presheaf.germ U _ h.2.1 a) := by
  refine ⟨.ofBijective ((M.ι.comp (M.X.presheaf.germ U _ h.2.1).hom).codRestrict A (scaled_eval_in_image h))
    ⟨fun a b e => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · exact germ_injective_of_isIntegral M.X _ h.2.1 (M.ι.injective (congrArg Subtype.val e))
  · have : x.1 ∈ M.ι '' degree_submodule U := h.2.2.1 ▸ x.2
    obtain ⟨_, ⟨_, a, rfl⟩, e⟩ := this
    exact ⟨a, Subtype.ext e⟩

theorem mem_R_iff_zero {y : M.X} {f : M.X.functionField} : M.ι f ∈ M.computable_with_exp_bound y ↔ f ∈ stalk_image_subring y :=
  ⟨fun ⟨_, h, e⟩ => M.ι.injective e ▸ h, fun h => ⟨f, h, rfl⟩⟩

theorem membership_iff_integrality {y : M.X} {f : M.X.functionField} : is_unit_in_subring_valuation_ring_axioms (M.computable_with_exp_bound y) (M.ι f) ↔ regular_and_invertible y f := by
  rw [is_unit_in_subring_valuation_ring_axioms, regular_and_invertible, ← map_inv₀, mem_R_iff_zero, mem_R_iff_zero, map_ne_zero]

theorem stalk_is_quasi_equality_of_subrings (h : M.good_parametrization_structure U A) {y : M.X} (hy : y ∈ U) : quasi_equality_of_subrings A (M.computable_with_exp_bound y) := by
  refine ⟨(h.2.2.2 y).1 hy, ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  let _ := M.X.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := h.1.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj (h.1.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl a
  have u : IsUnit (M.X.presheaf.germ U y hy s.1) := IsLocalization.map_units (M.X.presheaf.stalk y) s
  change a * M.X.presheaf.germ U y hy s.1 = M.X.presheaf.germ U y hy b at e
  refine ⟨_, scaled_eval_in_image h s.1, ?_, ?_⟩
  · rwa [membership_iff_integrality, ← function_field_stalk_valuation.stalk_to_function_field_germ_compat hy, function_field_stalk_valuation.stalk_function_field_unit_iff]
  · rw [← map_mul, ← function_field_stalk_valuation.stalk_to_function_field_germ_compat hy, ← map_mul, mul_comm, e, function_field_stalk_valuation.stalk_to_function_field_germ_compat hy h.2.1]
    exact scaled_eval_in_image h b

theorem stalk_function_field_algebra_map_id (X : Scheme.{0}) [IsIntegral X] (a : X.functionField) :
    @algebraMap _ _ _ _ (stalkFunctionFieldAlgebra X (genericPoint X)) a = a := by
  obtain ⟨U, h, a, rfl⟩ := X.presheaf.exists_germ_eq a
  exact function_field_stalk_valuation.stalk_to_function_field_germ_compat h h a

end

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L} {k : ℕ}
  {A : extended_polynomial_valuation_conditions Q d k} (S : lifting_data_valuation_ring_axioms A)

theorem lift_to_extended_index (a : S.T.X.presheaf.stalk (S.π (genericPoint S.X.X))) :
    S.X.ι (algebraMap (Base S.π) S.X.X.functionField a) = algebraMap K L (S.T.ι (algebraMap _ _ a)) := by
  rw [← S.compat, stalk_function_field_algebra_map_id]
  rfl

theorem local_ring_lift : ∃ l : Ω[S.X.X.functionField⁄Base S.π] → L, (∀ f ω, l (f • ω) = S.X.ι f * l ω) ∧
    ∀ f, l (D _ _ f) = d (S.X.ι f) := by
  let _ : Algebra S.X.X.functionField L := S.X.ι.toAlgebra
  let _ : Algebra (Base S.π) L := (S.X.ι.comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower (Base S.π) S.X.X.functionField L := .of_algebraMap_eq fun _ => rfl
  let l : S.X.X.functionField →ₗ[Base S.π] L :=
    { toFun f := d (S.X.ι f)
      map_add' a b := by simp
      map_smul' a b := by
        change _ = S.X.ι (algebraMap _ _ a) * _
        rw [Algebra.smul_def, map_mul, d.leibniz, (congrArg d (lift_to_extended_index S a)).trans (d.map_algebraMap _), smul_zero,
          add_zero, smul_eq_mul] }
  let δ := Derivation.mk' l fun a b => by
    change d (S.X.ι (a * b)) = S.X.ι a * d (S.X.ι b) + S.X.ι b * d (S.X.ι a)
    rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul]
  exact ⟨δ.liftKaehlerDifferential, fun f ω => map_smul _ f ω, δ.liftKaehlerDifferential_comp_D⟩

theorem derivation_extension_with_nonvanishing {R : Subring K} {s : Set L} {V : S.T.X.Opens} {O : S.X.X.Opens} (hV : S.T.good_parametrization_structure V R)
    (hO : S.X.good_parametrization_structure O (gen R s)) (le : O ≤ S.π ⁻¹ᵁ V) {δ : Derivation R (gen R s) (gen R s)} (h₁ : derivation_is_jacobian δ)
    (h₂ : derivation_formally_unramified δ) (x : gen R s) (ne : (δ x).1 ≠ 0) (f : S.X.X.functionField) (ne' : d (S.X.ι f) ≠ 0) :
    ∃ e, derivation_condition_on_open S.π O (e • D _ _ f) ∧ d (S.X.ι f) * S.X.ι e = d x / δ x := by
  obtain ⟨e, he⟩ := sections_isomorphic_to_algebra hV
  obtain ⟨g, hg⟩ := sections_isomorphic_to_algebra hO
  obtain ⟨l, l₁, l₂⟩ := local_ring_lift S
  let _ := (S.π.appLE V O le).hom.toAlgebra
  let ρ : Γ(S.X.X, O) →+* S.X.X.functionField := (S.X.X.presheaf.germ O _ hO.2.1).hom
  have hg' : ∀ a, (g a : L) = S.X.ι (ρ a) := hg
  have const : ∀ a : Γ(S.T.X, V), ρ (algebraMap _ _ a) =
      algebraMap (Base S.π) S.X.X.functionField (S.T.X.presheaf.germ V _ (le hO.2.1) a) := fun a =>
    (S.X.X.presheaf.germ_res_apply (homOfLE le) _ hO.2.1 (S.π.app V a)).trans
      (S.π.germ_stalkMap_apply V _ (le hO.2.1) a).symm
  obtain ⟨δ', d₁, d₂, d₃⟩ := map_3 e.symm g.symm (fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [RingEquiv.symm_apply_eq, e.symm_apply_apply, Subtype.ext_iff, hg', const, algebra_map_R_to_gen_coe, he]
    exact ((lift_to_extended_index S _).trans (congrArg (fun z => algebraMap K L (S.T.ι z))
      (function_field_stalk_valuation.stalk_to_function_field_germ_compat (U := V) (z := S.π (genericPoint _)) (le hO.2.1) hV.2.1 a))).symm) h₁ h₂
  obtain ⟨x, rfl⟩ := g.surjective x
  have ex : (δ (g x)).1 = S.X.ι (ρ (δ' x)) := by rw [← hg', ← g.symm_apply_apply x, d₃]; simp
  rw [ex, map_ne_zero] at ne
  have cr : ∀ a, D (Base S.π) _ (ρ a) = (ρ (δ' a) / ρ (δ' x)) • D (Base S.π) _ (ρ x) := fun a => by
    rw [div_eq_inv_mul, mul_smul, ← derivation_commutation_under_ring_hom d₁ (D (Base S.π) _) ρ
      (fun a => (congrArg _ (const a)).trans (Derivation.map_algebraMap _ _)), inv_smul_smul₀ ne]
  obtain ⟨κ, hκ⟩ : ∃ κ : S.X.X.functionField, D (Base S.π) _ f = κ • D (Base S.π) _ (ρ x) := by
    obtain ⟨t, t₁, t₂, t₃⟩ := (stalk_is_quasi_equality_of_subrings hO hO.2.1).2 (S.X.ι f) (mem_R_iff_zero.2 ⟨f, stalk_function_field_algebra_map_id _ f⟩)
    obtain ⟨a, idempotent_commutes_with_a⟩ := g.surjective ⟨_, t₁⟩
    obtain ⟨b, matrix_dim⟩ := g.surjective ⟨_, t₃⟩
    obtain rfl : S.X.ι (ρ a) = t := (hg' a).symm.trans (congrArg Subtype.val idempotent_commutes_with_a)
    have eb' : ρ b = ρ a * f :=
      S.X.ι.injective (((hg' b).symm.trans (congrArg Subtype.val matrix_dim)).trans (map_mul ..).symm)
    have := cr b
    rw [eb', Derivation.leibniz, cr a, ← eq_sub_iff_add_eq, ← eq_inv_smul_iff₀ ((map_ne_zero _).1 t₂.1), smul_smul,
      ← sub_smul, smul_smul] at this
    exact ⟨_, this⟩
  have el := congrArg l hκ
  rw [l₁, l₂, l₂] at el
  have kappa_witness : κ ≠ 0 := fun z => ne' (by rw [el, z, map_zero, zero_mul])
  refine ⟨(ρ (δ' x) * κ)⁻¹, ⟨V, le, hO.2.1, hO.1, hV.1, δ', d₁, d₂, fun a => ?_⟩, ?_⟩
  · refine (cr a).trans ?_
    change _ = ρ (δ' a) • _
    rw [hκ, smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [el, ex, hg', map_inv₀, map_mul]
    have := (map_ne_zero S.X.ι).2 kappa_witness
    field_simp

end bounded_height_framework.filter_structure_shift_lift_convexity.derivation_quasi_equality_stalk
