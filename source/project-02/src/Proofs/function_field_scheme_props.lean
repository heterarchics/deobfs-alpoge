import Proofs.pderiv_lift_resultant

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential smooth_proper_integral_curve TopologicalSpace
open scoped TensorProduct

namespace prop_implication_chain_1_holds

variable {T 𝒳 : Scheme.{0}} [IsIntegral 𝒳]

theorem vanishing_at_product {y : 𝒳} {a b : 𝒳.functionField} (ha : regular_and_invertible y a) (hb : regular_and_invertible y b) : regular_and_invertible y (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem denominator_inv {y : 𝒳} {a : 𝒳.functionField} (ha : regular_and_invertible y a) : regular_and_invertible y a⁻¹ :=
  ⟨inv_ne_zero ha.1, ha.2.2, by rw [inv_inv]; exact ha.2.1⟩

theorem scaled_star_projection (extended_scheme_structure_instance : main_prop_structure) (f : 𝒳 ⟶ T) {U Z : 𝒳.Opens} {V W : T.Opens} (h : U ≤ f ⁻¹ᵁ V) (g : genericPoint 𝒳 ∈ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (θ : Ω[𝒳.functionField⁄Base f]) (a : Γ(T, V)) (b : Γ(𝒳, U))
    (hW : W = T.basicOpen a) (morphism_evaluation_at_points : Z = 𝒳.basicOpen b) (h' : Z ≤ f ⁻¹ᵁ W) (g' : genericPoint 𝒳 ∈ Z) (y : 𝒳)
    (hy : y ∈ Z) (H : letI := (f.appLE V U h).hom.toAlgebra
      ∃ δ : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧ ∀ x, D (Base f) 𝒳.functionField
        (𝒳.presheaf.germ U _ g x) = (𝒳.presheaf.germ U _ g (δ x) : 𝒳.functionField) • θ) :
    letI := (f.appLE W Z h').hom.toAlgebra
    ∃ (δ : Derivation Γ(T, W) Γ(𝒳, Z) Γ(𝒳, Z)) (c : 𝒳.functionField), derivation_is_jacobian δ ∧ regular_and_invertible y c ∧
      ∀ x, D (Base f) 𝒳.functionField (𝒳.presheaf.germ Z _ g' x) =
        (𝒳.presheaf.germ Z _ g' (δ x) : 𝒳.functionField) • c • θ := by
  subst hW morphism_evaluation_at_points
  let := (f.appLE V U h).hom.toAlgebra
  let := (f.appLE _ _ h').hom.toAlgebra
  obtain ⟨δ, hD, -, hδ⟩ := H
  have := hU.isLocalization_basicOpen b
  have := hV.isLocalization_basicOpen a
  obtain ⟨δ', hD', h_delta_prime_bound⟩ := derivation_localization_away Γ(T, T.basicOpen a) extended_scheme_structure_instance.jacobian_presentation (B' := Γ(𝒳, 𝒳.basicOpen b)) a b
    (fun x => by
      change (T.presheaf.map (homOfLE (T.basicOpen_le a)).op ≫ f.appLE _ _ h').hom x =
        (f.appLE V U h ≫ 𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le b)).op).hom x
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]) δ hD
  let γ : Γ(𝒳, U) →+* 𝒳.functionField := (𝒳.presheaf.germ U _ g).hom
  let γ' : Γ(𝒳, 𝒳.basicOpen b) →+* 𝒳.functionField := (𝒳.presheaf.germ _ _ g').hom
  have hres : ∀ x, γ' (algebraMap Γ(𝒳, U) Γ(𝒳, 𝒳.basicOpen b) x) = γ x :=
    fun x => TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hb : regular_and_invertible y (γ b) := ((extended_scheme_structure_instance.function_field_stalk_valuation 𝒳).2.2 U g b y (𝒳.basicOpen_le b hy)).2.mpr hy
  have hb' : regular_and_invertible y (-γ b) :=
    ⟨neg_ne_zero.mpr hb.1, neg_mem hb.2.1, by rw [inv_neg]; exact neg_mem hb.2.2⟩
  refine ⟨δ', (-γ b)⁻¹, hD', denominator_inv hb', fun x => ?_⟩
  have h0 : ∀ z, D (Base f) 𝒳.functionField (γ' (algebraMap Γ(𝒳, U) _ z)) =
      γ' (δ' (algebraMap Γ(𝒳, U) _ z)) • (-γ b)⁻¹ • θ := fun z => by
    rw [h_delta_prime_bound, map_mul, map_neg, hres, hres, hres, smul_smul, mul_right_comm, mul_inv_cancel₀ hb'.1, one_mul]
    exact hδ z
  obtain ⟨k, z, hz⟩ := IsLocalization.Away.surj b x
  rw [← map_pow] at hz
  have h1 := h0 z
  rw [← hz, map_mul, Derivation.leibniz, Derivation.leibniz, h0, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    add_smul, mul_smul, mul_smul, add_right_inj] at h1
  refine smul_right_injective _ ?_ h1
  rw [hres, map_pow]
  exact pow_ne_zero k hb.1

end prop_implication_chain_1_holds

open prop_implication_chain_1_holds in
theorem prop_implication_chain_1_holds : trace_to_commutator_formula_implication := by
  rintro extended_scheme_structure_instance T 𝒳 _ f U U' θ θ' y ⟨V, h, g, hU, hV, H⟩ ⟨V', h', g', hU', hV', H'⟩ hy hy' ⟨w, hw⟩
  obtain ⟨a, a', ha, hya⟩ := exists_basicOpen_le_affine_inter hV hV' (f y) ⟨h hy, h' hy'⟩
  obtain ⟨b, b', hb, hyb⟩ := exists_basicOpen_le_affine_inter hU hU' y ⟨hy, hy'⟩
  let Z := 𝒳.basicOpen b ⊓ f ⁻¹ᵁ T.basicOpen a
  have e1 : Z = 𝒳.basicOpen (b * f.appLE V U h a) := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE, ← inf_assoc, inf_eq_left.mpr (𝒳.basicOpen_le b)]
  have e2 : Z = 𝒳.basicOpen (b' * f.appLE V' U' h' a') := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_appLE, ← inf_assoc, inf_eq_left.mpr (𝒳.basicOpen_le b'), ← ha, ← hb]
  have poly_arg_vanishes : y ∈ Z := ⟨hyb, hya⟩
  have seq_toM : genericPoint 𝒳 ∈ Z := ((genericPoint_spec 𝒳).mem_open_set_iff Z.isOpen).mpr ⟨y, trivial, poly_arg_vanishes⟩
  have morphism_evaluation_at_points : IsAffineOpen Z := e1 ▸ hU.basicOpen _
  have hle : Z ≤ f ⁻¹ᵁ T.basicOpen a := inf_le_right
  let := (f.appLE _ _ hle).hom.toAlgebra
  obtain ⟨δ, c, hD, hc, hδ⟩ := scaled_star_projection extended_scheme_structure_instance f h g hU hV θ a _ rfl e1 hle seq_toM y poly_arg_vanishes H
  obtain ⟨δ', c', hD', hc', h_delta_prime_bound⟩ := scaled_star_projection extended_scheme_structure_instance f h' g' hU' hV' θ' a' _ ha e2 hle seq_toM y poly_arg_vanishes H'
  obtain ⟨s, hs⟩ := (extended_scheme_structure_instance.jacobian_presentation _ _).2 δ δ' hD hD'
  obtain ⟨s', hs'⟩ := (extended_scheme_structure_instance.jacobian_presentation _ _).2 δ' δ hD' hD
  let γ : Γ(𝒳, Z) →+* 𝒳.functionField := (𝒳.presheaf.germ Z _ seq_toM).hom
  have : Nonempty Z := ⟨⟨y, poly_arg_vanishes⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, γ (δ x) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hk : ∀ x, D (Base f) 𝒳.functionField (γ x) = 0 := fun x => by
      have h1 : D (Base f) 𝒳.functionField (γ x) = γ (δ x) • c • θ := hδ x
      rw [h1, hn, zero_smul]
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 Z morphism_evaluation_at_points
    obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, Z)) w
    have hpq' : γ p / γ q = w := hpq
    apply hw
    rw [← hpq', Derivation.leibniz_div, hk, hk, smul_zero, smul_zero, sub_self, smul_zero]
  have h1 : γ (δ' x) = γ s * γ (δ x) := by rw [hs, ← map_mul]; rfl
  have h2 : γ (δ x) = γ s' * γ (δ' x) := by
    rw [← map_mul]
    exact congrArg γ (DFunLike.congr_fun hs' x)
  have h3 : γ s' * γ s = 1 := by
    rw [h1, ← mul_assoc] at h2
    exact mul_right_cancel₀ hx (h2.symm.trans (one_mul _).symm)
  have transcendence_basis_implies_intermediate_field_generation : regular_and_invertible y (γ s) := ⟨right_ne_zero_of_mul_eq_one h3, ((extended_scheme_structure_instance.function_field_stalk_valuation 𝒳).2.2 Z seq_toM s y poly_arg_vanishes).1, by
    rw [← eq_inv_of_mul_eq_one_left h3]
    exact ((extended_scheme_structure_instance.function_field_stalk_valuation 𝒳).2.2 Z seq_toM s' y poly_arg_vanishes).1⟩
  refine ⟨c⁻¹ * (γ s * c'), vanishing_at_product (denominator_inv hc) (vanishing_at_product transcendence_basis_implies_intermediate_field_generation hc'), ?_⟩
  have h4 : γ (δ x) • c • θ = γ (δ' x) • c' • θ' := (hδ x).symm.trans (h_delta_prime_bound x)
  rw [h1, mul_comm, mul_smul] at h4
  have h5 : c • θ = γ s • c' • θ' := smul_right_injective _ hx h4
  rw [mul_smul, mul_smul, ← h5, smul_smul, inv_mul_cancel₀ hc.1, one_smul]

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
