module
public import Proofs.framed_variety_base_change

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']

def isomorphism_compatibility_condition (π : framed_variety_data F B) (π' : framed_variety_data F B') {𝒟 : base_changed_data_type F B T}
    {h_base_changed_data : base_changed_data_type F B' T'} (φ : 𝒟.strong_morphism_of_descent_data h_base_changed_data) : Prop :=
  (∀ v : normalized_weyl_element B F.coord, (φ.ring_hom_3 v : K) = v) ∧
    (∀ t (v : normalized_weyl_element B F.coord), φ.onFun (t ⊗ₜ v) = φ.map_coeff_addHom t ⊗ₜ φ.ring_hom_3 v) ∧ ∀ b i,
      algebraMap B' T' (π'.action_2 b * φ.onBase (π.graded_localization.minor π.base)) * φ.matrix b i =
        algebraMap B' T' (φ.onBase (π.iterate_residue π'.base b i))

def diagram_isomorphism_existence : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : framed_variety_data F B') (𝒟 : base_changed_data_type F B T) (h_base_changed_data : base_changed_data_type F B' T')
    (β : B →ₐ[R] B') (j : T →+* T'), (∀ b, algebraMap B' K (β b) = algebraMap B K b) →
    (∀ b, j (algebraMap B T b) = algebraMap B' T' (β b)) → π.canonical_base_change_spec 𝒟 → π'.canonical_base_change_spec h_base_changed_data →
      ∃ φ : 𝒟.strong_morphism_of_descent_data h_base_changed_data, φ.onBase = β ∧ φ.map_coeff_addHom = j ∧ isomorphism_compatibility_condition π π' φ

def main_conjunction_prop_valuation_ring_division_transfer : Prop := minor_determinant_identities → tensor_universal_property → adjoin_smooth_formally_smooth_transfer_valuation_ring_division_transfer_2 → diagram_isomorphism_existence

def base_change_measure_transfer : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : framed_variety_data F B') (𝒟 : base_changed_data_type F B T) (h_base_changed_data : base_changed_data_type F B' T')
    (μ : base_change_index_type 𝒟) (μ' : base_change_index_type h_base_changed_data) (φ : 𝒟.strong_morphism_of_descent_data h_base_changed_data), base_change_condition_prop F B T →
    π.canonical_base_change_spec 𝒟 → π'.canonical_base_change_spec h_base_changed_data → π.base_change_function_spec μ → π'.base_change_function_spec μ' →
    (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) → isomorphism_compatibility_condition π π' φ →
      μ.scaling_condition_determinant_construction_bilinear_forms μ' φ.tomorphism_of_descent_data 1 1

def main_implication_with_base_change : Prop := minor_determinant_identities → base_change_measure_transfer

def determinant_one_under_morphism : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : framed_variety_data F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : framed_variety_data F B') (𝒟 : base_changed_data_type F B T) (h_base_changed_data : base_changed_data_type F B' T')
    (φ : 𝒟.strong_morphism_of_descent_data h_base_changed_data), 0 < g → (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) →
    isomorphism_compatibility_condition π π' φ → φ.matrix.det = 1

def main_implication_with_det_one : Prop := minor_determinant_identities → determinant_one_under_morphism

def scale_power_two_conditions : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : framed_variety_data F B),
    (∀ E, F.scale (algebraMap R K (F.minor E)) =
      2 ^ (F.degree_field + g * F.natural_number_field) * algebraMap R K (F.minor E)) ∧
    ∀ E j f, F.scale (π.graded_localization.field E j f) =
      2 ^ (F.degree_field + (g - 1) * F.natural_number_field) * π.graded_localization.field E j (F.scale f)

def localization_2adic_surjectivity : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : geometric_data_bundle R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h →
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ ∧
    AddSubgroup.closure (⋃ d : ℤ, {v : normalized_weyl_element B F.coord | F.scale v = 2 ^ d * (v : K)}) = ⊤ ∧
    ∀ c (v : normalized_weyl_element B F.coord), (v : K) ∈ adjoin_subalgebra B F.coord c → v ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : normalized_weyl_element B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ adjoin_subalgebra B F.coord c})

def existence_of_good_lattice_valuation_ring_division_transfer : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : geometric_data_bundle R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T)
    (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h → π.canonical_base_change_spec 𝒟 →
      ∃ Γ : 𝒟.graded_torsor_data, grading_scale_condition Γ

theorem lattice_existence_from_hypotheses (h₁ : localization_2adic_surjectivity) (h₂ : geometric_data) (h₃ : adjoin_smooth_formally_smooth_transfer_valuation_ring_division_transfer_2) :
    existence_of_good_lattice_valuation_ring_division_transfer := by
  intro R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ e he hs
  obtain ⟨g₁, g₂, g₃⟩ := h₁ R K g F B h e he
  have hc := (h₃ B K _ F.coord F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin).1
  refine ⟨⟨fun d => {b | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b},
    fun d => {v | F.scale v = 2 ^ d * (v : K)}, fun _ _ hb => hb, g₁, g₂, fun c v boolean_component_weight => ?_,
    h₂ _ K (normalized_weyl_element B F.coord).val.toRingHom F.scale Subtype.val_injective g₂⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [hs.2.2.1] at boolean_component_weight ⊢
  exact AddSubgroup.closure_mono (Set.inter_subset_inter_right _ fun w hw => (hc c w).2 hw)
    (g₃ c v ((hc c v).1 boolean_component_weight))

def twist_property_def {𝒟 : base_changed_data_type F B T} (t : Tˣ) (φ : 𝒟.morphism_of_descent_data 𝒟) : Prop :=
  (∀ (d : ℤ) (r : T) (v : normalized_weyl_element B F.coord), F.scale v = 2 ^ d * (v : K) →
    φ.onFun (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * φ.map_coeff_addHom r) ⊗ₜ v) ∧
    φ.matrix = Matrix.diagonal fun i => ((t ^ (-cyclic_index_weight F i) : Tˣ) : T)

def twist_existence_under_scaling : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : geometric_data_bundle R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T)
    (h : R) [IsLocalization.Away h B] (Γ : 𝒟.graded_torsor_data) (t : Tˣ) (σ : T →+* T),
    π.canonical_base_change_spec 𝒟 → grading_scale_condition Γ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap B T (algebraMap R B r)) = (t : T) ^ d * algebraMap B T (algebraMap R B r)) →
      ∃ φ : 𝒟.morphism_of_descent_data 𝒟, φ.map_coeff_addHom = σ ∧ twist_property_def t φ

def scaling_implies_twist_existence_valuation_ring_division_transfer_2 : Prop := scale_power_two_conditions → tensor_universal_property → twist_existence_under_scaling

def measure_and_det_formula_under_twist : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : geometric_data_bundle R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [CommRing T]
    [Algebra B T] (π : framed_variety_data F B) (𝒟 : base_changed_data_type F B T) (μ : base_change_index_type 𝒟) (t : Tˣ)
    (φ : 𝒟.morphism_of_descent_data 𝒟), 0 < g → base_change_condition_prop F B T → π.canonical_base_change_spec 𝒟 → π.base_change_function_spec μ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.map_coeff_addHom (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r)) → twist_property_def t φ →
      μ.scaling_condition_determinant_construction_bilinear_forms μ φ 1 ((t ^ (F.helper_composition_qt + F.degree_field + (g - 1 : ℤ) * F.natural_number_field) :
        Tˣ) : T) ∧ φ.matrix.det = ((t ^ (-F.degree_field : ℤ) : Tˣ) : T)

def scaling_implies_measure_det_formula_valuation_ring_division_transfer_2 : Prop := scale_power_two_conditions → measure_and_det_formula_under_twist

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
