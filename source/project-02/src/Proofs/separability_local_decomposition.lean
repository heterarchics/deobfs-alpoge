import Proofs.scheme_derivation_covering

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential smooth_proper_integral_curve TopologicalSpace
open scoped TensorProduct

namespace main_result_88
open IntermediateField

variable {E : Type} [Field E] [NumberField E] {C : smooth_proper_integral_curve E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {d : Derivation E C.field C.field} {t : C.field}

theorem bijective_scalar_multiplication (extended_scheme_structure_instance : main_prop_structure) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • omega_tprod E m (D E _ t) := by
  have hf : purely_transcendental E C.field := (extended_scheme_structure_instance.feasible_set_def E C).1
  have : FiniteDimensional E⟮t⟯ C.field := (extended_scheme_structure_instance.separating_polynomial_def E C.field hf.1).1 t ht
  exact (extended_scheme_structure_instance.powers E C.field hf.1 t m ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩).1

omit [NumberField E] in
theorem kaehler_differential_smul_height_kahler_differential_bounds (m : ℕ) (c : C.field) (ω : Ω[C.field⁄E]) : omega_tprod E m (c • ω) = c ^ m • omega_tprod E m ω := by
  simpa [omega_tprod] using (PiTensorProduct.tprod C.field).map_smul_univ (fun _ : Fin m => c) fun _ => ω

theorem lifted_polynomial (hI : Integral) (hM : full_reduction_structure_axioms C f i) {U : 𝒳.Opens} {y : 𝒳} (hy : y ∈ U) :
    genericPoint C.X ∈ i ⁻¹ᵁ U := by
  obtain ⟨_, e, hg, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
  change i (genericPoint C.X) ∈ U
  rw [hg]
  exact ((genericPoint_spec 𝒳).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

theorem local_deriv_bound (hP : affine_cover_pair) (hM : full_reduction_structure_axioms C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U δ} (h)
    (hU : good_parametrization_structure f U δ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (restrict_embedding_to_smaller_subalgebra C i U h) ∧ good_pair_for_derivation d B θ ∧ ∀ ϑ : Ω[C.field⁄E],
        (∀ a, D E C.field (restrict_embedding_to_smaller_subalgebra C i U h a) = restrict_embedding_to_smaller_subalgebra C i U h (δ a) • ϑ) ↔ ϑ = θ • D E _ t := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨B, θ, hB, hp, hθ⟩ := hP E (𝓞 E) C 𝒳 f i hM d hd U δ h hU
  refine ⟨B, θ, hB, hp, fun ϑ => ⟨fun h_threshold_pos => ?_, ?_⟩⟩
  · obtain ⟨z, hz, norm_nonneg_z, -⟩ := hp.gen ⊤ (fun _ => trivial) fun _ _ => trivial
    have hz' : z ∈ (B : Set C.field) := hz
    rw [hB] at hz'
    obtain ⟨a, rfl⟩ := hz'
    have h2 := h_threshold_pos a
    rw [hθ] at norm_nonneg_z
    rw [hD, hθ, mul_smul] at h2
    exact (smul_right_injective _ (left_ne_zero_of_mul norm_nonneg_z) h2).symm
  · rintro rfl a
    rw [hD, hθ, mul_smul]

theorem chain_polynomial (hP : affine_cover_pair) (hM : full_reduction_structure_axioms C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U h ϑ}
    (hU : monic_root_nondeg_deriv C f i U h ϑ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (restrict_embedding_to_smaller_subalgebra C i U h) ∧ good_pair_for_derivation d B θ ∧ ϑ = θ • D E _ t := by
  obtain ⟨δ, hδ, h_threshold_pos⟩ := hU
  obtain ⟨B, θ, hB, hp, hθ⟩ := local_deriv_bound hP hM h1 hD h hδ
  exact ⟨B, θ, hB, hp, (hθ ϑ).mp h_threshold_pos⟩

theorem number_field_primitive_element_for_finite_set (hI : Integral) (hP : affine_cover_pair) (hM : full_reduction_structure_axioms C f i) (h1 : d t = 1)
    (hD : ∀ u, D E _ u = d u • D E _ t) (y : 𝒳) : ∃ U h ϑ, y ∈ U ∧ monic_root_nondeg_deriv C f i U h ϑ := by
  obtain ⟨U, δ, hy, hU⟩ := hM.nodes y
  obtain ⟨B, θ, -, -, hθ⟩ := local_deriv_bound hP hM h1 hD (lifted_polynomial hI hM hy) hU
  exact ⟨U, _, _, hy, δ, hU, (hθ _).mpr rfl⟩

theorem mem_R_iff_zero (hP : affine_cover_pair) (hM : full_reduction_structure_axioms C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) (m : ℕ) (ω) :
    ω ∈ differential_submodule C f i m ↔ ∀ U h ϑ, monic_root_nondeg_deriv C f i U h ϑ → ∃ a, ω = restrict_embedding_to_smaller_subalgebra C i U h a • omega_tprod E m ϑ := by
  simp only [differential_submodule, Submodule.mem_iInf]
  refine forall₄_congr fun U h ϑ hU => ⟨fun hω => ?_, ?_⟩
  · obtain ⟨B, θ, hB, -⟩ := chain_polynomial hP hM h1 hD hU
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [map_add, add_smul]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : restrict_embedding_to_smaller_subalgebra C i U h a ∈ (B : Set C.field) := hB ▸ ⟨a, rfl⟩
      have hc : c • restrict_embedding_to_smaller_subalgebra C i U h a ∈ (B : Set C.field) := B.smul_mem ha c
      rw [hB] at hc
      obtain ⟨b, hb⟩ := hc
      exact ⟨b, by rw [hb, smul_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

theorem finite_cover_decomposition (hP : affine_cover_pair) (hC : abelian_data) (hM : full_reduction_structure_axioms C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t)
    (U : 𝒳 → 𝒳.Opens) (h : ∀ y, genericPoint C.X ∈ i ⁻¹ᵁ U y) (ϑ : 𝒳 → Ω[C.field⁄E]) (hy : ∀ y, y ∈ U y)
    (hU : ∀ y, monic_root_nondeg_deriv C f i (U y) (h y) (ϑ y)) : ∃ (n : ℕ) (y : Fin n → 𝒳)
      (B : Fin n → Subalgebra (𝓞 E) C.field) (θ : Fin n → C.field), atlas_condition d B θ ∧
        ∀ j, (B j : Set C.field) = .range (restrict_embedding_to_smaller_subalgebra C i _ (h (y j))) ∧ ϑ (y j) = θ j • D E _ t := by
  choose B θ hB hp hθ using fun y => chain_polynomial hP hM h1 hD (hU y)
  obtain ⟨n, y, hn⟩ := hC E (𝓞 E) C 𝒳 f i hM U hy
  refine ⟨n, y, fun j => B (y j), fun j => θ (y j), ⟨fun j => hp _, fun W hW => ?_⟩, fun j => ⟨hB _, hθ _⟩⟩
  obtain ⟨j, hj⟩ := hn W hW
  refine ⟨j, ?_⟩
  rw [hB]
  rintro _ ⟨a, rfl⟩
  exact hj _ a

theorem phi_in_module_generated_by_derivations (extended_scheme_structure_instance : main_prop_structure) (hP : affine_cover_pair) (hC : abelian_data) (hS : divisor_class_properties) (hM : full_reduction_structure_axioms C f i)
    (ht : Transcendental E t) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {m : ℕ} (hm : 0 < m) (φ : C.field)
    (H : ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ monic_root_nondeg_deriv C f i U h ϑ ∧
      φ • omega_tprod E m (D E _ t) = restrict_embedding_to_smaller_subalgebra C i U h a • omega_tprod E m ϑ) : φ ∈ kahler_span d m := by
  choose U h ϑ a hy hU ha using H
  obtain ⟨n, y, B, θ, hA, hB⟩ := finite_cover_decomposition hP hC hM h1 hD U h ϑ hy hU
  refine (hS E C.field (extended_scheme_structure_instance.feasible_set_def E C).1 d t m ht h1 hD hm φ).1 n B θ hA fun j => ?_
  have h2 := ha (y j)
  rw [(hB j).2, kaehler_differential_smul_height_kahler_differential_bounds, smul_smul] at h2
  have h3 : φ = _ := (bijective_scalar_multiplication extended_scheme_structure_instance ht m).1 h2
  rw [h3, mul_div_cancel_right₀ _ (pow_ne_zero m (hA.1 j).ne)]
  change _ ∈ (B j : Set C.field)
  rw [(hB j).1]
  exact ⟨_, rfl⟩

end main_result_88

open main_result_88 in
theorem main_result_88 : five_hypotheses_chain_to_opaque_conclusion := by
  intro extended_scheme_structure_instance hI hP hC hS E _ _ C 𝒳 f i m hM hm d t ht h1 hD
  choose U h ϑ hy hU using number_field_primitive_element_for_finite_set hI hP hM h1 hD
  obtain ⟨n, y, B, θ, hA, -⟩ := finite_cover_decomposition hP hC hM h1 hD U h ϑ hy hU
  refine ⟨⟨n, B, θ, hA⟩, fun φ => ?_⟩
  rw [mem_R_iff_zero hP hM h1 hD]
  constructor
  · intro H
    refine phi_in_module_generated_by_derivations extended_scheme_structure_instance hP hC hS hM ht h1 hD hm φ fun y => ?_
    obtain ⟨a, ha⟩ := H _ _ _ (hU y)
    exact ⟨_, _, _, a, hy y, hU y, ha⟩
  · intro H U h ϑ hU
    obtain ⟨B, θ, hB, hp, rfl⟩ := chain_polynomial hP hM h1 hD hU
    have h2 : _ ∈ (B : Set C.field) := (hS E C.field (extended_scheme_structure_instance.feasible_set_def E C).1 d t m ht h1 hD hm φ).2 B θ hp H
    rw [hB] at h2
    obtain ⟨a, ha⟩ := h2
    exact ⟨a, by rw [ha, kaehler_differential_smul_height_kahler_differential_bounds, smul_smul, div_mul_cancel₀ _ (pow_ne_zero m hp.ne)]⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
