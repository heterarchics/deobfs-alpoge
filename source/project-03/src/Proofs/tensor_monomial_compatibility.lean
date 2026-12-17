module
public import Proofs.diagram_isomorphism_measure

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

private theorem submodule_le_span {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (m : ℕ) :
    span_power B y m ≤ Submodule.span B (Set.range (finsupp_single_sum y : (Fin m → ι) → K)) := by
  induction m with
  | zero =>
    rw [span_power, pow_zero, Submodule.one_eq_span]
    exact Submodule.span_mono (by rintro _ rfl; exact ⟨Fin.elim0, by simp [finsupp_single_sum]⟩)
  | succ m ih =>
    rw [span_power, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨Fin.snoc β a, by simp [finsupp_single_sum, Fin.prod_univ_castSucc]⟩

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
  {π : framed_variety_data F B} {π' : framed_variety_data F B'} {𝒟 : base_changed_data_type F B T} {h_base_changed_data : base_changed_data_type F B' T'}
  {φ : 𝒟.strong_morphism_of_descent_data h_base_changed_data}

private theorem phi_preserves_monomial_basis (hφ : isomorphism_compatibility_condition π π' φ) (a : F.base_type) :
    φ.onFun (base_change_pole_unit F B T a) = base_change_pole_unit F B' T' a := by
  change φ.onFun ((1 : T) ⊗ₜ (ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a : normalized_weyl_element B F.coord)) =
    (1 : T') ⊗ₜ (ratio_is_unit B' F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a : normalized_weyl_element B' F.coord)
  rw [hφ.2.1, map_one]
  exact congrArg _ (Subtype.ext (hφ.1 _))

private theorem phi_commutes_with_algebra_map (hs : π.canonical_base_change_spec 𝒟) (hs' : π'.canonical_base_change_spec h_base_changed_data) (b : B) :
    φ.map_coeff_addHom (algebraMap B T b) = algebraMap B' T' (φ.onBase b) := by
  have h := φ.base_map_compat b
  rw [hs.1, hs'.1] at h
  exact h.symm

omit [Algebra R B] [Algebra R B'] in
private theorem onFun_respects_scalar_multiplication (t : T) (z : T ⊗[B] normalized_weyl_element B F.coord) :
    φ.onFun (t • z) = φ.map_coeff_addHom t • φ.onFun z := by
  rw [Algebra.smul_def, map_mul, φ.map_alg_hom_2, ← Algebra.smul_def]

variable (π π' φ) in
private def matrix_transfer_structure (t : T ⊗[B] span_power B F.coord (F.order + 2)) : Prop :=
  ∃ t' : T' ⊗[B'] span_power B' F.coord (F.order + 2),
    base_change_linear_map F B' T' _ t' = φ.onFun (base_change_linear_map F B T _ t) ∧
      ∀ l, linear_map_tensor_base_change B' T' (π'.form l) t' = φ.map_coeff_addHom (linear_map_tensor_base_change B T (π.form l) t)

private theorem matrix_transfer_structure.add {t s : T ⊗[B] span_power B F.coord (F.order + 2)}
    (ht : matrix_transfer_structure π π' φ t) (hs : matrix_transfer_structure π π' φ s) : matrix_transfer_structure π π' φ (t + s) := by
  obtain ⟨t', ht₁, ht₂⟩ := ht
  obtain ⟨s', hs₁, hs₂⟩ := hs
  exact ⟨t' + s', by simp [ht₁, hs₁], fun l => by simp [ht₂, hs₂]⟩

private theorem tensor_compatibility_holds_for_all (hφ : isomorphism_compatibility_condition π π' φ) (hs : π.canonical_base_change_spec 𝒟)
    (hs' : π'.canonical_base_change_spec h_base_changed_data) (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r)
    (t : T ⊗[B] span_power B F.coord (F.order + 2)) : matrix_transfer_structure π π' φ t := by
  have hle : Submodule.span B (Set.range (finsupp_single_sum F.coord : (Fin (F.order + 2) → _) → K)) ≤
      span_power B F.coord (F.order + 2) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 (finsupp_single_sum_in_chart_scheme_span B F.coord))
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => exact ht.add hs
  | tmul r s =>
    obtain ⟨s, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := s
    refine Submodule.span_induction
      (p := fun x hx => ∀ r, matrix_transfer_structure π π' φ (r ⊗ₜ ⟨x, hle hx⟩)) ?_ ?_ ?_ ?_
      (submodule_le_span F.coord _ aeval_homogeneous_scaling_span_integrality_transcendence) r
    · rintro _ ⟨γ, rfl⟩ r
      refine ⟨φ.map_coeff_addHom r ⊗ₜ ⟨finsupp_single_sum F.coord γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩, ?_, fun l => ?_⟩
      · simp only [LinearMap.baseChange_tmul, hφ.2.1]
        exact congrArg _ (Subtype.ext (by rw [hφ.1]; rfl))
      · simp [linear_map_tensor_base_change, π.form_eq, π'.form_eq, Algebra.smul_def,
          phi_commutes_with_algebra_map hs hs', hR]
    · intro r
      have h0 : (⟨0, hle (zero_mem _)⟩ : span_power B F.coord (F.order + 2)) = 0 := rfl
      rw [h0, tmul_zero]
      exact ⟨0, by simp, fun l => by simp⟩
    · intro x y hx hy ihx ihy r
      have h := (ihx r).add (ihy r)
      rwa [← tmul_add] at h
    · intro b x hx ih r
      have h := ih (b • r)
      rwa [smul_tmul] at h

private theorem minor_determinant_expansion (cone_satisfaction_2 : base_change_condition_prop F B T) (hs : π.canonical_base_change_spec 𝒟) (ω : 𝒟.triple_from_pair)
    (E : Fin g → F.base_type_2) (j : Fin g) :
    ∃ t, algebraMap B T (π.graded_localization.minor π.base) • base_change_linear_map F B T (F.order + 2) t =
      ∑ i, algebraMap B T (π.iterate_residue E j i) • (ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i := by
  have hz : ∑ i, algebraMap B T (π.iterate_residue E j i) • (ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i ∈
      𝒟.degree_submodule (F.order + 2) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ω.2 i trivial)
  obtain ⟨s, hs'⟩ := ((cone_satisfaction_2.2.2.2.2 (F.order + 2) (by omega)).2 _).1 fun c => by
    simpa only [hs.2.2.2.1, hs.2.2.2.2.1] using hz c
  obtain ⟨u, hu⟩ := π.h_minor_is_unit.map (algebraMap B T)
  refine ⟨(↑u⁻¹ : T) • s, ?_⟩
  rw [map_smul, smul_smul, ← hu, Units.mul_inv, one_smul, hs']

private theorem minor_determinant_transfer (hF : minor_determinant_identities) (hφ : isomorphism_compatibility_condition π π' φ)
    (hs : π.canonical_base_change_spec 𝒟) (hs' : π'.canonical_base_change_spec h_base_changed_data)
    (hR : ∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) (ω : 𝒟.triple_from_pair)
    (E : Fin g → F.base_type_2) (j : Fin g) {t : T ⊗[B] span_power B F.coord (F.order + 2)}
    {t' : T' ⊗[B'] span_power B' F.coord (F.order + 2)}
    (ht : algebraMap B T (π.graded_localization.minor π.base) • base_change_linear_map F B T _ t =
      ∑ i, algebraMap B T (π.iterate_residue E j i) • (ω : Fin g → T ⊗[B] normalized_weyl_element B F.coord) i)
    (ht' : base_change_linear_map F B' T' _ t' = φ.onFun (base_change_linear_map F B T _ t)) :
    algebraMap B' T' (π'.graded_localization.minor π'.base) • base_change_linear_map F B' T' _ t' =
      ∑ b, algebraMap B' T' (π'.iterate_residue E j b) •
        (φ.push ω : Fin g → T' ⊗[B'] normalized_weyl_element B' F.coord) b := by
  have exists_orthogonal_nilpotent_element : ∀ E, φ.onBase (π.graded_localization.minor E) = π'.graded_localization.minor E := fun E => by
    rw [π.as_determinant, hR, π'.as_determinant]
  have hw : ∀ i, φ.onBase (π.action_2 i) = first_entry_indicator (π'.graded_localization.minor π.base) i := by
    intro i
    simp only [framed_variety_data.action_2, first_entry_indicator]
    split_ifs <;> simp [exists_orthogonal_nilpotent_element]
  have h_matrix_def := fun b i => hφ.2.2 b i
  simp only [framed_variety_data.iterate_residue, map_mul, exists_orthogonal_nilpotent_element, hw] at h_matrix_def
  have h := congrArg φ.onFun ht
  simp only [onFun_respects_scalar_multiplication, map_sum, ← ht', phi_commutes_with_algebra_map hs hs', framed_variety_data.iterate_residue, map_mul, exists_orthogonal_nilpotent_element,
    hw] at h
  have hunit : IsUnit (algebraMap B' T' (π'.graded_localization.minor π.base)) := by
    simpa [exists_orthogonal_nilpotent_element] using (π.h_minor_is_unit.map φ.onBase).map (algebraMap B' T')
  refine (hunit.smul_left_cancel).1 ?_
  rw [smul_comm, h]
  simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.morphism_of_descent_data.push, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have proper_subgroup_existence := (hF B' K F.base_type F.base_type_2 g F.coord π'.graded_localization π'.injective).2.1
    π'.base E j (π.base a)
  rw [← mul_assoc, ← map_mul, proper_subgroup_existence, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [framed_variety_data.iterate_residue, map_mul]
  linear_combination (-algebraMap B' T' (π'.graded_localization.minor (Function.update E j (π'.base b))))
    * h_matrix_def b a

theorem main_implication_with_base_change_holds : main_implication_with_base_change := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_base_changed_data μ μ' φ cone_satisfaction_2 hs hs' hμ hμ' hR hφ
  refine ⟨fun β => ?_, ?_⟩
  · rw [one_smul, hμ.1, hμ'.1, map_prod]
    exact Finset.prod_congr rfl fun i _ => phi_preserves_monomial_basis hφ (β i)
  · rintro ⟨E, j, l⟩ ω
    obtain ⟨t, ht⟩ := minor_determinant_expansion cone_satisfaction_2 hs ω E j
    obtain ⟨t', ht'₁, ht'₂⟩ := tensor_compatibility_holds_for_all hφ hs hs' hR t
    rw [one_mul, hμ.2 E j l ω t ht, ← ht'₂,
      hμ'.2 E j l _ t' (minor_determinant_transfer hF hφ hs hs' hR ω E j ht ht'₁)]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
