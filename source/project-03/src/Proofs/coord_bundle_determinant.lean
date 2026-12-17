module
public import Proofs.minor_divisibility_lifting

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

namespace framed_variety_data

variable (π : framed_variety_data F B)

private def coord_linear_map :
    span_power B F.coord F.order →ₗ[B] (Fin g → F.base_type_2) × Fin g × F.monic_homogeneous_degree_condition → B where
  toFun s l := π.form l.2.2
    ⟨_, π.graded_localization.field_preserves_ideal_up_to_power F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system l.1 l.2.1 F.origin s.2⟩
  map_add' s t := by
    ext l
    rw [Pi.add_apply, ← map_add]
    congr 1
    ext
    simp [add_div, mul_add]
  map_smul' b s := by
    ext l
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp [smul_div_assoc]

private theorem coord_map_vanishes_on_special_section :
    π.coord_linear_map ⟨F.coord F.origin ^ F.order, power_in_valuation_ring _ _ _⟩ = 0 := by
  ext l
  refine (congrArg (π.form l.2.2) (Subtype.ext ?_)).trans (map_zero _)
  simp [div_self (pow_ne_zero F.order (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin))]

private theorem determinant_vanishes (s : Fin (F.rank + 1) → span_power B F.coord F.order)
    (γ : Fin (F.rank + 1) → (Fin g → F.base_type_2) × Fin g × F.monic_homogeneous_degree_condition) :
    (Matrix.of fun i j => π.coord_linear_map (s j) (γ i)).det = 0 := by
  have : IsDomain B := π.injective.isDomain (algebraMap B K)
  let one : span_power B F.coord F.order := ⟨F.coord F.origin ^ F.order, power_in_valuation_ring _ _ _⟩
  have not_indep_x : ¬LinearIndependent B fun k => Option.elim k one s := fun h => by
    have := h.cardinal_le_rank.trans π.rank_le
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp not_indep_x
  have hsum : ∑ j, c (some j) • π.coord_linear_map (s j) = 0 := by
    have house_one_le_one_house_function_and_theta_polynomials : π.coord_linear_map one = 0 := π.coord_map_vanishes_on_special_section
    have h1 : π.coord_linear_map (c none • Option.elim none one s) = 0 := by
      rw [map_smul]
      exact (congrArg _ house_one_le_one_house_function_and_theta_polynomials).trans (smul_zero _)
    have := congrArg π.coord_linear_map hc
    rw [Fintype.sum_option, map_add, h1, zero_add, map_sum] at this
    simpa only [map_smul, Option.elim, map_zero] using this
  have kernel_nonzero : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have k_nonneg : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply π.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, k_nonneg, one, Algebra.smul_def, F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (k_nonneg j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, kernel_nonzero, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsum (γ i)

end framed_variety_data

private theorem tensor_span_top {M : Type} [AddCommGroup M] [Module B M] :
    Submodule.span T (Set.range fun s : M => (1 : T) ⊗ₜ[B] s) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x with
  | tmul a s =>
    rw [show a ⊗ₜ[B] s = a • ((1 : T) ⊗ₜ[B] s) by rw [smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private theorem mem_submodule_iff_range_of_map {π : framed_variety_data F B} {𝒟 : base_changed_data_type F B T} (cone_satisfaction_2 : base_change_condition_prop F B T)
    (h_log_height_4 : π.canonical_base_change_spec 𝒟) (z : T ⊗[B] normalized_weyl_element B F.coord) :
    z ∈ 𝒟.degree_submodule F.order ↔ z ∈ LinearMap.range (base_change_linear_map F B T F.order) := by
  obtain ⟨-, -, -, eventually_near_zero, degree_bound_eq_2, -⟩ := h_log_height_4
  rw [← (cone_satisfaction_2.2.2.2.2 F.order le_rfl).2 z]
  change (∀ c, 𝒟.pole c ^ F.order * z ∈ 𝒟.adjoin_subalgebra c) ↔ _
  simp only [eventually_near_zero, degree_bound_eq_2]

theorem form_formula_implies_rank_property_valuation_ring_division_transfer_3 : form_formula_implies_rank_property_valuation_ring_division_transfer_2 := by
  intro group_convolution_form R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ cone_satisfaction_2 h_log_height_4 hp_prime_exists z γ
  have hmem : ∀ t, base_change_linear_map F B T F.order t ∈ 𝒟.degree_submodule F.order := fun t =>
    (mem_submodule_iff_range_of_map cone_satisfaction_2 h_log_height_4 _).2 ⟨t, rfl⟩
  let v : T ⊗[B] span_power B F.coord F.order →ₗ[T] Fin (F.rank + 1) → T :=
    LinearMap.pi fun i => μ.form (γ i) ∘ₗ 𝒟.derivation_map_descent_data_morphisms_pole_submodules ∘ₗ
      (base_change_linear_map F B T F.order).codRestrict _ hmem
  let Φ := (Matrix.detRowAlternating (n := Fin (F.rank + 1)) (R := T)).compLinearMap v
  have hΦ : Φ.toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (g := fun _ s => (1 : T) ⊗ₜ[B] s)
      (fun _ => tensor_span_top) fun s => ?_
    have boolean_component_weight : ∀ j i, v ((1 : T) ⊗ₜ[B] s j) i =
        algebraMap B T (π.coord_linear_map (s j) (γ i)) := fun j i =>
      group_convolution_form R K g F B T π 𝒟 μ h_log_height_4 hp_prime_exists (s j) _ (LinearMap.baseChange_tmul _ _ _)
        (γ i).1 (γ i).2.1 (γ i).2.2
    change (Matrix.of fun j i => v ((1 : T) ⊗ₜ[B] s j) i).det = 0
    simp_rw [boolean_component_weight]
    rw [← Matrix.det_transpose]
    refine ((RingHom.map_det (algebraMap B T) _).symm.trans ?_).trans (map_zero (algebraMap B T))
    exact congrArg _ (π.determinant_vanishes s γ)
  choose t ht using fun j => (mem_submodule_iff_range_of_map cone_satisfaction_2 h_log_height_4 _).1 (z j).2
  have hz : ∀ j, (base_change_linear_map F B T F.order).codRestrict _ hmem (t j) = z j := fun j =>
    Subtype.ext (ht j)
  rw [← Matrix.det_transpose]
  refine Eq.trans ?_ (congrArg (fun φ => φ t) hΦ)
  change _ = (Matrix.of fun j i => v (t j) i).det
  congr 1
  ext j i
  simp [v, hz]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
