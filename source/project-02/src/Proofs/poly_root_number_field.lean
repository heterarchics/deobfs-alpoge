import Proofs.abelian_variety_nullstellensatz
import Proofs.homogeneous_vanishing_chain
import Proofs.ramification_galois_descent
import Proofs.additive_subgroup_transfer
import Proofs.homogeneous_vanishing_height
import Proofs.integral_coefficient_vanishing

namespace abelian_variety_computability.torque_structure.root_existence_number_field

open CategoryTheory AlgebraicGeometry MonObj valuation_height_bounds_3.derivation_height_main MvPolynomial

private theorem separating_homogeneous_polynomial_root_existence_number_field (S : number_field_setup) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.pointed_stalk_hom K} {p : S.G.pointed_stalk_hom S.E} (hp : p ∉ S.lifted_data_construction P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.lifted_data_construction P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.vanishing_condition_transcendence_setup (S.lifted_data_construction P) p := fun h => hp ((S.equivalence_iff P p).1 h)
  unfold number_field_setup.vanishing_condition_transcendence_setup at h
  push Not at h
  exact h

theorem trivial_additive_subgroup_from_dense_points (S : number_field_setup) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.pointed_stalk_hom K₀} (morphism_evaluation_at_points : S.lifted_data_construction Z = Set.univ) {H₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)}
    (h_mem_ideal : S.admissible_pair_transcendence_setup H₀ ⊤) : H₀ = ⊤ := by
  classical
  obtain ⟨-, hfi, -, K₁, _, _, _, _, Z₀, -, zero_set_exists⟩ := h_mem_ideal
  have hrel : H₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  have : H₀.FiniteIndex := ⟨hrel⟩
  let : Fintype (S.G.pointed_stalk_hom S.E ⧸ H₀) := Fintype.ofFinite _
  have main_bound_applied : ∀ c p : S.G.pointed_stalk_hom S.E, p ∈ S.lifted_data_construction (Z₀ + S.const K₁ c) ↔ -c + p ∈ H₀ := by
    intro c p
    rw [number_field_setup.stabilizer_translation.add_const_2, zero_set_exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∃ c : S.G.pointed_stalk_hom S.E, ∀ y, -c + y ∈ H₀ := by
    by_contra hno
    push Not at hno
    choose y hyc using hno
    choose q e hq hqc hq_mem using fun c => separating_homogeneous_polynomial_root_existence_number_field S ((main_bound_applied c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.pointed_stalk_hom S.E ⧸ H₀)).image Quotient.out
    have hZT : aeval Z.1.rep (∏ c ∈ T, q c) = 0 := by
      refine (S.equivalence_iff Z Z).2 (fun _ _ _ h0 => h0) _ _
        (IsHomogeneous.prod T q e fun c _ => hq c) fun p _ => ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.pointed_stalk_hom S.E ⧸ H₀)))
        (hqc _ p ((main_bound_applied _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    rw [map_prod, Finset.prod_eq_zero_iff] at hZT
    obtain ⟨c, -, hc⟩ := hZT
    have hmem : y c ∈ S.lifted_data_construction Z := morphism_evaluation_at_points ▸ Set.mem_univ _
    exact hq_mem c (hmem (q c) (e c) (hq c) hc)
  obtain ⟨c, hc⟩ := house_one_le_one_house_function_and_theta_polynomials
  have hc0 : -c ∈ H₀ := by simpa using hc 0
  exact eq_top_iff.2 fun y _ => by simpa using H₀.add_mem (H₀.neg_mem hc0) (hc y)

theorem existence_of_mth_root_in_number_field (finite_level_property_holds : finite_level_property) (model_bounded_2 : power_annihilation) (presentation : property_jacobian_ideal)
    (main_result_180 : liouville_zero_set_property) (divisibility_closure_existence : divisibility_closure_condition) (K : setup_hypotheses_bundle) [NumberField K] (A : proper_integral_group_scheme K)
    (m : ℕ) (hm : m ≠ 0) (P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) : ∃ Q, Q ^ m = P := by
  obtain ⟨_, ⟨c⟩⟩ := finite_level_property_holds K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (implies_opaque_from_opaque.map_ne_zero_2 c)
  obtain ⟨n, ρ, ω, G', f, hρ, span, closed, hΛ, hf⟩ := implies_opaque_from_opaque.existence_of_polynomial_model model_bounded_2 presentation c
  have hirr := finite_place_norm_bounds_2.empty_set_implies main_result_180 hρ hΛ hf
  obtain ⟨cyclotomic_field_class, _, _, o, ξ, h_inr_eq_one, gauge_condition, hadj, hξ⟩ := finite_place_norm_bounds_2.surj_units_and_elements (E := hypothesis_bundle_discriminant_height_main) hρ hirr
  have hgen := finite_place_norm_bounds_2.evaluation_vector_satisfies_good_point (ω := ω) hρ hΛ h_inr_eq_one gauge_condition hadj
    fun q e hq => finite_place_norm_bounds_2.homogeneous_vanishing_equivalence hρ hirr h_inr_eq_one hξ hq
  have : IsAlgClosure K hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : number_field_setup :=
    { k := K, r := r, «ι» := Fin n, ρ := ρ, homogeneous := hρ, ω := ω, G := G', spanning := span
      closed := closed, E := hypothesis_bundle_discriminant_height_main }
  obtain ⟨K₀, _, _, _, _, Z, -, morphism_evaluation_at_points⟩ := S.existence_of_special_extension_derivation_height_main divisibility_closure_existence (K := cyclotomic_field_class) hgen
  obtain ⟨H₀, h_mem_ideal⟩ := divisibility_closure_existence S ⊤ fun p _ => AddSubgroup.mem_top p
  have htop := trivial_additive_subgroup_from_dense_points S morphism_evaluation_at_points h_mem_ideal
  obtain ⟨-, -, gauss_valuation_on_polynomials, -⟩ := h_mem_ideal
  obtain ⟨s, -, hs⟩ := gauss_valuation_on_polynomials m hm (f (.ofMul P)) (htop ▸ AddSubgroup.mem_top _)
  refine ⟨(f.symm s).toMul, Additive.ofMul.injective ?_⟩
  rw [ofMul_pow, ofMul_toMul, ← map_nsmul]
  change f.symm (m • s) = _
  rw [hs, f.symm_apply_apply]

end abelian_variety_computability.torque_structure.root_existence_number_field
