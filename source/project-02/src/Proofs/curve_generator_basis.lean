import Proofs.hahn_series_base_change_3
import Proofs.ring_span_coeff_tsum

noncomputable section

open scoped LaurentSeries TensorProduct

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ideal_integral_closure.curve_generators_and_smoothness

open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {R : Type} [CommRing R] {g : ℕ}

def adjoin_element_outside_support (C : step_function_structure_matrix_step_filtration_foundations R g) (l : {l : ℕ // l ∉ C.cardinality_delta_norm_bounds}) : C.ring :=
  ⟨C.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

private theorem scalar_mul_coe_subalgebra {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : (c • y).1 = c • y.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, hahn_algebra_map_single_zero, HahnSeries.single_zero_mul_eq_smul]

theorem generators_linearly_independent {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) : LinearIndependent R (adjoin_element_outside_support C) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) hs
  simp only [AddSubmonoidClass.coe_finsetSum, scalar_mul_coe_subalgebra, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, adjoin_element_outside_support] at h
  rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), hC.valuation_subring_span_decomposition i.1 i.2 i.1 i.2] at h
  · simpa using h
  · intro j _ hji
    have kernel_nonzero : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hC.valuation_subring_span_decomposition j.1 j.2 i.1 i.2]
    simp [kernel_nonzero]

theorem ring_spanned_by_generators {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) :
    (⊤ : Submodule R C.ring) ≤ Submodule.span R (Set.range (adjoin_element_outside_support C)) := by
  classical
  intro y _
  let S := (coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization.hahn_series_neg_coeff_finite_support y.1).toFinset
  let w : ℕ → C.ring := fun l => if h : l ∈ C.cardinality_delta_norm_bounds then 0 else y.1.coeff (-(l : ℤ)) • adjoin_element_outside_support C ⟨l, h⟩
  have hw : ∀ l, w l ∈ Submodule.span R (Set.range (adjoin_element_outside_support C)) := fun l => by
    by_cases h : l ∈ C.cardinality_delta_norm_bounds
    · simp only [w, h, ↓reduceDIte]; exact zero_mem _
    · simp only [w, h, ↓reduceDIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw' : ∀ l, (w l).1 = y.1.coeff (-(l : ℤ)) • C.f l := fun l => by
    by_cases h : l ∈ C.cardinality_delta_norm_bounds
    · simp only [w, h, ↓reduceDIte, ZeroMemClass.coe_zero, hC.zero l h, smul_zero]
    · simp only [w, h, ↓reduceDIte, scalar_mul_coe_subalgebra, adjoin_element_outside_support]
  have hy : y.1 = ∑ l ∈ S, y.1.coeff (-(l : ℤ)) • C.f l := by
    conv_lhs => rw [(coefficient_bundle.smooth_approximation_tools_2.ring_span_characterization.hasse_deriv_factorization.ring_iff_finite_sum_expansion C hC y.1).1 y.2]
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, S]
    intro h0
    exact hl (by simp [h0])
  have hz : (∑ l ∈ S, w l) = y := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hy]
    exact Finset.sum_congr rfl fun l _ => hw' l)
  rw [← hz]
  exact Submodule.sum_mem _ fun l _ => hw l

def basis_extension {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) : Module.Basis {l : ℕ // l ∉ C.cardinality_delta_norm_bounds} R C.ring :=
  Module.Basis.mk (generators_linearly_independent hC) (ring_spanned_by_generators hC)

theorem basis_element_is_power {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (l : {l : ℕ // l ∉ C.cardinality_delta_norm_bounds}) :
    basis_extension hC l = adjoin_element_outside_support C l := by
  simp [basis_extension]

def pair_data_map (C : step_function_structure_matrix_step_filtration_foundations R g) {L : Type} [CommRing L] (ρ : R →+* L) : C.ring →+* (C.map ρ).ring :=
  ((bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.BaseChange.hahn_series_map_ring_hom_hahn_series_linear_maps ρ).comp (C.ring.val : C.ring →+* R⸨X⸩)).codRestrict
    (C.map ρ).ring fun y => bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.BaseChange.map_ring_membership ρ y.2

theorem formally_smooth_map {R : Type} [CommRing R] {g : ℕ} (C : step_function_structure_matrix_step_filtration_foundations R g)
    (hC : C.good_hypotheses) [Algebra.FormallySmooth R C.ring] {L : Type} [Field L] (ρ : R →+* L) :
    Algebra.FormallySmooth L (C.map ρ).ring := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (C.map ρ).ring := ((algebraMap L (C.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (C.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : C.ring →ₐ[R] (C.map ρ).ring :=
    { pair_data_map C ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [hahn_algebra_map_single_zero, bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.BaseChange.hahn_series_map_single, hahn_algebra_map_single_zero] }
  let e₀ : L ⊗[R] C.ring →ₐ[L] (C.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let block_count_from_fintype := Algebra.TensorProduct.basis L (basis_extension hC)
  have frame_derivative_formula : ∀ i, e₀ (block_count_from_fintype i) = ⟨(C.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, basis_element_is_power]
    rfl
  have hli : LinearIndependent L fun i => e₀ (block_count_from_fintype i) := by
    have h := generators_linearly_independent (bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.BaseChange.map_preserves_surjectivity ρ hC)
    have heq : (fun i : {l : ℕ // l ∉ C.cardinality_delta_norm_bounds} => e₀ (block_count_from_fintype i)) = adjoin_element_outside_support (C.map ρ) :=
      funext fun i => by rw [frame_derivative_formula]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (block_count_from_fintype i)) ∘ₗ block_count_from_fintype.repr.toLinearMap :=
      block_count_from_fintype.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (block_count_from_fintype i)) ∘ₗ block_count_from_fintype.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (block_count_from_fintype i)) from hli).comp
        block_count_from_fintype.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (C.map ρ).ring ≤ e₀.range.map (C.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.ideal_integral_closure.curve_generators_and_smoothness
