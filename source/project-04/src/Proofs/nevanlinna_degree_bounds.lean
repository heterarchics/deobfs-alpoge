import Proofs.nevanlinna_characteristic

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.nevanlinna_degree_and_log_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

private theorem finsum_const_eq_ncard_mul_nevanlinna_degree_and_log_bounds {Y : Type} {F : Set Y} (hF : F.Finite) (c : ℝ) : ∑ᶠ _x ∈ F, c = F.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card F hF]

theorem degree_add_le_nevanlinna_degree_and_log_bounds (hC : C.valid_branch_chart) (hφ : C.log_asymptotic_bound φ δ) (hψ : C.log_asymptotic_bound ψ δ') :
    C.log_asymptotic_bound (φ + ψ) (δ + δ') := by
  obtain ⟨a, c, T, hT, h⟩ := (nevanlinna_characterization hC.1).1 hφ
  obtain ⟨a', c', T', hT', h'⟩ := (nevanlinna_characterization hC.1).1 hψ
  refine (nevanlinna_characterization hC.1).2 ⟨a + a', c + c', T ∪ T', hT.union hT', fun z hz => ?_⟩
  rw [mem_union, not_or] at hz
  simp only [Pi.add_apply]
  rw [finsum_mem_add_distrib (hC.2.2.2 _), Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (h z hz.1) (h' z hz.2)))
  congr 1
  ring

theorem degree_smul_le_nevanlinna_degree_and_log_bounds (hC : C.valid_branch_chart) (c : ℝ) (hφ : C.log_asymptotic_bound φ δ) : C.log_asymptotic_bound (c • φ) (c * δ) := by
  obtain ⟨a, b, T, hT, h⟩ := (nevanlinna_characterization hC.1).1 hφ
  refine (nevanlinna_characterization hC.1).2 ⟨c • a, |c| * b, T, hT, fun z hz => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum_mem, Finsupp.sum_smul_index (by simp)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg c))
  simp only [← abs_mul, mul_sub, Finsupp.mul_sum, mul_assoc]

theorem degree_self_bounded (sh : covering_basic_properties) (hC : C.valid_branch_chart) : C.log_asymptotic_bound C.α C.max_fiber_cardinality := by
  refine (nevanlinna_characterization hC.1).2 ⟨0, 0, _, punctured_disk_root_topology.nonzero_univariate_poly_finite_roots hC.1, fun z hz => ?_⟩
  have h : ∑ᶠ x ∈ C.fiber_of_p (fun _ => z), C.α x = ∑ᶠ _x ∈ C.fiber_of_p (fun _ => z), Real.log (1 + ‖z‖ ^ 2) :=
    finsum_mem_congr rfl fun x hx => by rw [structure_with_polynomial_data.α, show C.p x = _ from hx.2, punctured_disk_root_topology.norm_sq_eq_2]
  simp [h, finsum_const_eq_ncard_mul_nevanlinna_degree_and_log_bounds (hC.2.2.2 _), (sh 1 X C hC).2.1 _ hz]

theorem degree_le_of_pointwise_bound (sh : covering_basic_properties) (hC : C.valid_branch_chart) (hφ : C.log_asymptotic_bound φ δ) (hψ : C.log_asymptotic_bound ψ δ') {T : Set ℂ}
    (hT : T.Finite) {c : ℝ} (h : ∀ z ∉ T, ∀ x ∈ C.fiber_of_p (fun _ => z), φ x ≤ ψ x + c) : δ ≤ δ' := by
  refine nevanlinna_delta_monotone hC.1 hφ hψ (hT.union (punctured_disk_root_topology.nonzero_univariate_poly_finite_roots hC.1)) (c := C.max_fiber_cardinality * c) fun z hz => ?_
  rw [mem_union, not_or] at hz
  have hF := hC.2.2.2 fun _ => z
  rw [← (sh 1 X C hC).2.1 _ hz.2, ← finsum_const_eq_ncard_mul_nevanlinna_degree_and_log_bounds hF, ← finsum_mem_add_distrib hF,
    finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF]
  exact Finset.sum_le_sum fun x hx => h z hz.1 x (hF.mem_toFinset.1 hx)

theorem degree_pullback_mul_degree_cover (hC : C.valid_branch_chart) (hφ : C.log_asymptotic_bound φ δ) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {d : ℕ} (hπ : C.degree_d_covering π d) : (C.pull π).log_asymptotic_bound (φ ∘ π) (d * δ) := by
  obtain ⟨a, c, h⟩ := degree_smul_le_nevanlinna_degree_and_log_bounds hC d hφ
  refine ⟨a, c, fun s hs hs' => le_trans (le_of_eq ?_) (h s hs hs')⟩
  have hf : ∀ x ∈ C.fiber_of_p s, (π ⁻¹' {x}).Finite := fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)
  have e : (C.pull π).fiber_of_p s = ⋃ x ∈ C.fiber_of_p s, π ⁻¹' {x} := (biUnion_preimage_singleton π (C.fiber_of_p s)).symm
  rw [e, finsum_mem_biUnion (fun x _ y _ hxy => (disjoint_singleton.2 hxy).preimage π) (hC.2.2.2 s) hf]
  congr 3
  refine finsum_mem_congr rfl fun x hx => ?_
  rw [finsum_mem_congr (s := π ⁻¹' {x}) (f := φ ∘ π) (g := fun _ => φ x) rfl fun z hz => congrArg φ hz,
    finsum_const_eq_ncard_mul_nevanlinna_degree_and_log_bounds (hf x hx), ncard, hπ.2 x hx.1]
  simp

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.nevanlinna_degree_and_log_bounds
