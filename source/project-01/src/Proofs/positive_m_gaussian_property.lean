module
public import Proofs.character_fourier_theta
public import Proofs.shifted_lattice_config

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

theorem positive_M_implies_property {M : ℕ} (hM : 0 < M) : linear_independence_preservation_gaussian_theta_transformations_3 g M := by
  intro ι F hF hK
  set K := IntermediateField.adjoin ℚ {root_of_unity_exponential M}
  have eval_homogeneous_scaling_integral_nullstellensatz : ∀ (k : K) (x : localized_ring_gaussian_theta_transformations g), k • x = (k : ℂ) • x := fun _ _ => rfl
  have h_admissible_representability : ∀ i, admissible_series_representability (adjoined_subfield M) M (F i) := fun i =>
    member_of_family_satisfies_property hM (subalgebra_contains_target g M (hF i))
  have hcoeff : ∀ i d m, fourier_transform_linear_map M d m (F i) ∈ K := fun i d m => (h_admissible_representability i).fourier_coefficient_in_subfield hM d m
  rw [linearIndependent_iff'] at hK ⊢
  intro s c hc
  let b := Module.Free.chooseBasis K ℂ
  have key : ∀ j, ∀ i ∈ s, b.repr (c i) j = 0 := by
    intro j
    apply hK s (fun i => b.repr (c i) j)
    simp only [eval_homogeneous_scaling_integral_nullstellensatz]
    have h_log_height_bound_5 : admissible_series_representability ⊤ M (∑ i ∈ s, ((b.repr (c i) j : K) : ℂ) • F i) := by
      refine Finset.sum_induction _ (admissible_series_representability ⊤ M) (fun _ _ => admissible_series_representability.add) ?_ ?_
      · simpa using admissible_algebra_map (g := g) (L := ⊤) M (Subfield.zero_mem _)
      · intro i _
        exact ((h_admissible_representability i).mono le_top).smul (Subfield.mem_top _)
    refine h_log_height_bound_5.fourier_coefficients_determine_F hM fun d m => ?_
    have h0 := congrArg (fourier_transform_linear_map M d m) hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
    let a : ι → K := fun i => ⟨fourier_transform_linear_map M d m (F i), hcoeff i d m⟩
    have h1 : ∑ i ∈ s, a i • c i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    have h2 := congrArg (fun z => b.repr z j) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    have h3 : ∑ i ∈ s, (a i : ℂ) * ((b.repr (c i) j : K) : ℂ) = 0 := by
      have := congrArg (fun z : K => (z : ℂ)) h2
      push_cast at this
      exact this
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← h3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  intro i hi
  exact (b.repr.map_eq_zero_iff).1 (Finsupp.ext fun j => key j i hi)

end bounded_height_framework_2.gaussian_theta_transformations
