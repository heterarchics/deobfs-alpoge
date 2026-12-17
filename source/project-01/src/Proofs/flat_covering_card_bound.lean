module

public import Proofs.exponentiation_tensor_bounds
import Proofs.analytic_bound_limit

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

open flat_instance_coproduct_construction in
theorem flat_covering_card_bound (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, weighted_family (𝒜 σ)} (hu : vanishing_weight_condition 𝒰 u) {c₀ : C}
    (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).multivariate_polynomial_data_witt_vector_valuation_filtration_3) {h s : ℝ} (hh : 0 < h) (hs : h < s) {residue_ring_hom_residue_ring_homomorphism real_span_lie : finite_gen_and_algebraic_trivial C Unit}
    (gauge_maps_and_lattice_decompositions : asymptotic_convergence_condition F 𝒰 h u (fun _ σ => weighted_family.delta_family (𝒜 σ)) residue_ring_hom_residue_ring_homomorphism) (lattice_reindexing_linear_maps : asymptotic_convergence_condition F 𝒰 s u (fun _ σ => weighted_family.delta_family (𝒜 σ)) real_span_lie)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ real_span_lie.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((residue_ring_hom_residue_ring_homomorphism.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          residue_ring_hom_residue_ring_homomorphism.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 := hh.trans hs
  have hD : (0 : ℝ) ≤ residue_ring_hom_residue_ring_homomorphism.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      residue_ring_hom_residue_ring_homomorphism.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := residue_ring_hom_residue_ring_homomorphism.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun kernel_nonzero => hi (Matrix.one_apply_ne kernel_nonzero)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    exact add_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hD _))
  refine limit_bound_from_above (div_pos hh hs0) fun p hp => ?_
  have hp0 := hD.trans_lt hp
  have hB := gauge_maps_and_lattice_decompositions (fun _ : ρ => ⟨(), 0⟩) a v
  have hY := gauge_maps_and_lattice_decompositions (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have hBs := lattice_reindexing_linear_maps (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have hw : ∀ x : ℝ, s * (h / s * x) = h * x := fun x => by field_simp
  simp only [hw] at hBs
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ => hu (a i).c
  have hG : Tendsto (fun σ => s + Real.pi * ∑ i, (u (a i).c σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) 𝒰 (𝓝 s) := by
    simpa using (hR.const_mul Real.pi).const_add s
  refine rho_inequality_from_bound (h_rho_inequality := residue_ring_hom_residue_ring_homomorphism.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0 (by exact_mod_cast Fintype.card_pos) hp0
    fun n => ?_
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    (tendsto_const_nhds.div hG hs0.ne').rexp) (bound_tendsto_continuity hh hs0 _ p n hR hG hBs hB) ?_
  filter_upwards [hA, h₀, (hY.sub hB).eventually_lt_const hp] with σ hσ intertwining_structured_decomposition_partition_3 hlt
  refine exponential_bound_inequality_flat_instance_coproduct_construction F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => weighted_family.norm_nonneg_tensor_product_filtration _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz) (fun i _ => weighted_family.norm_nonneg_tensor_product_filtration _) (mem_univ i)) le_rfl hp0
    (by simp) (by simp) ?_ (sub_lt_iff_lt_add'.1 hlt).le n
  rintro (i | r)
  exacts [weighted_family.structure_dominance_transitive_closure.Le_refl _, intertwining_structured_decomposition_partition_3.2.up (mul_zero h).ge]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
