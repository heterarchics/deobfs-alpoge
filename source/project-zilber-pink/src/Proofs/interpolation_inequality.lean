module

public import Proofs.shifted_convolution_exponent
import Proofs.exp_log_bound_estimates

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

open flat_instance_coproduct_construction in
theorem interpolation_inequality (F : Flat) {S C : Type} {𝒰 : Filter S} [𝒰.NeBot] {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)] (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ)) {u : C → ∀ σ, weighted_family (𝒜 σ)}
    (hu : vanishing_weight_condition 𝒰 u) {c₀ : C} (h₀ : ∀ᶠ σ in 𝒰, (u c₀ σ).witt_vector_construction) {h s : ℝ} (hh : 0 < h) (hs : h < s)
    {basis_matrices real_span_lie : finite_generation_bound C Unit} (bounded_rational_matrix_shadowing_orbit_matrix_bounds : asymptotic_convergence_condition F 𝒰 h u (fun _ σ => weighted_family.pair_bounded (𝒜 σ)) basis_matrices)
    (lattice_reindexing_linear_maps : asymptotic_convergence_condition F 𝒰 s u (fun _ σ => weighted_family.pair_bounded (𝒜 σ)) real_span_lie)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    (Fintype.card ρ : ℝ) ≤ real_span_lie.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v +
      (Fintype.card ρ : ℝ) ^ (1 - h / s) *
        ((basis_matrices.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) -
          basis_matrices.N (fun _ : ρ => ⟨(), 0⟩) a v) ^ (h / s) := by
  classical
  have hs0 : 0 < s := hh.trans hs
  have hD := basis_matrices.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
    (Matrix.fromRows 1 0) (by rintro (i | i) j hq <;> simp_all [Matrix.one_apply])
  rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hD
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [Real.zero_rpow (sub_pos.2 ((div_lt_one hs0).2 hs)).ne']
  refine power_bound_at_threshold (div_pos hh hs0) fun p hp => ?_
  have hp0 : 0 < p := (sub_nonneg.2 (NNReal.coe_le_coe.2 hD)).trans_lt hp
  refine bound_inequality_exponent_bound (h_rho_inequality := basis_matrices.N (fun _ : ρ => ⟨(), 0⟩) a v) hh hs0
    (Nat.cast_pos.2 Fintype.card_pos) hp0 fun n => ?_
  have hR : Tendsto (fun σ => ∑ i, (u (a i).c σ).max_distance) 𝒰 (𝓝 0) := by
    simpa using tendsto_finsetSum _ fun i _ => hu (a i).c
  have hG := (hR.const_mul Real.pi).const_add s
  rw [mul_zero, add_zero] at hG
  have germ_at_zero_2 := bounded_rational_matrix_shadowing_orbit_matrix_bounds (fun _ : ρ => ⟨(), 0⟩) a v
  have germ_valuation_axioms := bounded_rational_matrix_shadowing_orbit_matrix_bounds (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)
  have cartan_matrix_condition := lattice_reindexing_linear_maps (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, h / s * (a i).h⟩) v
  have e (x : ℝ) : s * (h / s * x) = h * x := by field_simp
  simp only [mul_zero, neg_zero, e] at germ_at_zero_2 germ_valuation_axioms cartan_matrix_condition
  refine le_of_tendsto_of_tendsto (((tendsto_const_nhds.div hG hs0.ne').rexp).mul
    ((tendsto_const_nhds.div hG hs0.ne').rexp)) (bound_tendsto_limit hh hs0 _ p n hR hG cartan_matrix_condition germ_at_zero_2) ?_
  filter_upwards [hA, h₀, (germ_valuation_axioms.sub germ_at_zero_2).eventually (gt_mem_nhds hp)] with σ hA h₀ hY
  exact flat_exp_log_bound F (fun i => (u (a i).c σ).up (h * (a i).h)) v hh hs.le
    (sum_nonneg fun i _ => weighted_family.norm_nonneg_tensor_product_filtration _)
    (fun i => single_le_sum (f := fun i => (u (a i).c σ).max_distance) (fun i _ => weighted_family.norm_nonneg_tensor_product_filtration _)
      (mem_univ i))
    le_rfl hp0 rfl rfl (by rintro (i | i); exacts [weighted_family.structure_dominance_transitive_closure.identity_2 _, h₀.2.up (mul_zero h).ge])
    (sub_lt_iff_lt_add'.1 hY).le n

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
