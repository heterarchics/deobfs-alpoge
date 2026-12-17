module
public import Proofs.algebraic_independence_transform
public import Proofs.crt_residue_decomposition
public import Proofs.convex_sum_rearrangement
public import Proofs.zmod_lift_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.kernel_decomposition_product
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ} [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball]

theorem kernel_eq_implies_composition_eq_kernel_decomposition_product {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ Δ' : Type} (Y : saturation_set → Γ) {f : Γ → Δ}
    {g : Γ → Δ'} (h : Setoid.ker f = Setoid.ker g) :
    gamma_condition W (fun o => f (Y o)) = gamma_condition W (fun o => g (Y o)) := by
  apply W_eq_of_mutual_equiv
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mpr he
  · intro ω ω' he
    exact (Setoid.ext_iff.mp h (Y ω) (Y ω')).mp he

variable (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball) {X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball}

theorem alpha_decomposition_product (α : κ) : rho_image_in_adjoin α = w.m0 * D.M α * D.v₁ := by
  rw [D.bounding_formula α]
  simp only [large_construction_data.M, large_construction_data.N₀]
  ring

theorem all_factors_nonzero (α : κ) : w.m0 ≠ 0 ∧ D.M α ≠ 0 ∧ D.v₁ ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : rho_image_in_adjoin α ≠ 0 := NeZero.ne _
  have h2 : rho_image_in_ball ≠ 0 := NeZero.ne _
  rw [alpha_decomposition_product D α] at h1
  rw [D.rho_image_in_ball_2 α] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h1; simp [h]
  · intro h; apply h2; simp [h]

open Classical in
theorem weighted_sum_equals_target (hX : proper_analytic_action_data fun o i => X i o) {p : transcendental_witness L} (hp : p ∈ D.Ps ∪ D.P₂) :
    span_of_finset_pairwise Finset.univ (fun i : κ × Fin D.N => (D.norm_estimate_quadratic_remainder i.1 p).toNNReal • gamma_condition w.W (fun o =>
      (Ideal.Quotient.mk (D.place_ideal p) (w.twisted_module_map 1 (fun o => truncation_to_zmod (rho_image_in_adjoin i.1) (X i o)) o),
        quotient_by_omega (D.Ω i.1) (truncation_to_zmod (rho_image_in_adjoin i.1) (X i o)), quotient_mod_v (rho_image_in_adjoin i.1) (D.v' i.1) (X i o)))) = D.place_scaled_matrix X p := by
  haveI : NeZero w.m0 := ⟨w.entropy_admissible.h_m0_pos_2.ne'⟩
  have h_x_le_u := indep_pi_iff.1 hX
  have h_sum_elim_eq : ∀ i : κ × Fin D.N, measurable_wrt (D.pair_with_residue_construction X i) (X i) := by
    intro i ω ω' h
    simp only [large_construction_data.pair_with_residue_construction, large_construction_data.lift_to_ring_of_integers, large_construction_data.residue_map_algebraic_independence_transformed_family, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h]
  unfold large_construction_data.place_scaled_matrix
  by_cases hPs : p ∈ D.Ps
  · rw [if_pos hPs]
    unfold convex_combination_probabilistic_independence_bounds_3
    refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun i => ?_)
    beta_reduce
    haveI : NeZero (D.M i.1) := ⟨(all_factors_nonzero D i.1).2.1⟩
    haveI : NeZero D.v₁ := ⟨(all_factors_nonzero D i.1).2.2.1⟩
    haveI : NeZero (D.v' i.1) := ⟨(all_factors_nonzero D i.1).2.2.2⟩
    have h_witness_2 : D.norm_estimate_quadratic_remainder i.1 p = D.s i.1 p := by simp only [large_construction_data.norm_estimate_quadratic_remainder, if_pos hPs]
    rw [h_witness_2]
    congr 1
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff (algebraic_closure_zmod p.1.P) (p.1.P : ℕ)] at h0
      have hlt : (w.m0 : ℝ) < ((p.1.P : ℕ) : ℝ) := lt_of_le_of_lt w.entropy_admissible.supported_by_k_only (D.frobenius_condition p hPs).2.1
      have hlt' : w.m0 < (p.1.P : ℕ) := by exact_mod_cast hlt
      exact absurd (Nat.le_of_dvd w.entropy_admissible.h_m0_pos_2 h0) (not_le.mpr hlt')
    have hn : D.place_ideal p = RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      simp only [large_construction_data.place_ideal, if_pos hPs]
    exact kernel_eq_implies_composition_eq_kernel_decomposition_product w.W (X i)
      (triple_map_ker_eq_ring_hom_ker (alpha_decomposition_product D i.1) (D.rho_image_in_ball_2 i.1) (w.ext_galois_basis 1) p.1.ι hι hn)
  · have hP2 : p ∈ D.P₂ := by
      rcases Finset.mem_union.1 hp with h | h
      · exact absurd h hPs
      · exact h
    rw [if_neg hPs]
    have hI : mutually_independent (D.pair_with_residue_construction X) := additive_combinatorics_sieve.mutually_independent.equidistribution_transfer_additive_combinatorics_sieve h_x_le_u.2 h_sum_elim_eq
    have hL : ∀ i, Loc (D.pair_with_residue_construction X i) := fun i => Loc.pair_relation_base (h_x_le_u.1 i).1 (h_sum_elim_eq i)
    calc _ = convex_combination_probabilistic_independence_bounds_3 w.W (D.pair_with_residue_construction X) (D.a₂.toNNReal • 1) := by
          unfold convex_combination_probabilistic_independence_bounds_3
          refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun i => ?_)
          haveI : NeZero (D.M i.1) := ⟨(all_factors_nonzero D i.1).2.1⟩
          haveI : NeZero D.v₁ := ⟨(all_factors_nonzero D i.1).2.2.1⟩
          haveI : NeZero (D.v' i.1) := ⟨(all_factors_nonzero D i.1).2.2.2⟩
          have h_witness_2 : D.norm_estimate_quadratic_remainder i.1 p = D.a₂ := by simp only [large_construction_data.norm_estimate_quadratic_remainder, if_neg hPs, if_pos hP2]
          rw [h_witness_2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
          congr 1
          have hn : D.place_ideal p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
            simp only [large_construction_data.place_ideal, if_neg hPs]
          exact kernel_eq_implies_composition_eq_kernel_decomposition_product w.W (X i)
            (triple_map_ker_eq_divisor_map (alpha_decomposition_product D i.1) (D.rho_image_in_ball_2 i.1) (w.ext_galois_basis 1) ⟨D.u i.1, rfl⟩ hn)
      _ = D.a₂.toNNReal • convex_combination_probabilistic_independence_bounds_3 w.W (D.pair_with_residue_construction X) 1 := weighted_sum_smul_linearity w.W _ _
      _ = D.a₂.toNNReal • D.function_definable X := by
          rw [scale_one_gives_second w.W hI hL]
          rfl

end additive_combinatorics_sieve.Field.field_galois_approximation.kernel_decomposition_product
