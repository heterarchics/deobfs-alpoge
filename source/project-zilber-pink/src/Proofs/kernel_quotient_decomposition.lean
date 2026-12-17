module
public import Proofs.algebraic_independence_transform
public import Proofs.crt_residue_decomposition
public import Proofs.convex_sum_rearrangement
public import Proofs.uniform_fiber_cardinality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.weighted_indicator_integral
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

theorem kernel_eq_implies_composition_eq_kernel_decomposition_product {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {A Γ Γ' Δ : Type} (f : A → Γ) (g : A → Δ)
    (hfg : Setoid.ker f = Setoid.ker g) (φ : Γ → Γ') (hφ : Function.Injective φ) (Y : saturation_set → A) :
    gamma_condition W (fun o => φ (f (Y o))) = gamma_condition W (fun o => g (Y o)) := by
  have hk : ∀ x y : A, f x = f y ↔ g x = g y := fun x y => Setoid.ext_iff.mp hfg x y
  apply W_eq_of_mutual_equiv
  · intro o o' h
    exact congrArg φ ((hk (Y o) (Y o')).mpr h)
  · intro o o' h
    exact (hk (Y o) (Y o')).mp (hφ h)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {rho_image_in_adjoin : κ → ℕ} [∀ α, NeZero (rho_image_in_adjoin α)] {rho_image_in_ball : ℕ} [NeZero rho_image_in_ball]

variable (D : large_construction_data w c c₁ k κ rho_image_in_adjoin rho_image_in_ball) {X : κ × Fin D.N → saturation_set → uniform_ball w.D rho_image_in_ball}

open Classical in
theorem product_decomposition_eq_target (hX : proper_analytic_action_data fun o i => X i o) {p : transcendental_witness L} (hp : p ∈ D.Ps ∪ D.P₂) :
    span_of_finset_pairwise Finset.univ (fun i : κ × Fin D.N => (D.norm_estimate_quadratic_remainder i.1 p).toNNReal • gamma_condition w.W (fun o =>
      (Ideal.Quotient.mk (D.place_ideal p) (w.twisted_module_map D.σ (X i) o), quotient_by_omega (D.Ω i.1) (X i o), ()))) = D.place_scaled_matrix X p := by
  classical
  have hm0 : w.m0 ≠ 0 := w.entropy_admissible.h_m0_pos_2.ne'
  haveI : NeZero w.m0 := ⟨hm0⟩
  have h_coeff_bounded : ∀ α, rho_image_in_adjoin α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.bounding_formula α]; simp only [large_construction_data.M, large_construction_data.N₀, mul_assoc]
  have h_log_nonneg_27 : ∀ α, w.m0 * D.M α * D.v₁ ≠ 0 := fun α => by rw [← h_coeff_bounded α]; exact NeZero.ne _
  have nezero_conditions : ∀ i : κ × Fin D.N, NeZero (D.M i.1) ∧ NeZero D.v₁ ∧ NeZero (D.v' i.1) := fun i => by
    have h := h_log_nonneg_27 i.1
    refine ⟨⟨fun h' => h (by rw [h', mul_zero, zero_mul])⟩, ⟨fun h' => h (by rw [h', mul_zero])⟩,
      ⟨fun h' => NeZero.ne rho_image_in_ball (by rw [D.rho_image_in_ball_2 i.1, h', mul_zero])⟩⟩
  have hσ' : ∀ j, w.ext_galois_basis D.σ j = (MulSemiringAction.toAlgEquiv ℤ (𝓞 L) D.σ).toRingEquiv (w.ext_galois_basis 1 j) := fun j => by
    simp only [Ext.ext_galois_basis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, MulSemiringAction.toAlgEquiv_apply,
      one_smul]
    rfl
  by_cases hPs : p ∈ D.Ps
  · have exists_integer_valued_element_sharing_kernel := D.frobenius_condition p hPs
    have hι : p.1.ι ((w.m0 : ℕ) : 𝓞 L) ≠ 0 := by
      rw [map_natCast]
      intro h
      rw [CharP.cast_eq_zero_iff (algebraic_closure_zmod p.1.P) (p.1.P : ℕ)] at h
      have hle : ((p.1.P : ℕ) : ℝ) ≤ (w.m0 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
      linarith [w.entropy_admissible.supported_by_k_only, exists_integer_valued_element_sharing_kernel.2.1]
    have e1 : ∀ i : κ × Fin D.N, gamma_condition w.W (fun o =>
        (Ideal.Quotient.mk (D.place_ideal p) (w.twisted_module_map D.σ (X i) o), quotient_by_omega (D.Ω i.1) (X i o), ())) =
          gamma_condition w.W (D.pair_with_ideal_elem X p i) := by
      intro i
      haveI := (nezero_conditions i).1; haveI := (nezero_conditions i).2.1; haveI := (nezero_conditions i).2.2
      exact kernel_eq_implies_composition_eq_kernel_decomposition_product w.W (field_pair_map (w.ext_galois_basis D.σ) (D.place_ideal p) w.m0 (D.M i.1) (q := rho_image_in_ball))
        (fun x : uniform_ball w.D rho_image_in_ball => (p.1.ι (inv_apply_2 (w.ext_galois_basis 1) (middle_component_mod_M w.m0 (D.M i.1) x)),
          split_high_low w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (pair_map_ker_eq_ring_hom_ker (rho_image_in_adjoin := rho_image_in_adjoin i.1) (h_coeff_bounded i.1) (D.rho_image_in_ball_2 i.1) (w.ext_galois_basis 1) (w.ext_galois_basis D.σ) _ hσ' p.1.ι hι
          (fun a => exists_integer_valued_element_sharing_kernel.1 a) (by simp only [large_construction_data.place_ideal, if_pos hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    unfold large_construction_data.place_scaled_matrix
    rw [if_pos hPs]
    simp only [convex_combination_probabilistic_independence_bounds_3]
    congr 1
    funext i
    rw [e1 i]
    simp only [large_construction_data.norm_estimate_quadratic_remainder, if_pos hPs]
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.mp hp).resolve_left hPs
    have e2 : ∀ i : κ × Fin D.N, gamma_condition w.W (fun o =>
        (Ideal.Quotient.mk (D.place_ideal p) (w.twisted_module_map D.σ (X i) o), quotient_by_omega (D.Ω i.1) (X i o), ())) =
          gamma_condition w.W (D.pair_with_residue_construction X i) := by
      intro i
      haveI := (nezero_conditions i).1; haveI := (nezero_conditions i).2.1; haveI := (nezero_conditions i).2.2
      exact kernel_eq_implies_composition_eq_kernel_decomposition_product w.W (field_pair_map (w.ext_galois_basis D.σ) (D.place_ideal p) w.m0 (D.M i.1) (q := rho_image_in_ball))
        (fun x : uniform_ball w.D rho_image_in_ball => (basis_repr_to_zmod (w.ext_galois_basis 1) D.N₀ (inv_apply_2 (w.ext_galois_basis 1) (middle_component_mod_M w.m0 (D.M i.1) x)),
          split_high_low w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
        (pair_map_ker_eq_divisor_map (rho_image_in_adjoin := rho_image_in_adjoin i.1) (h_coeff_bounded i.1) (D.rho_image_in_ball_2 i.1) (w.ext_galois_basis 1) (w.ext_galois_basis D.σ) _ hσ'
          (N₀ := D.N₀) ⟨D.u i.1, rfl⟩ (by simp only [large_construction_data.place_ideal, if_neg hPs]))
        (fun z => (z.1, z.2, ())) (fun z z' h => by simpa [Prod.ext_iff] using h) (X i)
    have hU := indep_pi_iff.mp hX
    have h_ae_linear : mutually_independent (D.pair_with_residue_construction X) := composition_preserves_property_additive_combinatorics_sieve hU.2 (fun i (x : uniform_ball w.D rho_image_in_ball) =>
      (basis_repr_to_zmod (w.ext_galois_basis 1) D.N₀ (inv_apply_2 (w.ext_galois_basis 1) (middle_component_mod_M w.m0 (D.M i.1) x)), split_high_low w.m0 (D.M i.1) (D.v₁ * D.v' i.1) x))
    have h_local_analytic_frac : ∀ i, Loc (D.pair_with_residue_construction X i) := h_ae_linear.1
    unfold large_construction_data.place_scaled_matrix
    rw [if_neg hPs, large_construction_data.function_definable, ← scale_one_gives_second w.W h_ae_linear h_local_analytic_frac, ← weighted_sum_smul_linearity]
    simp only [convex_combination_probabilistic_independence_bounds_3]
    congr 1
    funext i
    rw [e2 i]
    simp only [large_construction_data.norm_estimate_quadratic_remainder, if_neg hPs, if_pos hP2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

end additive_combinatorics_sieve.Field.field_galois_approximation.weighted_indicator_integral
