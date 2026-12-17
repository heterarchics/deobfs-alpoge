module

public import Proofs.field_structure_module_gen
public import Proofs.independent_family_cone
public import Proofs.coordinate_map_expansion_surjective
public import Proofs.probabilistic_independence_bounds_5
public import Proofs.vojta_zmod_two_decomposition
public import Proofs.kernel_equivariance_local

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.injective_map_convolution_restriction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem injective_map_preserves_weighted_sum {K : Type} [Field K] (M : admissible_structure_entropy_decomposition_determinant K) {Γ Δ : Type} (f : Γ → Δ)
    (hf : Function.Injective f) (Y : product_finite_type → Γ) : kernel_quotient_path_construction M (fun o => f (Y o)) = kernel_quotient_path_construction M Y :=
  W_eq_of_mutual_equiv (fun ω ω' h => by simp only [h]) (fun ω ω' h => hf h)

theorem convolution_shift_identity_injective_map_convolution_restriction {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → product_finite_type → vec_mod_q w.D ω} (hG : field_structure_predicates K reindexed_Q a Λ X pos ω W) {inductive_hypothesis_statement_inductive_bound_existence : partition_block} (hBX : inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    matrix_patch w.W (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) t ⊞₂ inductive_hypothesis_statement_inductive_bound_existence.top w.W =
      matrix_patch w.W (fun α => compose_projection_inclusion p (W α)) t ⊞₂ inductive_hypothesis_statement_inductive_bound_existence.top w.W := by
  classical
  haveI : w.W.IsDense := w.toExt.is_dense_field_ext
  obtain ⟨R, _, e, he⟩ := additive_combinatorics_sieve.Field.coord_map_quotient.coord_map_finite_decomposition (w.basis_poly_term 1) p.1.ι hG.dvd
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  set E : product_finite_type → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift_vec_to_O (w.basis_poly_term 1) (W α o)) with h_e_def_3
  set Z : product_finite_type → ∀ α, vec_mod_q w.D (reindexed_Q (pos α)) := fun o α => X (pos α) o with z_def_4
  set f : (∀ α, vec_mod_q w.D (reindexed_Q (pos α))) → κ → 𝓞 L ⧸ RingHom.ker p.1.ι := fun z α => Ideal.Quotient.mk (RingHom.ker p.1.ι) (lift_vec_to_O (w.basis_poly_term 1) (z α)) with hf_def
  obtain ⟨-, h_unique_2, h_ratio_le⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hG.proper_analytic_action_22
  have trunc_error_bound : uniform_random_variable E := by
    have h1 := independent_family_measure.indep_equiv_map h_unique_2
      ((Equiv.piCongrRight fun _ : κ => e).trans (Equiv.arrowProdEquivProdArrow κ (fun _ => 𝓞 L ⧸ RingHom.ker p.1.ι) (fun _ => R)))
    have h2 : uniform_random_variable (shifted_pair (fun o α => (e (W α o)).1) fun o α => (e (W α o)).2) := h1
    have h3 := (indep_pair_iff_probabilistic_independence_bounds_3.1 h2).1
    have h4 : (fun o α => (e (W α o)).1) = E := by
      funext o α
      simp only [he, h_e_def_3]
    rwa [h4] at h3
  have h_indep_29 : Indep E Z := by
    refine h_ratio_le.symm.mono (fun ω₁ ω₂ h => ?_) (fun ω₁ ω₂ h => ?_)
    · funext α
      have := congrFun h α
      simp only at this
      simp only [h_e_def_3, this]
    · funext α
      have := congrFun h (pos α)
      simp only at this
      simp only [z_def_4, this]
  have hx := (additive_combinatorics_sieve.Field.field_galois_approximation.weighted_sum_equivalence (h := w.tomasking_structure) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) t).eqv
  have hle := additive_combinatorics_sieve.Field.field_galois_approximation.tower_eval_le_scaled (h := w.tomasking_structure) (G := fun _ : κ => 𝓞 L ⧸ RingHom.ker p.1.ι) (s₀ := 1) ht
  have key := le_implies_shift_invariance hx hle trunc_error_bound h_indep_29 f
  rw [one_smul] at key
  have htop : inductive_hypothesis_statement_inductive_bound_existence.top w.W = kernel_quotient_path_construction w.W Z := partition_block.Is.top hBX
  rw [htop]
  have hl : matrix_patch w.W (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) t =
      matrix_patch w.tomasking_structure.W (fun α o => (E o + f (Z o)) α) t := by
    unfold matrix_patch
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    congr 1
    show kernel_quotient_path_construction w.W (fun o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) = kernel_quotient_path_construction w.W (fun o => (E o + f (Z o)) α)
    have : (fun o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) =
        fun o => RingHom.kerLift p.1.ι ((E o + f (Z o)) α) := by
      funext o
      simp only [h_e_def_3, hf_def, z_def_4, Pi.add_apply, map_add, RingHom.kerLift_mk, compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map]
      exact add_comm _ _
    rw [this]
    exact injective_map_preserves_weighted_sum _ _ (RingHom.kerLift_injective _) _
  have hr : matrix_patch w.W (fun α => compose_projection_inclusion p (W α)) t = matrix_patch w.tomasking_structure.W (fun α o => E o α) t := by
    unfold matrix_patch
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    congr 1
    show kernel_quotient_path_construction w.W (compose_projection_inclusion p (W α)) = kernel_quotient_path_construction w.W (fun o => E o α)
    have : compose_projection_inclusion p (W α) = fun o => RingHom.kerLift p.1.ι (E o α) := by
      funext o
      simp only [h_e_def_3, RingHom.kerLift_mk, compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map]
    rw [this]
    exact injective_map_preserves_weighted_sum _ _ (RingHom.kerLift_injective _) _
  rw [hl, hr]
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.injective_map_convolution_restriction
