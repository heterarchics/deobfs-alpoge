module

public import Proofs.dense_data_automorphic
public import Proofs.scaled_log_quotient_measure
import Proofs.add_circle_log_exp_map
import Proofs.module_embedding_diagonalization
import Proofs.finsum_cone_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]

omit [W.IsDense] in
private theorem exists_gaussian_embedding (D : dense_data_structure W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod p}
    (hE : uniform_random_variable fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ γ, measurable_bdd_above_condition p γ → ∀ α, g • D.convolution_identity_D γ (single_entry_row p (n α)) = D.convolution_identity_D γ (E α) := by
  have names := well_behaved_via_embedding (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((indep_pi_family_iff.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem dense_data_structure.curried_module (D : dense_data_structure W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → product_finite_type → ZMod p} {E' : (Σ α, Fin (q α)) → product_finite_type → ZMod p} (hE : uniform_random_variable fun ω α => E α ω)
    (h_k_exists : uniform_random_variable fun ω a => E' a ω) : ∃ (M₀ : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (φ ψ : M₀.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2)
      (hφ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := W.M) (φ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S)
      (hψ : ∀ S : M₀.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := W.M) (ψ.app Unit S) = finite_strict_complete_distance.log_cubed_bound S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // measurable_bdd_above_condition p γ} → M₀.F), step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality x x' ∧ ∀ α γ,
        finite_strict_complete_distance.cone_maps_to_cone φ hφ (x (α, γ)) = D.convolution_identity_D γ.1 (E α) ∧ finite_strict_complete_distance.cone_maps_to_cone ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • box_finset_sum Finset.univ fun l => D.convolution_identity_D (γ.1 ∘ scaled_log_quotient p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := embedding_homomorphism_construction.exists_embedding_from_finite_type σ
  obtain ⟨t, ht⟩ := embedding_homomorphism_construction.exists_embedding_from_finite_type (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := embedding_homomorphism_construction.exists_diagonalizable_pair_with_coefficient_identity hq hs ht D
  obtain ⟨g, hg⟩ := exists_gaussian_embedding D hE hs.embedding_zero_component_injective
  obtain ⟨g', hg'⟩ := exists_gaussian_embedding D h_k_exists ht.embedding_zero_component_injective
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.log_bound_invariant g Unit _).trans (hφ S),
    fun S => (W.log_bound_invariant g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', smul_finsum_x, hg' _ (embedding_homomorphism_construction.scaled_log_quotient_preserves_property γ.2 pos)]
theorem measure_uniqueness_log_p (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (scaled_log_quotient p √2) = m) : m = inverse_density_measure p :=
  embedding_homomorphism_construction.uniqueness_scaled_gamma_and_measure_construction hp m h0 h1 h

private theorem independent_probabilistic_independence_bounds_2 (n : ℕ) : uniform_random_variable (single_entry_row p n) :=
  (indep_pi_family_iff.1 (well_behaved_via_embedding (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem pair_independent : uniform_random_variable fun ω (l : Fin 2) => single_entry_row p l ω :=
  well_behaved_via_embedding (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem norm_squared_integral_identity (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) :
    norm_from_origin (box_finset_sum Finset.univ fun l : Fin 2 => D.convolution_identity_D γ (single_entry_row p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat pair_independent
  have greedy_orthogonal_outside : inner_product_form (D.convolution_identity_D γ (single_entry_row p 0)) (D.convolution_identity_D γ (single_entry_row p 1)) = 0 := by
    have := (D.B embedding_homomorphism_construction.all).pairing_f_f_orthogonal hγ hγ (embedding_homomorphism_construction.linear_independent_two_basis_vectors zero_ne_one)
    rwa [D.link _ _ _ hγ (basis_ne_zero_x _), D.link _ _ _ hγ (basis_ne_zero_x _), e, e, eval_single_basis, eval_single_basis] at this
  have lower_step_map : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.finsum_fin_two zero_ne_one fun l => mem γ l hγ, lower_step_map, finsum_empty_is_zero, infop_zero_right, norm_add_sq_x, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2,
    D.up_n_eq_low_iff hγ hγ (independent_probabilistic_independence_bounds_2 _), D.up_n_eq_low_iff hγ hγ (independent_probabilistic_independence_bounds_2 _)]
  exact (congrArg (_ + 2 * ·) greedy_orthogonal_outside).trans (by ring)

private theorem integral_invariance_sqrt_p (D : dense_data_structure W) {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (scaled_log_quotient p √2 μ) * γ (scaled_log_quotient p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.curried_module (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => single_entry_row p 0)
    (E' := fun a => single_entry_row p a.2) ((independent_probabilistic_independence_bounds_2 0).comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.funUnique Unit _).symm))
    (pair_independent.comp (equiv_preserves_independence_probabilistic_independence_bounds ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((isometry_preserves_norm_probabilistic_independence_bounds_2 φ hφ (x ((), ⟨γ, hγ⟩))).trans (isometry_preserves_norm_probabilistic_independence_bounds_2 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← inner_self_eq_norm_sq_normed_cone_structure_2, D.up_n_eq_low_iff hγ hγ (independent_probabilistic_independence_bounds_2 0), norm_smul_normed_cone_structure, mul_pow, norm_squared_integral_identity D (embedding_homomorphism_construction.scaled_log_quotient_preserves_property hγ (by positivity))] at e
  simpa using e

theorem dense_data_structure.D_measure_eq_canonical (D : dense_data_structure W) (hp : 3 ≤ p) : D.m = inverse_density_measure p := by
  obtain ⟨fin, supp, mass⟩ := D.measure_properties_quadratic_form_energy_orthogonality_2
  refine measure_uniqueness_log_p hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integral_invariance_sqrt_p D ((measurable_bdd_above_condition.const 1).admissible_indicator hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (embedding_homomorphism_construction.measurable_power_map _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (embedding_homomorphism_construction.measurable_power_map _ hA)]
  rfl

end entropy_decomposition_determinant.probabilistic_independence_bounds
