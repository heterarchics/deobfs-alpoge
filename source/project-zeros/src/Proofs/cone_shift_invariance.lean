module
public import Proofs.cone_decomposition_validity
public import Proofs.cone_cross_entropy_bound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}

theorem cone_shift_invariance_field_valuation_galois {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) (h1 : ∀ α, ∀ μ ∈ open_interval_one_to_p p, a α 0 μ ≤ 1) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : product_finite_type → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E)
    (hi : Indep E Z) :
    Cone.cone_module_from_family S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ kernel_quotient_path_construction W Z =
      Cone.cone_module_from_family S n a E ⊞₂ kernel_quotient_path_construction W Z := by
  classical
  obtain ⟨h_k_exists_2, hi'⟩ := hi.rel_update hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := le_implies_shift_invariance (Cone.transform_preserves_validity S ha).eqv (Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S ha h1) h_k_exists_2 hi' fun d α => κ α d
  have hypothesis_name_2 : ∀ α, uniform_random_variable fun ω => E ω α := fun α =>
    hE.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have g_lt_encard : Cone.cone_module_from_family S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.cone_module_from_family S n a E :=
    finset_sum_congr_modular_pair_constructions fun α _ => Cone.cone_unit_scalar_invariance S (ha α) (u α) (hypothesis_name_2 α)
  rw [g_lt_encard, one_smul] at key
  exact key

end additive_combinatorics_sieve.Field
