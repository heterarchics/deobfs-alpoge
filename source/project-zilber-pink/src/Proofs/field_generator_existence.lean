module
public import Proofs.power_series_lift_construction

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem nonvanishing_shift_exists {j : ℕ} (hj : j < G.N) : ∃ g : equiv_relabeling_as_monodromy_matrix,
    (∀ k < G.n, loc_action g (G.X k) = fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.partial_product_primes k * inv_apply_2 b (G.right_divisibility j ω))) ∧ loc_action g G.Z = G.polynomial_closure j := by
  classical
  let transfer_data_e7_padic_matrix_and_dense_action : saturation_set → ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) := fun ω k => G.X k ω
  let W : saturation_set → uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀ := fun ω => (G.right_divisibility j ω, G.polynomial_closure j ω)
  obtain ⟨fderiv_input, h_ineq_bound, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp G.equiv_extension_preserves_injectivity
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_indep_pair_8, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ineq_bound
  obtain ⟨-, hCs, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_indep_pair_8
  have hW : proper_analytic_action_data W :=
    ((indep_pi_iff (E := fun i : Fin G.N => fun ω => (G.right_divisibility i ω, G.polynomial_closure i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep transfer_data_e7_padic_matrix_and_dense_action G.Z :=
    hI.mono (independent_family_measure.Z_independent_of_itself _) fun ω ω' h => congrArg Prod.fst h
  have h_ratio_le : Indep transfer_data_e7_padic_matrix_and_dense_action W :=
    hI.mono (independent_family_measure.Z_independent_of_itself _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : proper_analytic_action_data fun ω => (transfer_data_e7_padic_matrix_and_dense_action ω, G.Z ω) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨fderiv_input, one_point_weighted_sum_probabilistic_independence_bounds, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.apply_equiv_x fderiv_input h_ratio_le fun w : uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.partial_product_primes k * inv_apply_2 b w.1))
  have hZc : proper_analytic_action_data (G.polynomial_closure j) := independent_family_measure.pairwise_indep_proj_right hW
  have map_c4_c6 := hSI.mono (independent_family_measure.Z_independent_of_itself _)
    (show measurable_wrt (G.polynomial_closure j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hS, hZc, map_c4_c6⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (independent_family_measure.independent_implies hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end additive_combinatorics_sieve.Field.basis_representation_round_trip
