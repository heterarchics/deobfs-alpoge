module
public import Proofs.power_series_lift_construction

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem field_generator_existence {j : ℕ} (hj : j < G.N) : ∃ g : equiv_relabeling_as_monodromy_matrix,
    (∀ k < G.n, loc_action g (G.X k) = fun ω => add_basis_repr_to_zmod b (G.X k ω) (G.weighted_sum_motive k * lift_vec_to_O b (G.sign_order_encard_bounds j ω))) ∧ loc_action g G.Z = G.polynomial_closure j := by
  classical
  let e7_ex_transfer_map : product_finite_type → ((k : Fin G.n) → vec_mod_q D (G.modulus_exponent_shifted k)) := fun ω k => G.X k ω
  let W : product_finite_type → vec_mod_q D G.field_R_bound × vec_mod_q D G.B₀ := fun ω => (G.sign_order_encard_bounds j ω, G.polynomial_closure j ω)
  obtain ⟨fderiv_input, h_ineq_bound, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp G.unit_interval_measure
  obtain ⟨one_point_weighted_sum_probabilistic_independence_bounds, h_indep_pair_9, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_ineq_bound
  obtain ⟨-, hCs, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h_indep_pair_9
  have hW : uniform_random_variable W :=
    ((indep_pi_iff (E := fun i : Fin G.N => fun ω => (G.sign_order_encard_bounds i ω, G.polynomial_closure i ω))).mp hCs).1 ⟨j, hj⟩
  have hXZ : Indep e7_ex_transfer_map G.Z :=
    hI.mono (independent_family_measure.indep_self _) fun ω ω' h => congrArg Prod.fst h
  have h_ratio_le : Indep e7_ex_transfer_map W :=
    hI.mono (independent_family_measure.indep_self _) fun ω ω' h => congrArg (fun p => p.2.2 ⟨j, hj⟩) h
  have hV : uniform_random_variable fun ω => (e7_ex_transfer_map ω, G.Z ω) := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨fderiv_input, one_point_weighted_sum_probabilistic_independence_bounds, hXZ⟩
  obtain ⟨hS, hSI⟩ := Indep.rel_update fderiv_input h_ratio_le fun w : vec_mod_q D G.field_R_bound × vec_mod_q D G.B₀ =>
    Equiv.addRight (fun k : Fin G.n => basis_repr_to_zmod b (G.modulus_exponent_shifted k) (G.weighted_sum_motive k * lift_vec_to_O b w.1))
  have hZc : uniform_random_variable (G.polynomial_closure j) := independent_family_measure.pair_independent_snd hW
  have map_c4_c6 := hSI.mono (independent_family_measure.indep_self _)
    (show measurable_wrt (G.polynomial_closure j) W from fun ω ω' h => congrArg Prod.snd h)
  have hV' := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hS, hZc, map_c4_c6⟩
  obtain ⟨g, hg⟩ := conj' hV.1 hV'.1 (independent_family_measure.independent_implies_2 hV hV')
  refine ⟨g, fun k hk => ?_, ?_⟩
  · funext ω
    exact congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  · funext ω
    exact congrArg Prod.snd (congrFun hg ω)

end additive_combinatorics_sieve.Field.basis_representation_round_trip
