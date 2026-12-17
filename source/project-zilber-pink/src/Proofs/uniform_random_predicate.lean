module
public import Proofs.power_series_lift_construction
public import Proofs.basis_lift_round_trip
public import Proofs.zmod_approximation_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

theorem top_level_predicate_holds {j : ℕ} (hj : j < G.N) : proper_analytic_action_data (top G j) := by
  classical
  let pair_element : Fin G.N := ⟨j, hj⟩
  have h1 := (indep_pair_iff_probabilistic_independence_bounds_3 (E := fun ω (k : Fin G.n) => G.X k ω)
    (E' := fun ω => (G.Z ω, G.R ω, fun i : Fin G.N => (G.right_divisibility i ω, G.polynomial_closure i ω)))).mp G.equiv_extension_preserves_injectivity
  have h2 := (indep_pair_iff_probabilistic_independence_bounds_3 (E := G.Z)
    (E' := fun ω => (G.R ω, fun i : Fin G.N => (G.right_divisibility i ω, G.polynomial_closure i ω)))).mp h1.2.1
  have h3 := (indep_pair_iff_probabilistic_independence_bounds_3 (E := G.R) (E' := fun ω (i : Fin G.N) => (G.right_divisibility i ω, G.polynomial_closure i ω))).mp h2.2.1
  have hW : proper_analytic_action_data fun ω => (G.right_divisibility j ω, G.polynomial_closure j ω) :=
    ((indep_pi_iff (E := fun (i : Fin G.N) ω => (G.right_divisibility i ω, G.polynomial_closure i ω))).mp h3.2.1).1 pair_element
  have h_ratio_le : Indep (fun ω (k : Fin G.n) => G.X k ω) (fun ω => (G.right_divisibility j ω, G.polynomial_closure j ω)) :=
    h1.2.2.mono (independent_family_measure.Z_independent_of_itself _) (fun ω ω' h => congrArg (fun p => p.2.2 pair_element) h)
  have hP : proper_analytic_action_data fun ω => ((fun k : Fin G.n => G.X k ω), (G.right_divisibility j ω, G.polynomial_closure j ω)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h1.1, hW, h_ratio_le⟩
  have hQ : proper_analytic_action_data fun ω => (((fun k : Fin G.n => G.X k ω), G.polynomial_closure j ω), G.right_divisibility j ω) :=
    independent_family_measure.equiv_preserves_valid_config hP
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  obtain ⟨h_indep_pair_15, -, h_ae_linear⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp hQ
  have hXZ : proper_analytic_action_data fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
    indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨h1.1, h2.1, h1.2.2.mono (independent_family_measure.Z_independent_of_itself _) (fun ω ω' h => congrArg Prod.fst h)⟩
  obtain ⟨g, hg⟩ := conj' hXZ.1 h_indep_pair_15.1 (independent_family_measure.independent_implies hXZ h_indep_pair_15)
  have h_g_le_x : ∀ ω, ∀ k < G.n, G.X k (g.1.symm ω) = G.X k ω := fun ω k hk =>
    congrFun (congrArg Prod.fst (congrFun hg ω)) ⟨k, hk⟩
  have h_u_mem_2 : ∀ ω, G.Z (g.1.symm ω) = G.polynomial_closure j ω := fun ω => congrArg Prod.snd (congrFun hg ω)
  have is_homogeneous_2 : ∀ ω, lam G (g.1.symm ω) = lam G ω := fun ω =>
    Finset.sum_congr rfl fun k hk => by rw [h_g_le_x ω k (Finset.mem_range.mp hk)]
  have hB := G.m_k_valid_for_k_le_n (Nat.zero_le _)
  have hB' : (fun ω => basis_repr_to_zmod b (G.M 0) (G.tower_one_lower_bound 0 ω)) =
      fun ω => basis_repr_to_zmod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * inv_apply_2 b (G.Z ω)) :=
    funext fun ω => by rw [g_function_zero_case G ω, coeff_reduction_divisor]
  rw [hB'] at hB
  have hT : proper_analytic_action_data fun ω => basis_repr_to_zmod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * inv_apply_2 b (G.polynomial_closure j ω)) := by
    have h := hB.loc_action g
    have he : loc_action g (fun ω => basis_repr_to_zmod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * inv_apply_2 b (G.Z ω))) =
        fun ω => basis_repr_to_zmod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * inv_apply_2 b (G.polynomial_closure j ω)) := by
      funext ω
      show basis_repr_to_zmod b (G.M 0) (lam G (g.1.symm ω) + (G.S : 𝓞 L) * inv_apply_2 b (G.Z (g.1.symm ω))) = _
      rw [is_homogeneous_2, h_u_mem_2]
    rwa [he] at h
  have h_mem_t_2 : Indep (fun ω => basis_repr_to_zmod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * inv_apply_2 b (G.polynomial_closure j ω))) (G.right_divisibility j) :=
    h_ae_linear.mono (fun ω ω' h => by
      have hx : ∀ k < G.n, G.X k ω = G.X k ω' := fun k hk => congrFun (congrArg Prod.fst h) ⟨k, hk⟩
      have hz : G.polynomial_closure j ω = G.polynomial_closure j ω' := congrArg Prod.snd h
      have hl : lam G ω = lam G ω' :=
        Finset.sum_congr rfl fun k hk => by rw [hx k (Finset.mem_range.mp hk)]
      show basis_repr_to_zmod b _ (lam G ω + _ * inv_apply_2 b (G.polynomial_closure j ω)) = basis_repr_to_zmod b _ (lam G ω' + _ * inv_apply_2 b (G.polynomial_closure j ω'))
      rw [hl, hz]) (independent_family_measure.Z_independent_of_itself _)
  have hS := (Indep.apply_equiv_x hT h_mem_t_2 fun r => Equiv.addRight (basis_repr_to_zmod b (G.M 0) (G.restrict_last_coords * inv_apply_2 b r))).1
  have htop : top G j = fun ω => Equiv.addRight (basis_repr_to_zmod b (G.M 0) (G.restrict_last_coords * inv_apply_2 b (G.right_divisibility j ω)))
      (basis_repr_to_zmod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * inv_apply_2 b (G.polynomial_closure j ω))) := by
    funext ω
    simp only [top, Equiv.coe_addRight, encode_additive]
    abel
  rw [htop]
  exact hS

end additive_combinatorics_sieve.Field.basis_representation_round_trip
