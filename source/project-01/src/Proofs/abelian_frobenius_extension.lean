import Proofs.sigma_decomposition_lattice
import Proofs.lattice_reindex_preservation
import Proofs.galois_lattice_torsion
import Proofs.finite_polynomial_stabilizer
import Proofs.local_trivialization_compatibility

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {K M L : field_structure_def} [NumberField K] [NumberField M] [NumberField L] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}
  {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}

theorem good_data_structure_galois_lattice_torsion.make_instance (z : good_data_structure_galois_lattice_torsion X π W φ l) (le : K ≤ L) (f : ∀ γ : stabilizer_of_intermediate_field L, morphism_data_spectral_diophantine_framework ε π φ (galois_stabilizer_arithmetic.project_x le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ (∀ γ (a a' : pair_of_rational_vectors n),
      (∀ i, galois_stabilizer_arithmetic.project_x le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, trivial_action_mod_p (fun (γ : stabilizer_of_intermediate_field K) (P : axiom_bundle.main_structure_unitary_approximation_setup A) => γ • P) m → trivial_action_mod_p (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, ex_mem_degree_sum, law⟩ := z.ad_equiv_t_scalar_action
  let w : stabilizer_of_intermediate_field L →* AddMonoid.End (axiom_bundle.main_structure_unitary_approximation_setup A) :=
    (DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (axiom_bundle.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le)
  let ρ : ι → pair_of_rational_vectors n →+ axiom_bundle.main_structure_unitary_approximation_setup A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, theta_nonvanishing_bound, hN⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨U, -, u⟩ := law _ (f γ) N theta_nonvanishing_bound
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n := z.low
  have up : ∀ a ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := lift_galois_action_to_quotient w ρ (vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, adjugate_times_eval⟩ := group_action_lifting.T.coprime_power_divisibility.index_var (r := 2) l z.iso.ne
  have fx : ∀ γ : stabilizer_of_intermediate_field L, (∀ (j : ℕ) (P : axiom_bundle.main_structure_unitary_approximation_setup A), 2 ^ j • P = 0 → galois_stabilizer_arithmetic.project_x le γ • P = P) →
      ∀ j, phi_power_extension Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_scalar_torsion_trivial (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := adjugate_times_eval
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have to_algebra_object : galois_representation_structure_sigma_decomposition_and_lattice ε θ Φ := by
    refine torsion_implies_finiteness ex_mem_degree_sum ⟨fun γ N theta_nonvanishing_bound => ?_, fun N theta_nonvanishing_bound => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N theta_nonvanishing_bound
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : extended_index_type_sieve_bilinear_intersection_axioms n N × ι => lattice_reindexing_linear_maps.lie_algebra_slice_axioms_bundle.finite_stabilizer_of_polynomial (ρ x.2 (project_to_tail x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := vanishing_ideal_cone_geometry.integer_valued_sequences.exists_representative_decomposition theta_nonvanishing_bound hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (galois_stabilizer_arithmetic.project_x le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.sc_iterate_predicate.galois_fixed_matrix_entries.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, to_algebra_object, ex_mem_degree_sum⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 n) = x • (p ^ s • a : pair_of_rational_vectors n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (galois_stabilizer_arithmetic.project_x le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end lattice_reindexing_linear_maps.finite_cover_structure

end
