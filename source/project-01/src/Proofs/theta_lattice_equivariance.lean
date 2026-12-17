import Proofs.abelian_variety_heights_2
import Proofs.periodic_map_identity
import Proofs.centralizer_subalgebra_galois
import Proofs.torsion_element_exists
import Proofs.block_diagonal_linear_maps
import Proofs.polarization_lattice_membership
import Proofs.integral_lattice_valuation
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.frame_data_structures
open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure

theorem holds_operator_norm_indicator_properties {K M : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : Q →+* ℂ} {ε : ℚ → Q} {g : ℕ} {X : Ab M e ε (Fin g)} {π : pair_of_rational_vectors (Fin g) →+ axiom_bundle.main_structure_unitary_approximation_setup A} (h : abelian_module_periodicity_structure A X π)
    (σ : stabilizer_of_intermediate_field K) (f : ∀ P : axiom_bundle.main_structure_unitary_approximation_setup A, 4 • P = 0 → σ • P = P) (u : lattice_reindexing_linear_maps.finite_cover_structure.has_injective_code X.Ω) (hu : ∀ a, π a = 0 → π (u.1 a) = 0) {a a' : pair_of_rational_vectors (Fin g)}
    (r : σ • π a = π a') : σ • π (u.1 a) = π (u.1 a') := by
  obtain ⟨α, fin, act⟩ := h.H_det_one
  let O : AddSubgroup (lattice_reindexing_linear_maps.finite_cover_structure.has_injective_code X.Ω) :=
    { carrier := {u | ∀ a, π a = 0 → π (u.1 a) = 0}
      add_mem' := fun {x y} p q a z => by
        show π (x.1 a + y.1 a) = 0
        rw [map_add, p a z, q a z, add_zero]
      zero_mem' := fun _ _ => map_zero π
      neg_mem' := fun {x} p a z => by
        show π (-(x.1 a)) = 0
        rw [map_neg, p a z, neg_zero] }
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (⟨α σ, σ, rfl⟩ : α.range))
  have hn' : α σ ^ n = 1 := congrArg Subtype.val hn
  have key : α σ u = u := by
    refine periodic_additive_map_identity (O := O) (fun x p => ?_) (fun x p => ?_) n n0.ne' (AddMonoidHom.mk' (α σ) (map_add _)) (fun x p => ?_) (fun x => ?_) u hu
    · have : (2 : ℚ) • x = 0 := by
        rw [← p, two_smul, two_nsmul]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · have k : ∀ b, π b = 0 → x.1 b = 0 := fun b z => by
        have q : ∀ k : ℕ, ∃ l : (Fin g → ℤ) × (Fin g → ℤ), x.1 b = 2 ^ k • ((fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) : pair_of_rational_vectors (Fin g)) := fun k => by
          obtain ⟨y, m, rfl⟩ := p k
          obtain ⟨l, e⟩ := vanishing_ideal_cone_geometry.integral_lattice_valuation.membership_via_pair_embedding.1 (h.ker.1 (m b z))
          exact ⟨l, by rw [← e]; rfl⟩
        exact Prod.ext (funext fun i => rational_infinite_2_divisibility fun k => (q k).elim fun l e => ⟨l.1 i, congrArg (·.1 i) e⟩)
          (funext fun i => rational_infinite_2_divisibility fun k => (q k).elim fun l e => ⟨l.2 i, congrArg (·.2 i) e⟩)
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      obtain ⟨m, m0, z⟩ := torsion_element_exists h b
      have := k (m • b) ((map_nsmul _ _ _).trans z)
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 m0)
    · refine ⟨(4 : ℚ)⁻¹ • (α σ x - x), fun b z => ?_, ?_⟩
      · have bounded_rational_projection_from_linear_map : 4 • (4 : ℚ)⁻¹ • b = b := by
          rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
          norm_num
        have q := act σ x p _ _ (f (π ((4 : ℚ)⁻¹ • b)) (by rw [← map_nsmul, bounded_rational_projection_from_linear_map, z]))
        rw [f _ (by rw [← map_nsmul, ← map_nsmul, bounded_rational_projection_from_linear_map, p b z])] at q
        show π ((4 : ℚ)⁻¹ • ((α σ x).1 b - x.1 b)) = 0
        rw [smul_sub, ← map_smul, ← map_smul, map_sub, ← q, sub_self]
      · show α σ x = _
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        norm_num
    · show (α σ)^[n] x = x
      rw [← AlgEquiv.coe_pow, hn']
      rfl
  have := act σ u hu a a' r
  rwa [key] at this

theorem affine_transform (matrix_factorization_consequence : transcendence_basis_extension_main) (injective_spanning_property_holds : injective_spanning_property) {h : ℕ} {e : Q →+* ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {c : ℂ} {ε : ℚ → Q} {θ : pair_of_rational_vectors (Fin h) → Q} (ex_mem_degree_sum : noetherian_condition e W c ε θ)
    {a b : pair_of_rational_vectors (Fin h)} (l : a - b ∈ growth_condition_transcendence_degree_bounds_6 _) : sieve_parameter_conditions (theta_term_vanishing_ideal_cone_geometry 4 ε θ a) (theta_term_vanishing_ideal_cone_geometry 4 ε θ b) := by
  obtain ⟨-, T, _, x, τ, ρ, p⟩ := matrix_factorization_consequence h e W c ε θ ex_mem_degree_sum
  obtain ⟨-, q, -⟩ := injective_spanning_property_holds h e W c ε θ ex_mem_degree_sum T x τ ρ p
  have t : τ a = τ b := sub_eq_zero.1 ((map_sub τ a b).symm.trans (p.inj (((p.tor _).trans
    ((QuotientAddGroup.eq_zero_iff _).2 (lattice_membership_iff_rational_lattice.2 l))).trans (map_zero ρ).symm)))
  obtain ⟨s, s0, u⟩ := q a
  obtain ⟨s', s1, v⟩ := q b
  refine ⟨s / s', div_ne_zero s0 s1, ?_⟩
  rw [u, v, t, smul_smul, div_mul_cancel₀ _ s1]

end theta_abelian_variety_heights.P.frame_data_structures

open galois_stabilizer_arithmetic group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure theta_abelian_variety_heights.P.frame_data_structures in
theorem theta_abelian_variety_heights.P.jet_galois_equivariance_local (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) (injective_spanning_property_holds : theta_abelian_variety_heights.injective_spanning_property) (main_implication_5 : theta_abelian_variety_heights.galois_equivariance_property_theta_abelian_variety_heights) : theta_abelian_variety_heights.derivative_integral_vanishing := by
  intro K _ A m c s ψ hψ γ a a' r
  have integral_operator_analytic : (s.l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 s.un.iso.ne
  obtain ⟨b, rfl⟩ : ∃ b, a = s.l • b := ⟨(s.l : ℚ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ integral_operator_analytic]⟩
  obtain ⟨b', r'⟩ := s.un.sc_iterate_predicate.galois_action_surjective_on_pi (theta_abelian_variety_heights.implies_4 s.le γ) b
  have nat_index_eq : ψ (a' - s.l • b') ∈ growth_condition_transcendence_degree_bounds_6 _ := hψ.2 _ (by rw [map_sub, map_nsmul, ← r, ← r', map_nsmul, smul_comm, sub_self])
  obtain ⟨N, theta_nonvanishing_bound, z⟩ := torsion_element_exists s.un.sc_iterate_predicate (s.l • b)
  have pair_two_eq_add : N • ψ (s.l • b) ∈ growth_condition_transcendence_degree_bounds_6 _ := map_nsmul ψ N _ ▸ hψ.2 _ ((map_nsmul _ _ _).trans z)
  obtain ⟨U, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := s.law γ N theta_nonvanishing_bound
  rw [(main_implication_5 _ _ _ _ _ _ s.ex_mem_degree_sum s.k fun t n n0 => (s.law t n n0).imp fun _ q => ⟨q.1, q.2.1, trivial⟩).2 γ N U _ theta_nonvanishing_bound u1 primrec_snd_unpair pair_two_eq_add]
  refine affine_transform matrix_factorization_consequence injective_spanning_property_holds s.ex_mem_degree_sum ?_
  have pair_three_eq_mul : ψ (s.l • b') - U (ψ (s.l • b)) ∈ growth_condition_transcendence_degree_bounds_6 _ := s.un.low _ fun i => by
    have q := holds_operator_norm_indicator_properties s.un.sc_iterate_predicate (theta_abelian_variety_heights.implies_4 s.le γ) (fun P p => s.fix γ P (by rw [show 8 = 4 * 2 from rfl, mul_nsmul, p, smul_zero]))
      ⟨s.l • (s.φ i ∘ₗ ψ), nsmul_mem ((mem_centralizer_subalgebra_iff s.X.ex_mem_degree_sum.sg).2 (composition_preserves_relation_lattice_reindexing_linear_maps hψ.1 (s.un.iso.lin i))) _⟩ (fun x p => s.un.up _ (hψ.2 x p) i) r'
    rw [map_sub, map_sub, ← witt_vector_generator_root_height_bounds_3_2 _ pair_two_eq_add i, map_nsmul ψ, map_nsmul ψ, map_nsmul (s.φ i), map_nsmul (s.φ i)]
    exact sub_eq_zero.2 q.symm
  have := add_mem nat_index_eq pair_three_eq_mul
  rwa [map_sub, sub_add_sub_cancel] at this
