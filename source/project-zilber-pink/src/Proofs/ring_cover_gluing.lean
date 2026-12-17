import Proofs.valuation_ring_factorization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism
open Subring (inclusion closure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {y y' : vec_2 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : sq_matrix D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → sq_matrix D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : transcendental_witness p} {H : frobenius_lift_framework.graded_structure s.N l}
open IsLocalRing
variable (A : W.main_axioms_valuation_subring_equivalence H N) (P : W.valuation_subring_properties N v)
include A P
theorem height_bind_le [Fact p.Prime] (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (cmp : composition_compatibility) (pushout_derivation_lifting : pushout_and_derivation_lifting) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (block_to_move_alt : function_growth_property) (tag_of : subring_containment_property) {𝒢} (G : W.is_complete_family N 𝒢) (L : chain_threshold_structure M)
    (c : M.Coprime p) (j) : ∃ (ι : Type) (_ : Finite ι) (R : ι → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.quaternion_structure v M (R a)),
      (∀ a, j = (δ a).j) ∧ ∀ (ε : W.S j →+* v.V) y, W.triplet_structure y (orbit_embedding v ε) → ∃ a x, (δ a).shift_le_x x y := by
  obtain ⟨S, r, le, -⟩ := tag_of D C s K W l H N A p v P M j ∅ L c (by simp)
  obtain ⟨ι, _, Q, _, μ, q, f⟩ := chevalley_extension_main etale_eval2_hom_property cmp pushout_derivation_lifting lift_zeros_mod_nilpotent block_to_move_alt (A.etale_and_subring j).1 r.etale_and_subring P.pr.1 v (fun _ _ φ => ∃ g, evaluation_subspace.matroid_isomorphism (W.P j) W.𝒬 φ g)
    (fun _ _ _ _ _ η ⟨_, h⟩ => ⟨_, solution_map_along_ring_hom h η⟩) fun k _ _ x => let ⟨a, _, φ, g, y, h, e⟩ := G.2.2 j k x; ⟨a.R, _, φ, y, h.etale_and_subring.1, ⟨g, h.etale_and_subring.2⟩, e⟩
  choose q g q' using q
  refine ⟨{a // ∃ (x : Q a →+* v.V) (y : _), W.triplet_structure y ((orbit_embedding v x).comp (μ a))}, inferInstance, fun a => Q a, inferInstance,
    fun a => ⟨j, S, r, c, μ a, g a, q a, q' a, a.2⟩, fun _ => rfl, fun ε y h => ?_⟩
  have i : S ≤ W.integral_closure_subring_valuation_subring_equivalence_2 (W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring) := le.trans (sup_le (le_sup_left.trans subset_integral_closure) (inf_le_right.trans (integral_closure_monotone_of_subset A.Z_bounded_by_S_join_finite_range_eventually_constant)))
  have smul_linear_map : W.S j ⊔ ring_hom_agreement_on_vanishing_elements W.F v.V.toSubring ≤ W.NonnegMulHom y v.V.toSubring := sup_le (fun a m => (mem_integral_closure_subring_iff h.lift_zero_mem).2 ⟨_, (ε ⟨a, m⟩).2, h ⟨a, m⟩⟩)
    (integral_closure_le_of_mem fun c m => (mem_integral_closure_subring_iff h.lift_zero_mem).2 ⟨_, m, A.equiv_algebraMap h.lift_zero_mem c⟩)
  obtain ⟨ε', t⟩ := weierstrass_hyp_of_approximation (S := S) v fun a m =>
    have e := rel_exists_ev h.lift_zero_mem ⟨a, A.sup_level_bound h.lift_zero_mem h.le (integral_closure_monotone_of_subset (sup_le_sup_left (integral_closure_monotone_integral_extension_automorphism le_top) _) (i m))⟩
    ⟨_, e.int (fun s n => (mem_integral_closure_subring_iff h.lift_zero_mem).1 (smul_linear_map n)) (i m), e⟩
  obtain ⟨a, x, rfl⟩ := f ε'
  exact ⟨⟨a, x, y, t⟩, x, t⟩
omit A P in
theorem main_consequence_ring_hom_extension_gluing (etale_eval2_hom_property : noetherian_etale_regular_tuple_property) (cmp : composition_compatibility) (pushout_derivation_lifting : pushout_and_derivation_lifting) (push : complement_retraction_property) (lift_zeros_mod_nilpotent : etale_valuation_lifting) (block_to_move_alt : function_growth_property) (pt : embedding_existence_property) (tag_of : subring_containment_property) : global_solution_property := by
  refine fun D C s K W l H N A p _ v P => ⟨fun _ => existence_of_approximating_hom A P, fun M j S h ε y R _ φ g x c t etale_and_subring is e => ?_, fun 𝒢 G M L c => ?_⟩
  · obtain ⟨Q, _, η, η', ζ, g1, e1, rfl, rfl, q⟩ := push _ R _ ((etale_iff_composite_ring_hom A etale_eval2_hom_property φ).2 etale_and_subring) p _ _ _ φ _ _ x ε P.pr.1 h.etale_and_subring inferInstance (p_mem_E v)
      (fun a m => by simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem m : -a ∈ maximalIdeal _)) e
    exact ⟨Q, _, ⟨j, S, h, c, η', _, e1 ▸ g1, e1 ▸ solution_map_along_ring_hom is η, ζ, y, t⟩, η, ζ, rfl, rfl, rfl, DFunLike.congr_fun e1, rfl, t, q⟩
  choose ι _ R _ δ e h using height_bind_le A P etale_eval2_hom_property cmp pushout_derivation_lifting lift_zeros_mod_nilpotent block_to_move_alt tag_of G L c
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun a => R _ (f.symm a).2, inferInstance, fun a => δ _ (f.symm a).2, fun y i => ?_, fun j k _ _ ξ z => ?_⟩
  · obtain ⟨j, ε, t⟩ := existence_of_approximating_hom A P i
    obtain ⟨a, q⟩ := h j ε y t
    exact (f.symm.surjective.exists (p := fun a => ∃ x, (δ _ a.2).shift_le_x x y)).1 ⟨⟨j, a⟩, q⟩
  choose φ etale_and_subring e1 e2 using fun a => jac_times_prod A etale_eval2_hom_property (δ j a) (e j a)
  obtain ⟨E, hE⟩ := (block_to_move_alt _ _ _ φ etale_and_subring).2 (((maximalIdeal v.V).comap (eventually_relation_at_top A v.V)).map (cod_restrict_ring_hom A j)) fun 𝔪 m le => by
    obtain ⟨ε, y, t, rfl⟩ := truncated_composition_in_kernel A P etale_eval2_hom_property lift_zeros_mod_nilpotent pt 𝔪 (Ideal.map_le_iff_le_comap.1 le)
    obtain ⟨a, x, q⟩ := h j ε y t
    exact ⟨a, _, RingHom.ker_isPrime ((residue v.V).comp x), by rw [RingHom.comap_ker, ring_hom_uniqueness_ring_hom_extension_gluing t (e2 a x y q), RingHom.comp_assoc]⟩
  obtain ⟨a, -, x, rfl⟩ := hE k ξ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ξ)).2 fun a m =>
    z _ a rfl ((v.V.valuation_lt_one_iff _).1 m))
  exact (f.symm.surjective.exists (p := fun c => ∃ (e : j = (δ _ c.2).j) (x' : R _ c.2 →+* k),
    ∀ b, x.comp (φ a) b = x' ((δ _ c.2).φ ⟨b.1, e ▸ b.2⟩))).1 ⟨⟨j, a⟩, e j a, x, fun b => congrArg x (e1 a b)⟩
end almost_complex_lattice_automorphic.integral_extension_automorphism.Box_g6_eval
