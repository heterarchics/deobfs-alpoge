import Proofs.idempotent_projection_algebra
import Proofs.galois_orbit_membership_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core
open Matrix Set almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence

theorem top : goal_g := fun em twisted_coeval_term hu trace_norm_lt_one_implies_x_small volume_bound_measure ne h => ⟨ne, fun S D ℓ _ y m => by
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ := (h S).1 D ℓ y m
  refine ⟨(g2 1 one_pos).imp fun s d σ f => ?_, fun s => ?_⟩
  · obtain ⟨u, a, -⟩ := d σ f
    obtain ⟨⟨g, b, -⟩, c⟩ := g1 σ u a
    refine ⟨g, ⟨u, a, b⟩, fun g' ⟨u', a', b'⟩ => ?_⟩
    have := ultralimit_unique (A := 1) (B := 1) b b' fun N q => by rw [mul_one, one_mul]; exact relation_M_symmetric (c u' a' N q)
    rwa [padic_matrix_one_map, mul_one, one_mul] at this
  obtain ⟨H, e, p⟩ := eta2_over_eta3_cubed s
  obtain ⟨j, i⟩ := em ℓ
  have pa := (h S).2 D ℓ y m j i s
  rw [show {b : vec_2 D.n ℚ | ad D.L ℝ y *ᵥ int_to_rat_coe b = 0} = D.exists_commute (D.minimal_sub_object y) from Set.ext fun _ => (transfer_structure_congruence.p_adic_density_averaging.membership_iff_algebraic_bounds_and_galois_orbit_estimates m).symm]
  rw [e] at pa ⊢
  choose 𝔥 h1 h2 using fun g : {g ∈ H | p_adic_valuation_bound_spectral_decomposition_core ℓ 2 (g - 1)} => hu _ D.L (g.1.map j)
    ⟨(p _ g.2.1).1.1.map j.mapMatrix, ad_intertwining_map j (p _ g.2.1).1.2⟩ (twisted_coeval_term ℓ j _ _ g.2.2)
  have st : ∀ W, filter_structure_shift_lift_convexity (⋃ g, 𝔥 g) W ↔ filter_structure_shift_lift_convexity ((·.map j) '' {g ∈ H | p_adic_valuation_bound_spectral_decomposition_core ℓ 2 (g - 1)}) W := fun W =>
    ⟨fun a => forall_mem_image.2 fun g u => (h2 ⟨g, u⟩ W).1 (fun x t => a x (mem_iUnion.2 ⟨_, t⟩)) _ rfl,
      fun a x t => (mem_iUnion.1 t).elim fun g t => (h2 g W).2 (fun _ o => a _ ⟨g, g.2, o.symm⟩) x t⟩
  have fx : ∀ a : vec_2 D.n ℚ_[ℓ], (∀ g ∈ H, g *ᵥ a = a) → ∀ x ∈ ⋃ g, 𝔥 g, x *ᵥ (j ∘ a) = 0 := fun a f x t => (mem_iUnion.1 t).elim fun g t =>
    (h1 g x t).2 _ ((ring_hom_map_matVec_mul j _ a).symm.trans (congrArg _ (f _ g.2.1)))
  have hd := fun b (u : b ∈ D.exists_commute (D.minimal_sub_object y)) g w => (p g w).2.2.2 b ((transfer_structure_congruence.p_adic_density_averaging.membership_iff_algebraic_bounds_and_galois_orbit_estimates m).1 u)
  have cast_vec_int_to_rat : (fun x : vec_2 D.n ℚ => unit_conjugate (int_to_rat_coe x)) = fun x i => (x i : ℂ) := funext fun x => funext fun i => Complex.ofReal_ratCast (x i)
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := trace_norm_lt_one_implies_x_small D y m (⋃ g, 𝔥 g) (fun x t => ⟨(mem_iUnion.1 t).elim fun g t => (h1 g x t).1,
    (Submodule.span_le (p := LinearMap.ker x.mulVecLin)).2 (forall_mem_image.2 fun b u => (congrArg (x *ᵥ ·)
      ((congrFun cast_vec_int_to_rat b).trans (funext fun i => (map_ratCast j (b i)).symm))).trans (fx _ (hd b u) x t))⟩) fun T P a f =>
    pa T P a fun g u d => a.to_module_map.2 (fun k => (st _).1 (a.to_module_map.1 f k)) _ ⟨g, ⟨u, d⟩, rfl⟩
  refine ⟨fun a => ⟨fun f => span_rational_characterization.2 fun ψ => ?_, fun u g w => (Submodule.span_le (p := LinearMap.eqLocus g.mulVecLin .id)).2
    (forall_mem_image.2 fun b t => hd b t g w) u⟩, volume_bound_measure ℓ j _ H (fun g w => ⟨(p g w).2.1, (p g w).2.2.1⟩) fun W a =>
      (matrix_left_inverse W ((st W).2 a)).imp fun W' b => ⟨b.1, (st W').1 b.2⟩⟩
  obtain ⟨r, t⟩ := j.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have := matrix_right_inverse _ (fx a f)
  rw [cons_bit, cast_vec_int_to_rat] at this
  exact (congrArg (· ∈ _) (funext fun i => congrArg ψ (LinearMap.congr_fun t (a i)))).mp (span_rational_characterization.1 this (ψ ∘ₗ r))⟩

end almost_complex_lattice_automorphic.spectral_decomposition_core
