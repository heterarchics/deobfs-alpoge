import Proofs.convergent_subalgebra_idempotent
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.good_pair_approximation
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L adjoin_generator_algebraic_structure convergent_subalgebra_idempotent Polynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {e : sq_matrix D.n ℝ} {π g : sq_matrix D.n ℚ}

theorem truncated_composition_in_kernel {R : Type} [CommRing R] {p c : sq_matrix D.n R} (h : is_idempotent_adjoint_compatible p) (hc : c ∈ analytic_matrix_symplectic D R) :
    ∃ b ∈ Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)), p * b = p * c :=
  h.lift_equiv ((Subalgebra.toSubmodule (Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)))).map (LinearMap.mulLeft R p))
    ⟨1, Subalgebra.one_mem _, mul_one p⟩
    (fun x => ⟨_, Algebra.subset_adjoin (R := R) ⟨x, rfl⟩, by
      show p * ad D.L R _ = _
      rw [← h.l, ← mul_assoc, h.id]⟩)
    (fun _ _ _ _ ⟨u, u1, double_submodule_via_product⟩ ⟨v, v1, v2⟩ => ⟨u * v, Subalgebra.mul_mem _ u1 v1, by
      rw [← double_submodule_via_product, ← v2]; exact h.mul (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) u1) v⟩) hc
theorem sym {R : Type} [CommRing R] {p : sq_matrix D.n R} (h : is_idempotent_adjoint_compatible p) : pᵀ * transpose_relation D.L R = transpose_relation D.L R * p := matrix_bilinear_form_injective fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, ← h.r, ← h.l, mul_assoc]
theorem map_mul_conj_mul (l : ℝ →ₗ[ℚ] ℚ) (a : sq_matrix D.n ℚ) : (e * map_to_real_x a).map l = e.map l * a := Matrix.ext fun i j => by
  simp [mul_apply, map_to_real_x, mul_comm (e _ _), ← Rat.smul_def, mul_comm (l _)]
theorem map_conj_mul_eq (l : ℝ →ₗ[ℚ] ℚ) (a : sq_matrix D.n ℚ) : (map_to_real_x a * e).map l = a * e.map l := Matrix.ext fun i j => by
  simp [mul_apply, map_to_real_x, ← Rat.smul_def]
theorem trace_map_relation (l : ℝ →ₗ[ℚ] ℚ) (a : sq_matrix D.n ℚ) : (e.map l * a).trace = l (e * map_to_real_x a).trace := by
  rw [← map_mul_conj_mul]; exact (AddMonoidHom.map_trace l _).symm
structure good_pair_structure_good_pair_approximation (e : sq_matrix D.n ℝ) (π : sq_matrix D.n ℚ) : Prop where
  i_e_anticommutation : idempotent_projection D e
  ce : is_idempotent_adjoint_compatible π
  term_soudpy : e * map_to_real_x π = e
  z : ∀ v, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ int_to_rat_coe v = 0) → π *ᵥ v = 0
  inj : ∀ B B', e.map (algebraMap ℝ ℂ) * map_int_poly_to_rat ℂ B = e.map (algebraMap ℝ ℂ) * map_int_poly_to_rat ℂ B' → π * B = π * B'
theorem linear_map_lift (le_H_plus_one_times_pi : F.gram_matrix_determinant) (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (h : idempotent_projection D e) {U : nat_le_mul_class D.n} (t : D.stewart_theorem_identity U D.y₀) (s : D.shifted_set U D.y₀ = D.X) :
    ∃ π, good_pair_structure_good_pair_approximation e π ∧ ∀ v, π *ᵥ v ∈ U := by
  obtain ⟨π, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := special_submodule_idempotent.existence_of_commuting_projection le_H_plus_one_times_pi term_soudpy central_idempotent_axioms_conclusion h t s
  exact ⟨π, ⟨h, ⟨(pow_four_le_two_pow π 1 (by rw [p2, map_one, mul_one])).trans (mul_one π), fun v => (ad_H_is_diagonalizable v).2.symm, fun v => ((ad_H_is_diagonalizable v).2.trans (ad_H_is_diagonalizable v).1).symm⟩,
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (by rwa [← special_submodule_idempotent.map_ofReal_eq_rat_to_complex] at p2)),
    fun v k => two_pow_le_ack_three v (special_submodule_idempotent.e_zero_is_one central_idempotent_axioms_conclusion h k), pow_four_le_two_pow⟩, p1⟩
theorem good_pair_structure_good_pair_approximation.span_implies (h : good_pair_structure_good_pair_approximation e π) (a : degree_bound_transfer D g) : g * (1 - π) = 1 - π := mulVec_injective (funext fun v => by
  rw [← mulVec_mulVec]
  refine a.2 _ fun y hy => ?_
  have := (h.i_e_anticommutation.2 (int_to_rat_coe ((1 - π) *ᵥ v))).2 y hy
  rwa [← coe_matrix_vecMul_commute, mulVec_mulVec _ e, show map_to_real_x (1 - π) = map_to_real_x 1 - map_to_real_x π from map_sub (map_int_poly_to_rat ℝ) _ _, coe_matrix_one, mul_sub, mul_one, h.term_soudpy, sub_self,
    zero_mulVec, sub_zero, ← coe_matrix_one, ← show map_to_real_x (1 - π) = map_to_real_x 1 - map_to_real_x π from map_sub (map_int_poly_to_rat ℝ) _ _, coe_matrix_vecMul_commute] at this)
theorem good_pair_structure_good_pair_approximation.mapped_G_satisfies_condition (el : group_action_closure_axioms) (h : good_pair_structure_good_pair_approximation e π) (a : degree_bound_transfer D g) : g * π = π * g := by
  have b := rational_normality_lift el a
  have k : (1 - π)ᵀ * transpose_relation D.L ℚ = transpose_relation D.L ℚ * (1 - π) := by rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, sym h.ce]
  have : (1 - π) * g = 1 - π := ((isUnit_iff_isUnit_det _).2 (M_nonsingular D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← k]
    conv_lhs => rw [← h.span_implies a, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc gᵀ, parabolic_automorphism_structure.transpose_relation b.2 (mul_nonsing_inv _ b.1)])
  have := this.trans (h.span_implies a).symm
  rwa [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, eq_comm] at this
theorem good_pair_structure_good_pair_approximation.good_pair_map_mul_pi_eq (h : good_pair_structure_good_pair_approximation e π) : e.map (algebraMap ℝ ℂ) * map_int_poly_to_rat ℂ π = e.map (algebraMap ℝ ℂ) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix h.term_soudpy
  rwa [map_mul, show map_to_real_x π = map_int_poly_to_rat ℝ π from rfl, map_matrix_algebra_compat] at this

theorem good_pair_structure_good_pair_approximation.Q_to_B (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (field_descent_valuation_3 : F.field_descent_valuation) (h : good_pair_structure_good_pair_approximation e π) : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
    (∀ ε ∈ Set.range fun l : ℝ →ₗ[ℚ] ℚ => e.map l, ∀ b' ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
      (ε * π * b' * b).trace = 0) → π * b = 0 := fun b hb k => by
  obtain ⟨V, t, s⟩ := relation_image_theta_series_lie_algebra field_descent_valuation_3 D
  obtain ⟨e', i, -, -, n⟩ := term_soudpy D
  rw [← special_submodule_idempotent.idempotent_unique central_idempotent_axioms_conclusion h.i_e_anticommutation i, ← val_adjugate h.i_e_anticommutation] at n
  have nat_matrix_to_real := convergent_subalgebra_idempotent.e_is central_idempotent_axioms_conclusion h.i_e_anticommutation
  have m : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)), map_to_real_x b ∈ analytic_matrix_symplectic D ℝ := fun b hb =>
    adjoin_closure_under_map (analytic_matrix_symplectic D ℝ) (by rintro _ ⟨x, rfl⟩; rw [matrix_map_commutes_with_ad]; exact ad_mem_adjoin_range_ad _) hb
  obtain ⟨a, a1, a2⟩ := truncated_composition_in_kernel nat_matrix_to_real (m b hb)
  let W := Submodule.span ℝ ((fun b => e * map_to_real_x b) '' (Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)) : Set (sq_matrix D.n ℚ)))
  have w : W * W ≤ W := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, u1, rfl⟩, _, ⟨v, v1, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_mem u1 v1, by simp only [rat_det_mul]; exact nat_matrix_to_real.mul (m u u1) _⟩
  have := (n V t s).2 a a1 fun c hc => by
    have hc : c ∈ analytic_matrix_symplectic D ℝ := Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hc
    rw [a2, trace_mul_comm, ← mul_assoc, ← nat_matrix_to_real.mapped_G_satisfies_condition hc]
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (map_to_real_x b))) |>.2 ?_
      (nat_matrix_to_real.lift_equiv W (Submodule.subset_span ⟨1, one_mem _, by simp only [coe_matrix_one, mul_one]⟩)
        (adjoin_generator_algebraic_structure.top (W.comap (LinearMap.mulLeft ℝ e ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℝ)) (algebraMap ℚ ℝ) fun x => Submodule.subset_span
          ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, by
            show e * map_to_real_x (ad D.L ℚ _) = e * ad D.L ℝ (int_to_rat_coe x)
            rw [← h.ce.l, rat_det_mul, ← mul_assoc, h.term_soudpy, ad_real_commutes_with_coe]⟩) (fun _ _ _ _ u v => w (Submodule.mul_mem_mul u v)) hc)
    rintro _ ⟨u, u1, rfl⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (e * map_to_real_x u * map_to_real_x b).trace).1 fun l => ?_
    rw [← k _ ⟨l, rfl⟩ u u1, mul_assoc (e.map l * π), mul_assoc (e.map l), trace_map_relation, rat_det_mul, ← mul_assoc, h.term_soudpy, rat_det_mul, mul_assoc]
  refine (h.inj b 0 ?_).trans (mul_zero π)
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (a2.symm.trans this)
  rwa [map_mul, show map_to_real_x b = map_int_poly_to_rat ℝ b from rfl, map_matrix_algebra_compat, map_zero, ← mul_zero (e.map (algebraMap ℝ ℂ)), ← map_zero (map_int_poly_to_rat ℂ)] at this

theorem good_pair_structure_good_pair_approximation.definable_x (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (el : group_action_closure_axioms) (h : good_pair_structure_good_pair_approximation e π) {δ δ' : sq_matrix D.n ℚ} {y x} {η : sq_matrix D.n ℂ} (a : bounded_by_iterated D δ y x) (a' : degree_bound_transfer D δ')
    (b : N.is_good_transform D η) (c : η * e.map ofReal = e.map ofReal * η) (d : (e * map_to_real_x δ').map ofReal * η = η * (e * map_to_real_x δ).map ofReal) :
    ∃ x', compatible_subring_structure π δ x (π * δ') x' := by
  have C_map_subtype_commutes : is_idempotent_adjoint_compatible (e.map (algebraMap ℝ ℂ)) := (convergent_subalgebra_idempotent.e_is central_idempotent_axioms_conclusion h.i_e_anticommutation).map (algebraMap ℝ ℂ)
  have g1 := beta_characterization_via_ring_hom term_soudpy central_idempotent_axioms_conclusion el h.i_e_anticommutation ℂ a.1
  have g2 := beta_characterization_via_ring_hom term_soudpy central_idempotent_axioms_conclusion el h.i_e_anticommutation ℂ a'
  have f : ∀ g, (e * map_to_real_x g).map ofReal = e.map (algebraMap ℝ ℂ) * map_int_poly_to_rat ℂ g := fun g => by
    rw [← map_matrix_algebra_compat (F := ℝ)]; exact map_mul (algebraMap ℝ ℂ).mapMatrix _ _
  rw [f, f] at d
  have k := compatible_subring_structure.conj (x := x) C_map_subtype_commutes b c (by rw [mul_assoc, g1]) (by rw [mul_assoc, g2]) d (compatible_subring_structure.self C_map_subtype_commutes g1.symm)
  have e1 := h.good_pair_map_mul_pi_eq
  have e2 : map_int_poly_to_rat ℂ π * e.map (algebraMap ℝ ℂ) = e.map (algebraMap ℝ ℂ) := ((isUnit_iff_isUnit_det _).2 (M_nonsingular D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← sym (p := map_int_poly_to_rat ℂ π) (h.ce.map (algebraMap ℚ ℂ)), mul_assoc, ← sym C_map_subtype_commutes, ← mul_assoc, ← transpose_mul, e1])
  have hi := h.inj
  generalize e.map (algebraMap ℝ ℂ) = p at *
  generalize η *ᵥ _ = z at k
  have q : ∀ P, p * aeval (p * map_int_poly_to_rat ℂ δ') P = p * map_int_poly_to_rat ℂ (aeval (π * δ') P) := fun P => by
    have := eta_conjugates_aeval (η := 1) (r := p * map_int_poly_to_rat ℂ δ') (r' := map_int_poly_to_rat ℂ (π * δ')) (by simp) C_map_subtype_commutes.id (by rw [mul_assoc, g2]) (by
      rw [map_mul, mul_assoc, g2, ← mul_assoc, ← mul_assoc, e1, e2]) (by
      rw [one_mul, mul_one, map_mul, ← mul_assoc, ← mul_assoc, C_map_subtype_commutes.id, e1]) P
    rwa [one_mul, mul_one, aeval_algHom_apply] at this
  obtain ⟨P₀, h0⟩ := zero_zero_from_blocks a
  obtain ⟨m, m1, double_poly_map⟩ : ∃ m, π * m = m ∧ p * map_int_poly_to_rat ℂ m = p * ad D.L ℂ z :=
    ⟨π * aeval (π * δ') P₀, by rw [← mul_assoc, h.ce.id], by rw [map_mul, ← mul_assoc, e1, ← q, (k P₀).2 h0]⟩
  obtain ⟨x', rfl⟩ := derivation_is_inner_simultaneous_diagonalization_lie D.mem (δ := m) fun v => by
    have := hi (ad D.L ℚ (m *ᵥ v)) (m * ad D.L ℚ v - ad D.L ℚ v * m) (by
      rw [map_sub, map_mul, map_mul, matrix_map_commutes_with_ad, matrix_map_commutes_with_ad, ← ring_hom_map_matVec_mul, C_map_subtype_commutes.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc,
        C_map_subtype_commutes.mapped_G_satisfies_condition (ad_mem_adjoin_range_ad _), mul_assoc _ p, show (algebraMap ℚ ℂ).mapMatrix m = map_int_poly_to_rat ℂ m from rfl, double_poly_map, C_map_subtype_commutes.l, ad_antisymmetry_lie_algebra_adjoint_properties])
    rwa [h.ce.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc, h.ce.mapped_G_satisfies_condition (ad_mem_adjoin_range_ad _), mul_assoc _ π, m1] at this
  refine ⟨x', fun P => ⟨fun u => hi _ _ ?_, fun u => hi _ _ (by rw [double_poly_map, (k P).2 u, q])⟩⟩
  have := eta_conjugates_aeval (η := 1) (r := ad D.L ℂ z) (r' := map_int_poly_to_rat ℂ (ad D.L ℚ x')) (by simp) C_map_subtype_commutes.id (C_map_subtype_commutes.mapped_G_satisfies_condition (ad_mem_adjoin_range_ad _)) (by
    rw [matrix_map_commutes_with_ad]; exact C_map_subtype_commutes.mapped_G_satisfies_condition (ad_mem_adjoin_range_ad _)) (by rw [one_mul, mul_one, double_poly_map]) P
  rwa [one_mul, mul_one, aeval_algHom_apply, ← (k P).1 u] at this
theorem base_change_good_pair_approximation (K : Type) [CommRing K] [Algebra ℚ K] {α r x x'} (h : compatible_subring_structure π α x r x') :
    compatible_subring_structure (map_int_poly_to_rat K π) α x (map_int_poly_to_rat K r) (algebraMap ℚ K ∘ x') := fun P =>
  ⟨fun u => by rw [← matrix_map_commutes_with_ad, aeval_algHom_apply, ← map_mul, ← (h P).1 u], fun u => by
    rw [← matrix_map_commutes_with_ad, aeval_algHom_apply, ← map_mul, ← map_mul, (h P).2 u]⟩

end almost_complex_lattice_automorphic.galois_descent_framework.good_pair_approximation
