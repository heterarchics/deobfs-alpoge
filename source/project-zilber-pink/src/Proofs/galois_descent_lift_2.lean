import Proofs.galois_descent_compatibility
import Proofs.galois_descent_valuation_5

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix Finset data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L Complex Polynomial
open matrix_degree_bounded (Frame refined_local_solution_data Over multiplier_structure transpose_2 le_pow_base_bound)
open filtration_structure_module_map_teichmuller_2 (p_adic_data_structure lift_compatibility_condition symplectic_change_of_basis)

variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D C p} {d d' : ℕ} {x : vec_2 D.n ℝ} {δ α β : sq_matrix D.n ℚ} {γ : gl_int D.n}
theorem mul_integral_extension_automorphism_4 (α β : sq_matrix D.n ℚ) : le_pow_base_bound (α * β) = le_pow_base_bound α * le_pow_base_bound β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem hom_composition_action (α β : sq_matrix D.n ℚ) : transpose_2 (D' := D) (α * β) x = transpose_2 (D' := D) α (transpose_2 (D' := D) β x) :=
  (congrArg (· *ᵥ x) (rat_det_mul α β)).trans (mulVec_mulVec x _ _).symm
theorem hom_group_action_equiv : transpose_2 (D' := D) (int_vec_to_rat γ) x = multiplicative_action_instance γ x := congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) x
theorem mul_integral_extension_automorphism_3 (h : multiplier_structure D D d α) (h' : multiplier_structure D D d' β) : multiplier_structure D D (d * d') (α * β) := by
  obtain ⟨a, b, α', c, l, r, i⟩ := h
  obtain ⟨a', b', β', c', l', r', i'⟩ := h'
  have m : ∀ {α β}, D.Hom D α → D.Hom D β → D.Hom D (α * β) := fun {α β} h h' =>
    ⟨parabolic_automorphism_structure.mul h.1 h'.1, fun y k => (congrArg (· ∈ D.X) (hom_composition_action α β)).mpr (h.2 _ (h'.2 y k))⟩
  have n : ∀ {d d' : ℕ} {α β : sq_matrix D.n ℚ}, (∀ i j, (d * α i j).den = 1) → (∀ i j, (d' * β i j).den = 1) → ∀ i j,
      ((d * d' : ℕ) * (α * β) i j).den = 1 := fun {d d' α β} h h' i j => by
    rw [show (d * d' : ℕ) * (α * β) i j = (∑ k, (d * α i k).num * (d' * β k j).num : ℤ) by
      simp only [Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h _ _), Rat.coe_int_num_of_den_eq_one (h' _ _),
        mul_apply, mul_sum, Nat.cast_mul, mul_mul_mul_comm (d : ℚ) d'], Rat.den_intCast]
  exact ⟨mul_pos a a', m b b', β' * α', m c' c, by rw [mul_assoc, ← mul_assoc α', l, one_mul, l'],
    by rw [mul_assoc, ← mul_assoc β, r', one_mul, r], fun j k => ⟨n (fun j k => (i j k).1) (fun j k => (i' j k).1) j k,
      mul_comm d' d ▸ n (fun j k => (i' k j).2) (fun j k => (i k j).2) k j⟩⟩
theorem unit_for (lv : F.theta_abelian_variety_heights) (h : γ ∈ D.tag_of 3) : multiplier_structure D D 1 (int_vec_to_rat γ) :=
  have k : ∀ γ ∈ D.tag_of 3, D.Hom D (int_vec_to_rat γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, int_vec_to_rat γ⁻¹, k _ (inv_mem h), (gl_int_to_matrix_R_inv γ).2, (gl_int_to_matrix_R_inv γ).1, fun i j => by simp [int_vec_to_rat]⟩
theorem from_integer_denominators (c : d.Coprime p) (h : ∀ i j, (d * α i j).den = 1) : integral_matrix e.v (le_pow_base_bound α) := fun i j => by
  have := Top.galois_span_eigenvectors.integer_bound e.v.le_add_dup (d * α i j).num
  rwa [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (h i j), Rat.cast_mul, Rat.cast_natCast, map_mul, ← Int.cast_natCast,
    Top.galois_span_eigenvectors.lift_mul_invariance e.v.le_add_dup e.v.hp.1 (units_map_uniformizer _) (Int.natCast_dvd_natCast.not.2 (e.v.hp.1.coprime_iff_not_dvd.1 c.symm)), one_mul] at this
theorem sc_iterate_holds_for_integer_lift (A : sq_matrix D.n ℤ) : integral_matrix e.v (le_pow_base_bound (matrix_degree_bounded.map_int_to_rat A)) := from_integer_denominators p.coprime_one_left fun i j => by simp
theorem aeval_preservation_galois_descent_and_valuation_bounds {N : ℕ} {w : Fin N → Fin 3} {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // w a = j})
    {k : sq_matrix N ℂ} (h : step_function_structure_entropy_decomposition_determinant w k) (f : ℂ[X]) : step_function_structure_entropy_decomposition_determinant w (aeval k f) ∧ fromBlocks_2 q (aeval k f) = aeval (fromBlocks_2 q k) f := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun i j l => smul_eq_zero_of_right a (one_apply_ne fun z => l.ne (by rw [z])), submatrix_of_identity (R := ℂ) q ▸ rfl⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun i j l => (congrArg₂ (· + ·) (a.1 i j l) (b.1 i j l)).trans (add_zero _), rfl⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← ih.2]
    exact ⟨ih.1.mul h, fromBlocks_mul q ih.1 h⟩

variable (H : good_element_structure_graded_factorization_step e) {c : refined_local_solution_data e.w C e.s 3} (map_ofReal_formula : c ∈ e.𝒜 3) {E : symplectic_change_of_basis e}
include H map_ofReal_formula
theorem factor_through_distinguished (property_N : unit_eigenvalue_condition) (R : structure_morphism e x δ) {ξ : c.R →+* e.w.V} (o : c.is_pull_family ξ x E) :
    ∃ index_map_2 G, e.ι.comp index_map_2 = ξ ∧ lift_compatibility_condition e c e.sigma_on_W index_map_2 G ∧ step_function_structure_entropy_decomposition_determinant e.s.w (G.map (cast_to_complex e e.ι)) := by
  classical
  obtain ⟨-, ⟨d, cd, hk⟩, fx, wt, hw, hr⟩ := R
  obtain ⟨M, a, admissible_from_relation, z, η, η', K, k, s, s', r, r', g, eq⟩ := iterate_R_ge_two H map_ofReal_formula map_ofReal_formula cd hk o ((congrArg (c.is_pull_family ξ · E) fx).mpr o)
  have F := (c.fr _ _ _ o).2.1
  have to_onnf_abbrev := diag_weight_shift F (y_in_D_X o) (e.hH.2.1 ▸ e.hH.1.transpose_relation)
  have sp := (property_N D x (y_in_D_X o) δ hk.2.1.1 (det_ne_zero_of_left_inverse hk.2.2.choose_spec.2.1) fx).2.1
  have f_i_nonzero : aeval (le_pow_base_bound δ) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := (aeval_map_algebraMap ℂ _ _).trans
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  have over_morphism_component_properties : ∀ b, ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).eval b = 0 → b ∈ scaling_factor_existence δ := fun b h =>
    mem_rootSet.2 ⟨sp.ne_zero, (eval_map_algebraMap _ b).symm.trans h⟩
  obtain ⟨P, ev, poly_map_fixed⟩ : ∃ P : ℂ[X], (∀ b ∈ scaling_factor_existence δ, P.eval b = wt b) ∧ P.map (reindexed_product_function e) = P := by
    let S := (rootSet_finite (minpoly ℚ δ) ℂ).toFinset
    have ev : ∀ b ∈ S, (Lagrange.interpolate S id fun b => (wt b : ℂ)).eval b = wt b := fun b m =>
      Lagrange.eval_interpolate_at_node (fun b => (wt b : ℂ)) (Set.injOn_id _) m
    have dg := Lagrange.degree_interpolate_lt (s := S) (fun b => (wt b : ℂ)) (Set.injOn_id _)
    refine ⟨_, fun b m => ev b ((Set.Finite.mem_toFinset _).2 m),
      eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt dg) dg fun b m => ?_⟩
    have : reindexed_product_function e b = b := sub_eq_zero.1 (e.v.ν.eq_zero.1 ((e.v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨q, t⟩ := (hr b ((Set.Finite.mem_toFinset _).1 m)).1 _ l
      have := Top.galois_span_eigenvectors.nonarchimedean_sub_lt e.v.le_add_dup ((e.v.fr _).1.trans_lt t) t
      rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    exact (congrArg (Polynomial.eval · _) this.symm).trans ((eval_map_apply _ b).trans (by rw [ev b m, map_intCast]))
  have a0 : ad D.L ℂ (I • unit_conjugate x) = aeval (le_pow_base_bound δ) P := separable_matrix_eigenvalue_uniqueness sp.map f_i_nonzero fun b z h t => by rw [hw z b h, aeval_eigenvector_eigenvalue_galois_descent_and_valuation_bounds h, ev b (over_morphism_component_properties b t)]
  have hP : h_lift_zmod e.s E x = aeval k P := lift_factorization_existence F ((F.2.1 _).symm.trans (a0 ▸ intertwining_aeval_galois_descent_and_valuation_bounds eq P))
  have kappa_injective : aeval k ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 :=
    lift_factorization_existence F ((intertwining_aeval_galois_descent_and_valuation_bounds eq _).symm.trans (by rw [f_i_nonzero, Matrix.mul_zero, Matrix.zero_mul]))
  obtain ⟨ζ, rfl⟩ := ring_hom_extension_via_determinant e H.fixed_point_neighborhood_convergence H.leaf_2 a z (fun j => η' (c.t j) - η (c.t j)) (det_is_unit_from_matrix_factorization (z := ξ)
    (B := (fromBlocks_2 e.s.low k - 1) * fromBlocks_2 e.s.low K) (by
      rw [sub_mul, one_mul, ← fromBlocks_mul _ g.1 r.h_mu_property.1, transpose_sub, mul_sub, ← r.b_jacobi_identity, ← r'.b_jacobi_identity, s, s', ← sub_mul]
      exact congrArg (· * _) (Matrix.ext fun i j => (congrArg (cast_to_complex e z) (map_sub (a.d i) _ _)).trans (map_sub _ _ _))) (by
      rw [det_mul, map_mul]
      refine one_le_mul_of_one_le_of_one_le (imag_det_lower_bound fun b y y0_in_domain_X h => not_lt.1 fun l => ?_)
        (imag_det_lower_bound fun b y y0_in_domain_X h => (r.h_mu_property.span_covers_top _ b y y0_in_domain_X h).ge)
      replace h : fromBlocks_2 e.s.low k *ᵥ y = (b + 1) • y := by rw [add_smul, one_smul, ← h, sub_mulVec, one_mulVec, sub_add_cancel]
      have m := over_morphism_component_properties _ ((smul_eq_zero.1 ((aeval_eigenvector_eigenvalue_galois_descent_and_valuation_bounds h _).symm.trans (by
        rw [← (aeval_preservation_galois_descent_and_valuation_bounds _ g.1 _).2, kappa_injective]; exact zero_mulVec y))).resolve_right y0_in_domain_X)
      have u : fromBlocks_2 e.s.low (h_lift_zmod e.s E x) *ᵥ y = (1 : ℂ) • y := by rw [to_onnf_abbrev.fromBlocks_2]; simp
      have x0 : unit_conjugate x ≠ 0 := fun t => y0_in_domain_X (by
        rw [h_lift_zmod, t, smul_zero, mulVec_zero, ad_zero_simultaneous_diagonalization_lie, one_smul] at u; exact u.symm.trans (zero_mulVec y))
      have A_factorial_bound : le_pow_base_bound δ *ᵥ unit_conjugate x = (1 : ℂ) • unit_conjugate x := by
        rw [one_smul]; exact (mat_vec_mul_commutes_real_embedding (map_to_real_x δ) x).symm.trans (congrArg unit_conjugate fx)
      rw [hP, (aeval_preservation_galois_descent_and_valuation_bounds _ g.1 _).2, aeval_eigenvector_eigenvalue_galois_descent_and_valuation_bounds h, ev _ m, (hr _ m).2 1 (over_morphism_component_properties _ ((smul_eq_zero.1 ((aeval_eigenvector_eigenvalue_galois_descent_and_valuation_bounds A_factorial_bound _).symm.trans (by
        rw [f_i_nonzero, zero_mulVec]))).resolve_right x0)) (by rwa [add_sub_cancel_right]), (smul_eq_zero.1 ((hw _ 1 A_factorial_bound).symm.trans (by
          rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_self_zero, smul_zero]))).resolve_right x0, zero_smul, one_smul] at u
      exact y0_in_domain_X u.symm)) fun j => ⟨0, (map_zero _).trans ((map_sub z _ _).trans (sub_eq_zero.2
        (DFunLike.congr_fun (s'.trans s.symm) (c.t j)))).symm⟩
  obtain ⟨G₀, u₀⟩ := frobenius_ring_hom H admissible_from_relation ζ
  obtain ⟨G, u⟩ := frobenius_ring_hom H map_ofReal_formula (ζ.comp η)
  have t : ζ.comp η = ζ.comp η' := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1)
    (DFunLike.congr_fun (s.trans s'.symm) y)))
  have v := r'.fr ζ G₀ G rfl u₀ (t ▸ u)
  obtain ⟨K', -, i⟩ := r.h_mu_property.action_preserves_membership
  rw [Matrix.map_mul, mul_assoc, ← r.fr ζ G₀ G rfl u₀ u, ← mul_assoc, ← mul_assoc,
    (IsUnit.of_mul_eq_one_right K' i).mul_left_inj] at v
  refine ⟨_, G, s, u, galois_equiv_iff to_onnf_abbrev (h' := (h_lift_zmod e.s E x).map (reindexed_product_function e)) (fun i j l => (congrArg (reindexed_product_function e) (to_onnf_abbrev i j l)).trans (by
    split_ifs <;> simp)) ?_⟩
  rw [hP, intertwining_aeval_galois_descent_and_valuation_bounds v, ← congrArg (aeval (k.map (reindexed_product_function e))) poly_map_fixed]
  exact congrArg (· * _) (map_aeval_eq_aeval_map (ψ := (reindexed_product_function e).mapMatrix) (RingHom.ext fun a => Matrix.ext fun i j => by
    simp [algebraMap_matrix_apply, apply_ite e.v.σ]) P k).symm

theorem existence_lift_and_compatibility_witt_vector_factorization {ξ : c.R →+* e.W} {G : sq_matrix e.s.N e.W} (o : c.is_pull_family (e.ι.comp ξ) x E) (u : lift_compatibility_condition e c e.sigma_on_W ξ G)
    (fl : step_function_structure_entropy_decomposition_determinant e.s.w (G.map (cast_to_complex e e.ι))) : ∃ b ∈ e.𝒜 3, ∃ index_map_2 φ E', b.is_pull_family (e.ι.comp index_map_2) x E' ∧ matrix_degree_bounded.Lift b φ ∧ matrix_degree_bounded.strict_weight_vanishing (e.Φ b φ) ∧
      e.sigma_on_W.comp index_map_2 = RingHom.comp index_map_2 φ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  have inj : ∀ y, cast_to_complex e e.ι y = 0 → y = 0 := fun y h => Subtype.ext (Subtype.ext h)
  obtain ⟨φ, f, t⟩ := id u
  obtain ⟨g, ⟨⟨unit_determinant_in_group, -⟩, -⟩, rfl⟩ := H.wn 3 c map_ofReal_formula φ f ξ G t
  obtain ⟨Y, t, eq⟩ := t
  have fg : step_function_structure_entropy_decomposition_determinant e.s.w g := fun i j l => inj _ ((mul_eq_zero.1 (((map_mul _ _ _).symm.trans (congrArg _
    (diagonal_mul _ g i j).symm)).trans (fl i j l))).resolve_left (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0))
  obtain ⟨g', i⟩ := unit_determinant_in_group.exists_left_inv
  let q := Equiv.refl {a // e.s.w a = 2}
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have eigenvalue_condition_pullback : Y.map ρ = 1 := (Matrix.ext fun i j => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton'.1 ((H.ty 3 c map_ofReal_formula φ f _ _ Y t).1 i j)
    exact (congrArg ρ h.symm).trans (by
      rw [map_mul, show ρ p = 0 from (IsLocalRing.residue_eq_zero_iff _).2 ((is_unit_iff_valuation_ge_one_galois_descent_and_valuation_bounds e).not.2 (not_le.2
        ((congrArg e.v.ν (map_natCast (cast_to_complex e e.ι) p)).trans_lt (units_map_uniformizer _)))), mul_zero])))).trans (Matrix.map_one ρ ρ.map_zero ρ.map_one)
  obtain ⟨b, graded_alg_hom_iterated, η, k, y, φ', matrix_compatibility_under_map, ⟨E', o'⟩, s, f', h_fintype_8⟩ := e.full_system_cond.can 3 c map_ofReal_formula φ _ x E f o
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      have := (isUnit_det_of_left_inverse ((fromBlocks_mul q (fg.action_preserves_membership i) fg).symm.trans ((congrArg (fromBlocks_2 q) i).trans (submatrix_of_identity q)))).map ρ
      refine fun z => this.ne_zero (Eq.trans ?_ z)
      refine (ρ.map_det _).trans ((congrArg det (Matrix.ext fun i j => ?_)).trans ((ρ.comp ξ).map_det _).symm)
      have := congrFun (congrFun ((congrArg (Matrix.map · ρ) eq).trans (Matrix.map_mul.trans (by rw [eigenvalue_condition_pullback, one_mul]))) i) j
      have w := e.hH.2.2 i
      rw [map_apply, filtration_structure_module_map_teichmuller_2.weight_condition_commute_frobenius, diagonal_mul, show (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 0 by have := i.2; omega, pow_zero, one_mul] at this
      exact this))
  obtain ⟨K, r, -⟩ := ratio_of_values_A1 H graded_alg_hom_iterated map_ofReal_formula dvd_rfl dvd_rfl p.coprime_one_left (positive_d one_pos) matrix_compatibility_under_map o' (by rw [s, hom_identity_action]; exact o)
  obtain ⟨ζ, rfl⟩ := ring_hom_extension_via_determinant e H.fixed_point_neighborhood_convergence H.leaf_2 b y _ (det_is_unit_from_matrix_factorization r.b_jacobi_identity (imag_det_lower_bound fun b y y0_in_domain_X h => (r.h_mu_property.span_covers_top _ b y y0_in_domain_X h).ge))
    fun j => ⟨_, (DFunLike.congr_fun s (c.t j)).symm⟩
  obtain rfl : ζ.comp η = ξ := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) (DFunLike.congr_fun s y)))
  obtain ⟨_, Y', t', rfl⟩ := H.fb 3 b graded_alg_hom_iterated φ' f' ζ
  have v := r.fr ζ _ _ rfl ⟨φ', f', Y', t', rfl⟩ u
  obtain ⟨K', g', i'⟩ := r.h_mu_property.action_preserves_membership
  obtain ⟨-, -, h, hΦ⟩ := (e.full_system_cond.phi 3 b graded_alg_hom_iterated).2.2 φ' f'
  obtain ⟨Ψ, j⟩ : ∃ Ψ, Ψ * (e.Φ b φ').map (cast_to_complex e (e.ι.comp ζ)) = 1 := IsUnit.exists_left_inv (by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]
    exact (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by rw [map_pow, map_natCast]; exact (pow_ne_zero _ p0).isUnit)).mul
      (h.isUnit.map (cast_to_complex e (e.ι.comp ζ)).mapMatrix))
  have := ((g'.1.map (map_zero (reindexed_product_function e))).mul (fl.mul r.h_mu_property.1)).mul ((step_function_structure_entropy_decomposition_determinant.map h_fintype_8 (map_zero _)).action_preserves_membership j)
  rw [v, ← mul_assoc, ← Matrix.map_mul, i', Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, mul_assoc] at this
  change step_function_structure_entropy_decomposition_determinant e.s.w (Y'.map (cast_to_complex e e.ι) * ((e.Φ b φ').map (cast_to_complex e (e.ι.comp ζ)) * Ψ)) at this
  rw [mul_eq_one_comm.1 j, mul_one] at this
  exact ⟨b, graded_alg_hom_iterated, ζ, φ', E', o', f', h_fintype_8, (H.ty 3 b graded_alg_hom_iterated φ' f' _ _ Y' t').2 ((submodule_duality_characterization e).2 fun i k l => inj _ (this i k l))⟩

omit H map_ofReal_formula
theorem sigma_is_unit (fixed_point_neighborhood_convergence : filtration_structure_module_map_teichmuller_2.hensel_lifting_etale) (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) (lv : F.theta_abelian_variety_heights) (c2 : F.main_rank_bound) (m0 : transfer_structure_congruence.galois_analytic_division_framework) (property_N : unit_eigenvalue_condition) (ok : filtration_structure_module_map_teichmuller_2.lift_uniqueness_condition) (ty : filtration_structure_module_map_teichmuller_2.existence_uniqueness_of_solutions)
    (nat : filtration_structure_module_map_teichmuller_2.intertwiner_compatibility) (fb : filtration_structure_module_map_teichmuller_2.frobenius_lift_theta_axioms_bundle) (gl_int_to_matrix_R : filtration_structure_module_map_teichmuller_2.parametric_solver_property) : good_point_implies_valuation := fun D C g S => (big_theorem fixed_point_neighborhood_convergence leaf_2 c2 ok ty nat fb gl_int_to_matrix_R D C g S).imp
  fun _ h => ⟨h.1, fun p _ e s l x δ R x' u mk => by
  have H := h.2 p e s l
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  obtain ⟨c, map_ofReal_formula, ξ, E, o⟩ := e.full_system_cond.cover 1 x p.coprime_one_left R.1
  obtain ⟨ξ, G, rfl, t, fl⟩ := factor_through_distinguished H map_ofReal_formula property_N R o
  obtain ⟨b, graded_alg_hom_iterated, ζ, φ, E', o', f, h_fintype_8, cm⟩ := existence_lift_and_compatibility_witt_vector_factorization H map_ofReal_formula o t fl
  obtain ⟨γ, hγ, fr, E₁, E₂, o₁, o₂, eq⟩ := e.full_system_cond.ord b graded_alg_hom_iterated φ f h_fintype_8 _ x E' o'
  obtain ⟨i, θ, co, -⟩ := e.full_system_cond.fn 3 b graded_alg_hom_iterated
  obtain ⟨j, hδ⟩ := e.M_of.opaque_composition_claim.1
  replace hδ := mul_integral_extension_automorphism_3 hδ (unit_for lv hγ)
  change multiplier_structure D D _ (e.δ * matrix_degree_bounded.map_int_to_rat γ.1) at hδ
  generalize e.δ * matrix_degree_bounded.map_int_to_rat γ.1 = α at fr o₂ eq hδ
  have function_definable_alt : e.w.near_frobenius_condition e.v.σ := fun y h => (valuation_lt_one_iff_nu_lt_one e).2 ((e.v.fr y).2 ((e.valuation_power_set_bound y).1 h))
  obtain ⟨r, height_zero_real, hr⟩ := ((C.ex 3 _ three_pos dvd_rfl (e.M_of.fix _ (.inl function_definable_alt)).1).2 _ _ _ mk (C.wf _ _ _ _ mk).2.2.1).2.2
  obtain ⟨c1, q_bracket_bound⟩ := co _ _ _ o₁
  obtain ⟨c2, pm_identity⟩ := co _ _ _ o₂
  obtain ⟨γ', hγ', rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ c2.1 _ (C.wf _ _ _ _ mk).2.1).1
    ⟨r * e.v.σ (C.θ 3 x i) / C.θ 3 (transpose_2 α x) i, div_ne_zero (mul_ne_zero height_zero_real ((_root_.map_ne_zero _).2 c1.2.1)) c2.2.1, hr.trans (_root_.funext fun k => by
      have := (pm_identity k).symm.trans (((congrArg (cast_to_complex e e.ι) (DFunLike.congr_fun cm (θ k))).symm.trans (e.hK.1 _)).trans (congrArg e.v.σ (q_bracket_bound k)))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, map_div₀, mul_assoc,
        mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 c1.2.1)])⟩
  refine ⟨int_vec_to_rat γ' * α, ⟨j, by simpa only [one_mul, mul_one] using mul_integral_extension_automorphism_3 (unit_for lv hγ') hδ⟩, (hom_composition_action _ _).trans hom_group_action_equiv,
    fun M _ countable_mv_polynomial => ?_, fun d β cd hβ hx z k a z0 hz ha => ?_⟩
  · obtain ⟨γ₁, h₁, sp, ⟨n, A, ev⟩, -⟩ := fr _ _ u function_definable_alt mk M 0 countable_mv_polynomial
    have lc := (((e.M_of.sub_fin_succ M 0 countable_mv_polynomial).1 _ _ ⟨_, sp.choose_spec.2.1, sp.choose_spec.2.1, fun _ _ _ => by
      rw [sub_self, map_zero]; exact zero_lt_one⟩).2 (γ₁ * γ'⁻¹) (mul_mem h₁ (inv_mem hγ')) (by
        rwa [← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel_right])).1
    choose B hB using (((lv D _).1 _).1 (inv_mem lc)).2
    refine eqv_monotone (dvd_mul_left M 3) ((C.wf _ _ _ _ mk).2.2.2.1 M _ (by omega) (dvd_mul_left M 3))
      ⟨n, (γ₁ * γ'⁻¹)⁻¹.1 * A + p ^ n • (of B * u (3 * M)), ?_⟩
    have w : int_vec_to_rat (γ₁ * γ'⁻¹)⁻¹ - 1 = ((3 * M : ℕ) : ℚ) • frobenius_lift_framework.map_int_to_rat (of B) := Matrix.ext fun i k => by
      simpa [int_vec_to_rat, frobenius_lift_framework.map_int_to_rat, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hB i k)
    have w' : int_vec_to_rat γ' = int_vec_to_rat (γ₁ * γ'⁻¹)⁻¹ * int_vec_to_rat γ₁ := (congrArg int_vec_to_rat (by group)).trans (gl_int_to_matrix_R_mul _ _)
    change (p : ℚ) ^ n • (int_vec_to_rat γ₁ * α - frobenius_lift_framework.map_int_to_rat (u (3 * M))) = _ • frobenius_lift_framework.map_int_to_rat A at ev
    rw [coe_int_matrix_eq_mapMatrix (_ + _), map_add, map_nsmul, map_mul, map_mul, ← coe_int_matrix_eq_mapMatrix A, ← coe_int_matrix_eq_mapMatrix (of B), ← coe_int_matrix_eq_mapMatrix (u _), smul_add, ← mul_smul_comm,
      ← ev, smul_comm, ← smul_mul_assoc, ← w, w', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul_comm, ← smul_add]
    exact congrArg _ (by change _ = int_vec_to_rat _ * _ + _; noncomm_ring)
  have F := (b.fr _ _ _ o₁).2.1
  by_cases integer_matrix_one : E₁ *ᵥ z = 0
  · have cp := (F.2.2.1 z).1 integer_matrix_one
    obtain rfl : k = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hz.symm.trans (by
      rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact smul_eq_zero_of_right _ (cp x c1.1)))).resolve_right z0)
    obtain ⟨γ₁, h₁, -, -, off⟩ := fr _ _ u function_definable_alt mk 1 1 p.coprime_one_left
    obtain ⟨-, -, B', -, identity_in_set, -, bounded_of_succ⟩ := mul_integral_extension_automorphism_3 hβ (unit_for lv (mul_mem hγ' (inv_mem h₁)))
    rw [mul_one] at bounded_of_succ
    obtain ⟨u', wf, -⟩ := (m0 D (transfer_structure_congruence.transfer_from_class C) _ _ _ u mk).1
    choose Z one_point_weighted_sum_probabilistic_independence_bounds using (wf.inv p e.v.hp.1.pos).1
    obtain ⟨s, i, s1, s2⟩ := algebraic_fixed_point e.v z0
    choose y hy eval_mv_poly_map using off (s • z) (fun i => (e.valuation_power_set_bound _).2 (s2 i)) fun y h => by rw [mulVec_smul, cp y h, smul_zero]
    replace ha : le_pow_base_bound (β * int_vec_to_rat (γ' * γ₁⁻¹)) *ᵥ le_pow_base_bound (int_vec_to_rat γ₁ * α) *ᵥ (s • z) = a • s • z := by
      rw [mulVec_mulVec, ← mul_integral_extension_automorphism_4, mul_assoc, ← mul_assoc _ (int_vec_to_rat γ₁), show int_vec_to_rat (γ' * γ₁⁻¹) * int_vec_to_rat γ₁ = int_vec_to_rat γ' from
        (gl_int_to_matrix_R_mul _ _).symm.trans (congrArg int_vec_to_rat (inv_mul_cancel_right γ' γ₁)), mulVec_smul, ha, smul_comm]
    generalize s • z = z at s1 s2 eval_mv_poly_map ha
    have submatrix_2 : ∀ {y : ℂ}, e.v.ν y ≤ 1 → e.v.ν (p * y) < 1 := fun h =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (units_map_uniformizer _) h)
    have relation_monotone_zero_level : ∀ i, e.v.ν ((le_pow_base_bound (int_vec_to_rat γ₁ * α) *ᵥ z) i - (le_pow_base_bound (matrix_degree_bounded.map_int_to_rat (u p)) *ᵥ z) i) < 1 := fun i => by
      have := eval_mv_poly_map i
      simp only [pow_one] at this
      rw [← Pi.sub_apply, ← sub_mulVec, ← Matrix.map_sub _ Rat.cast_sub]
      exact (congrArg e.v.ν this).trans_lt (submatrix_2 ((e.valuation_power_set_bound _).1 (hy i)))
    have le : ∀ {U}, integral_matrix e.v U → ∀ {z : vec_2 D.n ℂ}, (∀ i, e.v.ν (z i) ≤ 1) → ∀ i, e.v.ν ((U *ᵥ z) i) ≤ 1 := fun h _ k i =>
      le_of_forall_gt fun r l => h.map_submodule_by_linear (one_pos.trans l) (fun j => (k j).trans_lt l) i
    have a1 := le (from_integer_denominators cd fun i j => (bounded_of_succ i j).1) (fun i => sub_add_cancel _ ((le_pow_base_bound (matrix_degree_bounded.map_int_to_rat (u p)) *ᵥ z) i) ▸
      (e.v.le_add_dup _ _).trans (max_le (relation_monotone_zero_level i).le (le (sc_iterate_holds_for_integer_lift _) s2 i))) i
    rw [ha, Pi.smul_apply, s1, smul_eq_mul, mul_one] at a1
    refine a1.eq_of_not_lt fun l => ?_
    have a2 := (from_integer_denominators cd fun i j => (bounded_of_succ j i).2).map_submodule_by_linear one_pos (z := a • z) fun i =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) l (s2 i))
    rw [← ha, mulVec_mulVec, ← mul_integral_extension_automorphism_4, identity_in_set, one_integral_extension_automorphism, one_mulVec] at a2
    have a3 := Top.galois_span_eigenvectors.nonarchimedean_sub_lt e.v.le_add_dup ((sc_iterate_holds_for_integer_lift (u' p)).map_submodule_by_linear one_pos (fun i => sub_sub_cancel _ ((le_pow_base_bound (matrix_degree_bounded.map_int_to_rat (u p)) *ᵥ z) i) ▸
      Top.galois_span_eigenvectors.nonarchimedean_sub_lt e.v.le_add_dup (a2 i) (relation_monotone_zero_level i)) i) (submatrix_2 (le (sc_iterate_holds_for_integer_lift (of Z)) s2 i))
    rw [mulVec_mulVec, show le_pow_base_bound (matrix_degree_bounded.map_int_to_rat (u' p)) * le_pow_base_bound (matrix_degree_bounded.map_int_to_rat (u p)) = (p : ℂ) • le_pow_base_bound (matrix_degree_bounded.map_int_to_rat (of Z)) + 1 from
      eq_add_of_sub_eq (Matrix.ext fun i k => by simpa [mul_apply, one_apply] using congrArg (Int.cast : ℤ → ℂ) (one_point_weighted_sum_probabilistic_independence_bounds i k)),
      add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, s1, map_one] at a3
    exact a3.false
  obtain ⟨-, -, -, -, -, -, -, K, -, -, -, -, unit_inverse_in_group, eK⟩ := iterate_R_ge_two H graded_alg_hom_iterated graded_alg_hom_iterated ((mul_one d).symm ▸ cd) (mul_integral_extension_automorphism_3 hβ (unit_for lv hγ')) o₂
    (by rw [hom_composition_action, hom_group_action_equiv, hx]; exact o₁)
  obtain ⟨-, -, h, hΦ⟩ := (e.full_system_cond.phi 3 b graded_alg_hom_iterated).2.2 φ f
  have phi_equiv_frame : (e.Φ b φ).map (cast_to_complex e (e.ι.comp ζ)) = diagonal (fun c => (p : ℂ) ^ (2 - e.s.w c : ℕ)) * h.1.map (cast_to_complex e (e.ι.comp ζ)) := by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]; simp only [map_pow, map_natCast]
  have polynomial_expression_quadratic_form_packing_bounds := step_function_structure_entropy_decomposition_determinant.map (f := cast_to_complex e (e.ι.comp ζ)) h_fintype_8 (map_zero _)
  have transformed_cubic := unit_implies_good_eigenvalue (e.ι.comp ζ) h.isUnit fun i j l => (mul_eq_zero.1 ((diagonal_mul _ _ i j).symm.trans
    ((congrFun (congrFun phi_equiv_frame i) j).symm.trans (polynomial_expression_quadratic_form_packing_bounds i j l)))).resolve_left (pow_ne_zero _ p0)
  have ev : (K * (e.Φ b φ).map (cast_to_complex e (e.ι.comp ζ))) *ᵥ E₁ *ᵥ z = (p * a) • E₁ *ᵥ z := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← show _ = (e.Φ b φ).map (cast_to_complex e (e.ι.comp ζ)) * E₁ from eq, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← eK, Matrix.mul_assoc, ← mul_integral_extension_automorphism_4, mul_assoc, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul, smul_smul]
  have paired_weight_bracket_h_e_o := e2_bv_invertibility F z
  rw [hz, mulVec_smul] at paired_weight_bracket_h_e_o
  have to_onnf_abbrev := diag_weight_shift F c1.1 (e.hH.2.1 ▸ e.hH.1.transpose_relation)
  generalize E₁ *ᵥ z = y at integer_matrix_one ev paired_weight_bracket_h_e_o
  obtain ⟨i, hi, basis_product⟩ := exists_min_image (univ.filter fun i => y i ≠ 0) e.s.w ((Function.ne_iff.1 integer_matrix_one).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, h⟩)
  replace hi := (mem_filter.1 hi).2
  let q := Equiv.refl {a // e.s.w a = e.s.w i}
  have y0_in_domain_X : ∀ c, e.s.w c < e.s.w i → y c = 0 := fun c l => by_contra fun z => (basis_product c (mem_filter.2 ⟨mem_univ _, z⟩)).not_gt l
  have matrix_right_inverse := congrFun (matrix_cons_mul_vec q to_onnf_abbrev.to_module_map y0_in_domain_X) ⟨i, rfl⟩
  rw [to_onnf_abbrev.fromBlocks_2, paired_weight_bracket_h_e_o, smul_mulVec, one_mulVec] at matrix_right_inverse
  obtain rfl : 1 - ((e.s.w i : ℕ) : ℤ) = k := by exact_mod_cast mul_right_cancel₀ hi matrix_right_inverse
  have matrix_left_inverse := matrix_cons_mul_vec q (unit_inverse_in_group.1.mul polynomial_expression_quadratic_form_packing_bounds) y0_in_domain_X
  rw [ev, fromBlocks_mul q unit_inverse_in_group.1 polynomial_expression_quadratic_form_packing_bounds, show fromBlocks_2 q ((e.Φ b φ).map (cast_to_complex e (e.ι.comp ζ))) = (p : ℂ) ^ (2 - e.s.w i : ℕ) •
    fromBlocks_2 q (h.1.map (cast_to_complex e (e.ι.comp ζ))) from Matrix.ext fun a c => (congrFun (congrFun phi_equiv_frame a) c).trans
      ((diagonal_mul _ _ _ _).trans (by rw [a.2]; rfl)), mul_smul_comm, ← fromBlocks_mul q unit_inverse_in_group.1 transformed_cubic.1, smul_mulVec,
    ← eq_inv_smul_iff₀ (pow_ne_zero _ p0)] at matrix_left_inverse
  have unit_shift_lemma := (unit_inverse_in_group.mul transformed_cubic).span_covers_top q _ _ (fun z => hi (congrFun z ⟨i, rfl⟩)) (matrix_left_inverse.trans (smul_smul _ (p * a) _))
  have ρ := (e.v.ν.pos p0).ne'
  rw [map_mul, map_inv₀, map_pow, map_mul, inv_mul_eq_one₀ (pow_ne_zero _ ρ)] at unit_shift_lemma
  refine mul_left_cancel₀ ρ (unit_shift_lemma.symm.trans ?_)
  rw [← zpow_one_add₀ ρ, ← zpow_natCast]
  exact congrArg _ (by omega)⟩

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
