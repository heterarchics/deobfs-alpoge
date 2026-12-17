import Proofs.matrix_det_bound
import Proofs.spectral_approximation_predicate

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 toroidal_decomposition_data)
open almost_complex_lattice_automorphic.derivations_valuations_frobenius

open IsLocalRing in
theorem equivariant_approximation_existence {F : ℕ → ℕ} (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure F) (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (trace_norm_lt_one_implies_x_small : modular_bilinear_vanishing) (abs_le_one_cases : isotropic_subspace_structure) (opaque_theorem_with_five_hypotheses : fast_growing_bounds_algebraic.M.ad_image_span_condition F) : fast_growing_bounds_algebraic.M.m_def_7 (fast_growing_bounds_algebraic.iterate_99 F) := fun D 𝔱 ρ M R sd real_span_lie lv => by
  classical
  obtain ⟨E, E', t, i, -, -, exponential_bound_k_bounded_field_degree_framework, dg⟩ := eigenbasis_diagonalization ρ
  have h_mul_decompose := dg _ _ ρ.exists_commute.2.2
  have am : ∀ {S : Subring ℂ}, matrix_entries_in_subring_factorization_bound_matrix_iterates S E → matrix_entries_in_subring_factorization_bound_matrix_iterates S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonal_subring_membership_iff i a a').1 (h_mul_decompose ▸ zeta_first_n_coords ρ.ω ▸ int_matrix_entries_integral ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have := to_onnf_abbrev.prod_pow_units sd.1
  obtain ⟨M0, block_matrix_type, transfer_relation_at_N⟩ := id lv
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le sd.2.1.1
  have norm_estimate_quadratic_remainder : ∀ x y, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R (E x y) := fun x y => exponential_bound_k_bounded_field_degree_framework x y ▸ real_span_lie.2.2.1 _ (x, ())
  have h_finset_prod := to_onnf_abbrev.matrix_inv norm_estimate_quadratic_remainder i nn
  have property_B_monotone_in_R : ∀ σ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (F (F (F R))) (ρ.a σ) := fun σ => by
    have := to_onnf_abbrev.bounded_mat_mul (to_onnf_abbrev.bounded_mat_mul h_finset_prod (E' := le_pow_base_bound (map_int_to_rat ρ.ω)) (fun x y => (fast_growing_bounds_algebraic.M.prop_implies_succ (real_span_lie.2.2.2 x y)).up) (by omega)) (fun x y => (norm_estimate_quadratic_remainder x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [zeta_first_n_coords, h_mul_decompose, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  intro p hp d V l σ
  obtain ⟨v, rfl⟩ : ∃ v : transcendental_witness p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have mv : ∀ {b z}, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry b z → b < p → z ∈ v.V := fun h o => fast_growing_bounds_algebraic.M.ab_membership_in_valuations h p hp o _ l
  have tower_one_lower_bound : M < p := by omega
  have a : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E := fun x y => mv (norm_estimate_quadratic_remainder x y) (by omega)
  have a' : matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E' := fun x y => mv (h_finset_prod x y) (by omega)
  have k := mv (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (to_onnf_abbrev.bounded_det_F (fast_growing_bounds_algebraic.M.matrix_entry_state_sequence_property to_onnf_abbrev sd) (by omega))) (by omega)
  have u := fun σ τ => mv (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (to_onnf_abbrev.bounded_sub_F (property_B_monotone_in_R σ) (property_B_monotone_in_R τ))) (by omega)
  have sp : ∀ j (A B : sq_matrix D.n ℂ), (∀ s ∈ int_vec_to_rat '' (D.tag_of M : Set (gl_int D.n)), matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (A * le_pow_base_bound s * B)) →
      matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (A * le_pow_base_bound (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := opaque_theorem_with_five_hypotheses D M R sd lv real_span_lie.1.2.1 j
    rw [q, show le_pow_base_bound (∑ γ ∈ S, c γ • int_vec_to_rat γ) = ∑ γ ∈ S, (c γ : ℂ) • le_pow_base_bound (int_vec_to_rat γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv (fast_growing_bounds_algebraic.M.prop_implies_succ (m γ w).2) (by omega)) x y
  have := Nat.le_of_dvd M0 block_matrix_type
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using submatrix_2 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have inverse_right_mul_eq_one : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (inverse_right_mul_eq_one β ▸ inverse_in_rho_H k h), fun γ m => ?_, by_contra fun n => no_conjugation_into_subring k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact scalar_mul_preserves_rho_H l_fixes_vector_c block_matrix_type b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, inverse_right_mul_eq_one, e] at b
      rw [← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4]
      exact (congrArg (fun X => matrix_entries_in_subring_factorization_bound_matrix_iterates _ (le_pow_base_bound X)) b).mpr (int_matrix_entries_integral _)
    have := Fact.mk hp
    have := weighted_trace (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : sq_matrix D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : sq_matrix D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_mul_decompose.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have determinant_nat_abs : ∀ (R : Type) [CommRing R], (transpose_relation D.L R).det = (transpose_relation D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := eigenvalue_submodule_bound ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.exists_commute.1.ne n)) (u _ _) ((residue_zero_iff_valuation_lt_one_etale_ring_hom (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (representation_transpose_commute ρ _) (fun z => nu (M_nonsingular D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((determinant_nat_abs _).symm.trans z)
        rw [determinant_nat_abs, e, Int.cast_mul, Int.cast_natCast]; exact submatrix_2 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := abs_le_one_cases _ p _ W (by omega) ad_trace_form_symmetric w_of_EE_identity w_of_WEx_identity
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have real_inner_product_compatibility : ∀ {B B' : sq_matrix D.n ℤ} {β β'}, map_int_to_rat B = (p : ℚ) • β → map_int_to_rat B' = (p : ℚ) • β' → map_int_to_rat (Bᵀ * transpose_relation D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * transpose_relation D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, show map_int_to_rat Bᵀ = (map_int_to_rat B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let local_chart_structure_nonvanishing_interpolation := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, map_int_to_rat B = (p : ℚ) • μ β ∧ congruent_mod_n (p ^ 2) (Bᵀ * transpose_relation D.L ℤ * B) 0 ∧
      ∃ u : vec_2 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, local_chart_structure_nonvanishing_interpolation β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := membership_in_rho_H_iff.1 h
      obtain ⟨-, bound_iterated, k_leq_R_bound, -, ⟨B, eB⟩, -⟩ := iff_integral_extension_automorphism.1 b
      have o : Bᵀ * transpose_relation D.L ℤ * B = (p : ℤ) ^ 2 • transpose_relation D.L ℤ := norm_injective (by rw [real_inner_product_compatibility eB eB, L.parabolic_automorphism_structure.transpose_relation k_leq_R_bound.1 bound_iterated, coe_int_smul_compat]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ transpose_relation D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, transpose_relation, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have inverse_twelve_k_sq : B.map Int.cast = (p : ℂ) • le_pow_base_bound (μ β) := (zeta_first_n_coords B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have scaled_card_term : ∀ j, x j ∈ W := fun j => W_cubed_zero _ (funext fun y => by
        have := (residue_zero_iff_valuation_lt_one_etale_ring_hom ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : sq_matrix D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * le_pow_base_bound (μ β) : sq_matrix D.n ℂ) := by
            rw [← mul_smul_comm, ← inverse_twelve_k_sq, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (submatrix_2 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * le_pow_base_bound (μ β) y j by simpa [e] using congrFun₂ inverse_twelve_k_sq y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (scaled_card_term j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (scaled_card_term j) _ (scaled_card_term j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨transpose_relation D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, local_chart_structure_nonvanishing_interpolation β s → local_chart_structure_nonvanishing_interpolation β' s → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using trace_norm_lt_one_implies_x_small _ p _ B B' s hp (by omega) ad_trace_form_symmetric (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : map_int_to_rat (of Z) = (μ β)ᵀ * transpose_relation D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (real_inner_product_compatibility e e') x y))
      refine derivation_vanishes_on_k0 k ?_
      have := int_matrix_entries_integral (S := v.V.toSubring) (of Z)
      rwa [o, mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, show le_pow_base_bound (transpose_relation D.L ℚ) = transpose_relation D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show le_pow_base_bound (μ β)ᵀ = (le_pow_base_bound (μ β))ᵀ from rfl, ← adjugate_relation_inverse h.1, mul_assoc, ← mul_integral_extension_automorphism_4] at this
    choose! y hy using fun s (h : ∃ β, local_chart_structure_nonvanishing_interpolation β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := lift_to_set_member hp (Nat.coprime_of_lt_prime M0.ne' tower_one_lower_bound hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (equiv_trans_inner_product_convergence c'.1.2.1 (equiv_symm_inner_product_convergence h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, inverse_right_mul_eq_one, e, ← mul_assoc, left_inv_2 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using fixed_weight_structure.group_element_eigenvalue ρ.wt (weight_and_action hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (le_pow_base_bound δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (linear_map_norm_smul δ _).symm.trans (congrArg unit_conjugate ((coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (f a m))))) (ρ.tor τ)
  have h_delta_eq := dg _ _ hx
  have commutation_with_action : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_delta_eq fun j => commutation_with_action _
  obtain ⟨-, h1, h2, h3, -⟩ := iff_integral_extension_automorphism.1 hk
  have q' := equiv_scaling_preservation (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (iff_integral_extension_automorphism.1 h).2.2.2.2.1.choose_spec (iff_integral_extension_automorphism.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (norm_is_integral_at_p (v := v) hp co h).le constructed_subring_le_valuation_ring
  have r' := (norm_is_integral_at_p (v := v) hp co (inv_integral_extension_automorphism h)).le constructed_subring_le_valuation_ring
  refine membership_in_rho_H_iff.2 ⟨prime_divisibility_from_equiv hp v co h (inv_integral_extension_automorphism h) (iff_integral_extension_automorphism.2 ⟨hp.pos, h1, h2, h3, coprime_power_reduction hp hk c1, coprime_power_reduction hp (inv_integral_extension_automorphism hk) c2⟩) (norm_one_integral_extension_automorphism.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (commute_inverse h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((mul_integral_extension_automorphism_4 ..).trans (Eq.trans ?_ (mul_integral_extension_automorphism_4 ..).symm))
    exact fixed_weight_structure.eigenvector_separation ρ.e fun j => by simp only [zeta_first_n_coords, ← mulVec_mulVec, ρ.exists_commute.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [mul_integral_extension_automorphism_4, mul_integral_extension_automorphism_4, ← mul_assoc, ← mul_assoc, commute_implies_mul_commute c, mul_assoc (le_pow_base_bound η), dg (_ * le_pow_base_bound δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.exists_commute.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((diagonal_subring_membership_iff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (mem_of_valuation_le_one_2 (by simp [commutation_with_action, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4, mul_assoc, mul_assoc, left_inv_2 h, mul_one, ← mul_assoc, left_inv_2 h, one_mul, h_delta_eq, diagonal_subring_membership_iff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (mem_of_valuation_le_one_2 ?_) l
    simpa [commutation_with_action] using r_le_f_r (this (t.symm (σ, 2)))

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
