import Proofs.matrix_det_bound
import Proofs.eigenvalue_submodule_map

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.X
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv toroidal_decomposition_data map_int_to_rat le_pow_base_bound)

theorem theorem_X_main {F : ℕ → ℕ} {𝒮 : zeta_measure_structure} (to_onnf_abbrev : fast_growing_bounds_algebraic.fast_growing_structure F) (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (opaque_theorem_with_five_hypotheses : ad_image_span_condition) (trace_norm_lt_one_implies_x_small : modular_bilinear_vanishing) (abs_le_one_cases : isotropic_subspace_structure) (ball_norm_equivalence : fast_growing_bounds_algebraic.M.ad_image_span_condition F) (nb : fast_growing_bounds_algebraic.M.m_def_7 F)
    (tor : fast_growing_bounds_algebraic.M.existence_x F) : fast_growing_bounds_algebraic.M.gl_n_over_l (fast_growing_bounds_algebraic.iterate_99 F) 𝒮 := fun D 𝔱 ρ C M T o m R real_span_lie twist_unit => by
  classical
  have one := real_span_lie.1
  have is := twist_unit.is
  obtain ⟨sd, -, left_right_mul, -⟩ := twist_unit.sz
  obtain ⟨M0, block_matrix_type, transfer_relation_at_N⟩ := id left_right_mul
  have sc_inv_lam_pow_c := one.2.1
  obtain ⟨E, E', t, i, e_poly, h_matrix_inv, exponential_bound_k_bounded_field_degree_framework, dg⟩ := eigenbasis_diagonalization ρ
  have h_mul_decompose := dg _ _ ρ.exists_commute.2.2
  have dq : ∀ {S : Subring ℂ} {X : sq_matrix D.n ℂ} {l : _ → ℂ}, matrix_entries_in_subring_factorization_bound_matrix_iterates S E → matrix_entries_in_subring_factorization_bound_matrix_iterates S E' → (∀ j, X *ᵥ ρ.e j = l j • ρ.e j) → matrix_entries_in_subring_factorization_bound_matrix_iterates S X → ∀ j, l j ∈ S :=
    fun a a' e h j => t.apply_symm_apply j ▸ (diagonal_subring_membership_iff i a a').1 (dg _ _ e ▸ h) (t.symm j)
  have := to_onnf_abbrev.prod_pow_units sd.1
  have n0 : D.n ≤ R := sd.2.1.1
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le n0
  have norm_estimate_quadratic_remainder : ∀ x y, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry R (E x y) := fun x y => exponential_bound_k_bounded_field_degree_framework x y ▸ real_span_lie.2.2.1 _ (x, ())
  have h_finset_prod := to_onnf_abbrev.matrix_inv norm_estimate_quadratic_remainder i nn
  have property_B_monotone_in_R : ∀ σ, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (F (F (F R))) (ρ.a σ) := fun σ => by
    have := to_onnf_abbrev.bounded_mat_mul (to_onnf_abbrev.bounded_mat_mul h_finset_prod (E' := le_pow_base_bound (map_int_to_rat ρ.ω)) (fun x y => (fast_growing_bounds_algebraic.M.prop_implies_succ (real_span_lie.2.2.2 x y)).up) (by omega)) (fun x y => (norm_estimate_quadratic_remainder x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [zeta_first_n_coords, h_mul_decompose, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  have mv : ∀ {p} {v : transcendental_witness p} {b z}, p.Prime → fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry b z → b < p → z ∈ v.V := fun hp h o => fast_growing_bounds_algebraic.M.ab_membership_in_valuations h _ hp o _ (transcendental_witness.lt _)
  have fr : ∀ p (v : transcendental_witness p), p.Prime → fast_growing_bounds_algebraic.iterate_99 F R < p → (M < p ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring E') ∧ (transpose_relation D.L ℂ).det⁻¹ ∈ v.V ∧
      ∀ σ δ, toroidal_decomposition_data v 𝔱 M (ρ.e (σ, 1)) δ → δ ∈ ρ.H v.V p M σ := fun p v hp l => ⟨⟨by omega, fun x y => mv hp (norm_estimate_quadratic_remainder x y) (by omega),
    fun x y => mv hp (h_finset_prod x y) (by omega)⟩, mv hp (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (to_onnf_abbrev.bounded_det_F (fast_growing_bounds_algebraic.M.matrix_entry_state_sequence_property to_onnf_abbrev sd) (by omega))) (by omega), fun σ δ h => by
      simpa using (nb D 𝔱 ρ M R sd real_span_lie left_right_mul p hp (by omega) _ v.lt σ).2 v.lt 1 1 1 δ (Nat.coprime_one_left p) (norm_one_is_unit one_pos) (mul_one 1)
        (.one_left _) (by simpa using h)⟩
  obtain ⟨ν, nu⟩ : ∃ ν : T.G →* sq_matrix D.n ℂ, ∀ g, ν g = le_pow_base_bound (o.mat g) := ⟨(Rat.castHom ℂ).mapMatrix.toMonoidHom.comp o.mat, fun _ => rfl⟩
  choose d₀ hk using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have inverse_right_mul_eq_one : ∀ g, o.mat g⁻¹ = (o.mat g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lv : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1 := fun g => by simpa using is.tag_of g
  have ex : ∀ s ∈ int_vec_to_rat '' (D.tag_of M : Set (gl_int D.n)), ∃ g ∈ m.Γ, ν g = le_pow_base_bound s := by
    rintro _ ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, unit_for h⟩
    exact ⟨g, (lv g).2 ⟨γ, h, e⟩, (nu g).trans (congrArg le_pow_base_bound e)⟩
  have ΓK : ∀ S, m.Γ ≤ K ν S := fun S =>
    have : ∀ g ∈ m.Γ, matrix_entries_in_subring_factorization_bound_matrix_iterates S (ν g) := fun g h => by obtain ⟨γ, -, e⟩ := (lv g).1 h; rw [nu, e]; exact int_matrix_entries_integral _
    fun g h => ⟨this g h, this _ (inv_mem h)⟩
  have op : ∀ S (c : ℕ), 0 < c → m.Γ ⊓ J ν S c ∈ T.Op := fun S c c0 => (o.op _).2 ⟨M * c, mul_pos M0 c0, fun g γ h e => by
    obtain ⟨a, b⟩ := ((field_property_instance D _).1 γ).1 h
    have q := (lv g).2 ⟨γ, Subgroup.subset_closure ⟨a, transfer_structure_congruence.approx_cong_of_dvd (dvd_mul_right _ _) b⟩, e⟩
    choose Y z using transfer_structure_congruence.approx_cong_of_dvd (dvd_mul_left c M) b
    refine ⟨q, ΓK S q, _, int_matrix_entries_integral (of Y), ?_⟩
    rw [nu, e, zeta_first_n_coords, zeta_first_n_coords, ← sub_eq_iff_eq_add']
    ext x y
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (z x y)⟩
  have fiber_norm_scaling : ∀ S c, c ∈ S → ((m.Γ ⊓ J ν S c).subgroupOf m.Γ).Normal := fun S c h =>
    ⟨fun a b g => ⟨(g * a * g⁻¹).2, conjugate_j_by_k_stays_in_j h (ΓK S g.2) b.2⟩⟩
  have kappa_abs_sum : ∀ {p} {v : transcendental_witness p} {g}, (transpose_relation D.L ℂ).det⁻¹ ∈ v.V → matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (le_pow_base_bound (o.mat g)) → g ∈ K ν v.V.toSubring :=
    fun k h => ⟨nu _ ▸ h, by rw [nu, inverse_right_mul_eq_one]; exact inverse_det_in_subring k (hk _) h⟩
  let Z : Subgroup T.G := ⟨⟨⟨{g | Commute (o.mat g) (map_int_to_rat ρ.ω)}, fun a b => by simpa using Commute.mul_left a b⟩, by simp⟩,
    fun {g} a => show Commute _ _ from inverse_right_mul_eq_one g ▸ commute_inverse (hk g) a⟩
  let Y : Subgroup T.G := ⟨⟨⟨{g | ∀ a ∈ 𝔱, o.mat g *ᵥ a = a}, fun a b x h => by rw [map_mul, ← mulVec_mulVec, b x h, a x h]⟩, by simp⟩,
    fun {g} a x h => by conv_lhs => rw [← a x h, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]⟩
  have nat_poly_bound_growth_bound_predicates : ∀ {g} {l : _ → ℂ}, (∀ j, le_pow_base_bound (o.mat g) *ᵥ ρ.e j = l j • ρ.e j) → ∀ N j, le_pow_base_bound (o.mat (g ^ N)) *ᵥ ρ.e j = l j ^ N • ρ.e j :=
    fun e N j => by rw [← nu, map_pow, nu]; exact matrix_power_eigenvalue_eigenvalue_valuation_filtration (e j) N
  intro r hr nat_literal_bound W lw _ swap_flag
  obtain ⟨w, rfl⟩ : ∃ w : transcendental_witness r, w.V = W := ⟨⟨W, lw⟩, rfl⟩
  have tr : ∀ h, centralizing_element 𝔱 h → ∃ δ, toroidal_decomposition_data w 𝔱 M h δ :=
    tor D _ 𝔱 M R ⟨sd, one.1, sd.2.2, real_span_lie.2.1⟩ M0 transfer_relation_at_N r hr (by omega) _ lw lw (fast_growing_bounds_algebraic.M.valuation_subring_monotone_bounded_integer_matrix_constructions swap_flag (by omega))
  obtain ⟨⟨submodule_bound, b, b'⟩, proj_second_component, mul_comm_le_mul_pow_add⟩ := fr r w hr nat_literal_bound
  have c0 := m.op.2 _ (op w.V.toSubring r hr.pos)
  have c1 : (m.Γ ⊓ J ν w.V.toSubring r).relIndex m.Γ ≤ r ^ (D.n * D.n) := by
    have := Fact.mk hr
    choose γ _ e using fun g : m.Γ => (lv g).1 g.2
    refine (Nat.card_le_card_of_injective (fun q (x : Fin D.n × Fin D.n) => (((γ q.out).1 x.1 x.2 : ℤ) : ZMod r)) fun q q' h =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ?_)).trans_eq (by simp)
    choose Y z using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h (x, y))
    have f : ν q'.out = ν q.out + (r : ℂ) • le_pow_base_bound (map_int_to_rat (of Y)) := by
      rw [nu, nu, e, e, zeta_first_n_coords, zeta_first_n_coords, zeta_first_n_coords, ← sub_eq_iff_eq_add']
      ext x y
      simpa using congrArg (Int.cast : ℤ → ℂ) (z x y)
    exact ⟨(q.out⁻¹ * q'.out).2, ΓK _ (q.out⁻¹ * q'.out).2, _, (ΓK _ q.out.2).2.mul (int_matrix_entries_integral (of Y)), show ν (q.out.1⁻¹ * q'.out.1) = _ by
      rw [map_mul, f, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩
  refine fast_growing_bounds_algebraic.M.ab_monotone_implication (fast_growing_bounds_algebraic.M.ab_iff_val_membership (fast_growing_bounds_algebraic.M.ab_prime_gt_n (fast_growing_bounds_algebraic.iterate_99 F r))) (fun p v hp pl δ Δ hΔ hδ => ?_) le_rfl
  have := to_onnf_abbrev.prod_pow_units (R := r) (show 65536 ≤ r by omega)
  have := to_onnf_abbrev.mul R n0 n0
  have := to_onnf_abbrev.pow r (a := r) (c := D.n * D.n)
  have pr : r < p := by omega
  have pc := c1.trans_lt (show _ < p by omega)
  obtain ⟨⟨pM, a, a'⟩, k, fr_witness⟩ := fr p v hp (by omega)
  have u := fun σ τ => mv (v := v) hp (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.property_preserved_under_inverse (to_onnf_abbrev.bounded_sub_F (property_B_monotone_in_R σ) (property_B_monotone_in_R τ))) (by omega)
  have sp : ∀ j (A B : sq_matrix D.n ℂ), (∀ s ∈ int_vec_to_rat '' (D.tag_of M : Set (gl_int D.n)), matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (A * le_pow_base_bound s * B)) →
      matrix_entries_in_subring_factorization_bound_matrix_iterates v.V.toSubring (A * le_pow_base_bound (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := ball_norm_equivalence D M R sd left_right_mul sc_inv_lam_pow_c j
    rw [q, show le_pow_base_bound (∑ γ ∈ S, c γ • int_vec_to_rat γ) = ∑ γ ∈ S, (c γ : ℂ) • le_pow_base_bound (int_vec_to_rat γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv hp (fast_growing_bounds_algebraic.M.prop_implies_succ (m γ w).2) (by omega)) x y
  have co := (Nat.coprime_primes hr hp).2 pr.ne
  have countable_mv_polynomial := (Nat.coprime_of_lt_prime M0.ne' pM hp).symm
  have multiply_by_function_linear_map := fun j => pow_mem (natCast_mem w.V.toSubring r) j
  have fintype_index : ∀ j, OpSubgroupStructure m (m.Γ ⊓ J ν w.V.toSubring (r ^ j)) ∧ ¬ p ∣ (m.Γ ⊓ J ν w.V.toSubring (r ^ j)).relIndex m.Γ := fun j => by
    have q := op w.V.toSubring _ (pow_pos hr.pos j)
    rw [Nat.cast_pow] at q
    have := fiber_norm_scaling _ _ (natCast_mem w.V.toSubring r)
    exact ⟨⟨q, inf_le_left, fiber_norm_scaling _ _ (multiply_by_function_linear_map j)⟩, fun d => (hp.dvd_mul.1 (property_R_monotone_with_params hp (fiber_norm_scaling _ _ (multiply_by_function_linear_map j)) (m.op.2 _ q) (fun γ h => ⟨pow_mem h _, by
      rw [pow_mul]; exact iterated_p_power_in_j_filtration (((m.Γ ⊓ J ν w.V.toSubring r).subgroupOf m.Γ).pow_index_mem ⟨γ, h⟩).2 j⟩) d)).elim
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero c0) pc) fun d => Nat.not_dvd_of_pos_of_lt hr.pos pr (hp.dvd_of_dvd_pow d)⟩
  have h_gamma_le_delta : m.Γ ≤ Δ ⊓ Z := fun g h => by
    obtain ⟨γ, h, e⟩ := (lv g).1 h
    exact ⟨(hΔ g).2 (e ▸ ⟨⟨0, unit_for h⟩, norm_one_integral_extension_automorphism ▸ equiv_implies_eqv (((field_property_instance D M).1 γ).1 h).2⟩), show Commute _ _ from
      e ▸ (mul_integral_extension_automorphism_2 ..).symm.trans ((congrArg map_int_to_rat (commutation_divisibility l_fixes_vector_c block_matrix_type h ρ.exists_commute.2.1)).trans (mul_integral_extension_automorphism_2 ..))⟩
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ η ∈ Δ ⊓ Z, ∃ j, matrix_entries_in_subring_factorization_bound_matrix_iterates w.V.toSubring ((r : ℂ) ^ j • ν η) ∧ matrix_entries_in_subring_factorization_bound_matrix_iterates w.V.toSubring ((r : ℂ) ^ j • ν η⁻¹) := fun η h =>
    ((hΔ η).1 h.1).1.imp fun j h => by rw [nu, nu, inverse_right_mul_eq_one, ← Nat.cast_pow]; exact ⟨integral_element_in_subring_factorization_bound_matrix_iterates h, integral_element_in_subring_factorization_bound_matrix_iterates (inv_integral_extension_automorphism h)⟩
  have h_ij_result := fun i => fr_witness _ _ (hδ i).1
  have extended_derivation_iterated_derivations_taylor_expansion := fun i => norm_is_integral_at_p (v := w) hr co.symm (h_ij_result i).1
  have kappa_abs_sum_2 := fun i => kappa_abs_sum proj_second_component ((extended_derivation_iterated_derivations_taylor_expansion i).le constructed_subring_le_valuation_ring)
  choose x hx x1 c0_prime_bound using fun i => eigenvalue_existence_with_product_condition ρ (h_ij_result i).1 (hδ i).1.2.1
  have lm : ∀ σ, ∀ η ∈ Δ ⊓ Z, ∀ β, intertwines_ad ρ v σ (o.mat β) → intertwines_ad ρ v σ (o.mat (η * β)) := fun σ η h β ⟨⟨d, c, e⟩, f, n⟩ => by
    obtain ⟨j, q⟩ := ((hΔ η).1 h.1).1
    have z := kappa_abs_sum k ((norm_is_integral_at_p hp (co.pow_left j) q).le constructed_subring_le_valuation_ring)
    refine ⟨⟨_, (co.pow_left j).mul_left c, by rw [map_mul, mul_assoc]; exact mul_integral_extension_automorphism_3 q e⟩, ?_,
      fun y => n (nu _ ▸ ((mul_mem_cancel_left z).1 (kappa_abs_sum k y)).1)⟩
    rw [map_mul, mul_integral_extension_automorphism_4, ← mul_assoc, commute_implies_mul_commute h.2, mul_assoc, ← nu η]; exact z.1.mul f
  have log_house : ∀ {σ β}, β ∈ ρ.H v.V p M σ → intertwines_ad ρ v σ β := fun h => ⟨⟨1, p.coprime_one_left, (one_mul p).symm ▸ h.1⟩, (membership_in_rho_H_iff.1 h).2.2.2⟩
  have key : ∀ i β, o.mat β ∈ ρ.H v.V p M (ρ.J (Fin.cast o.can.2 i)) → ∀ η ∈ Δ ⊓ Z, ∀ j, ∃ γ ∈ m.Γ ⊓ J ν w.V.toSubring (r ^ j),
      β * (γ * η) * β⁻¹ ∈ Δ ⊓ Z := fun s β h η g j => by
    obtain ⟨S, local_chart_structure_nonvanishing_interpolation, s1, s2, cancellation_mod_three⟩ := finsupp_of_tuple ρ k trace_norm_lt_one_implies_x_small abs_le_one_cases i h_mul_decompose a a' u hp (hr.two_le.trans_lt pr).ne' (ρ.J (s.cast o.can.2))
    choose! y hy using fun s (h : ∃ β : T.G, local_chart_structure_nonvanishing_interpolation (o.mat β) s) => h
    have q := log_house (inverse_right_mul_eq_one β ▸ inverse_in_rho_H k h)
    obtain ⟨γ, c, z⟩ := hensel_lemma_holds (P := K ν v.V.toSubring) (𝓗 := {β | intertwines_ad ρ v _ (o.mat β)}) hp (fun β h => ⟨fun γ g => lm _ _ (h_gamma_le_delta g) β h,
      by_contra fun n => h.2.2 (subring_membership_via_conjugation k (hk β) fun j => sp j _ _ fun s c => by
        obtain ⟨g, c, e⟩ := ex s c
        rw [← e, ← inverse_right_mul_eq_one, ← nu, ← nu, ← map_mul, ← map_mul]
        exact (not_not.1 fun z => n ⟨g, c, z⟩).1)⟩) (Finset.card_image_le.trans s1) (fun β h =>
      let ⟨s, c, e⟩ := s2 _ h; ⟨_, Finset.mem_image_of_mem y c, kappa_abs_sum k (by rw [map_mul, inverse_right_mul_eq_one]; exact cancellation_mod_three _ _ s (hy s ⟨β, e⟩) e)⟩)
      (fun N n e => (hδ s).2 N ((T.up _ (op v.V.toSubring _ (mul_pos hp.pos hp.pos))).1 N fun γ g => (e γ g.1).2 fun β ⟨⟨d, c, f⟩, _⟩ => by
        simpa using (conjugate_j_by_eta_stays_in_j (η := β⁻¹) (g := γ) (one_mem _) (by rw [nu, inverse_right_mul_eq_one]; exact scalar_multiple_in_subring_valuation hp c (inv_integral_extension_automorphism f))
          (by rw [inv_inv, nu]; exact scalar_multiple_in_subring_valuation hp c f) (by simpa using g.2)).1) n fun γ g g' => by
        have z := (e γ g').1 g _ (log_house (h_ij_result s))
        obtain ⟨γ', c, f⟩ := (lv γ).1 g'
        have q := scalar_mul_preserves_rho_H l_fixes_vector_c block_matrix_type c (h_ij_result s)
        rw [← f, ← map_mul] at q
        obtain ⟨γ', c, f⟩ := lift_to_set_member hp countable_mv_polynomial (j := 1) (j' := 1) ((pow_one p).symm ▸ (h_ij_result s).1) ((pow_one p).symm ▸ q.1)
          (equiv_trans_inner_product_convergence (h_ij_result s).2.1 (equiv_symm_inner_product_convergence q.2.1)) (by rw [← inverse_right_mul_eq_one, ← map_mul, ← nu, ← mul_assoc]; exact z.1)
          (by rw [← inverse_right_mul_eq_one, ← map_mul, ← nu]; simpa [mul_assoc] using z.2)
        exact (lv _).2 ⟨γ', c, by rw [mul_assoc, map_mul, f, inverse_right_mul_eq_one, ← mul_assoc, left_inv_2 (hk _), one_mul]⟩)
      (fintype_index j).1.2.2 (fintype_index j).2 _ q _ (lm _ _ g _ q)
    have g' := mul_mem (h_gamma_le_delta c.1) g
    refine ⟨γ, c, (hΔ _).2 ?_, Z.mul_mem (Z.mul_mem h.2.2.1 g'.2) (Z.inv_mem h.2.2.1)⟩
    rw [map_mul, map_mul, inverse_right_mul_eq_one]
    refine predicate_monotone_in_radius_v2 (v := v) hp countable_mv_polynomial hr h.1 ((hΔ _).1 g'.1) ?_
    rw [← inverse_right_mul_eq_one, ← map_mul, ← map_mul, ← nu]
    simpa only [inv_inv, mul_assoc] using z.1
  refine ⟨Δ ⊓ Z, inf_le_left, K ν w.V.toSubring, fun j => J ν w.V.toSubring (r ^ j), ⟨le_antisymm (fun g h => ?_) (le_inf h_gamma_le_delta (ΓK _)), kappa_abs_sum_2,
    ⟨antitone_nat_of_succ_le fun j => pow_succ (r : ℂ) j ▸ j_filtration_decreasing (natCast_mem _ r), fun j => ⟨fun _ h => h.1, fun _ k _ => conjugate_j_by_k_stays_in_j (multiply_by_function_linear_map j) k⟩⟩,
    fun s η h => ⟨key s _ (h_ij_result s) η h, (key s _ (inverse_right_mul_eq_one _ ▸ inverse_in_rho_H k (h_ij_result s)) η h 0).imp fun γ c => ⟨c.1.1, by simpa using c.2⟩⟩,
    fun η h j => let ⟨c, e, e'⟩ := extract_witness_from_existential_bounded_field_degree_framework η h; ⟨c + c + j, fun g q => conjugate_j_by_eta_stays_in_j (multiply_by_function_linear_map j) e e' (by rwa [← pow_add, ← pow_add])⟩, fun j => ?_,
    fun η h η' h' N triangular_action_conditions => ?_, fun s N triangular_action_conditions => by_contra fun n => ?_⟩, fintype_index⟩
  · obtain ⟨⟨j, q⟩, e⟩ := (hΔ g).1 h.1.1
    obtain ⟨γ, c, f⟩ := lift_to_set_member hr (Nat.coprime_of_lt_prime M0.ne' submodule_bound hr).symm (j := 0) (norm_one_is_unit one_pos) q (equiv_symm_inner_product_convergence e)
      (by rw [inv_one, one_mul, ← nu]; exact h.2.1) (by rw [mul_one, ← inverse_right_mul_eq_one, ← nu]; exact h.2.2)
    exact (lv g).2 ⟨γ, c, f.trans (one_mul _)⟩
  · choose N triangular_action_conditions e using fun s => torsion_element_power_in_j hr (kappa_abs_sum_2 s) (nu _ ▸ extended_derivation_iterated_derivations_taylor_expansion s)
    refine ⟨(∏ s, N s) * r ^ j, mul_pos (Finset.prod_pos fun s _ => triangular_action_conditions s) (pow_pos hr.pos j), fun s => ?_⟩
    obtain ⟨c, f⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ s)
    rw [f, pow_mul, pow_mul]
    exact iterated_p_power_in_j_filtration (pow_mem (e s) c) j
  · obtain ⟨c, c1, c2⟩ := extract_witness_from_existential_bounded_field_degree_framework η h
    obtain ⟨c', abs_le_one_cases, -⟩ := extract_witness_from_existential_bounded_field_degree_framework η' h'
    have root_group_element := fun s j => pow_mem (dq e_poly h_matrix_inv (hx s) (rational_matrix_maps_to_subring _) j) N
    choose κ hκ using fun z : _ × _ × _ => bilinear_rank hr w (algebraic_closure_Q_in_C.inv_mem (algebraic_closure_Q_in_C.sub_mem (root_group_element z.1 z.2.1) (root_group_element z.1 z.2.2)))
    refine ⟨∑ z, κ z + (c' + c), fun γ g s e q j l z => ?_⟩
    have off : ∀ y y', y ≠ y' → (E' * ν s * E) y y' ∈ w.V := fun y y' n => by
      have gen : ∀ {A : sq_matrix D.n ℂ} {l : _ → ℂ}, (∀ j, A *ᵥ ρ.e j = l j • ρ.e j) → l (t y) ≠ l (t y') →
          (E' * ν s * E) y y' = (l (t y) - l (t y'))⁻¹ * (E' * (A * ν s - ν s * A) * E) y y' := fun f n => by
        rw [dg _ _ f, mul_sub, sub_mul, Matrix.sub_apply, definable_x i, construct_H_from_e i, mul_comm _ (_ ∘ t <| y'), ← sub_mul]
        exact (inv_mul_cancel_left₀ (sub_ne_zero.2 n) _).symm
      by_cases f : (t y).1 = (t y').1
      · obtain ⟨j, f⟩ : ∃ j, x j (t y) ^ N ≠ x j (t y') ^ N := by_contra fun z => no_trivial_eigenvalue_contradiction ρ sc_inv_lam_pow_c _ _ (fun j => nat_poly_bound_growth_bound_predicates (hx j) (N * 2))
          (fun j => ⟨j.cast o.can.2.symm, fun c => eigenvalue_not_root_of_unity ρ (hδ _).1 (hx _) (by omega)⟩) (t y).1 fun j c => (pow_mul _ _ _).trans
            (three_way_shifted_sum (f := fun c => x j ((t y).1, c) ^ N) (by simp [x1]) (by simp [← mul_pow, c0_prime_bound]) (fun q => n (t.injective (Prod.ext f q)))
              ((not_not.1 (not_exists.1 z j)).trans (by rw [f])) c)
        obtain ⟨-, X, q_bracket_bound, pm_identity⟩ := q j
        obtain ⟨c₀, ev_negation_identity⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ (j, t y, t y')))
        have := mul_mem (hκ (j, t y, t y')) ((b'.mul ((q_bracket_bound.mul (((abs_le_one_cases.mul (ΓK _ g).1).mul c1).mul (pow_mem (kappa_abs_sum_2 j) N).1)).smul (multiply_by_function_linear_map c₀))).mul b y y')
        rw [gen (nat_poly_bound_growth_bound_predicates (hx j) N) f, ← nu, ← map_mul, show δ j ^ N * s = δ j ^ N * s * (δ j ^ N)⁻¹ * s⁻¹ * (s * δ j ^ N) by group, map_mul, pm_identity,
          add_mul, one_mul, map_mul, add_sub_cancel_left, e, map_mul, map_mul, ev_negation_identity]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul] at this ⊢
        convert this using 1; ring
      · rw [gen ρ.exists_commute.2.2 (ρ.exists_commute.1.ne f), ← zeta_first_n_coords, nu, ← mul_integral_extension_automorphism_4, ← mul_integral_extension_automorphism_4,
          (show Commute (o.mat s) _ from (e ▸ mul_mem (mul_mem h' (h_gamma_le_delta g)) h : s ∈ Δ ⊓ Z).2).eq]
        simp
    obtain ⟨y, hy, -⟩ := eigenvalue_existence_with_product_condition ρ (hk _) (Y.inv_mem (Y.pow_mem (x := δ j) (hδ j).1.2.1 l))
    refine (mul_mem_cancel_left (inv_mem (pow_mem (kappa_abs_sum_2 j) l))).1 (kappa_abs_sum proj_second_component (subring_membership_via_valuation i hr b b' (c := c + c) (fun y y' n => ?_) fun l' => ?_))
    · rw [map_mul, mul_integral_extension_automorphism_4, dg _ _ hy, definable_x i, ← nu]
      exact mul_mem (dq b b' hy (nu _ ▸ (pow_mem (kappa_abs_sum_2 j) l).2) _) (off y y' n)
    · have := (c2.mul (pow_mem z l').1).mul c1
      rwa [smul_mul_assoc, smul_mul_smul_comm, ← pow_add, ← map_mul, ← map_mul, conj_pow, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left, map_pow, nu] at this
  set σ := ρ.J (s.cast o.can.2)
  obtain ⟨_, h⟩ := tr _ (e_sigma_one_is_eigenvalue ρ σ)
  obtain ⟨τ, rfl⟩ := (o.inj.2 _).2 ⟨_, (mul_comm_le_mul_pow_add _ _ h).1⟩
  have h_mem_inf_4 : τ ∈ Δ ⊓ Z := ⟨(hΔ _).2 ⟨h.1, h.2.2.1⟩, (mul_comm_le_mul_pow_add _ _ h).2.2.1⟩
  obtain ⟨y, hy, -⟩ := eigenvalue_existence_with_product_condition ρ (hk τ) h.2.1
  have n := fun η h => (not_not.1 fun z => n ⟨η, h, z⟩).1
  have := commute_on_span_extension (opaque_theorem_with_five_hypotheses D M M0 block_matrix_type sc_inv_lam_pow_c) (A := ν (δ s ^ N)) (h := ρ.e (σ, 1)) (fun z c => by
    obtain ⟨g, c, e⟩ := ex z c
    have q := commute_adjoin_element i hr b b' (g := ν (g⁻¹ * δ s ^ N * g)) ((h_matrix_inv.mul (nu _ ▸ rational_matrix_maps_to_subring _)).mul e_poly) (fun j => valuation_of_eigenvalue ρ h hy (t j)) fun l =>
      ⟨_, _, n _ (mul_mem (pow_mem h_mem_inf_4 l) (h_gamma_le_delta (inv_mem c))), n _ (mul_mem (inv_mem (pow_mem h_mem_inf_4 l)) (h_gamma_le_delta (inv_mem c))), fun A f => by
        rw [f.trans ((nu _).trans (dg _ _ (nat_poly_bound_growth_bound_predicates hy l))).symm]
        simp only [← map_mul]
        exact ⟨congrArg ν (by group), congrArg ν (by group)⟩⟩
    have q' := (weight_and_action (hk (g⁻¹ * δ s ^ N * g))).ad_linear_expansion (unit_mul_inv_eq_one_sieve_and_relation_foundation (hk _)) (ρ.e (σ, 1))
    rw [dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp), ← nu] at q'
    have q' := ad_L_injective_char_zero D.mem (q'.trans ((congrArg (· * le_pow_base_bound (o.mat (g⁻¹ * δ s ^ N * g))⁻¹) q.eq).symm.trans (by
      rw [mul_assoc, nu, unit_mul_inv_eq_one_sieve_and_relation_foundation (hk _), mul_one]
      exact (dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp)).symm)))
    rw [← e]
    conv_rhs => rw [← q']
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]) (ρ.e (σ, 0))
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ρ.wt, mulVec_neg, neg_inj, mulVec_smul, nu, nat_poly_bound_growth_bound_predicates (hx s)] at this
  exact eigenvalue_not_root_of_unity ρ (hδ s).1 (hx s) triangular_action_conditions zero_ne_one (smul_left_injective ℂ (ρ.e.ne_zero (σ, 0)) (by simpa using this))

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure.X
