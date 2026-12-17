import Proofs.galois_fixed_integrality
import Proofs.adic_embedding_diagonalization
import Proofs.bounded_complex_property
import Proofs.bounded_predicate_tower
import Proofs.rank_bound_monotonicity

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.tower_exp_and_integral_bounds almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B Polynomial IsLocalRing

theorem bounded_denominator_approximation_automorphism_fixed_points_and_prime_gaps (R : ℕ) (a : ℂ) (b : growth_param_conditions R) (h : vanishing_ideal_cone_geometry R a) : ∃ c ≤ A 9 R, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p)
    (ι : ℚ_[p] →+* ℂ), c < p → (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have r' : ∀ j, 2 ≤ nat_poly_bound_growth_bound_predicates^[j] R := fun j => t.trans (R_le_iterated_F j R)
  have it : ∀ m k, nat_poly_bound_growth_bound_predicates^[m] (nat_poly_bound_growth_bound_predicates^[k] R) = nat_poly_bound_growth_bound_predicates^[m + k] R := fun m k => (Function.iterate_add_apply _ _ _ _).symm
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = R.factorial := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by rw [hd]; exact_mod_cast (Nat.factorial_pos R).ne'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  have h_exp_conj_bounds : θ = (R.factorial : ℂ) * a := by rw [hθ, zsmul_eq_mul, hd, Int.cast_natCast]
  have i : IsIntegral ℤ θ := h_exp_conj_bounds ▸ (fast_growing_bounds_algebraic.K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality R a h).2.2.2.2.1
  have h1 : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[5] R) θ := by
    have := set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer (K := ℂ) (c := (R.factorial : ℤ)) (R := nat_poly_bound_growth_bound_predicates^[1] R) (by simpa using factorial_le_tower_exp R)
      (one_le_two.trans (r' 1))) (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone h (R_le_iterated_F 1 R)) (r' 1)
    rw [it, Int.cast_natCast, ← h_exp_conj_bounds] at this
    exact this
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : ∀ (V : ValuationSubring ℂ) (p : ℕ), p.Prime → nat_poly_bound_growth_bound_predicates^[13] R < p → V.valuation (p : ℂ) < 1 →
      (aeval θ (derivative (minpoly ℤ θ)))⁻¹ ∈ V := by
    intro V p hp c boolean_component_weight
    classical
    have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ θ))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t', v', rfl⟩ := Multiset.mem_map.1 u
    have h2 : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[5] R) t' := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v')))⟩
    have h3 := bounded_add_tower_exp_and_integral_bounds (fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone h1 (R_le_iterated_F 4 _)) (set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer (K := ℂ) (c := -1) (by simpa using one_le_two.trans (r' 5))
      (one_le_two.trans (r' 5))) h2 (r' 5)) ((r' 5).trans (R_le_iterated_F 4 _))
    rw [it, it, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (fast_growing_bounds_algebraic.K.dependence_transfer.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (fast_growing_bounds_algebraic.K.dependence_transfer.property_preserved_under_inverse h3)).2.2.2.2.2.1 p hp c V boolean_component_weight
  refine ⟨nat_poly_bound_growth_bound_predicates^[13] R, (iterated_map_bound_bounded_k b).trans (tower_index_monotone (by norm_num) R), fun p _ e ι l n s => ?_⟩
  have hp : p.Prime := Fact.out
  have fl : R.factorial < p := ((factorial_le_tower_exp R).trans (R_le_iterated_F 12 (nat_poly_bound_growth_bound_predicates R))).trans_lt l
  have dl : d.natAbs < p := by rw [hd, Int.natAbs_natCast]; exact fl
  have predicate_from_base_condition : e.w.V.valuation (p : ℂ) < 1 := (valuation_lt_instance e (p : ℂ)).1 (by rw [← map_natCast ι p, n]; exact Padic.norm_p_lt_one)
  have bV := bi e.w.V p hp l predicate_from_base_condition
  clear bi
  have f_i_nonzero := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at f_i_nonzero f1 bV
  have inv_apply_2 : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := inv_apply_2 θ i
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.valuation_power_set_bound _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← valuation_lt_instance]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have g_at_base : aeval θ f = 0 := Subtype.ext ((ev f).trans f_i_nonzero)
  have g1 : IsUnit (aeval θ (derivative f)) :=
    IsUnit.of_mul_eq_one ⟨_, bV⟩ (Subtype.ext (by rw [MulMemClass.coe_mul, ev, OneMemClass.coe_one]; exact mul_inv_cancel₀ f1))
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := sigma_iterate_residue_power e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, integer_matrix_one, total_scale, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, g_at_base, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans g_at_base)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [integer_matrix_one, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (total_scale.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.valuation_power_set_bound _).2 (by rw [← x, n, norm_div, p_adic_norm_of_small_integer d0 dl, div_one]; exact z.2)⟩

theorem opaque_main_result : condition_B := fun R a b h => bounded_denominator_approximation_automorphism_fixed_points_and_prime_gaps R a b h

end fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
