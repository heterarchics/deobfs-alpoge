import Proofs.perfectoid_symmetry_range
import Proofs.bounded_field_degree_2
import Proofs.p_adic_frobenius_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
open MvPowerSeries IsLocalRing
theorem combined_hypotheses_implication_adic_completeness_and_polynomial_factorization (embed_to_r_vector : power_series_ring_properties) (cp : p_adic_completion_uniqueness) (wt : loc_global_hypotheses) : base_nonempty_property := fun _ => ⟨1, one_pos, fun p e _ _ => by
  have hp := e.v.hp.1
  obtain ⟨-, w_is, -, lift_p_exists, -⟩ := wt.2 p e
  obtain ⟨⟨φ₁, nat_poly_bound_growth_bound_predicates, -⟩, p_lifts_to_ring, pS, -, uS, variable_in_iterated_poly_has_degree_one, -⟩ := embed_to_r_vector p 1 e.W e.sigma_on_W hp w_is lift_p_exists
  obtain ⟨O, _, ι, φ, p_power_in_O, h_clearing, cm, ⟨τ, hτ⟩, d1, d2, un⟩ := cp p _ φ₁ (X 0) hp pS.1 (p_lifts_to_ring _ nat_poly_bound_growth_bound_predicates)
  let π : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* PowerSeries (ResidueField e.W) :=
    (renameEquiv _ finOneEquiv).toRingEquiv.toRingHom.comp (MvPowerSeries.map (residue e.W))
  have πX : π (X 0) = PowerSeries.X := (congrArg _ (map_X _ _)).trans (rename_X _ _)
  have πs : Function.Surjective π := (renameEquiv _ finOneEquiv).surjective.comp fun F => by
    choose c h using fun m => residue_surjective (coeff m F)
    exact ⟨c, MvPowerSeries.ext h⟩
  have h_property_2 : ∀ s, π s = 0 ↔ (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ s := fun s => ⟨fun h => map_natCast (C (σ := Fin 1) (R := e.W)) p ▸ const_dvd_iff_coeff_dvd fun m =>
    (not_unit_iff_dvd wt _).1 ((residue_eq_zero_iff _).1 (congrArg (coeff m) ((map_eq_zero_iff _ (renameEquiv _ finOneEquiv).injective).1 h))),
    fun ⟨c, h⟩ => by
      rw [h, map_mul, map_natCast, ← map_natCast (PowerSeries.C.comp (residue e.W)), RingHom.comp_apply,
        (residue_eq_zero_iff _).2 ((not_unit_iff_dvd wt _).2 dvd_rfl), map_zero, zero_mul]⟩
  let κ := HahnSeries.ofPowerSeries ℤ (ResidueField e.W)
  have p0 : (p : LaurentSeries (ResidueField e.W)) = 0 := by
    rw [← map_natCast (κ.comp π), RingHom.comp_apply, (h_property_2 _).2 dvd_rfl, map_zero]
  have x0 : κ PowerSeries.X ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 PowerSeries.X_ne_zero
  obtain ⟨ρ, hρ, -⟩ := un (LaurentSeries _) (κ.comp π) (by rw [p0, Ideal.span_singleton_zero]; infer_instance)
    (by rw [RingHom.comp_apply, πX]; exact x0.isUnit)
  have rho_commutes_algebra_map : ∀ s, ρ (ι s) = κ (π s) := RingHom.congr_fun hρ
  have h_rho_tau_bound : ρ τ = κ PowerSeries.X := by rw [hτ, rho_commutes_algebra_map, πX]
  have product_triple_homomorphism : ∀ y, (p : O) ∣ y → ρ y = 0 := fun _ ⟨c, h⟩ => by rw [h, map_mul, map_natCast, p0, zero_mul]
  have st : truncation_cone_approximation p ι := fun s h => (h_property_2 s).1 (HahnSeries.ofPowerSeries_injective (((rho_commutes_algebra_map s).symm.trans (product_triple_homomorphism _ h)).trans (map_zero κ).symm))
  have h_rho_zero_div : ∀ y, ρ y = 0 → (p : O) ∣ y := fun y h => by
    obtain ⟨a, k, q⟩ := d1 y
    have := product_triple_homomorphism _ q
    rw [map_sub, map_mul, h, mul_zero, zero_sub, neg_eq_zero, rho_commutes_algebra_map, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, h_property_2] at this
    rwa [dvd_sub_left (by simpa only [map_natCast] using map_dvd ι this), ← hτ, (τ.isUnit.pow k).dvd_mul_left] at q
  have sj : Function.Surjective ρ := fun x => by
    obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (ResidueField e.W)) x
    obtain ⟨s, rfl⟩ := πs f
    refine ⟨ι s * τ⁻¹.1 ^ j, mul_right_cancel₀ (pow_ne_zero j x0) (Eq.trans ?_ q.symm)⟩
    rw [← h_rho_tau_bound, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one, rho_commutes_algebra_map]; rfl
  choose θ hθ using fun d : ℕ => ((embed_to_r_vector p 1 _ φ₁ hp pS (p_lifts_to_ring _ nat_poly_bound_growth_bound_predicates)).2.2.2.2.1 O _ p_power_in_O.2 ι (fun _ => p * τ⁻¹.1 ^ d)
    fun _ => Ideal.mem_span_singleton.2 ⟨_, rfl⟩).exists
  obtain ⟨s, hs, -⟩ := un O (ι.comp (MvPowerSeries.map e.sigma_on_W)) p_power_in_O.2 (by rw [RingHom.comp_apply, map_X, ← hτ]; exact τ.isUnit)
  have cs : (MvPowerSeries.map e.sigma_on_W).comp φ₁ = φ₁.comp (MvPowerSeries.map e.sigma_on_W) :=
    (uS _ _ variable_in_iterated_poly_has_degree_one (C.comp (e.sigma_on_W.comp e.sigma_on_W)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [nat_poly_bound_growth_bound_predicates.2.2.2], fun i => by simp [nat_poly_bound_growth_bound_predicates.2.2.1]⟩ ⟨RingHom.ext fun x => by simp [nat_poly_bound_growth_bound_predicates.2.2.2], fun i => by
        simp [nat_poly_bound_growth_bound_predicates.2.2.1]⟩
  exact ⟨⟨O, ι, φ₁, φ, τ, ρ, fun d => (θ d).range, ⟨nat_poly_bound_growth_bound_predicates, cm, hτ⟩, ⟨p_power_in_O, h_clearing, (show RingHom.ker ρ = _ from Ideal.ext fun y =>
      (Iff.intro (h_rho_zero_div y) (product_triple_homomorphism y)).trans Ideal.mem_span_singleton.symm) ▸ RingHom.ker_isMaximal_of_surjective ρ sj, st⟩,
    ⟨sj, product_triple_homomorphism _ dvd_rfl, h_rho_tau_bound.trans (HahnSeries.ofPowerSeries_X ..), fun y => ⟨fun ⟨f, q⟩ => (πs f).imp fun s t => h_rho_zero_div _ (by
      rw [map_sub, rho_commutes_algebra_map, t, ← q, sub_self]), fun ⟨s, q⟩ => ⟨π s, ((sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (product_triple_homomorphism _ q))).trans (rho_commutes_algebra_map s)).symm⟩⟩⟩,
    fun d => ⟨θ d, (hθ d).1, (hθ d).2 0, rfl⟩, s, hs, (un O ((s.comp φ).comp ι) p_power_in_O.2 (by
      rw [RingHom.comp_apply, ← hτ]; exact τ.isUnit.map _)).unique rfl (by
        rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc, cm, RingHom.comp_assoc, ← cs, RingHom.comp_assoc, cm,
          ← RingHom.comp_assoc _ ι s, hs, RingHom.comp_assoc])⟩⟩⟩
theorem single_hypothesis_implication (embed_to_r_vector : power_series_ring_properties) : level_one_power_series_property := fun _ => ⟨1, one_pos, fun p e _ _ r => by
  have hp := e.v.hp.1
  obtain ⟨w_is, lift_p_exists, var_in_poly_filtration, const_in_poly_filtration⟩ := r.nat_poly_bound_growth_bound_predicates.1
  obtain ⟨-, p_lifts_to_ring, pS, -, u1, c1, -⟩ := embed_to_r_vector p 1 e.W e.sigma_on_W hp w_is lift_p_exists
  obtain ⟨-, -, -, -, double_submodule_via_product, c2, -⟩ := embed_to_r_vector p 2 e.W e.sigma_on_W hp w_is lift_p_exists
  obtain ⟨-, -, -, -, -, -, -, -, ψ, -, h_subst_result_2, substitution_result⟩ := embed_to_r_vector p 1 _ r.φ₁ hp pS (p_lifts_to_ring _ r.nat_poly_bound_growth_bound_predicates.1)
  let ε := (MvPowerSeries.finSuccEquiv e.W 1).toRingEquiv
  have exp_neg_lambda : ∀ c, ε (C c) = .C (C c) := finSuccEquiv_C
  have ε0 : ε (X 0) = .X := finSuccEquiv_X_zero
  have h_radius_3 : ε (X 1) = .C (X 0) := finSuccEquiv_X_succ 0
  let φ₂ := ε.symm.toRingHom.comp (ψ.comp ε.toRingHom)
  have h2 : ∀ F, ε (φ₂ F) = ψ (ε F) := fun F => ε.apply_symm_apply _
  have variable_inl : ∀ i, φ₂ (X i) = X i ^ p := Fin.forall_fin_two.2 ⟨ε.injective (by rw [h2, map_pow, ε0, h_subst_result_2]),
    ε.injective (by rw [h2, map_pow, h_radius_3, substitution_result, var_in_poly_filtration, map_pow])⟩
  have gap_expression : ∀ x, φ₂ (C x) = C (e.sigma_on_W x) := fun x => ε.injective (by rw [h2, exp_neg_lambda, exp_neg_lambda, substitution_result, const_in_poly_filtration])
  have m1 : ∀ i k : Fin 2, (if i = k then 0 else X 0 : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∈ Ideal.span (Set.range X) := fun i k => by
    split_ifs
    exacts [zero_mem _, Ideal.subset_span ⟨0, rfl⟩]
  choose embed_single_coord embed_right_real variable_inr using fun i => (double_submodule_via_product _ _ c1 C _ (m1 i)).exists
  choose pr embed_left_real left_gap_positive_part_langlands_T_sequence_bounds using fun j : Fin 2 => (u1 _ _ c2 C (fun _ => X j.rev) fun _ => Ideal.subset_span (Set.mem_range_self _)).exists
  have embed_single_coord_eq : ∀ i x, embed_single_coord i (C x) = C x := fun i => RingHom.congr_fun (embed_right_real i)
  have h_pr_c_eq_c : ∀ i x, pr i (C x) = C x := fun i => RingHom.congr_fun (embed_left_real i)
  have a0 : PowerSeries.constantCoeff.comp ε.toRingHom = embed_single_coord 0 := (double_submodule_via_product _ _ c1 C _ (m1 0)).unique
    ⟨RingHom.ext fun x => by simp [exp_neg_lambda], Fin.forall_fin_two.2 ⟨by simp [ε0], by simp [h_radius_3]⟩⟩ ⟨embed_right_real 0, variable_inr 0⟩
  refine ⟨φ₂, embed_single_coord, pr, (PowerSeries.map r.ι).comp ε.toRingHom, ⟨w_is, lift_p_exists, variable_inl, gap_expression⟩, fun F ⟨G, q⟩ => ?_,
    RingHom.ext fun F => by rw [← a0]; rfl, fun c => by simp [exp_neg_lambda], fun φ' x c => RingHom.ext fun F => ?_, fun i => ⟨?_, ?_, embed_left_real i, fun j => ?_⟩⟩
  · have : C (p : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) ∣ (ε F : MvPowerSeries Unit _) := const_dvd_iff_coeff_dvd fun m => r.local_ring_lift_condition.2.2.2 _ ⟨coeff m G, (congrArg (coeff m) q).trans (by
      rw [← map_natCast (C (σ := Unit) (R := r.O)) p]; exact coeff_C_mul m G _)⟩
    rw [map_natCast] at this
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using map_dvd ε.symm this
  · change φ' (PowerSeries.map r.ι (ε F)) = PowerSeries.map r.ι (ε (φ₂ F))
    rw [h2]
    refine sub_eq_zero.1 (determinant_of_identity_is_zero (z := PowerSeries.X) inferInstance
      (fun G => φ' (PowerSeries.map r.ι G) - PowerSeries.map r.ι (ψ G)) (fun G => ⟨PowerSeries.X ^ (p - 1), .mk fun n => PowerSeries.coeff (n + 1) G, ?_⟩) _)
    rw [mul_pow_sub_one hp.ne_zero]
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const G]
    simp only [map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, x, c, h_subst_result_2, substitution_result,
      show ∀ s, r.φ (r.ι s) = r.ι (r.φ₁ s) from RingHom.congr_fun r.nat_poly_bound_growth_bound_predicates.2.1, add_sub_add_right_eq_sub, ← mul_sub]
  · refine (double_submodule_via_product _ _ c1 (C.comp e.sigma_on_W) _ fun k => Ideal.pow_mem_of_mem _ (m1 i k) _ hp.pos).unique
      ⟨RingHom.ext fun x => by simp [embed_single_coord_eq, const_in_poly_filtration], fun k => ?_⟩ ⟨RingHom.ext fun x => by simp [embed_single_coord_eq, gap_expression], fun k => by simp only [RingHom.comp_apply, variable_inl, map_pow, variable_inr]⟩
    rw [RingHom.comp_apply, variable_inr]
    split_ifs
    exacts [by rw [map_zero, zero_pow hp.ne_zero], var_in_poly_filtration 0]
  · refine (double_submodule_via_product _ ⊥ inferInstance (RingHom.id _) (fun _ => 0) fun _ => rfl).unique ⟨RingHom.ext fun x => by simp [embed_single_coord_eq], fun k => ?_⟩
      ⟨RingHom.ext fun x => by simp, fun k => by simp⟩
    rw [RingHom.comp_apply, variable_inr]
    split_ifs <;> simp
  · refine (u1 _ _ c1 C (fun _ => if i = j.rev then 0 else X 0) fun _ => m1 _ _).unique
      ⟨RingHom.ext fun x => by simp [embed_single_coord_eq, h_pr_c_eq_c], fun k => by rw [RingHom.comp_apply, left_gap_positive_part_langlands_T_sequence_bounds, variable_inr]⟩ ⟨?_, fun k => ?_⟩
    · split_ifs
      exacts [rfl, RingHom.ext fun x => by simp]
    · obtain rfl := Subsingleton.elim k 0
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
