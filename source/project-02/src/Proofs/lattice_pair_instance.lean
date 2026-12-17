import Proofs.valuation_submodule_properties

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module house_bound_transfer

theorem main_theorem_57 : main_log_height_bound := by
  intro hL hS k F F' _ _ _ _ _ _ _ X X' g U left_kernel_of_one_minus_eps hdim E E' hE h_k_exists
  classical
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hL.multiplicative_to_additive_valuation
  have hC := hL.trivial_on_base
  have hV := hL.val_residue_approx
  obtain ⟨n, p, hp, hp1, hp2⟩ := hS k F F' X X' g U left_kernel_of_one_minus_eps hdim
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  have := hL.infinitely_many_valuations_2 k F
  have := hL.infinitely_many_valuations_2 k F'
  have hfin : ((E.support : Set (valuation_subring_data_reduced_basis_valuation k F)) ∪ {P | P.to_fin_conversion p.1 ≠ 0}).Finite :=
    (Finset.finite_toSet _).union (hL.valuation_finite_support_3 k F p.1 hp1)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, not_or, not_not] at hx
  obtain ⟨h_poly_comb_prop, hpx⟩ := hx
  have h_valuation_conditions : ∀ u ∈ U, x.upper_tail_sup 0 u.1 := fun u hu => by
    simpa [h_poly_comb_prop] using (hL.valuation_ring_membership k F E u.1).mp (hE (Submodule.mem_map_of_mem hu)) x
  let μ : U →ₗ[k] k :=
    { toFun := fun u => x.val (u : F × F').1
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Prod.fst_add]
        exact x.val_add_height_bound_valuation_framework hM hA hC hV (h_valuation_conditions u u.2) (h_valuation_conditions v v.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
        exact smul_fst_commutes hL x (h_valuation_conditions u u.2) c }
  have h_selector_def : x.val p.1 ≠ 0 := valuation_nonzero_root_implies_nonzero_val hL x hp1 hpx
  have key : ∀ (y : valuation_subring_data_reduced_basis_valuation k F') (w : F') (a b : k), (∀ u ∈ U, y.upper_tail_sup 0 (u.2 * w)) →
      (∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) → b = 0 := by
    intro y w a b hw hab
    have h := (valuation_submodule_power_induction hL U x y w a b (fun u hu => ⟨h_valuation_conditions u hu, hw u hu⟩) hab n p hp).2.2
    rw [hp2, zero_mul, valuation_zero_at_zero_valuation_residue_field_approximation hL, mul_zero] at h
    exact pow_eq_zero_iff'.mp ((mul_eq_zero.mp h.symm).resolve_right h_selector_def) |>.1
  have h_map_ne_zero_6 : ∃ u0 : U, μ u0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have residual_vector : valuation_subring_data_reduced_basis_valuation k F' := Classical.arbitrary _
    have h := key residual_vector 0 0 1 (fun u _ => by rw [mul_zero]; exact residual_vector.zero_base_valuation_arithmetic_laurent_series 0)
      (fun u hu => by rw [zero_mul, one_mul]; exact (hno ⟨u, hu⟩).symm)
    exact one_ne_zero h
  obtain ⟨u0, hu0⟩ := h_map_ne_zero_6
  have hsurj : Function.Surjective μ := fun c =>
    ⟨(c / μ u0) • u0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu0]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  have h_ker_rank : finrank k ((LinearMap.ker μ).map U.subtype) = finrank k (LinearMap.ker μ) :=
    ((LinearMap.ker μ).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm
  have hmem : ∀ v ∈ (LinearMap.ker μ).map U.subtype, v ∈ U ∧ x.val v.1 = 0 := by
    intro v frame_derivative_formula
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp frame_derivative_formula
    exact ⟨u.2, LinearMap.mem_ker.mp hu⟩
  have tau_maps_into_o : ∀ v (frame_derivative_formula : v ∈ U), μ ⟨v, frame_derivative_formula⟩ = 0 → v ∈ (LinearMap.ker μ).map U.subtype :=
    fun v frame_derivative_formula h0 => Submodule.mem_map.mpr ⟨⟨v, frame_derivative_formula⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  have hd : divisor_data.degree_2 (Finsupp.single x (1 : ℤ) : divisor_data k F) = 1 := by
    unfold divisor_data.degree_2
    exact Finsupp.sum_single_index rfl
  refine ⟨(LinearMap.ker μ).map U.subtype, Submodule.map_subtype_le _ _, E - Finsupp.single x 1,
    by omega, by rw [divisor_data.degree_sub, hd]; ring, ?_, ?_⟩
  · intro f hf
    obtain ⟨v, frame_derivative_formula, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨hvU, cons_le_sum_pairs⟩ := hmem v frame_derivative_formula
    rw [hL.valuation_ring_membership k F]
    intro P
    by_cases hP : P = x
    · rw [hP]
      simpa [h_poly_comb_prop] using valuation_zero_root_implies_value_one hL x (h_valuation_conditions v hvU) cons_le_sum_pairs
    · have h1 := (hL.valuation_ring_membership k F E v.1).mp (hE (Submodule.mem_map_of_mem hvU)) P
      simpa [Finsupp.single_apply, hP, Ne.symm hP] using h1
  · refine ⟨le_trans (Submodule.map_mono (Submodule.map_subtype_le _ _)) h_k_exists.1, fun y => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨v0, cons_le_sum_pairs, h_sum_pairs_bound, cons_le_sum_pairs_bound⟩ := h_k_exists.2 y
    obtain ⟨kronecker_delta_index, h_mem_map, rfl⟩ := Submodule.mem_map.mp cons_le_sum_pairs
    simp only [LinearMap.snd_apply] at h_sum_pairs_bound cons_le_sum_pairs_bound
    have embed_extended_into_augmented := y.valuation_uniformizer_is_nonzero hL.h_val_surjective
    set z : F' := y.frame_K_of_other_place ^ (E' y) with hz
    have h_bound_31 : z ≠ 0 := zpow_ne_zero _ embed_extended_into_augmented
    have h_base_change_zero_2 : y.to_fin_conversion z = E' y := by
      rw [hz, y.valuation_int_pow_scales hM embed_extended_into_augmented, y.valuation_uniformizer_val hL.h_val_surjective, mul_one]
    have h_val_cond_l : ∀ u ∈ U, y.upper_tail_sup 0 (u.2 * z) := fun u hu => by
      have h1 := (hL.valuation_ring_membership k F' E' u.2).mp (h_k_exists.1 (Submodule.mem_map_of_mem hu)) y
      simpa using y.field_valuation_mul hM h1 (Or.inr h_base_change_zero_2.ge)
    let lam : U →ₗ[k] k :=
      { toFun := fun u => y.val ((u : F × F').2 * z)
        map_add' := fun u v => by
          simp only [Submodule.coe_add, Prod.snd_add, add_mul]
          exact y.val_add_height_bound_valuation_framework hM hA hC hV (h_val_cond_l u u.2) (h_val_cond_l v v.2)
        map_smul' := fun c u => by
          simp only [Submodule.coe_smul, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply,
            smul_eq_mul]
          exact smul_fst_commutes hL y (h_val_cond_l u u.2) c }
    have sigmoid_lt_one_x : ∀ u : U, (u : F × F') ∈ (LinearMap.ker μ).map U.subtype → lam u = 0 := by
      intro u hu
      change y.val ((u : F × F').2 * z) = 0
      by_cases h0 : (u : F × F').2 = 0
      · rw [h0, zero_mul, valuation_zero_at_zero_valuation_residue_field_approximation hL]
      · apply valuation_one_implies_root hL
        have kernel_nonzero := hno _ (Submodule.mem_map_of_mem hu) h0
        have independent_on_Z := (hL.valuation_ring_membership k F' E' (u : F × F').2).mp
          (h_k_exists.1 (Submodule.mem_map_of_mem u.2)) y
        rw [y.iff_le_valuation h0] at independent_on_Z
        simp only [LinearMap.snd_apply] at kernel_nonzero
        refine Or.inr ?_
        rw [hM k F' y _ _ h0 h_bound_31, h_base_change_zero_2]
        omega
    have h_lam_nonneg : y.val (kronecker_delta_index.2 * z) ≠ 0 := by
      apply valuation_nonzero_root_implies_nonzero_val hL y (mul_ne_zero h_sum_pairs_bound h_bound_31)
      rw [hM k F' y _ _ h_sum_pairs_bound h_bound_31, h_base_change_zero_2, cons_le_sum_pairs_bound]
      ring
    have hab : ∀ u ∈ U, μ u0 * y.val (u.2 * z) = lam u0 * x.val u.1 := by
      intro u hu
      have h1 : μ (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      have h2 := sigmoid_lt_one_x _ (tau_maps_into_o _ (Submodule.coe_mem (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0)) h1)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h2
      have e1 : lam ⟨u, hu⟩ = y.val (u.2 * z) := rfl
      have e2 : μ ⟨u, hu⟩ = x.val u.1 := rfl
      rw [e1, e2] at h2
      rw [h2, mul_comm]
    have hb := key y z (μ u0) (lam u0) h_val_cond_l hab
    have h3 := hab kronecker_delta_index h_mem_map
    rw [hb, zero_mul] at h3
    exact h_lam_nonneg ((mul_eq_zero.mp h3).resolve_left hu0)

end bounded_height_framework.reduced_basis_valuation.Pair
