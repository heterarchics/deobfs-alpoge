module
public import Proofs.fraction_subring_extension
public import Proofs.algebraic_power_basis
public import Proofs.adjoin_integral_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]

theorem adjoin_two_elements_polynomial_expression {F E : Type} [Field F] [Field E] [Algebra F E] {x y z : E}
    (hz : z ∈ Algebra.adjoin F {x, y}) : ∃ p : F[X][Y], aevalAeval x y p = z := by
  have hle : Algebra.adjoin F {x, y} ≤ (aevalAeval x y : F[X][Y] →ₐ[F] E).range := by
    rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, aevalAeval_X x y⟩, ⟨Y, aevalAeval_Y x y⟩⟩
  exact hle hz

theorem fraction_decomposition_adjoin_linear_recurrence_and_polynomial_bounds {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}
    (htop : adjoin F {x, y} = ⊤) (g : E) :
    ∃ p q : F[X][Y], aevalAeval x y q ≠ 0 ∧ g = aevalAeval x y p / aevalAeval x y q := by
  have hg : g ∈ adjoin F {x, y} := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hg
  obtain ⟨p, rfl⟩ := adjoin_two_elements_polynomial_expression ha
  obtain ⟨q, rfl⟩ := adjoin_two_elements_polynomial_expression hb
  by_cases hq : aevalAeval x y q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem valuation_extension_from_surjective_ring_map (V : ValuationSubring k) (r : V →+* index_degree) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) {G : V[X][Y]} {x y : L} {weighted_assignment_eval yb : sum_type_with_bool_pair}
    (h : transcendental_pair_structure x y (G.map (mapRingHom (algebraMap V k))))
    (hb : transcendental_pair_structure weighted_assignment_eval yb (G.map (mapRingHom r))) :
    ∃ R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair, R.base_valuation_subring = V ∧ (∀ a : V, R.reduce_base_element a = r a) ∧ y ∈ R.W ∧
      R.reduce_element x = weighted_assignment_eval ∧ R.reduce_element y = yb ∧ R.transcendental_reduction_element x := by
  set f : V →+* k := algebraMap V k with hf
  have hinj : Function.Injective (mapRingHom f) :=
    map_injective f (show Function.Injective (fun a : V => (a : k)) from Subtype.val_injective)
  have measurable_g : G.Monic := monic_of_injective hinj h.monic
  have h_coeff_degree_4 : (G.map (mapRingHom f)).natDegree = G.natDegree := measurable_g.natDegree_map _
  have h_nat_degree_4 : (G.map (mapRingHom r)).natDegree = G.natDegree := measurable_g.natDegree_map _
  let ev : V[X][Y] →+* L :=
    (aevalAeval x y : k[X][Y] →ₐ[k] L).toRingHom.comp (mapRingHom (mapRingHom f))
  let eval_aval_commute : V[X][Y] →+* sum_type_with_bool_pair :=
    (aevalAeval weighted_assignment_eval yb : index_degree[X][Y] →ₐ[index_degree] sum_type_with_bool_pair).toRingHom.comp (mapRingHom (mapRingHom r))
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ u, ev u = aevalAeval x y (u.map (mapRingHom f)) := fun _ => rfl
  have h_iff_direction : ∀ u, eval_aval_commute u = aevalAeval weighted_assignment_eval yb (u.map (mapRingHom r)) := fun _ => rfl
  have existence_of_differentiable_determinant_function : ∀ u, ev u = 0 → eval_aval_commute u = 0 := by
    intro u hu
    have log_height_division_bound := modByMonic_add_div u G
    have infimum_related_value : (u %ₘ G).map (mapRingHom f) = 0 := by
      apply h.power_basis_linear_independence
      · rw [degree_map_eq_of_injective hinj, h_coeff_degree_4]
        exact (degree_modByMonic_lt _ measurable_g).trans_eq (degree_eq_natDegree measurable_g.ne_zero)
      · have h1 := congrArg ev log_height_division_bound
        rw [map_add, map_mul, hu, homogeneous_form_eval_diophantine_approximation_main_2 G, h.aeval_eq_zero, zero_mul, add_zero] at h1
        rw [← homogeneous_form_eval_diophantine_approximation_main_2]
        exact h1
    rw [Polynomial.map_eq_zero_iff hinj] at infimum_related_value
    rw [← log_height_division_bound, infimum_related_value, zero_add, map_mul, h_iff_direction G, hb.aeval_eq_zero, zero_mul]
  let A : Subring L := ev.range
  have hsurj : Function.Surjective ev.rangeRestrict := RingHom.rangeRestrict_surjective ev
  have additive_surjective_kernel_lattice : RingHom.ker ev.rangeRestrict ≤ RingHom.ker eval_aval_commute := fun u hu => by
    rw [RingHom.mem_ker] at hu ⊢
    exact existence_of_differentiable_determinant_function u (congrArg Subtype.val hu)
  let ρ : A →+* sum_type_with_bool_pair := ev.rangeRestrict.liftOfSurjective hsurj ⟨eval_aval_commute, additive_surjective_kernel_lattice⟩
  have hρ : ∀ u, ρ (ev.rangeRestrict u) = eval_aval_commute u := fun u =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have h_ratfunc_eval_pair : ∀ a : V, ev (C (C a)) = algebraMap k L a := fun a => by
    rw [homogeneous_form_eval_diophantine_approximation_main_2]; simp [hf]
  have h_eval_aval_comm : ∀ a : V, eval_aval_commute (C (C a)) = algebraMap index_degree sum_type_with_bool_pair (r a) := fun a => by
    rw [h_iff_direction]; simp
  have dvr_unique : ∀ a : V, algebraMap k L a ∈ A := fun a => ⟨C (C a), h_ratfunc_eval_pair a⟩
  have rho_le_bound_2 : ∀ a : V, ρ ⟨algebraMap k L a, dvr_unique a⟩ = algebraMap index_degree sum_type_with_bool_pair (r a) := fun a => by
    rw [← h_eval_aval_comm, ← hρ]
    congr 1
    exact Subtype.ext (h_ratfunc_eval_pair a).symm
  have h_good_structure_bound : ∀ g : sum_type_with_bool_pair, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b := by
    intro g
    obtain ⟨p, q, hq, rfl⟩ := fraction_decomposition_adjoin_linear_recurrence_and_polynomial_bounds hb.adjoin_conjugate_ranges_is_top g
    have hs := map_surjective (mapRingHom r) (map_surjective r hr)
    obtain ⟨P, rfl⟩ := hs p
    obtain ⟨Q, rfl⟩ := hs q
    refine ⟨ev.rangeRestrict P, ev.rangeRestrict Q, ?_, ?_⟩
    · rw [hρ, h_iff_direction]; exact hq
    · rw [hρ, hρ, h_iff_direction, h_iff_direction]
  have homogeneous_scaling_identity : ∀ p : k[X][Y], aevalAeval x y p ≠ 0 →
      ∃ (c : k) (u : V[X][Y]), eval_aval_commute u ≠ 0 ∧ aevalAeval x y p = algebraMap k L c * ev u := by
    intro p hp
    set bounded_chart_structure := G.map (mapRingHom f) with h_g_le_k
    set p' := p %ₘ bounded_chart_structure with h_p_def_3
    have hp' : aevalAeval x y p' = aevalAeval x y p := by
      have h1 := congrArg (aevalAeval x y : k[X][Y] →ₐ[k] L) (modByMonic_add_div p bounded_chart_structure)
      rw [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero] at h1
      exact h1
    have h_eq_pair : p' ≠ 0 := fun h0 => hp (by rw [← hp', h0, map_zero])
    have h_dp_eq_dq : p'.degree < G.natDegree := by
      rw [← h_coeff_degree_4]
      exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    let s : Finset (Σ _ : ℕ, ℕ) := p'.support.sigma fun j => (p'.coeff j).support
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, p'.coeff j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h_eq_pair (Polynomial.ext hc)
      obtain ⟨i, hi⟩ : ∃ i, (p'.coeff j).coeff i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (Polynomial.ext hc)
      exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 hi⟩⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmax⟩ :=
      s.exists_max_image (fun left_cancel_J_mul_Jprime => V.valuation ((p'.coeff left_cancel_J_mul_Jprime.1).coeff left_cancel_J_mul_Jprime.2)) hs
    set c := (p'.coeff j₀).coeff i₀ with h_c_def_4
    have hc : c ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
    have hle : ∀ j i, V.valuation ((p'.coeff j).coeff i) ≤ V.valuation c := by
      intro j i
      by_cases h0 : (p'.coeff j).coeff i = 0
      · rw [h0, map_zero]; exact zero_le
      · have hj : p'.coeff j ≠ 0 := fun h1 => h0 (by rw [h1, coeff_zero])
        exact hmax ⟨j, i⟩ (Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 h0⟩)
    set q := C (C c⁻¹) * p' with hq_def
    have hqc : ∀ j i, (q.coeff j).coeff i = c⁻¹ * (p'.coeff j).coeff i := fun j i => by
      rw [hq_def, coeff_C_mul, coeff_C_mul]
    have hqV : ∀ j i, (q.coeff j).coeff i ∈ V := fun j i => by
      rw [← V.valuation_le_one_iff, hqc, map_mul, map_inv₀]
      have boolean_component_weight : V.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (V.valuation c)⁻¹ * V.valuation ((p'.coeff j).coeff i)
          ≤ (V.valuation c)⁻¹ * V.valuation c := by gcongr; exact hle j i
        _ = 1 := inv_mul_cancel₀ boolean_component_weight
    obtain ⟨Q, hQ⟩ : ∃ Q : V[X][Y], Q.map (mapRingHom f) = q := by
      refine (mem_lifts (f := mapRingHom f) q).1 ((lifts_iff_coeff_lifts q).2 fun j => ?_)
      obtain ⟨P, hP⟩ := (mem_lifts (f := f) (q.coeff j)).1
        ((lifts_iff_coeff_lifts (q.coeff j)).2 fun i => ⟨⟨_, hqV j i⟩, rfl⟩)
      exact ⟨P, hP⟩
    have h_q_plus_one_bound : (Q.coeff j₀).coeff i₀ = 1 := by
      have h1 := congrArg (fun P : k[X][Y] => (P.coeff j₀).coeff i₀) hQ
      simp only [coeff_map, coe_mapRingHom] at h1
      rw [hqc, inv_mul_cancel₀ hc] at h1
      exact Subtype.ext h1
    refine ⟨c, Q, ?_, ?_⟩
    · intro h0
      rw [h_iff_direction] at h0
      have hz := hb.power_basis_linear_independence ?_ h0
      · have h2 := congrArg (fun P : index_degree[X][Y] => (P.coeff j₀).coeff i₀) hz
        simp only [coeff_map, coe_mapRingHom, h_q_plus_one_bound, map_one, coeff_zero] at h2
        exact one_ne_zero h2
      · rw [h_nat_degree_4]
        calc (Q.map (mapRingHom r)).degree ≤ Q.degree := degree_map_le
          _ = q.degree := by rw [← hQ, degree_map_eq_of_injective hinj]
          _ = p'.degree := by rw [hq_def, degree_C_mul (C_ne_zero.2 (inv_ne_zero hc))]
          _ < G.natDegree := h_dp_eq_dq
    · rw [homogeneous_form_eval_diophantine_approximation_main_2, hQ, hq_def, map_mul, ← hp', aevalAeval_C, aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  have hL : ∀ g : L, g ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ g = algebraMap k L c * a / b := by
    intro g hg
    obtain ⟨p, q, hq, rfl⟩ := fraction_decomposition_adjoin_linear_recurrence_and_polynomial_bounds h.adjoin_conjugate_ranges_is_top g
    have hp : aevalAeval x y p ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
    obtain ⟨c₁, u₁, hu₁, e₁⟩ := homogeneous_scaling_identity p hp
    obtain ⟨c₂, sum_problem_instance_parameters, hu₂, e₂⟩ := homogeneous_scaling_identity q hq
    rw [e₂] at hq
    obtain ⟨hc₂, hv₂⟩ := mul_ne_zero_iff.1 hq
    refine ⟨c₁ / c₂, ev.rangeRestrict u₁, ev.rangeRestrict sum_problem_instance_parameters, by rwa [hρ], by rwa [hρ], ?_⟩
    rw [e₁, e₂, map_div₀]
    simp only [RingHom.coe_rangeRestrict]
    field_simp
  obtain ⟨R, h_vars_subset, h_transform_set_2, hRA⟩ := existence_of_valuation_ring_extension V r hr hr₀ A ρ dvr_unique rho_le_bound_2 hL h_good_structure_bound
  have hres : ∀ u, ev u ∈ R.W ∧ R.reduce_element (ev u) = eval_aval_commute u := fun u => by
    have := hRA (ev.rangeRestrict u)
    rwa [hρ] at this
  have hx : ev (C X) = x := by rw [homogeneous_form_eval_diophantine_approximation_main_2]; simp
  have hy : ev Y = y := by rw [homogeneous_form_eval_diophantine_approximation_main_2]; simp
  have hxb : eval_aval_commute (C X) = weighted_assignment_eval := by rw [h_iff_direction]; simp
  have hyb : eval_aval_commute Y = yb := by rw [h_iff_direction]; simp
  obtain ⟨hxW, hxr⟩ := hres (C X)
  obtain ⟨hy_witness, hyr⟩ := hres Y
  rw [hx] at hxW hxr
  rw [hxb] at hxr
  rw [hy] at hy_witness hyr
  rw [hyb] at hyr
  refine ⟨R, h_vars_subset, h_transform_set_2, hy_witness, hxr, hyr, hxW, hxr ▸ hb.transcendental, ?_⟩
  rw [hxr, ← hb.natDegree_eq, ← h.natDegree_eq, h_nat_degree_4, h_coeff_degree_4]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
