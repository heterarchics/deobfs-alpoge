import Proofs.integral_approx_valuation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace almost_complex_lattice_automorphic.number_theoretic_transfer.local_ring_discriminant
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

open PowerSeries in
theorem power_series_pth_power_decomposition {W : Type} [CommRing W] (hp : p.Prime) (nu : ¬ IsUnit (p : W)) (lift_uniqueness_mod_p : ∀ a : W, ∃ b, (p : W) ∣ a - b ^ p) (f : W⟦X⟧) :
    ∃ g : ℕ → W⟦X⟧, (p : W⟦X⟧) ∣ f - ∑ j ∈ Finset.range p, X ^ j * g j ^ p := by
  haveI := Fact.mk hp
  haveI := CharP.quotient W p nu
  choose b hb using lift_uniqueness_mod_p
  refine ⟨fun j => mk fun m => b (coeff (p * m + j) f), ?_⟩
  have : ∀ n, (p : W) ∣ coeff n (f - ∑ j ∈ Finset.range p, X ^ j * (mk fun m => b (coeff (p * m + j) f)) ^ p) := fun n => by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map]
    simp only [map_sub, map_sum, map_mul, map_pow, map_X]
    simp only [← map_frobenius_expand p hp.ne_zero, coeff_X_pow_mul', coeff_map, coeff_expand, coeff_mk]
    rw [Finset.sum_eq_single_of_mem (n % p) (Finset.mem_range.2 (Nat.mod_lt n hp.pos)) fun j hj c => ?_, if_pos (Nat.mod_le n p),
      if_pos (Nat.dvd_sub_mod n), Nat.mul_div_cancel' (Nat.dvd_sub_mod n), Nat.sub_add_cancel (Nat.mod_le n p), frobenius_def,
      ← map_pow, ← map_sub]
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (hb _))
    split_ifs with a d
    · exact (c ((Nat.mod_eq_of_lt (Finset.mem_range.1 hj)).symm.trans ((Nat.modEq_iff_dvd' a).2 d))).elim
    · exact map_zero _
    · rfl
  choose c hc using this
  exact ⟨mk c, PowerSeries.ext fun n => by rw [hc, ← map_natCast (PowerSeries.C (R := W)), coeff_C_mul, coeff_mk]⟩
theorem frobenius_norm_bound (hp : p.Prime) {a : ℕ → C} (h : ∀ i, ‖a i‖ ≤ 1) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, a i) ^ p - ∑ i ∈ Finset.range n, a i ^ p‖ ≤ ‖(p : C)‖ := by
  induction n with
  | zero => simp [hp.ne_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← sub_sub, sub_right_comm,
      ← sub_add_sub_cancel _ ((∑ i ∈ Finset.range n, a i) ^ p), sub_right_comm]
    exact l_function_monotone_under_subsets ((apply_group_element_at_index hp (sum_mem (S := main_hypotheses_bundle_automorphic_transfer_framework_2 C) fun i _ => h i) (h n)).trans (mul_le_of_le_one_right (norm_nonneg _) (h n))) ih
theorem inst_mem_setOf {W Ω : Type} [CommRing W] [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
    (hp : p.Prime) (lt : ‖(p : C)‖ < 1) (lift_uniqueness_mod_p : ∀ a : W, ∃ b, (p : W) ∣ a - b ^ p) (e : PowerSeries W →+* Ω) (t : ℕ → Ω)
    (t0 : t 0 = e .X) (t1 : ∀ j, t (j + 1) ^ p = t j) (s : Ω →+* C) (K' : Subfield C) (cl : IsClosed (K' : Set C))
    (div_p_in_V : ∀ a ∈ K', ‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖)
    (hs : ∀ f, (s (e f) ∈ K' ∧ ‖s (e f)‖ ≤ 1) ∧ (‖s (e f)‖ < 1 ↔ (p : PowerSeries W) ∣ f)) (ht : ∀ j, s (t j) ∈ K')
    (alg : ∀ a : Ω, IsAlgebraic e.range a) (b : Finset Ω) {r : ℝ} (r1 : r < 1) (h : Ω ≃+* Ω)
    (fx : ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω), h a = a) (hb : ∀ a ∈ b, h a ∈ b ∧ h.symm a ∈ b)
    (mv : ∃ a ∈ b, h a ≠ a) : ∃ y ∈ Subfield.closure (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} ∪ b : Set Ω),
      IsIntegral e.range y ∧ r < ‖s (h y - y)‖ := by
  classical
  letI := NormedField.induced Ω C s s.injective
  have subgroup_finiteness_property_base : ∀ a, ‖s a‖ = ‖a‖ := fun _ => rfl
  haveI : IsUltrametricDist Ω := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    (congrArg norm (map_add s x y)).trans_le (norm_add_le_max _ _)
  have valuation_lt_of_unit_mul : ‖(p : Ω)‖ < 1 := (congrArg norm (map_natCast s p)).trans_lt lt
  have p0 : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have q0 := norm_pos_iff.2 p0
  have hR : ∀ a ∈ e.range, ‖a‖ ≤ 1 := by rintro _ ⟨f, rfl⟩; exact (hs f).1.2
  have pr := fun x => algebraic_fixed_point e.range hp valuation_lt_of_unit_mul hR (by
    rintro _ ⟨f, rfl⟩ a
    obtain ⟨g, rfl⟩ := (hs f).2.1 a
    exact ⟨g, by rw [map_mul, map_natCast, mul_div_cancel_left₀ _ p0]⟩) (alg x)
  have mk_indexed_function : ∀ j, ‖t j‖ ≤ 1 := fun j => by
    induction j with
    | zero => exact t0 ▸ (hs _).1.2
    | succ j ih => exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by rwa [← norm_pow, t1])
  have hS : ∀ a ∈ (e.range ∪ Set.range t : Set Ω), ‖a‖ ≤ 1 ∧ ∃ y ∈ Subring.closure (e.range ∪ Set.range t : Set Ω),
      ‖a - y ^ p‖ < 1 := by
    rintro _ (⟨f, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨g, hg⟩ := power_series_pth_power_decomposition hp (fun u => (by simp : ‖s (e 1)‖ = 1).not_lt ((hs 1).2.2 (map_natCast (PowerSeries.C (R := W)) p ▸
        (u.map _).dvd))) lift_uniqueness_mod_p f
      refine ⟨(hs f).1.2, ∑ j ∈ Finset.range p, t 1 ^ j * e (g j), sum_mem fun j _ => mul_mem (pow_mem
        (Subring.subset_closure (.inr ⟨1, rfl⟩)) j) (Subring.subset_closure (.inl ⟨_, rfl⟩)), ?_⟩
      have a := (hs _).2.2 hg
      have c := (frobenius_norm_bound hp (a := fun j => t 1 ^ j * e (g j)) (fun j => matrix_mul_span_mem (two_pow_q_leq_C (mk_indexed_function 1) j) (hs _).1.2) p).trans_lt valuation_lt_of_unit_mul
      simp only [mul_pow, pow_right_comm (t 1) _ p, t1 0, t0] at c
      rw [subgroup_finiteness_property_base] at a
      simp only [map_sub, map_sum, map_mul, map_pow] at a
      rw [← sub_sub_sub_cancel_right _ _ (∑ j ∈ Finset.range p, e .X ^ j * e (g j) ^ p)]
      exact (tag_submodule_bounded_by_filtration (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt a c)
    · exact ⟨mk_indexed_function j, t (j + 1), Subring.subset_closure (.inr ⟨_, rfl⟩), by simp [t1]⟩
  have extend_scalars_submodule_theta_series_lie_algebra : (Subfield.closure (e.range ∪ Set.range t : Set Ω)).map s ≤ K' := Subfield.map_le_iff_le_comap.2
    (Subfield.closure_le.2 (by rintro _ (⟨f, rfl⟩ | ⟨j, rfl⟩); exacts [(hs f).1.1, ht j]))
  have multiplicative_factorization_x : (e.range : Set Ω) ⊆ e.range ∪ Set.range t := Set.subset_union_left
  generalize (e.range ∪ Set.range t : Set Ω) = S at *
  generalize hL : Subfield.closure (S ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} ∪ b : Set Ω) = L
  have left_mul_end : ∀ a ∈ (S ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} ∪ b : Set Ω), a ∈ L := fun a ha => hL ▸ Subfield.subset_closure ha
  have transcendence_and_degree_bounds : Subfield.closure S ≤ L := Subfield.closure_le.2 fun a ha => left_mul_end a (.inl (.inl ha))
  have st : ∀ σ : Ω ≃+* Ω, (∀ a ∈ (S ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω), σ a = a) → (∀ a ∈ b, σ a ∈ b) → ∀ a ∈ L, σ.toRingHom a ∈ L :=
    fun σ x y => hL.ge.trans ((Subfield.closure_le (t := L.comap σ.toRingHom)).2 fun a ha => ha.elim
      (fun c => show σ a ∈ L from (x a c).symm ▸ left_mul_end a (.inl c)) fun c => left_mul_end _ (.inr (y a c)))
  by_contra! c
  replace c : ∀ y ∈ L, ‖y‖ ≤ 1 → ‖h y - y‖ ≤ r := fun y hy one_le_y_x => by
    obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := pr y
    obtain ⟨z, z0, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := unit_avoidance_subset e.range hR L (fun a ha => left_mul_end a (.inl (.inl (multiplicative_factorization_x ha)))) hy one_le_y_x f1 f2 l_fixes_vector_c
    have a : ‖h z‖ = 1 := by
      rw [← add_sub_cancel z (h z), affine_set (a := z) (b := h z - z) (((c z z0 total_scale).trans_lt r1).trans_eq integer_matrix_one.symm), integer_matrix_one]
    rw [← mul_one ‖h y - y‖, ← a, ← norm_mul, show (h y - y) * h z = h (z * y) - z * y - (h z - z) * y by rw [map_mul]; ring]
    exact tag_submodule_bounded_by_filtration (c _ (mul_mem z0 hy) power_p_minus_one_in_closure) (matrix_mul_span_mem (c z z0 total_scale) one_le_y_x)
  have le : ∀ y ∈ L, y ≠ 0 → ‖h y‖ ≤ ‖y‖ := fun y hy y0_in_domain_X => not_lt.1 fun a => by
    have one_le_y_x := norm_pos_iff.2 y0_in_domain_X
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖(p : Ω)‖⁻¹ ((one_lt_div one_le_y_x).2 a)
    obtain ⟨m, m1, double_poly_map⟩ := exists_mem_Ioc_zpow (pow_pos one_le_y_x n) ((one_lt_inv₀ q0).2 valuation_lt_of_unit_mul)
    have w : ∀ x : Ω, ‖x ^ n * p ^ (m + 1)‖ ≤ 1 ↔ ‖x‖ ^ n ≤ ‖(p : Ω)‖⁻¹ ^ (m + 1) := fun x => by
      rw [norm_mul, norm_pow, norm_zpow, inv_zpow, ← one_div, le_div_iff₀ (zpow_pos q0 _)]
    have := l_function_monotone_under_subsets ((w y).2 double_poly_map) ((c _ (mul_mem (pow_mem hy n) (zpow_mem (_root_.natCast_mem L p) _)) ((w y).2 double_poly_map)).trans r1.le)
    rw [add_sub_cancel, map_mul, map_pow, map_zpow₀, map_natCast, w, zpow_add_one₀ (inv_pos.2 q0).ne'] at this
    rw [div_pow, lt_div_iff₀ (pow_pos one_le_y_x n)] at hn
    nlinarith [inv_pos.2 q0]
  obtain ⟨σ, s1, s2⟩ := extend_isometry_to_alg_closed_field (s.comp L.subtype) (fun _ => rfl) (RingEquiv.ofRingHom (h.toRingHom.restrict L L
    (st h fx fun a ha => (hb a ha).1)) (h.symm.toRingHom.restrict L L (st h.symm (fun a ha => h.symm_apply_eq.2 (fx a ha).symm)
      fun a ha => (hb a ha).2)) (RingHom.ext fun a => Subtype.ext (h.apply_symm_apply a))
        (RingHom.ext fun a => Subtype.ext (h.symm_apply_apply a))) fun ⟨y, hy⟩ => by
    show ‖h y‖ = ‖y‖
    obtain rfl | y0_in_domain_X := eq_or_ne y 0
    · rw [map_zero]
    have := le _ (inv_mem hy) (inv_ne_zero y0_in_domain_X)
    rw [map_inv₀, norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.2 ((map_ne_zero h).2 y0_in_domain_X)) (norm_pos_iff.2 y0_in_domain_X)] at this
    exact le_antisymm (le y hy y0_in_domain_X) this
  replace s1 : ∀ a ∈ L, σ (s a) = s (h a) := fun a ha => s1 ⟨a, ha⟩
  replace s2 : ∀ x ∈ (L.map s).topologicalClosure, ‖σ x‖ = ‖x‖ := fun x hx => s2 x (closure_mono (by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩) hx)
  have ap : ∀ (M : Subfield Ω), ∀ x ∈ (M.map s).topologicalClosure, ∀ ε : ℝ, 0 < ε → ∃ a ∈ M, ‖x - s a‖ < ε := fun M x hx ε e0 => by
    obtain ⟨_, ⟨a, ha, rfl⟩, d⟩ := Metric.mem_closure_iff.1 hx ε e0
    exact ⟨a, ha, (dist_eq_norm _ _).symm.trans_lt d⟩
  have im : ∀ (M : Subfield Ω), ∀ a ∈ M, s a ∈ (M.map s).topologicalClosure := fun M a ha => subset_closure ⟨a, ha, rfl⟩
  have subfield_closure_le : ((Subfield.closure S).map s).topologicalClosure ≤ (L.map s).topologicalClosure := closure_mono (Set.image_mono transcendence_and_degree_bounds)
  have relation_monotone_zero_level : ∀ x ∈ (L.map s).topologicalClosure, ∀ a ∈ L, ‖σ x - x - s (h a - a)‖ ≤ ‖x - s a‖ := fun x hx a ha => by
    rw [map_sub, ← s1 a ha, sub_sub_sub_comm, ← map_sub]
    exact tag_submodule_bounded_by_filtration (s2 _ (sub_mem hx (im L a ha))).le le_rfl
  have scaling_factor_existence : ∀ (ζ : C) j, ζ ^ p ^ j = 1 → ∃ ξ, ξ ^ p ^ j = 1 ∧ s ξ = ζ := fun ζ j a => by
    haveI := NeZero.mk (pow_pos hp.pos j).ne'
    obtain ⟨ξ, x⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ j)
    obtain ⟨i, -, rfl⟩ := (x.map_of_injective s.injective).eq_pow_of_pow_eq_one a
    exact ⟨ξ ^ i, by rw [pow_right_comm, x.pow_eq_one, one_pow], map_pow s ξ i⟩
  obtain ⟨y, y0_in_domain_X, one_le_y_x, y2⟩ := tau_difference_formula (NormedField.toAbsoluteValue C) ((Subfield.closure S).map s).topologicalClosure (b.image s) r hp
    norm_add_le_max lt (fun a ha => ⟨div_p_in_V a (closure_minimal extend_scalars_submodule_theta_series_lie_algebra cl ha), fun a1 => by
      obtain ⟨x, x0, x1⟩ := ap _ a ha 1 one_pos
      obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := pr x
      obtain ⟨u, u0, u1⟩ := drop_first_two_vars_ring_hom hp valuation_lt_of_unit_mul S hS x0 (by rw [← subgroup_finiteness_property_base, ← sub_sub_cancel a (s x)]; exact tag_submodule_bounded_by_filtration a1 x1.le)
        (fun i => multiplicative_factorization_x (f1 i)) f2 l_fixes_vector_c
      rw [← subgroup_finiteness_property_base, map_sub, map_pow] at u1
      exact ⟨_, im _ u u0, sub_add_sub_cancel a (s x) _ ▸ (norm_add_le_max _ _).trans_lt (max_lt x1 u1)⟩⟩)
    (fun τ x a ha => complete_subfield_norm_equality _ isClosed_closure.isComplete ⟨_, inv_mem (_root_.natCast_mem _ p), ((one_lt_inv₀ (norm_pos_iff.2
      (Nat.cast_ne_zero.2 hp.ne_zero))).2 lt).trans_eq (norm_inv _).symm⟩ ((AlgEquiv.ofRingEquiv (f := τ) fun a =>
        x a.1 a.2).toAlgHom.comp (algebraicClosure _ C).val) (algebraicClosure _ C).val ⟨a, mem_algebraicClosure_iff.2 ha⟩)
    (Finset.forall_mem_image.2 fun a _ => (alg a).ringHom_of_comp_eq (s.restrict e.range _ fun a ha =>
      im _ a (Subfield.subset_closure (multiplicative_factorization_x ha))) s (fun _ _ e => Subtype.ext (s.injective (congrArg Subtype.val e))) rfl) r1
  replace y0_in_domain_X : y ∈ (L.map s).topologicalClosure := Subfield.closure_le.2 (by
    rintro a ((e | e) | ⟨j, e⟩)
    · exact subfield_closure_le e
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 e
      exact im L a (left_mul_end a (.inr ha))
    · obtain ⟨ξ, x, rfl⟩ := scaling_factor_existence a j e
      exact im L ξ (left_mul_end ξ (.inl (.inr ⟨j, x⟩)))) y0_in_domain_X
  replace y2 : r < ‖σ y - y‖ := y2 σ (fun x hx => sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_gt fun ε e0 => by
      obtain ⟨a, a0, a1⟩ := ap _ x hx ε e0
      have := relation_monotone_zero_level x (subfield_closure_le hx) a (transcendence_and_degree_bounds a0)
      rw [show h a = a from (Subfield.closure_le (t := RingHom.eqLocusField (h : Ω →+* Ω) (RingHom.id Ω))).2
        (fun z hz => fx z (.inl hz)) a0, sub_self, map_zero, sub_zero] at this
      exact this.trans_lt a1))) (fun ζ j a => by
      obtain ⟨ξ, x, rfl⟩ := scaling_factor_existence ζ j a
      rw [s1 ξ (left_mul_end ξ (.inl (.inr ⟨j, x⟩))), fx ξ (.inr ⟨j, x⟩)])
    (mv.elim fun a x => ⟨s a, Finset.mem_image_of_mem s x.1, (s1 a (left_mul_end a (.inr x.1))).trans_ne (s.injective.ne x.2)⟩)
  obtain ⟨a, a0, a1⟩ := ap L y y0_in_domain_X _ (lt_min (((norm_nonneg _).trans (c 1 (one_mem L) norm_one.le)).trans_lt y2) one_pos)
  obtain ⟨a1, a2⟩ := lt_min_iff.1 a1
  refine (max_lt a1 y2).not_ge ?_
  rw [← sub_add_cancel (σ y - y) (s (h a - a))]
  exact l_function_monotone_under_subsets (le_max_of_le_left (relation_monotone_zero_level y y0_in_domain_X a a0)) (le_max_of_le_right (c a a0 (by
    rw [← subgroup_finiteness_property_base, ← sub_sub_cancel y (s a)]; exact tag_submodule_bounded_by_filtration one_le_y_x a2.le)))

end
end almost_complex_lattice_automorphic.number_theoretic_transfer.local_ring_discriminant
