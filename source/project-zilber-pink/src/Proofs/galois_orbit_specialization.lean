import Proofs.frobenius_pairing_orthogonality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
open Matrix Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

variable {D : data_bundle_almost_complex_lattice_automorphic} {u u' : ℕ → sq_matrix D.n ℤ} {y : vec_2 D.n ℝ}

theorem vanishing_extension_to_reals {U : nat_le_mul_class D.n} {r : vec_2 D.n ℚ} (o : ∀ a ∈ U, fixed_subfield_def D r a = 0) {w : vec_2 D.n ℝ} (hw : w ∈ real_span_lie U) :
    fixed_subfield_def D (int_to_rat_coe r) w = 0 := by
  have z := bounded_lattice_approximation.span_map_eq_map_span (Matrix.toLinearMap₂' ℝ (transpose_relation D.L ℝ) (int_to_rat_coe r)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', bounded_lattice_approximation.dot_prod_coe_commute, show _ ⬝ᵥ _ = _ from o a ha]; simp) hw
  rwa [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z

theorem specialized_chart_implication (m0 : galois_analytic_division_framework) (span_of_algebra_map_image : frobenius_lift_framework) (hk : tensor_extension_with_matrix_compatibility) (el : algebraic_integer_fixed_vector) : pair_transition_existence := by
  intro D T σ y y' u a pa m h
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨α, Q, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := el D y (T.wf _ _ _ _ m).1 a h
  obtain ⟨β, -, k_leq_R_bound, card_le_two_pow_T, -⟩ := hk D D T T σ α y y' y' u u pa a1 m (a2.symm ▸ m)
  obtain ⟨a', c1, c2⟩ := (span_of_algebra_map_image D u u' w).2.2.1 a _ (a_le_t_minus_invR_times_J_with_Q ▸ (span_of_algebra_map_image D u u' w).2.2.2 α β Q k_leq_R_bound)
  refine ⟨a', ?_, c1⟩
  obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.2 a3
  have e : map_to_real_x (β - 1) = map_to_real_x β - 1 := (map_sub (Rat.castHom ℝ).mapMatrix β 1).trans (by rw [map_one]; rfl)
  rw [spectral_sl2_analytic, ad_antisymmetric_simultaneous_diagonalization_lie, ad_real_commutes_with_coe, ← c2, mul_comm, map_mul, rat_det_mul, ← mulVec_mulVec, map_sub, Polynomial.aeval_X, map_one, map_one, e,
    sub_mulVec, one_mulVec, ← card_le_two_pow_T, sub_self, mulVec_zero, neg_zero]

theorem main_implication_chain_4_algebraic_bounds_and_galois_orbit_estimates : main_implication_chain_4_transfer_structure_congruence := by
  intro l_fixes_vector_c m0 span_of_algebra_map_image sp pc specialized_chart_implication D C σ y u m
  obtain ⟨u', w, -⟩ := (m0 D (transfer_from_class C) σ y y u m).1
  obtain ⟨hy, -, triple_product_of_t_minus_one_is_zero, -⟩ := C.wf _ _ _ _ m
  have l1 := (span_of_algebra_map_image D u u' w).1
  let c : vec_2 D.n ℤ →+ vec_2 D.n ℚ := (Int.castAddHom ℚ).compLeft _
  let A := (D.exists_commute (D.minimal_sub_object y)).toAddSubgroup.comap c
  choose ρ r1 r2 using fun a : A => show ∃ b : A, germ_data_structure u (cast_vec_int_to_rat a.1) (cast_vec_int_to_rat b.1) ∧
      ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a.1 - b.1) i by
    obtain ⟨a', h1, h2⟩ := specialized_chart_implication D (transfer_from_class C) σ y y u _ (pc D D C C) m ((membership_iff_algebraic_bounds_and_galois_orbit_estimates hy).1 a.2)
    obtain ⟨b, rfl, h3⟩ := (l1 _ _ h2).2.2.2.2.2 a.1 rfl
    exact ⟨⟨b, (membership_iff_algebraic_bounds_and_galois_orbit_estimates hy).2 h1⟩, h2, h3⟩
  have key := l_fixes_vector_c A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => -fixed_subfield_def D a.1 b.1) fun b b' => by
      rw [← neg_add, fixed_subfield_def, fixed_subfield_def, fixed_subfield_def, ← dotProduct_add, ← mulVec_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show -fixed_subfield_def D (a.1 + a'.1) b.1 = -fixed_subfield_def D a.1 b.1 + -fixed_subfield_def D a'.1 b.1 by rw [fixed_subfield_def, add_dotProduct, neg_add]; rfl) ρ
    (fun a b => congrArg Neg.neg (dot_product_symmetry (L := D.L) a.1 b.1)) (fun a ne => neg_pos.2 (not_le.1 fun e => ne (Subtype.ext (funext fun i => by
      have := ((sp D).2 y hy).2.1 (int_to_rat_coe (cast_vec_int_to_rat a.1)) ((membership_iff_algebraic_bounds_and_galois_orbit_estimates hy).1 a.2) (by
        rw [fixed_subfield_def, bounded_lattice_approximation.dot_prod_coe_commute, show _ ⬝ᵥ _ = _ from pairing_compatibility_with_map a.1 a.1]; exact_mod_cast e)
      simpa [int_to_rat_coe, cast_vec_int_to_rat] using congrFun this i)))) (fun a b => congrArg Neg.neg (by
      have := ((l1 _ _ (r1 a)).2.2.1 _ _ (r1 b)).2.2.1
      rw [pairing_compatibility_with_map, pairing_compatibility_with_map] at this
      exact_mod_cast this.symm)) fun a => by
      have e : ∀ i, (3 : ℤ) ∣ ((ρ a).1 - a.1) i := fun i => by
        rw [show (ρ a).1 - a.1 = (u 3 - 1) *ᵥ a.1 - (u 3 *ᵥ a.1 - (ρ a).1) by rw [sub_mulVec, one_mulVec]; abel]
        refine dvd_sub ?_ (r2 a 3 three_pos i)
        rw [mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (triple_product_of_t_minus_one_is_zero i j).mul_right _
      choose b hb using e
      replace hb : (ρ a - a).1 = 3 • b := funext fun i => (hb i).trans (nsmul_eq_mul 3 _).symm
      have : c (ρ a - a).1 ∈ D.exists_commute (D.minimal_sub_object y) := (ρ a - a).2
      rw [hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Submodule.smul_mem_iff _ (by norm_num)] at this
      exact ⟨⟨b, this⟩, Subtype.ext hb⟩
  intro a ha N i hN
  have := r2 ⟨a, (membership_iff_algebraic_bounds_and_galois_orbit_estimates hy).2 ha⟩ N hN i
  rwa [key] at this

theorem split {U : nat_le_mul_class D.n} (h : D.compatible_tau_lie U y) (a : vec_2 D.n ℚ) : ∃ b ∈ U, ∀ x ∈ U, fixed_subfield_def D (a - b) x = 0 := by
  have e : ∀ z, z ∈ (toBilin' (transpose_relation D.L ℚ)).orthogonal U → ∀ x ∈ U, fixed_subfield_def D z x = 0 := fun z hz x hx =>
    (dot_product_symmetry z x).trans ((toBilin'_apply' _ x z).symm.trans (hz x hx))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (transpose_relation D.L ℚ)) (W := U) fun x z h => by
    rwa [toBilin'_apply', dot_product_symmetry, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun z a b => bounded_lattice_approximation.lie_module_property h a (e z b))
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := a)))
  exact ⟨b, hb, (add_sub_cancel_left b z).symm ▸ e z hz⟩

theorem bottom_iff_le_closure : D.shift_deriv (D.minimal_sub_object y) = ⊥ ↔ D.minimal_sub_object y ≤ D.exists_commute (D.minimal_sub_object y) :=
  Submodule.span_eq_bot.trans ⟨fun h a ha => mem_iff_ad_zero.2 fun x hx => h _ ⟨x, hx, a, ha, rfl⟩,
    fun h _ ⟨x, hx, a, ha, e⟩ => e ▸ mem_iff_ad_zero.1 (h ha) x hx⟩
theorem order_reversal {U : nat_le_mul_class D.n} : U ≤ D.exists_commute (D.exists_commute U) := fun a ha => mem_iff_ad_zero.2 fun x hx => by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 hx a ha, neg_zero]

theorem main_implication_chain_1_algebraic_bounds_and_galois_orbit_estimates : main_implication_chain_1_transfer_structure_congruence := by
  intro m0 k span_of_algebra_map_image sp pc specialized_chart_implication rc D C σ y y' u m ⟨hy, cm⟩
  obtain ⟨u', w, m', -⟩ := (m0 D (transfer_from_class C) σ y y' u m).1
  have hy' := (C.wf _ _ _ _ m).2.1
  have w' := relation_symmetric_algebraic_bounds_and_galois_orbit_estimates w
  rw [bottom_iff_le_closure] at cm
  have h1 : ∀ a ∈ D.exists_commute (D.minimal_sub_object y), ∃ a' ∈ D.exists_commute (D.minimal_sub_object y'), germ_data_structure u a a' := fun a h =>
    (specialized_chart_implication D (transfer_from_class C) σ y y' u a (pc D D C C) m ((membership_iff_algebraic_bounds_and_galois_orbit_estimates hy).1 h)).imp fun _ e => ⟨(membership_iff_algebraic_bounds_and_galois_orbit_estimates hy').2 e.1, e.2⟩
  have h2 : ∀ a ∈ D.exists_commute (D.minimal_sub_object y'), ∃ a' ∈ D.exists_commute (D.minimal_sub_object y), germ_data_structure u' a a' := fun a h =>
    (specialized_chart_implication D (transfer_from_class C) _ y' y u' a (pc D D C C) m' ((membership_iff_algebraic_bounds_and_galois_orbit_estimates hy').1 h)).imp fun _ e => ⟨(membership_iff_algebraic_bounds_and_galois_orbit_estimates hy).2 e.1, e.2⟩
  have c1 := (span_of_algebra_map_image D u u' w).2.1 _ _ h1
  have c2 := (k D u' u w' _ _ ((span_of_algebra_map_image D u' u w').2.1 _ _ h2)).2.2.2.1
  have r1 := (k D u' u w' _ _ (k D u u' w _ _ c1).2.2.2.1).1
  have r2 := (k D u u' w _ _ ((k D u u' w _ _ c2).2.1 _ _ c1).1).1
  rw [inf_of_le_left (show D.exists_commute (D.exists_commute (D.minimal_sub_object y)) ≤ D.exists_commute (D.minimal_sub_object y) from fun z hz => mem_iff_ad_zero.2 fun x hx =>
    mem_iff_ad_zero.1 hz x (cm hx))] at r2
  have bounded_index_implies_property := order_reversal.trans ((Submodule.eq_of_le_of_finrank_le inf_le_left (r1.trans r2)).ge.trans inf_le_right)
  refine ⟨⟨hy', bottom_iff_le_closure.2 bounded_index_implies_property⟩, (span_of_algebra_map_image D u u' w).2.1 _ _ fun a ha => ?_⟩
  obtain ⟨a', a1, a2⟩ := h1 a (cm ha)
  obtain ⟨s, s1, s2⟩ := split (strong_implies_weak_condition (projection_satisfies_relation hy')) a'
  have bound_iterated := sub_mem a1 (bounded_index_implies_property s1)
  obtain ⟨b, k_leq_R_bound, card_le_two_pow_T⟩ := h2 _ bound_iterated
  replace card_le_two_pow_T := ((span_of_algebra_map_image D u' u w').1 _ _ card_le_two_pow_T).1
  have e1 := rc D C σ y y' u _ _ m ((membership_iff_algebraic_bounds_and_galois_orbit_estimates hy).1 k_leq_R_bound) card_le_two_pow_T
  rw [show fixed_subfield_def D y' (int_to_rat_coe (a' - s)) = 0 from (dot_product_symmetry _ _).trans (vanishing_extension_to_reals s2 (projection_satisfies_relation hy').2.2), Complex.ofReal_zero, mul_zero,
    map_eq_zero, mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at e1
  have l : D.minimal_sub_object y ≤ D.minimal_sub_object y ⊓ LinearMap.ker (toBilin' (transpose_relation D.L ℚ) b) := sInf_le ⟨fun x hx z hz => by
    rw [mem_iff_ad_zero.1 (cm hz.1) x hx.1]; exact zero_mem _, real_span_inf.ge ⟨(projection_satisfies_relation hy).2.2, toR_mem_span_toR.2 fun φ => by
      have := congrArg φ ((dot_product_symmetry _ _).trans e1)
      rw [LinearMap.mem_ker, toBilin'_apply', ← map_zero φ, ← this]
      simp only [dotProduct, mulVec, map_sum, int_to_rat_coe, transpose_relation, of_apply, ← Rat.smul_def, ← zsmul_eq_mul, map_smul, map_zsmul,
        Function.comp, smul_eq_mul]⟩⟩
  have e2 : fixed_subfield_def D b a = 0 := (toBilin'_apply' _ b a).symm.trans (l ha).2
  rw [(((span_of_algebra_map_image D u u' w).1 _ _ card_le_two_pow_T).2.2.1 _ _ a2).2.2.1] at e2
  have g_inverse_lipschitz := ((sp D).2 y' hy').2.1 _ ((membership_iff_algebraic_bounds_and_galois_orbit_estimates hy').1 bound_iterated) (by
    rw [fixed_subfield_def, bounded_lattice_approximation.dot_prod_coe_commute, mulVec_sub, dotProduct_sub, show _ ⬝ᵥ _ = _ from e2, show _ ⬝ᵥ _ = _ from s2 s s1]; simp)
  obtain rfl : a' = s := sub_eq_zero.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun g_inverse_lipschitz i))
  exact ⟨_, s1, a2⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging
