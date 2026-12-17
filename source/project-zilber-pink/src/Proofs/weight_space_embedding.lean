import Proofs.growth_function_iteration
import Proofs.matrix_factorization_prop
import Proofs.eigenbasis_diagonalization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.weight_space_embedding
open almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.L Complex Submodule almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors almost_complex_lattice_automorphic.valuation_frobenius_approximation.eigenbasis_diagonalization_2
variable {F G : Sc} {R : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 U : nat_le_mul_class D.n}

theorem d_fixes_t (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) : D.exists_commute 𝔱 = 𝔱 := Submodule.ext fun x => by
  rw [a x, data_bundle_almost_complex_lattice_automorphic.exists_commute]
  simp only [mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  exact forall₂_congr fun b _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero]

theorem projection_matrix : le_pow_base_bound (0 : vec_2 D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem semiconj_map (x y : vec_2 D.n ℚ) : le_pow_base_bound (x + y) = le_pow_base_bound x + le_pow_base_bound y := funext fun _ => Rat.cast_add _ _
theorem q_triangle_inequalities (t : ℚ) (x : vec_2 D.n ℚ) : le_pow_base_bound (t • x) = (t : ℂ) • le_pow_base_bound x := funext fun _ => Rat.cast_mul _ _
theorem span_contains_weight_space (h : bounded_sum_inductive R U) : cons_bit U ≤ span ℂ {x ∈ cons_bit U | vector_weight_support R x} := span_le_iff.2 fun u m => by
  replace m := h m
  induction m using span_induction with
  | mem x p => exact subset_span ⟨mem_span_iff_x.2 p.1, fun i => algebraic_element_preserved_forward (Rat.castHom ℂ) (p.2 i)⟩
  | zero => rw [projection_matrix]; exact zero_mem _
  | add x y _ _ p q => rw [semiconj_map]; exact add_mem p q
  | smul t x _ p => rw [q_triangle_inequalities]; exact smul_mem _ _ p

theorem weight_space_monotone {V : nat_le_mul_class D.n} (h : U ≤ V) : cons_bit U ≤ cons_bit V := span_le_iff.2 fun _ m => mem_span_iff_x.2 (h m)

theorem row_update_single (r : sc_property F) (sl : bounded_by_s_class R D.L) (b : matrix_degree_bounded.growth_param_conditions D c 𝔱) (at_5 : bounded_sum_inductive R 𝔱) {x : vec_2 D.n ℂ} (n : x ∉ cons_bit 𝔱)
    (e : ∀ h ∈ cons_bit 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ x = l • x) : ∃ s : ℂ, s ≠ 0 ∧ vector_weight_support (F R) (s • x) := by
  choose! l hl using e
  exact (r D R 𝔱 c (fun t => l (le_pow_base_bound t)) x ⊤ sl b.1 (d_fixes_t b.2.1) at_5 n fun t m =>
    ⟨hl _ (mem_span_iff_x.2 m), IntermediateField.mem_top⟩).2.imp fun s p => ⟨p.1, p.2.1⟩

theorem recursive_finset (g : separable_property F G) (r : sc_property F) (at_5 : separable_element F) (b : good_trivialization_at_R R D c 𝔱) :
    (∀ U, matrix_degree_bounded.good_submodule_condition c 𝔱 U → bounded_sum_inductive (G R) U) ∧ {U | matrix_degree_bounded.good_submodule_condition c 𝔱 U}.encard ≤ G R := by
  classical
  obtain ⟨sd, b, st, -⟩ := b
  have sl : bounded_by_s_class R D.L := ⟨sd.1, sd.2.1⟩
  have h := b.1
  have a := b.2.1
  obtain ⟨I, _, β, χ, e, s⟩ := bound_n_H h a
  have y := maps_into_submodule.2 h.2.2
  have conditional_select : ∀ U, matrix_degree_bounded.good_submodule_condition c 𝔱 U → ∀ y ∈ cons_bit U, ∀ j, β.repr y j ≠ 0 → β j ∉ cons_bit 𝔱 → β j ∈ cons_bit U := fun U u y m j d n =>
    one_point_case_split_teichmuller_lift_aggregation β (fun k f => ((s j).resolve_left n k f).elim fun t g => ⟨_, _, e t, g, fun _ => bilinear_on_spans
      (fun r r' w w' => rational_ad_mul_compat_complex (L := D.L) r w ▸ mem_span_iff_x.2 (u.2.1 r r' w w')) t.2⟩) m d
  refine ⟨fun U u => ?_, ?_⟩
  · obtain ⟨V, v0, v1⟩ : ∃ V : nat_le_mul_class D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ V) ∧
        ∀ W : nat_le_mul_class D.n, (∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W) → V ≤ W :=
      ⟨sInf {W | ∀ t ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ t *ᵥ x ∈ W}, fun t p x q => mem_sInf.2 fun W w => w t p x q, fun W w => sInf_le w⟩
    have trace_zero_sl2_subalgebra := u.1.1.2.1
    have coprime_integer_valuation_unit := v1 U u.2.1
    have v2 : ∀ {t x}, t ∈ cons_bit 𝔱 → x ∈ cons_bit U → B D.L t x ∈ cons_bit V :=
      bilinear_on_spans fun r r' w w' => rational_ad_mul_compat_complex (L := D.L) r w ▸ mem_span_iff_x.2 (v0 r r' w w')
    have scaling_factor_existence : ∀ y ∈ cons_bit U, ∀ j, β.repr y j ≠ 0 → β j ∉ cons_bit 𝔱 → β j ∈ cons_bit V := fun y m j d n => by
      by_contra z
      refine n (characterization_of_weight_space_by_bilinear a fun t p => ?_)
      have k := v2 (mem_span_iff_x.2 p) (conditional_select U u y m j d n)
      have k' := e ⟨_, mem_span_iff_x.2 p⟩ j
      rw [k'] at k ⊢
      rw [of_not_not fun o => z ((smul_mem_iff _ o).1 k), zero_smul]
    have s1 : bounded_sum_inductive (F (F R)) V := (at_5 D _ V V (sl.mono (r_le_f_r g.1 R))).1 (span_le_iff.2 (v1
      { carrier := {x | le_pow_base_bound x ∈ span ℂ {x ∈ cons_bit V | vector_weight_support (F R) x}}
        zero_mem' := by rw [Set.mem_setOf_eq, projection_matrix]; exact zero_mem _
        add_mem' := fun p q => by rw [Set.mem_setOf_eq, semiconj_map]; exact add_mem p q
        smul_mem' := fun t _ p => by rw [Set.mem_setOf_eq, q_triangle_inequalities]; exact smul_mem _ _ p }
      fun t p x q => show le_pow_base_bound (ad D.L ℚ t *ᵥ x) ∈ span ℂ {x ∈ cons_bit V | vector_weight_support (F R) x} from eval_in_V_pow β fun j d => by
        have n : β j ∉ cons_bit 𝔱 := fun z => d (by
          rw [rational_ad_mul_compat_complex, co β (e ⟨_, mem_span_iff_x.2 p⟩), (smul_eq_zero.1 ((e ⟨_, mem_span_iff_x.2 p⟩ j).symm.trans
            (bilinear_form_vanishes_on_special_set a (mem_span_iff_x.2 p) z))).resolve_right (β.ne_zero j), zero_mul])
        obtain ⟨k, kappa_injective, matrix_right_inverse⟩ := row_update_single r sl b st n fun t m => ⟨_, e ⟨t, m⟩ j⟩
        exact (smul_mem_iff _ kappa_injective).1 (subset_span ⟨smul_mem _ _ (scaling_factor_existence _ (mem_span_iff_x.2 (u.2.1 t p x q)) j d n), matrix_right_inverse⟩)))
    have s2 := ((at_5 D _ V V (sl.mono (up g.1 R 0 2))).2.2.2 s1).2.2.1
    have du : D.shift_deriv V ≤ U := span_le.2 (by rintro _ ⟨x, p, x', q, rfl⟩; exact trace_zero_sl2_subalgebra x (coprime_integer_valuation_unit p) x' (coprime_integer_valuation_unit q))
    have i_two_ge_one : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V ⊔ D.shift_deriv V := fun x p v q => by
      obtain ⟨w, w', t, t', rfl⟩ := mem_sup.1 ((mem_span_iff_x (U := V ⊔ 𝔱)).1 (eval_in_V_pow β fun j d => (em (β j ∈ cons_bit 𝔱)).elim
        (weight_space_monotone le_sup_right ·) fun n => weight_space_monotone le_sup_left (scaling_factor_existence _ (mem_span_iff_x.2 p) j d n)))
      rw [ad_additive_adjoint_structure_constants, add_mulVec]
      exact add_mem (mem_sup_right (subset_span ⟨w, w', v, q, rfl⟩)) (mem_sup_left (v0 t t' v (coprime_integer_valuation_unit q)))
    have inv_gamma_mul_eq_one : U ≤ V ⊔ D.shift_deriv V := u.1.2 _ (fun x p => sup_le (c := (V ⊔ D.shift_deriv V).comap (ad D.L ℚ x).mulVecLin)
      (i_two_ge_one x (sup_le coprime_integer_valuation_unit du p)) (span_le.2 (by
        rintro _ ⟨v, q, w, q', rfl⟩
        show ad D.L ℚ x *ᵥ ad D.L ℚ v *ᵥ w ∈ V ⊔ D.shift_deriv V
        rw [twisted_discriminant, ad_antisymmetric_simultaneous_diagonalization_lie v]
        exact add_mem (i_two_ge_one _ (trace_zero_sl2_subalgebra x (sup_le coprime_integer_valuation_unit du p) v (coprime_integer_valuation_unit q)) w q') (neg_mem (i_two_ge_one _ (trace_zero_sl2_subalgebra x (sup_le coprime_integer_valuation_unit du p) w (coprime_integer_valuation_unit q')) v q)))))
      fun w p => by
        rw [← neg_mem_iff, ← ad_y_squared_neg_one h.1 p.2, ← maps_into_submodule, real_embed_preserves_ad]
        exact weight_space_monotone le_sup_left (v2 y (maps_into_submodule.2 (ad_real_span_closure u.1.1.2.2 w p.1)))
    exact inv_gamma_mul_eq_one.trans (sup_le (le_trans s1 (span_mono fun x p => ⟨coprime_integer_valuation_unit p.1, p.2.mono (g.iterate_le_g_r R 2)⟩))
      (le_trans s2 (span_mono fun x p => ⟨du p.1, p.2.mono (g.iterate_le_g_r R 3)⟩)))
  · have k : ∀ U U', matrix_degree_bounded.good_submodule_condition c 𝔱 U → matrix_degree_bounded.good_submodule_condition c 𝔱 U' → {j | β j ∈ cons_bit U} = {j | β j ∈ cons_bit U'} → U ≤ U' :=
      fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => by
        rw [← neg_mem_iff, ← ad_y_squared_neg_one h.1 b.2, ← maps_into_submodule, real_embed_preserves_ad]
        refine mem_comap.1 (eval_in_V_pow β fun j d => mem_comap.2 ((em (β j ∈ cons_bit 𝔱)).elim (fun z => bilinear_form_vanishes_on_special_set a y z ▸ zero_mem _) fun z => ?_))
        exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (conditional_select U u _ (maps_into_submodule.2 (ad_real_span_closure u.1.1.2.2 w b.1)) j d z))
    refine (Set.encard_le_encard_of_injOn (f := fun U => {j | β j ∈ cons_bit U}) (Set.mapsTo_univ _ _) fun U u U' u' q =>
      (k U U' u u' q).antisymm (k U' U u' u q.symm)).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_set, ← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
    exact Nat.cast_le.2 ((tower_exp_and_integral_bounds.two_pow_q_leq_C (Nat.le_add_left _ _) (sl.2.1.trans (Nat.le_add_right _ _))).trans
      ((iterate_le_f_r (k := 1) g.1 sl.1).trans (g.iterate_le_g_r R 1)))

theorem weight_decomposition_bounded_fiber (g : separable_property F G) (r : sc_property F) (at_5 : separable_element F) : bounded_fiber_count_basis_existence_decomposition G := by
  refine ⟨fun D c 𝔱 R b => ⟨(recursive_finset g r at_5 b).1, ENat.toNat_le_of_le_coe (recursive_finset g r at_5 b).2, ?_⟩,
    fun D c 𝔱 R b => (recursive_finset g r at_5 b).2⟩
  obtain ⟨sd, b, st, -⟩ := b
  obtain ⟨-, -, β, -, e⟩ := nat_literal_bound D c 𝔱 b
  obtain ⟨f, f1, f2, l_fixes_vector_c⟩ := exists_fun_fin_finrank_span_eq ℂ {z : vec_2 D.n ℂ | vector_weight_support (G R) z ∧
    (∀ h ∈ cons_bit 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : sq_matrix D.n ℂ, parabolic_automorphism_structure D.L g → (∀ h ∈ cons_bit 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : vec_2 D.n ℂ | _} = H at f f1 f2 l_fixes_vector_c
  have t : ⊤ ≤ span ℂ H := fun y _ => eval_in_V_pow β fun j _ => (em (β j ∈ cons_bit 𝔱)).elim (fun z => span_mono (fun x p => hG.le
    ⟨p.2.mono (g.iterate_le_g_r R 0), fun t m => ⟨0, (bilinear_form_vanishes_on_special_set b.2.1 m p.1).trans (zero_smul _ _).symm⟩,
      fun g _ m => ⟨1, (m _ p.1).trans (one_smul _ _).symm⟩⟩) (span_contains_weight_space st z)) fun z => by
    obtain ⟨k, kappa_injective, matrix_right_inverse⟩ := row_update_single r ⟨sd.1, sd.2.1⟩ b st z (e j).1
    exact (smul_mem_iff _ kappa_injective).1 (subset_span (hG.le ⟨matrix_right_inverse.mono (g.iterate_le_g_r R 1), fun t m => ((e j).1 t m).imp fun l o => by
      rw [mulVec_smul, o, smul_comm], fun g g1 g2 => ((e j).2 g g1 g2).imp fun l o => by rw [mulVec_smul, o, smul_comm]⟩))
  subst hG
  refine ⟨(Module.Basis.mk l_fixes_vector_c (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]
end fast_growing_bounds_algebraic.basis_existence_decomposition.weight_space_embedding
