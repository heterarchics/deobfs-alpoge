import Proofs.frobenius_height_conjecture_2
import Proofs.height_bound_symplectic_transfer
import Proofs.integer_matrix_embedding
import Proofs.matrix_modular_equivalence
import Proofs.algebraic_power_trace

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.Top.special_element_embedding
open Module Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging

theorem is_unit_preserved_under_ring_map (fib : pushout_property) (field_special_element_in_closure : F.special_element_in_closure) (pd : matrix_entries_are_polynomials_of_degree_le) (lp : direct_sum_preserves_structure) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (sp : step_2_commutator_property) (p_lifts_to_ring : all_decomposable) (S : zeta_measure_structure) : E.homomorphism_degree_bound S := by
  intro D D' α h
  have l : D'.minimal_sub_object 0 ≤ ⊥ := sInf_le ⟨(bounded_lattice_approximation.trivial_submodule_point_properties (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  obtain ⟨c, hc⟩ := height_pairing_transfer.height_bound_transfer_abstract (z := 0) fib field_special_element_in_closure pd lp direct_sum_submodule_correspondence_instance sp p_lifts_to_ring (S.C D) (S.C D') h.1 ⟨by rw [ad_zero_simultaneous_diagonalization_lie, Matrix.zero_mul],
    bottom_iff_le_closure.2 (l.trans bot_le)⟩ fun y hy => by rw [add_zero]; exact h.2 y hy
  refine ⟨c + 1, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, abs_le_one_cases, -, s, s0, main_result_step_three⟩ := hc y k η a b
  rw [add_zero] at abs_le_one_cases main_result_step_three
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), abs_le_one_cases, by positivity, s, s0, fun i => ⟨(main_result_step_three i).1, (main_result_step_three i).2.1,
    fun σ => ((main_result_step_three i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩

variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ}
theorem trivial_subspace_if_annihilated (t : D.stewart_theorem_identity U y) (k : ∀ w ∈ real_span_lie U, ad D.L ℝ y *ᵥ w = 0) : U = ⊥ :=
  le_bot_iff.1 (t.2 ⊥ (bounded_lattice_approximation.trivial_submodule_point_properties t.1.1).2.1 fun w hw => by
    have := ad_y_squared_neg_one t.1.1 hw.2
    rw [k w hw.1, mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _)

theorem invariant_subspace_under_lie_action (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (sp : step_2_commutator_property) (h : Minimal (fun V => D.stewart_theorem_identity V y ∧ V ≠ ⊥) U) {V : nat_le_mul_class D.n}
    (le : V ≤ U) (id : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : V = ⊥ ∨ V = U := by
  have t := h.1.1
  have ir := ad_real_span_pair_closure (L := D.L) (W := real_span_lie V) fun x a v b => coe_mem_real_span (id x a v b)
  have n : D.compatible_tau_lie V y := ⟨t.1.1, fun x a => id x (le a), fun v b => by
    obtain ⟨a, a1, a2⟩ := (le_H_plus_one_times_pi D U y t.1).2.2.1
    have := mem_span_iff_ad_zero.1 a2 _ (coe_mem_real_span (le b))
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (coe_mem_real_span b)⟩
  obtain ⟨V₀, a1, a2, a3⟩ := (field_descent_valuation_3 D V y).1 n
  by_cases e : V₀ = ⊥
  swap
  · exact .inr (le.antisymm ((h.2 ⟨a2, e⟩ (a1.trans le)).trans a1))
  subst e
  have m := ((galois_gl_finite_fiber_3 D V y n).2.1 ⊥ a2.1 a3.ge).1
  have z : real_span_lie V ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := finrank_meet_eq_double_dim a2.1
    rw [show real_span_lie (⊥ : nat_le_mul_class D.n) ⊓ D.pp y = ⊥ from le_bot_iff.1 fun w a => transcendence_degree.orbit_closure_of_bot a.1, finrank_bot] at this
    rw [finrank_meet_eq_double_dim n]
    omega)
  have k : ∀ v ∈ real_span_lie V, ad D.L ℝ y *ᵥ v = 0 := fun v a => z.le ⟨ad_real_span_closure n.2.2 v a, v, rfl⟩
  have c : U ≤ D.exists_commute V := t.2 _ (le_H_plus_one_times_pi D V y n).2.2.2.1.2.1 fun w a => mem_span_iff_ad_zero.2 fun v b => by
    have j := twisted_discriminant (L := D.L) y v (ad D.L ℝ y *ᵥ w)
    rw [ad_y_squared_neg_one t.1.1 a.2, k v b, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_add, ad_antisymmetric_simultaneous_diagonalization_lie v, mulVec_neg, k _ (ir _ (ad_real_span_closure t.1.2.2 w a.1) v b),
      mulVec_neg, neg_inj] at j
    exact j.symm
  refine .inl (le_bot_iff.1 fun v a => ?_)
  have := trivial_intersection_implies_zero sp t.1 ((field_descent_valuation_3 D U y).2 t).2.1 (coe_mem_real_span (le a)) (coe_mem_real_span (mem_iff_ad_zero.2 fun x b => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mem_iff_ad_zero.1 (c b) v a, neg_zero]))
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)

theorem finsupp_of_tuple : {x | ∃ β : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℚ, β.rank = D₁.n ∧ respects_quadratic_scaling D₁ D ⊤ β x y}.Countable := by
  have : Countable (algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D₁.n → ℚ))
  rw [Set.setOf_exists]
  refine Set.countable_iUnion fun β => Set.Subsingleton.countable fun x a x' b => ?_
  have r := β.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℚ (LinearMap.range β.mulVecLin) = _ from a.1, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at r
  refine sub_eq_zero.1 (ad_trivial_kernel D₁.mem (ext_iff_mulVec.2 fun v => (ad_real_span_closure (W := ⊥) (fun z _ => ?_) v mem_real_span_top).trans
    (zero_mulVec v).symm))
  rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, Submodule.mem_bot, sub_eq_zero]
  exact injective_mul_vec_of_ker_eq_bot r ((a.2.2.2 z trivial).2.symm.trans (b.2.2.2 z trivial).2)

theorem special_perm_commutes_with_product (l_fixes_vector_c : uniform_scaling_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (m0 : galois_analytic_division_framework) (k : K) (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) {T₁ : transfer_structure_transfer_structure_congruence D₁} {T : transfer_structure_transfer_structure_congruence D} (p : Pair T₁ T)
    {φ : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℤ} {y₁ σ u u₁} (nat_literal_bound : respects_quadratic_scaling D₁ D ⊤ (map_int_to_rat φ) y₁ y) (m₁ : T₁.is_Galois_equivariant_pair σ y₁ y₁ u₁) (m : T.is_Galois_equivariant_pair σ y y u) (N : ℕ)
    (hN : 0 < N) : congruent_mod_n N (u N * φ) (φ * u₁ N) := fun i j => by
  obtain ⟨E, e, P, perm_cond_apply, fin_sum_inclusion, co⟩ := p
  obtain ⟨G, to_onnf_abbrev⟩ := (direct_sum_submodule_correspondence_instance D₁ D E e perm_cond_apply).1 ⊤ (map_int_to_rat φ)
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := stability_under_galois l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose co ((fin_sum_inclusion σ _ _ fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
    fun _ _ => congruent_mod_N_refl⟩) ((((direct_sum_submodule_correspondence_instance D₁ D E e perm_cond_apply).2.2 _ _ G to_onnf_abbrev).2.2 _ _).2 nat_literal_bound) N hN (probability_x e (Pi.single j 1) (φ *ᵥ Pi.single j 1))
    ((to_onnf_abbrev _).2 ⟨cast_vec_int_to_rat (Pi.single j 1), trivial, by
      rw [← embedding_mul_vec]
      exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [probability_x, cast_vec_int_to_rat]⟩)
  obtain ⟨x, -, hx⟩ := (to_onnf_abbrev _).1 bound_iterated
  obtain rfl : cast_vec_int_to_rat (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [probability_x])
  have c : b (e (.inr i)) = (φ *ᵥ fun i => b (e (.inl i))) i := Int.cast_injective (α := ℚ) ((congrFun hx _).trans (by
    rw [← embedding_mul_vec]; simp [probability_x, cast_vec_int_to_rat]))
  have d1 : (N : ℤ) ∣ (u N * φ) i j - b (e (.inr i)) := by
    simpa [reindex_family_via_equiv_structure_transfer_via_reindexing, probability_x, mulVec, dotProduct, ← e.sum_comp, mul_apply, Pi.single_apply] using k_leq_R_bound (e (.inr i))
  have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j - b (e (.inl l)) := fun l => by
    simpa [reindex_family_via_equiv_structure_transfer_via_reindexing, probability_x, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using k_leq_R_bound (e (.inl l))
  have d3 := dvd_sub d1 (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (φ i l))
  simp only [mul_sub, Finset.sum_sub_distrib, c, mulVec, dotProduct, sub_sub_sub_cancel_right] at d3
  exact d3

theorem existence_of_special_element_full (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (l_fixes_vector_c : uniform_scaling_bound) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation) (sp : step_2_commutator_property) (m0 : galois_analytic_division_framework) (k : K) (span_of_algebra_map_image : linear_map_compatibility_condition_transfer_structure_congruence_2)
    (matrix_entry_bound_conjTranspose : pair_zmod_function_space) (pc : expressible_by_small_circuit) (direct_sum_submodule_correspondence_instance : direct_sum_submodule_correspondence) (to_onnf_abbrev : tensor_compatibility_under_direct_sum) (opaque_implication_3 : diophantine_approximation_and_covering) (S : zeta_measure_structure) : E.minimal_subspace_transfer S := by
  intro D U y h
  have t := h.1.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := existence_of_integer_embedding le_H_plus_one_times_pi sp t.1 ((field_descent_valuation_3 D U y).2 t).2.1
  have iq := mulvec_injective_trivial_kernel inj
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have commutator_x : ∀ x x', map_int_to_rat φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (map_int_to_rat φ *ᵥ x) *ᵥ map_int_to_rat φ *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, ad_int_to_ring_transfer_special_element_embedding hom, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ y *ᵥ map_to_real_x (map_int_to_rat φ) *ᵥ v = map_to_real_x (map_int_to_rat φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [ad_subtractive_simultaneous_diagonalization_lie, Matrix.sub_mul, sub_eq_zero, ← ad_int_to_ring_transfer_special_element_embedding hom] at z
    rw [algebra_map_int_to_real, mulVec_mulVec, z, mulVec_mulVec]
  have inverse_right_mul_eq_one := Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 iq)
  have S_maps_basis_into_U := submodule_eq_image_of_mul_vec la
  have nat_literal_bound : respects_quadratic_scaling D₁ D ⊤ (map_int_to_rat φ) D₁.y₀ y := by
    refine ⟨⟨⟨x0, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => commutator_x x x', by
      rw [← coe_matrix_vecMul_commute, e]⟩⟩
    refine (inverse_right_mul_eq_one ((S_maps_basis_into_U.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (Submodule.map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, commutator_x x x'⟩
    · obtain ⟨c, d⟩ := c
      rw [S_maps_basis_into_U, span_map_eq_map_span] at c
      obtain ⟨v, -, rfl⟩ := c
      rw [← neg_mem_iff, ← ad_y_squared_neg_one t.1.1 d, mulVecLin_apply, e, e, span_map_eq_map_span]
      exact ⟨_, b ⟨mem_real_span_top, _, rfl⟩, rfl⟩
  refine ⟨D₁, φ, ⟨fun a => h.1.2 (trivial_subspace_if_annihilated t fun w c => ?_), fun V a => ?_⟩, ⟨(LinearMap.finrank_range_of_inj
    (f := φ.mulVecLin) inj).trans (finrank_fin_fun ℤ), hom⟩, la, z, fun k₀ hk => ?_⟩
  · rw [S_maps_basis_into_U, span_map_eq_map_span] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [mulVecLin_apply, e, a, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero]
  · refine (invariant_subspace_under_lie_action le_H_plus_one_times_pi galois_gl_finite_fiber_3 field_descent_valuation_3 sp h (V := V.map (map_int_to_rat φ).mulVecLin) ((Submodule.map_mono le_top).trans S_maps_basis_into_U.ge) ?_).imp
      (fun b => inverse_right_mul_eq_one (b.trans (Submodule.map_bot _).symm)) fun b => inverse_right_mul_eq_one (b.trans S_maps_basis_into_U)
    rintro x c _ ⟨v, d, rfl⟩
    obtain ⟨x, -, rfl⟩ := S_maps_basis_into_U.le c
    exact ⟨_, a x v d, commutator_x x v⟩
  generalize S.C D₁ = C₁, S.C D = C at hk ⊢
  have hζ := (C₁.base 3 three_pos dvd_rfl).2
  have derive_transcendence_axioms_from_chain := hk.2.1
  have al : ∀ i j, IsAlgebraic ℚ (C₁.θ 3 D₁.y₀ i / C₁.θ 3 D₁.y₀ j) := fun i j => iff_is_algebraic.1 (element_is_algebraic_over_integers ((property_N _ algebraic_closure_is_countable).2.1 _
      (((finsupp_of_tuple (y := y)).image fun x => C₁.θ 3 x i / C₁.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (opaque_implication_3 D C k₀ y hk).2.1 σ fun a b => s a (iff_is_algebraic.2
      (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, b⟩ : k₀))))
    obtain ⟨a1, a2⟩ := C₁.ex 3 σ three_pos dvd_rfl (s _ (iff_is_algebraic.2 hζ))
    obtain ⟨x, u₁, m₁, c⟩ := a1 _ x0
    obtain ⟨U', β, bound_iterated, -, k_leq_R_bound, ⟨d, A, B, d0, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩, -⟩ := to_onnf_abbrev D₁ D (transfer_from_class C₁) (transfer_from_class C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) nat_literal_bound m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (k_leq_R_bound.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (transfer_from_class C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (transfer_from_class C) σ y y u m).1
    refine ⟨x, ⟨β, ((span_of_algebra_map_image D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, card_le_two_pow_T, block_matrix_assembly, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 iq)).trans (finrank_fin_fun ℚ)), bound_iterated⟩,
      (normalize_proportional (a2 _ _ _ m₁ c).2.2 i j).trans (map_div₀ σ _ _).symm⟩
    have := le_two_pow_T N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this))))
  let s : Set ℂ := insert (C₁.ζ 3) (Set.range fun p : _ × _ => C₁.θ 3 D₁.y₀ p.1 / C₁.θ 3 D₁.y₀ p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k₀ ⊔ IntermediateField.adjoin ℚ s := fun x a =>
    le_sup_right (a := k₀) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨k₀ ⊔ IntermediateField.adjoin ℚ s, le_sup_left, ⟨x0, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩,
    fun σ u u₁ _ m m₁ => special_perm_commutes_with_product l_fixes_vector_c le_H_plus_one_times_pi m0 k matrix_entry_bound_conjTranspose direct_sum_submodule_correspondence_instance (pc _ _ C₁ C) nat_literal_bound m₁ m⟩

end almost_complex_lattice_automorphic.Top.special_element_embedding
