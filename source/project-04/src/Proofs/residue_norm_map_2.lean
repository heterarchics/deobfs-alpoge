import Proofs.p_basis_jacobian_trace
import Proofs.graded_monomial_filtration
set_option autoImplicit false
noncomputable section
namespace transcendence_bounded_freeness.dual_pair_separation
open Filter Submodule Finset
namespace homogeneous_dynamical_system
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] {W : ValuationSubring K} {a b : K} {f : ι → K}
def ρ (W : ValuationSubring K) : W →+* residue_field_of_W W := IsLocalRing.residue W
theorem residue_map_applies_to_element (h : a ∈ W) : reduction_mod_W W a = ρ W ⟨a, h⟩ := dif_pos h
theorem indicator_multiplicative_on_set (h : a ∈ W) (h' : b ∈ W) : reduction_mod_W W (a * b) = reduction_mod_W W a * reduction_mod_W W b := by
  rw [residue_map_applies_to_element h, residue_map_applies_to_element h', residue_map_applies_to_element (mul_mem h h'), ← map_mul]; rfl
theorem norm_one_residue_norm_map : reduction_mod_W W 1 = 1 := (residue_map_applies_to_element (one_mem W)).trans (map_one (ρ W))
theorem reduction_map_pow (h : a ∈ W) (n : ℕ) : reduction_mod_W W (a ^ n) = reduction_mod_W W a ^ n := by rw [residue_map_applies_to_element h, residue_map_applies_to_element (pow_mem h n), ← map_pow]; rfl
theorem norm_sum_x (h : ∀ i, f i ∈ W) : reduction_mod_W W (∑ i, f i) = ∑ i, reduction_mod_W W (f i) := by
  rw [sum_congr rfl fun i _ => residue_map_applies_to_element (h i), ← map_sum, residue_map_applies_to_element (sum_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem residue_map_finset_prod (h : ∀ i, f i ∈ W) : reduction_mod_W W (∏ i, f i) = ∏ i, reduction_mod_W W (f i) := by
  rw [prod_congr rfl fun i _ => residue_map_applies_to_element (h i), ← map_prod, residue_map_applies_to_element (prod_mem fun i _ => h i)]
  exact congrArg _ (Subtype.ext (by simp))
theorem norm_surjective_x (x : residue_field_of_W W) : ∃ a ∈ W, reduction_mod_W W a = x :=
  let ⟨a, e⟩ := IsLocalRing.residue_surjective (R := W) x
  ⟨a.1, a.2, (residue_map_applies_to_element a.2).trans e⟩
theorem norm_image_partial_sum (h : ∀ i, f i ∈ W) (N : ℕ) : reduction_mod_W W '' exists_bounded_degree_ratio_representation f N = exists_bounded_degree_ratio_representation (reduction_mod_W W ∘ f) N := by
  rw [exists_bounded_degree_ratio_representation, Set.image_image]
  exact Set.image_congr fun α _ => (residue_map_finset_prod fun i => pow_mem (h i) _).trans (prod_congr rfl fun i _ => reduction_map_pow (h i) _)
theorem subfield_closure_is_fg [good_ring L] (φ : K →+* L) (f : ι → K) (h : ∀ a, φ a ∈ IntermediateField.adjoin ℚ (Set.range (φ ∘ f))) : good_ring K :=
  haveI := φ.charZero
  { fg := ⟨(Set.finite_range f).toFinset, eq_top_iff.2 fun a _ => by
      obtain ⟨b, m, e⟩ := (IntermediateField.adjoin_map ℚ _ φ.toRatAlgHom).ge (Set.range_comp φ f ▸ h a)
      rw [Set.Finite.coe_toFinset]
      exact φ.injective e ▸ m⟩
    reg := fun a g =>
      let ⟨q, e⟩ := IntermediateField.mem_bot.1 (good_ring.reg (φ a) (g.algHom φ.toRatAlgHom))
      IntermediateField.mem_bot.2 ⟨q, φ.injective ((φ.toRatAlgHom.commutes q).trans e)⟩ }
end homogeneous_dynamical_system
open homogeneous_dynamical_system
theorem congruence_bound (full_closure_structure_instance : reduction_preserves_module_structure) (reduction_preserves_trace_and_discriminant_foundations_2 : reduction_preserves_trace_and_derivatives) : finite_net_property := by
  intro W R L σ _ _ _ _ z D s G I H fr s0 constraint_function vanishing_condition_set
  obtain ⟨K, _, _, y, fd, _, hy, hK⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra K L) (y : σ → K), FiniteDimensional K L ∧
      Algebra.IsSeparable K L ∧ algebraMap K L ∘ y = z ∧ ∀ a, algebraMap K L a ∈ IntermediateField.adjoin ℚ (Set.range z) :=
    ⟨_, _, _, fun i => ⟨z i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fr.fin, fr.sep, rfl, fun a => a.2⟩
  have := subfield_closure_is_fg _ y (hy ▸ hK)
  have := subfield_closure_is_fg (algebraMap ℚ L) (0 : σ → ℚ) fun a => IntermediateField.algebraMap_mem _ a
  obtain ⟨n, m, m', du⟩ := global_map (k := K) (L := L)
  obtain ⟨U, fU, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, u4⟩ : ∃ U : Submodule ℚ L, U.FG ∧ G ≤ U ∧ (∀ r ∈ I, H r ≤ U) ∧ 1 ∈ U ∧ ∀ l, m l ∈ U ∧ m' l ∈ U :=
    ⟨G ⊔ I.sup H ⊔ span ℚ (insert 1 (Set.range m ∪ Set.range m')), (constraint_function.sup (fg_finset_sup I H fun r _ => vanishing_condition_set r)).sup
      (fg_span (((Set.finite_range m).union (Set.finite_range m')).insert 1)), le_sup_of_le_left le_sup_left,
      fun r h => le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h)), mem_sup_right (subset_span (.inl rfl)),
      fun l => ⟨mem_sup_right (subset_span (.inr (.inl ⟨l, rfl⟩))), mem_sup_right (subset_span (.inr (.inr ⟨l, rfl⟩)))⟩⟩
  obtain ⟨d, e, d0, -, hd⟩ := den ((fU.mul (fU.mul fU)).map ((algebraMap K L).toAddMonoidHom.comp
    (Algebra.trace K L).toAddMonoidHom).toRatLinearMap) (by rintro _ ⟨x, -, rfl⟩; exact hK _)
  refine ⟨(Q ℚ z (e * 3) * U).map (LinearMap.mulLeft ℚ (d⁻¹ ^ 3)), ((fg_span (monomial_set_finite _ _)).mul fU).map _, ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := full_closure_structure_instance W R ℚ L
  unfold good_function_structure_probabilistic_independence_bounds
  filter_upwards [a1, (full_closure_structure_instance W R K L).1, (reduction_preserves_trace_and_discriminant_foundations_2 W R K L).1 fd, a3 _ (monomial_set_finite z e), eventually_all.2 fun i => R.mem L (z i),
    eventually_all.2 fun i => (R.mem L (m i)).and (R.mem L (m' i)), R.mem L d, R.mem L d⁻¹,
    show {p | p.Prime} ∈ approximation_transfer_3 from mem_inf_of_right (mem_principal_self _)]
    with p ⟨_, c1, c2⟩ ⟨⟨o⟩, matrix_divisibility_implies_subspace_preservation, _⟩ box_power box_scalar_multiple wz equiv_gamma_in_lie_algebra wd h_equiv_gamma hp o' C hC j r hr q g hg
  obtain ⟨card_le_two_pow_threshold, complex_expression_le_bound⟩ := @box_power o
  have : FiniteDimensional (residue_field_of_W (W K p)) (residue_field_of_W (W L p)) := Module.finite_of_finrank_pos (card_le_two_pow_threshold ▸ Module.finrank_pos)
  have t0 : ∀ a ∈ W L p, algebraMap K L (Algebra.trace K L a) ∈ W L p ∧
      o.β (Algebra.trace _ _ (reduction_mod_W (W L p) a)) = reduction_mod_W _ (algebraMap K L (Algebra.trace K L a)) := fun a h =>
    ⟨o.monomial_X_mul_ball_containment.1.ge (complex_expression_le_bound a h).1, (congrArg o.β (complex_expression_le_bound a h).2).trans (o.monomial_X_mul_ball_containment.2 _)⟩
  have reduction_maps_element_into_image : ∀ {V : Submodule ℚ L} {x}, x ∈ V → reduction_mod_W _ x ∈ map_stab (W ℚ p) (W L p) V := fun h => subset_span ⟨_, h, rfl⟩
  have deg_lex_monomial_order : ∀ {V : Submodule ℚ L}, V ≤ U → map_stab (W ℚ p) (W L p) V ≤ map_stab _ _ U := fun h => span_mono (Set.image_mono h)
  have := combined_construction (τ := o.β.toAddMonoidHom.comp (Algebra.trace (residue_field_of_W (W K p)) (residue_field_of_W (W L p))).toAddMonoidHom) (d := reduction_mod_W _ d) (e := e) hp hC.lin
    hC.mon hC.gen o.β.range (by
      rintro _ ⟨c, rfl⟩ x
      exact (congrArg o.β (map_smul (Algebra.trace _ _) c x)).trans (map_mul _ _ _))
    (fun x => (congrArg o.β (trace_frobenius hp x)).trans (map_pow _ _ _)) (fun x => ⟨_, rfl⟩) (fun i => ⟨_, (o.monomial_X_mul_ball_containment.2 (y i)).trans (congrArg _ (congrFun hy i))⟩)
    (m := reduction_mod_W _ ∘ m) (m' := reduction_mod_W _ ∘ m') (fun x => by
      obtain ⟨x, h, rfl⟩ := norm_surjective_x x
      have t := fun l => t0 _ (mul_mem (equiv_gamma_in_lie_algebra l).1 h)
      refine ((congrArg _ (du x)).trans (norm_sum_x fun l => mul_mem (t l).1 (equiv_gamma_in_lie_algebra l).2)).trans (sum_congr rfl fun l _ => ?_)
      rw [indicator_multiplicative_on_set (t l).1 (equiv_gamma_in_lie_algebra l).2, ← (t l).2, indicator_multiplicative_on_set (equiv_gamma_in_lie_algebra l).1 h]; rfl)
    (norm_one_residue_norm_map (W := W L p) ▸ reduction_maps_element_into_image witt_vector_generator_root_height_bounds_3_2) (fun l => ⟨reduction_maps_element_into_image (u4 l).1, reduction_maps_element_into_image (u4 l).2⟩) (fun a h b h' c h'' => by
      obtain ⟨a, i, w, rfl⟩ := (a2 p U a).1 h
      obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
      obtain ⟨c, i'', w'', rfl⟩ := (a2 p U c).1 h''
      have t := t0 _ (mul_mem w (mul_mem w' w''))
      rw [← indicator_multiplicative_on_set w' w'', ← indicator_multiplicative_on_set w (mul_mem w' w''), Q, ← norm_image_partial_sum wz, ← box_scalar_multiple.1]
      have := reduction_maps_element_into_image (hd (algebraMap K L (Algebra.trace K L (a * (b * c)))) ⟨_, mul_mem_mul i (mul_mem_mul i' i''), rfl⟩)
      rw [indicator_multiplicative_on_set wd t.1, ← t.2] at this
      exact this)
    (show j ≤ p by nlinarith) (mul_le_mul' (pow_le_pow_left' (deg_lex_monomial_order u1) j) (deg_lex_monomial_order (primrec_snd_unpair r hr)) hg)
  obtain ⟨x, i, w, v⟩ := (a2 p (Q ℚ z (e * 3) * U) _).1 (mul_le.2 (fun a h b h' => by
    rw [Q, ← norm_image_partial_sum wz] at h
    obtain ⟨a, i, w, rfl⟩ := (a2 p (Q ℚ z (e * 3)) a).1 (span_mono (Set.image_mono subset_span) h)
    obtain ⟨b, i', w', rfl⟩ := (a2 p U b).1 h'
    exact indicator_multiplicative_on_set w w' ▸ reduction_maps_element_into_image (mul_mem_mul i i')) this)
  exact ⟨_, ⟨x, i, rfl⟩, (indicator_multiplicative_on_set (pow_mem h_equiv_gamma 3) w).trans (by
    rw [v, reduction_map_pow h_equiv_gamma, ← mul_assoc, ← mul_pow, ← indicator_multiplicative_on_set h_equiv_gamma wd, inv_mul_cancel₀ d0, norm_one_residue_norm_map, one_pow, one_mul])⟩
end transcendence_bounded_freeness.dual_pair_separation
