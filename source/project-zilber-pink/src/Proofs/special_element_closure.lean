import Proofs.bounded_denominator_quotient
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.special_element_closure_congruence
open Matrix Complex Filter Topology almost_complex_lattice_automorphic.L adjoin_generator_algebraic_structure good_pair_approximation
variable {D : data_bundle_almost_complex_lattice_automorphic} {N M : ℕ} {u v : sq_matrix D.n ℤ} {γ β : gl_int D.n} {y : vec_2 D.n ℝ}

theorem of_card_le_r (c2 : F.main_rank_bound) (h : γ ∈ D.tag_of 3) (hy : y ∈ D.X) (e : multiplicative_action_instance γ y = y) : γ = 1 := by
  have b : real_span_lie (⊥ : nat_le_mul_class D.n) = ⊥ := le_bot_iff.1 (real_span_le_iff.2 fun x a => by
    rw [show x = 0 from a]; exact funext fun _ => Rat.cast_zero)
  have w : D.shifted_set ⊥ y = {y} := Set.ext fun x => ⟨fun a => sub_eq_zero.1 (b.le a.2), fun a => by
    rw [show x = y from a]; exact ⟨hy, by rw [sub_self]; exact zero_mem _⟩⟩
  have := (c2 D ⊥ y γ h ⟨⟨hy, fun x a z _ => by rw [show x = 0 from a, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; rfl, fun x a => by
    rw [show int_to_rat_coe x = 0 from b.le (coe_mem_real_span a), mulVec_zero]; exact zero_mem _⟩, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ((mulVec_injective (funext fun z => (this z (mem_iff_ad_zero.2 fun x a => by
    rw [show x = 0 from a, ad_zero_simultaneous_diagonalization_lie, zero_mulVec])).trans (one_mulVec z).symm)).trans gl_int_to_matrix_R_one.symm))
def differential_matrix_data (D : data_bundle_almost_complex_lattice_automorphic) (a : vec_2 D.n ℤ) : Prop := ∀ x ∈ D.X, ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a) = 0
def special_element_condition_special_element_closure_congruence {R : Type} [CommRing R] (z : sq_matrix D.n R) : Prop := almost_complex_lattice_automorphic.N.is_good_transform D z ∧ ∀ a, differential_matrix_data D a → z *ᵥ (Int.castRingHom R ∘ a) = Int.castRingHom R ∘ a
section
variable {R : Type} [CommRing R] {z z' : sq_matrix D.n R}
theorem special_element_condition_special_element_closure_congruence.mul (a : special_element_condition_special_element_closure_congruence z) (b : special_element_condition_special_element_closure_congruence z') : special_element_condition_special_element_closure_congruence (z * z') := ⟨map_mul_distrib a.1 b.1, fun x h => by rw [← mulVec_mulVec, b.2 x h, a.2 x h]⟩
theorem special_element_condition_special_element_closure_congruence.action_preserves_membership (a : special_element_condition_special_element_closure_congruence z) : special_element_condition_special_element_closure_congruence z⁻¹ := ⟨inverse_preserves_normality a.1, fun x h => by
  conv_lhs => rw [← a.2 x h, mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
theorem embed_in_closure_special_element_closure_congruence (el : group_action_closure_axioms) (h : γ ∈ D.tag_of 3) : special_element_condition_special_element_closure_congruence (map_int_to_rat R γ.1) :=
  ⟨a_commutes_with_map _ ⟨(isUnit_iff_isUnit_det _).1 γ.isUnit, (((field_property_instance D 3).1 γ).1 h).1.1⟩, fun a k => by
    have := ((el D).2.2.1 γ h).2 (cast_vec_int_to_rat a) k
    rw [ring_hom_map_matVec_mul, show γ.1 *ᵥ a = a from funext fun i => Int.cast_injective (α := ℚ)
      ((congrFun (ring_hom_map_matVec_mul (Int.castRingHom ℚ) γ.1 a) i).symm.trans (congrFun this i))]⟩
end
theorem nonsingular_iff_det_nonzero : special_element_condition_special_element_closure_congruence (map_int_to_rat (ZMod N) u) ↔ IsUnit (map_int_to_rat (ZMod N) u) ∧ ∀ a, congruent_mod_n N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧
    (differential_matrix_data D a → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i) := by
  have k : ∀ a, map_int_to_rat (ZMod N) u *ᵥ (Int.castRingHom _ ∘ a) = Int.castRingHom _ ∘ a ↔ ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i := fun a => by
    rw [ring_hom_map_matVec_mul, funext_iff]
    exact forall_congr' fun i => eq_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub (a i) _ N)
  refine ⟨fun h => ⟨norm_is_unit h.1, fun a => ⟨zmod_matrix_equiv_iff.2 (by rw [map_mul, map_mul, map_ad_map, map_ad_map, ← ring_hom_map_matVec_mul, h.1.2]), fun c => (k a).1 (h.2 a c)⟩⟩,
    fun h => ⟨⟨(isUnit_iff_isUnit_det _).1 h.1, (convergent_subalgebra_idempotent.admissibility_via_column_maps _ u).2 fun j => zmod_matrix_equiv_iff.1 (h.2 _).1⟩, fun a c => (k a).2 ((h.2 a).2 c)⟩⟩
theorem lift_to_set_member (h : γ ∈ D.tag_of 3) (e : map_int_to_rat (ZMod N) γ.1 = 1) : γ ∈ D.tag_of N :=
  ((field_property_instance D N).1 γ).2 ⟨(((field_property_instance D 3).1 γ).1 h).1, zmod_matrix_equiv_iff.2 (e.trans (map_one _).symm)⟩
theorem teichmuller_downward (h : M ∣ N) (e : map_int_to_rat (ZMod N) u = map_int_to_rat (ZMod N) v) : map_int_to_rat (ZMod M) u = map_int_to_rat (ZMod M) v :=
  zmod_matrix_equiv_iff.1 fun i j => (Int.natCast_dvd_natCast.2 h).trans (zmod_matrix_equiv_iff.2 e i j)

theorem alpha_x_zero_iff_orthogonal (le_H_plus_one_times_pi : F.gram_matrix_determinant) (extract_witness_from_existential_bounded_field_degree_framework : special_submodule_idempotent.orbit_boundedness) (term_soudpy : schwarz_vanishing_approximation) (central_idempotent_axioms_conclusion : central_idempotent_axioms) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ (N₁ : ℕ) (ι : Type) (_ : Fintype ι) (γ : ι → gl_int D.n), 0 < N₁ ∧
    (∀ i, γ i ∈ D.tag_of 3) ∧ ∀ M u v, special_element_condition_special_element_closure_congruence (map_int_to_rat (ZMod (N₁ * M)) u) → special_element_condition_special_element_closure_congruence (map_int_to_rat (ZMod (N₁ * M)) v) → (∀ i, ∃ b : sq_matrix D.n (ZMod (N₁ * M)),
      map_int_to_rat (ZMod (N₁ * M)) u * map_int_to_rat (ZMod (N₁ * M)) (γ i).1 = b * map_int_to_rat (ZMod (N₁ * M)) u ∧
        map_int_to_rat (ZMod (N₁ * M)) v * map_int_to_rat (ZMod (N₁ * M)) (γ i).1 = b * map_int_to_rat (ZMod (N₁ * M)) v) → congruent_mod_n M u v := by
  obtain ⟨e, he, -⟩ := term_soudpy D
  obtain ⟨V, t, s, sp⟩ := extract_witness_from_existential_bounded_field_degree_framework D 3 three_pos dvd_rfl
  obtain ⟨π, h, t_is_divisible_by_p⟩ := linear_map_lift le_H_plus_one_times_pi term_soudpy central_idempotent_axioms_conclusion he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (t_is_divisible_by_p (Pi.single i 1)))
  choose γ h_gamma_lt h_intro_104 using fun i j => (g i j).2
  obtain ⟨⟨b, index_three⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim (fun p : Σ i, Fin (n i) => c p.1 p.2) fun p : Fin D.n × Fin D.n => π p.1 p.2)
  choose z hz using hb
  have kappa_injective : (transpose_relation D.L ℤ).det ≠ 0 := fun k => M_nonsingular (R := ℚ) D.mem (by
    rw [show transpose_relation D.L ℚ = map_int_to_rat ℚ (transpose_relation D.L ℤ) from rfl, ← RingHom.map_det, k, map_zero])
  have triangular_action_conditions := Int.natAbs_pos.2 (mul_ne_zero kappa_injective (nonZeroDivisors.ne_zero index_three))
  refine ⟨_, Σ i, Fin (n i), inferInstance, fun p => γ p.1 p.2, triangular_action_conditions, fun p => h_gamma_lt _ _, fun M u v hu boolean_component_weight H l i => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : vec_2 D.n ℤ, Int.castRingHom ℚ ∘ a = b • π *ᵥ Pi.single i 1 :=
    ⟨fun k => z (.inr (k, i)), funext fun k => (hz _).trans (by simp)⟩
  have a1 : ad D.L ℤ a = ∑ j, z (.inl ⟨i, j⟩) • ((γ i j).1 - 1) := Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
    show map_int_to_rat ℚ _ = map_int_to_rat ℚ _
    rw [map_ad_map, ha, ad_eq_linear_map, map_zsmul, ← ad_eq_linear_map, ← hg, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, ← h_intro_104, ← smul_assoc, ← Int.cast_smul_eq_zsmul ℚ (z _)]
      exact congrArg (· • _) (hz (.inl ⟨i, j⟩)).symm)
  have a2 : differential_matrix_data D (b • Pi.single i 1 - a) := fun y hy => by
    have e0 : cast_vec_int_to_rat (b • Pi.single i 1 - a) = (1 - π) *ᵥ (b • Pi.single i 1) := by
      rw [sub_mulVec, one_mulVec, mulVec_smul, ← ha, ← pi_single_map_eq_comp (Int.castRingHom ℚ)]
      exact funext fun k => by simp [cast_vec_int_to_rat]
    have := (he.2 (int_to_rat_coe (cast_vec_int_to_rat (b • Pi.single i 1 - a)))).2 y hy
    rwa [show e *ᵥ _ = 0 by rw [e0, ← coe_matrix_vecMul_commute, mulVec_mulVec, show map_to_real_x (1 - π) = map_to_real_x 1 - map_to_real_x π from map_sub (map_int_poly_to_rat ℝ) _ _, coe_matrix_one, mul_sub,
      mul_one, h.term_soudpy, sub_self, zero_mulVec], sub_zero] at this
  refine Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 triangular_action_conditions.ne') ?_
  rw [← Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, abs_mul, abs_abs, ← abs_mul, abs_dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  generalize ((transpose_relation D.L ℤ).det * b).natAbs * M = N at *
  have w := boolean_component_weight.action_preserves_membership.mul hu
  have w_is_grade_zero := mul_nonsing_inv_cancel_left _ (map_int_to_rat (ZMod N) u) boolean_component_weight.1.1
  have w_of_EE_identity : ∀ j, (map_int_to_rat (ZMod N) v)⁻¹ * map_int_to_rat (ZMod N) u * map_int_to_rat (ZMod N) (γ i j).1 = map_int_to_rat (ZMod N) (γ i j).1 * ((map_int_to_rat (ZMod N) v)⁻¹ * map_int_to_rat (ZMod N) u) := fun j =>
    (norm_is_unit boolean_component_weight.1).mul_left_cancel (by
      obtain ⟨c, c1, c2⟩ := H ⟨i, j⟩
      rw [← mul_assoc, w_is_grade_zero, ← mul_assoc, c1, c2, mul_assoc, w_is_grade_zero])
  generalize (map_int_to_rat (ZMod N) v)⁻¹ * map_int_to_rat (ZMod N) u = x at *
  have w_of_WEx_identity : ad D.L (ZMod N) ((x - 1) *ᵥ (Int.castRingHom _ ∘ a)) = 0 := by
    rw [sub_mulVec, one_mulVec, ad_subtractive_simultaneous_diagonalization_lie, sub_eq_zero]
    refine (norm_is_unit w.1).mul_right_cancel ?_
    rw [← w.1.2, ← map_ad_map, a1, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_sub, map_one, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, w_of_EE_identity, mul_one, one_mul]
  have W_cubed_zero : (x - 1) *ᵥ (Int.castRingHom _ ∘ a) = b • (x - 1) *ᵥ Pi.single i 1 := by
    have := w.2 _ a2
    rw [show Int.castRingHom (ZMod N) ∘ (b • Pi.single i 1 - a) = b • Pi.single i 1 - Int.castRingHom _ ∘ a from by
      rw [← pi_single_map_eq_comp (Int.castRingHom (ZMod N))]; exact funext fun k => by simp, mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
    rw [← mulVec_smul, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, this]
  have W_Ex_zero_if_EE_eigen := congrArg (fun t => (map_int_to_rat (ZMod N) v *ᵥ (transpose_relation D.L (ZMod N)).adjugate *ᵥ t) l)
    (show transpose_relation D.L (ZMod N) *ᵥ (b • (x - 1) *ᵥ Pi.single i 1) = 0 from funext fun k => by
      rw [← single_one_dotProduct k (_ *ᵥ _), ad_trace_bilinear_form, ← W_cubed_zero, w_of_WEx_identity, mul_zero, trace_zero]; rfl)
  simp only [mulVec_zero] at W_Ex_zero_if_EE_eigen
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, mulVec_smul, mulVec_mulVec, mul_sub, w_is_grade_zero,
    mul_one, ← map_sub, mulVec_single_one, show transpose_relation D.L (ZMod N) = map_int_to_rat (ZMod N) (transpose_relation D.L ℤ) from rfl, ← RingHom.map_det] at W_Ex_zero_if_EE_eigen
  simpa [mul_assoc] using W_Ex_zero_if_EE_eigen

theorem algebraic_fixed_point (T : Set ℂ) (f : T.Finite) (h : ∀ z ∈ T, IsAlgebraic ℚ z) :
    ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ z ∈ T, σ z = z := by
  haveI := f.to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨ζ, hζ⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ T)
  refine ⟨ζ, (Algebra.IsAlgebraic.isAlgebraic ζ).algHom (IntermediateField.val _), fun τ hτ z hz => ?_⟩
  have f : ∀ z : IntermediateField.adjoin ℚ T, τ z = z := fun z => by
    have hz : z ∈ IntermediateField.adjoin ℚ {ζ} := hζ ▸ trivial
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact hτ
    | algebraMap q => simp
    | add x y _ _ hx hy => rw [IntermediateField.coe_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [IntermediateField.coe_mul, map_mul, hx, hy]
    | inv x _ hx => rw [IntermediateField.coe_inv, map_inv₀, hx]
  exact f ⟨z, IntermediateField.subset_adjoin _ _ hz⟩

end almost_complex_lattice_automorphic.galois_descent_framework.special_element_closure_congruence
