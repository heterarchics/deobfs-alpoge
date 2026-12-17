import Proofs.dual_submodule_transfer

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Module almost_complex_lattice_automorphic.L
variable {D : data_bundle_almost_complex_lattice_automorphic} {U U' V W : nat_le_mul_class D.n} {u u' : ℕ → sq_matrix D.n ℤ}

theorem span_product_in_span (h : ∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ W) {y z : vec_2 D.n local_data_structure_p_adic_valuation_galois_2} (a : y ∈ sum_x_coords U) (b : z ∈ sum_x_coords V) :
    ad D.L local_data_structure_p_adic_valuation_galois_2 y *ᵥ z ∈ sum_x_coords W := by
  rw [ad_antisymmetric_simultaneous_diagonalization_lie]
  refine neg_mem (matrix_mul_span_mem (fun x c => ?_) y a)
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, ad_coe_int_to_rat]
  exact neg_mem (scalar_mul_maps_span (h x c) b)
theorem orthogonal_complement_char_transfer_structure_congruence {y : vec_2 D.n local_data_structure_p_adic_valuation_galois_2} : y ∈ sum_x_coords (D.exists_commute U) ↔ ∀ x ∈ sum_x_coords U, ad D.L local_data_structure_p_adic_valuation_galois_2 x *ᵥ y = 0 :=
  ⟨fun h _ a => dual_submodule_bot_trivial (span_product_in_span (fun x b _ c => mem_iff_ad_zero.1 c x b) a h),
    fun h φ => mem_iff_ad_zero.2 fun x a => scalar_mul_comp_linear_eq_zero (by rw [← ad_coe_int_to_rat]; exact h _ (dual_submodule_rational_iff.2 a)) φ⟩
def ad_injective_via_dot_product (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) : nat_le_mul_class D.n :=
  ⨅ x ∈ U, LinearMap.ker (replicateRow (Fin 1) (transpose_relation D.L ℚ *ᵥ x)).mulVecLin
theorem annihilator_membership_transfer_structure_congruence {z : vec_2 D.n ℚ} : z ∈ ad_injective_via_dot_product D U ↔ ∀ x ∈ U, fixed_subfield_def D z x = 0 := by
  simp only [ad_injective_via_dot_product, Submodule.mem_iInf, LinearMap.mem_ker, fixed_subfield_def, dotProduct_comm z]
  exact forall₂_congr fun _ _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
theorem linear_map_pairing_compat (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) (y : vec_2 D.n local_data_structure_p_adic_valuation_galois_2) (x : vec_2 D.n ℚ) : φ (fixed_subfield_def D y (semiconj_map x)) = fixed_subfield_def D (φ ∘ y) x := by
  rw [fixed_subfield_def, fixed_subfield_def, char_poly_int_to_rat, rat_matrix_mul_vec_embedding, dotProduct_comm, dotProduct_comm (φ ∘ y)]
  exact congrFun (linear_map_commutes_with_matrix φ (replicateRow (Fin 1) (transpose_relation D.L ℚ *ᵥ x)) y) 0
theorem double_annihilator_char {y : vec_2 D.n local_data_structure_p_adic_valuation_galois_2} : y ∈ sum_x_coords (ad_injective_via_dot_product D U) ↔ ∀ x ∈ sum_x_coords U, fixed_subfield_def D y x = 0 := by
  refine ⟨fun h x a => ?_, fun h φ => annihilator_membership_transfer_structure_congruence.2 fun x a => by rw [← linear_map_pairing_compat, h _ (dual_submodule_rational_iff.2 a), map_zero]⟩
  have := matrix_mul_span_mem (g := replicateRow (Fin 1) y * transpose_relation D.L local_data_structure_p_adic_valuation_galois_2) (W := ⊥) (fun z b => by
    rw [← mulVec_mulVec]
    exact funext fun _ => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      (linear_map_pairing_compat φ y z).trans (annihilator_membership_transfer_structure_congruence.1 (h φ) z b)) x a
  rw [← mulVec_mulVec] at this
  exact congrFun this 0
theorem integral_element_characterization {N : ℕ} {v : sq_matrix D.n ℤ} :
    D.projection_structure_step_filtration_projection U N v ↔ 0 < N ∧ ∀ x, map_int_to_rat v *ᵥ x ∈ U ∧ ((N : ℚ) • (1 : sq_matrix D.n ℚ) - map_int_to_rat v) *ᵥ x ∈ ad_injective_via_dot_product D U := by
  have e : ∀ a, ((N : ℚ) • (1 : sq_matrix D.n ℚ) - map_int_to_rat v) *ᵥ cast_vec_int_to_rat a = (N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat (v *ᵥ a) := fun a => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, embedding_mul_vec]
  refine and_congr_right fun _ => ⟨fun h x => le_of_gen_le (U := ⊤) (W := U.comap (map_int_to_rat v).mulVecLin ⊓
    (ad_injective_via_dot_product D U).comap ((N : ℚ) • (1 : sq_matrix D.n ℚ) - map_int_to_rat v).mulVecLin) (fun a _ => ⟨?_, ?_⟩) trivial, fun h a => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ U) (embedding_mul_vec v a)).mp (h a).1
  · exact (congrArg (· ∈ ad_injective_via_dot_product D U) (e a)).mpr (annihilator_membership_transfer_structure_congruence.2 (h a).2)
  · exact (congrArg (· ∈ U) (embedding_mul_vec v a)).mpr (h _).1
  · exact annihilator_membership_transfer_structure_congruence.1 (e a ▸ (h _).2)
theorem existence_of_v_under_D {N : ℕ} (h : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) : ∃ v, D.projection_structure_step_filtration_projection U N v := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  refine ⟨of fun i j => b j i, integral_element_characterization.2 ⟨h.1, fun x => ?_⟩⟩
  rw [pi_eq_sum_univ' x, mulVec_sum, mulVec_sum]
  refine ⟨sum_mem fun j _ => ?_, sum_mem fun j _ => ?_⟩ <;> rw [mulVec_smul] <;> refine Submodule.smul_mem _ _ ?_
  · rw [mulVec_single_one]; exact p j
  · refine (congrArg (· ∈ ad_injective_via_dot_product D U) (funext fun i => ?_)).mp (annihilator_membership_transfer_structure_congruence.2 (q j))
    by_cases e : i = j <;> simp [cast_vec_int_to_rat, e]
theorem infimum_is_bot {N : ℕ} {v : sq_matrix D.n ℤ} (h : D.projection_structure_step_filtration_projection U N v) : U ⊓ ad_injective_via_dot_product D U ≤ ⊥ := fun z ⟨a, b⟩ =>
  eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (funext fun i => by
    have e := annihilator_membership_transfer_structure_congruence.1 ((integral_element_characterization.1 h).2 (Pi.single i 1)).2 z a
    have e' := annihilator_membership_transfer_structure_congruence.1 b _ ((integral_element_characterization.1 h).2 (Pi.single i 1)).1
    rw [fixed_subfield_def, dot_product_symmetry] at e'
    rw [fixed_subfield_def, sub_mulVec, sub_dotProduct, e', sub_zero, smul_mulVec, one_mulVec, smul_dotProduct, single_dotProduct, one_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h.1.ne'))

theorem k : K := fun D u u' w U U' h => by
  have g := (equiv_iff_span_map w.c).1 h
  refine ⟨unit_submodule_dim_le w.i g, fun V V' h' => ?_, equiv_of_gen_map w.c fun x a => ?_, (equiv_iff_span_map w.symm.c).2 fun y a => orthogonal_complement_char_transfer_structure_congruence.2 fun x b => ?_,
    fun r => ?_⟩
  · have g' := (equiv_iff_span_map w.c).1 h'
    refine ⟨(equiv_iff_span_map w.c).2 fun y a => dual_submodule_inter (g y (dual_submodule_monotone_transfer_structure_congruence inf_le_left a)) (g' y (dual_submodule_monotone_transfer_structure_congruence inf_le_right a)),
      equiv_of_gen_map w.c fun x a => ?_⟩
    obtain ⟨b, p, c, q, rfl⟩ := Submodule.mem_sup.1 a
    rw [map_add, mulVec_add]
    exact add_mem (dual_submodule_monotone_transfer_structure_congruence le_sup_left (g _ (dual_submodule_rational_iff.2 p))) (dual_submodule_monotone_transfer_structure_congruence le_sup_right (g' _ (dual_submodule_rational_iff.2 q)))
  · refine (Submodule.span_le (p := (((sum_x_coords (D.shift_deriv U')).comap (ad_mul_vec_swap_right u).mulVecLin).restrictScalars ℚ).comap semiconj_map)).2 ?_ a
    rintro _ ⟨b, p, c, q, rfl⟩
    show ad_mul_vec_swap_right u *ᵥ semiconj_map _ ∈ sum_x_coords _
    rw [← rat_matrix_mul_vec_embedding, ← ad_coe_int_to_rat, w.h.commutator_x]
    refine span_product_in_span (fun x a x' b => ?_) (g _ (dual_submodule_rational_iff.2 p)) (g _ (dual_submodule_rational_iff.2 q))
    exact Submodule.subset_span ⟨x, a, x', b, rfl⟩
  · rw [← w.symm.inv_apply_2 x, ← w.symm.h.commutator_x, orthogonal_complement_char_transfer_structure_congruence.1 a _ (g x b), mulVec_zero]
  have g' := (conjugate_sandwich_eq_id w.i g r).1
  refine ⟨(equiv_iff_span_map w.symm.c).2 g', fun N v N' p d => ?_⟩
  obtain ⟨t, q⟩ := existence_of_v_under_D d
  obtain ⟨transform_neg_I_smul_composition, p⟩ := integral_element_characterization.1 p
  obtain ⟨h_not_dvd, q'⟩ := integral_element_characterization.1 q
  have z : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_not_dvd.ne'
  have s : ∀ x, ((N / N' : ℚ) • map_int_to_rat t) *ᵥ x ∈ U' ∧ ((N : ℚ) • (1 : sq_matrix D.n ℚ) - (N / N' : ℚ) • map_int_to_rat t) *ᵥ x ∈ ad_injective_via_dot_product D U' := fun x => by
    rw [show (N : ℚ) • (1 : sq_matrix D.n ℚ) = (N / N' : ℚ) • (N' : ℚ) • 1 by rw [smul_smul, div_mul_cancel₀ _ z], ← smul_sub,
      smul_mulVec, smul_mulVec]
    exact ⟨U'.smul_mem _ (q' x).1, Submodule.smul_mem _ _ (q' x).2⟩
  have e : ad_mul_vec_swap_right (fun M => u M * v * u' M) = mod_p_map ((N / N' : ℚ) • map_int_to_rat t) := mulVec_injective (funext fun y => by
    rw [approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero]
    refine dual_submodule_bot_trivial (dual_submodule_monotone_transfer_structure_congruence (infimum_is_bot q) (dual_submodule_inter (sub_mem (g _ (scalar_mul_maps_span (fun x _ => (p x).1) (dual_submodule_top_universal _)))
      (scalar_mul_maps_span (fun x _ => (s x).1) (dual_submodule_top_universal _))) ?_))
    have a := sub_mem (scalar_mul_maps_span (fun x _ => (s x).2) (dual_submodule_top_universal y)) (double_annihilator_char.2 fun x b => (congrArg _ (w.inv_apply_2 x).symm).trans
      ((w.k _ _).trans (double_annihilator_char.1 (scalar_mul_maps_span (fun x _ => (p x).2) (dual_submodule_top_universal (ad_mul_vec_swap_right u' *ᵥ y))) _ (g' x b))))
    rwa [map_sub, map_sub, map_smul, rat_matrix_det_one, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      mulVec_sub, mulVec_smul, w.inv_apply_2, sub_sub_sub_cancel_left] at a)
  obtain ⟨v', ev⟩ := integral_lift_via_coprime_denominator ((w.c.mul (.const v)).mul w.symm.c) e
  refine ⟨v', integral_element_characterization.2 ⟨transform_neg_I_smul_composition, ev ▸ s⟩, (equiv_int_iff_matrix_eq w.c w.c).2 ?_⟩
  rw [← ev, ← e, approx_to_adic_matrix_mul, approx_to_adic_matrix_mul, of_real_implies_complex, mul_assoc, w.symm.i, mul_one]

end almost_complex_lattice_automorphic.transfer_structure_congruence
