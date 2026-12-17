import Proofs.annihilator_pairing_span

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence
open Matrix Module almost_complex_lattice_automorphic.L

theorem pairing_algebra_map_compat (D : data_bundle_almost_complex_lattice_automorphic) (a b : vec_2 D.n ℚ) : fixed_subfield_def D (semiconj_map a) (semiconj_map b) = algebraMap ℚ local_data_structure_p_adic_valuation_galois_2 (fixed_subfield_def D a b) := by
  rw [fixed_subfield_def, fixed_subfield_def, char_poly_int_to_rat, rat_matrix_mul_vec_embedding]; exact ((algebraMap ℚ local_data_structure_p_adic_valuation_galois_2).map_dotProduct _ _).symm
theorem ad_map_linear_equiv (D : data_bundle_almost_complex_lattice_automorphic) (φ : local_data_structure_p_adic_valuation_galois_2 →ₗ[ℚ] ℚ) (y : vec_2 D.n local_data_structure_p_adic_valuation_galois_2) : ad D.L ℚ (φ ∘ y) = (ad D.L local_data_structure_p_adic_valuation_galois_2 y).map φ := by
  ext i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sum, smul_eq_mul, mul_comm _ (Int.cast _), ← zsmul_eq_mul,
    map_zsmul, Function.comp]
theorem rational_matrix_factorization_transfer_structure_congruence {m n : ℕ} {g : algebraic_structure_data_centralizer_adjoin_approximation m n local_data_structure_p_adic_valuation_galois_2} (h : ∀ x, ∃ b, g *ᵥ semiconj_map x = semiconj_map b) : ∃ β, g = mod_p_map β := by
  choose b e using fun j => h (cast_vec_int_to_rat (Pi.single j 1))
  simp only [embedding_single, mulVec_single_one] at e
  exact ⟨of fun i j => b j i, Matrix.ext fun i j => congrFun (e j) i⟩

theorem span_of_algebra_map_image : frobenius_lift_framework := fun D u u' w => by
  simp only [equiv_iff_gen_eq w.c, equiv_iff_gen_eq w.symm.c, equiv_iff_rational_matrix_eq w.c w.c]
  refine ⟨fun a a' h => ⟨by rw [← h, w.symm.inv_apply_2], fun c => by rw [map_smul, map_smul, mulVec_smul, h], fun b b' h' =>
    ⟨by rw [map_add, map_add, mulVec_add, h, h'], by rw [← rat_matrix_mul_vec_embedding, ← rat_matrix_mul_vec_embedding, ← ad_coe_int_to_rat, ← ad_coe_int_to_rat, w.h.commutator_x, h, h'],
      (algebraMap ℚ local_data_structure_p_adic_valuation_galois_2).injective (by rw [← pairing_algebra_map_compat, ← pairing_algebra_map_compat, ← h, ← h', w.k]), fun e => embedding_rat_injective (by rw [← h, ← h', e])⟩,
    fun U U' c p => dual_submodule_rational_iff.1 (h ▸ (equiv_iff_span_map w.c).1 c _ (dual_submodule_rational_iff.2 p)), by rw [← ad_coe_int_to_rat, ← ad_coe_int_to_rat, w.h, h], fun A e => ?_⟩,
    fun U U' h => equiv_of_gen_map w.c fun x p => ?_, fun a B h => ?_, fun α β Q h => ?_⟩
  · subst e
    obtain ⟨B, rfl⟩ := exists_integer_vector_from_rational_vector w.c h
    exact ⟨B, rfl, (limit_mul_eq_iff w.c).2 h⟩
  · obtain ⟨b, q, e⟩ := h x p
    exact e ▸ dual_submodule_rational_iff.2 q
  · obtain ⟨φ, p⟩ := exists_weight_one
    have e : ad D.L local_data_structure_p_adic_valuation_galois_2 (ad_mul_vec_swap_right u *ᵥ semiconj_map a) = mod_p_map B := by rw [w.h.ad_linear_expansion w.i, ad_coe_int_to_rat, h, mul_assoc, w.i, mul_one]
    have e' : B = ad D.L ℚ (φ ∘ (ad_mul_vec_swap_right u *ᵥ semiconj_map a)) := by rw [ad_map_linear_equiv, e]; exact Matrix.ext fun i j => (p _).symm
    exact ⟨_, inst_mem_setOf fun ψ => ad_L_injective_char_zero D.mem (by rw [ad_map_linear_equiv, ad_map_linear_equiv D ψ, ad_coe_int_to_rat, ← e', e]), e'⟩
  · induction Q using Polynomial.induction_on with
    | C c => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_smul, rat_matrix_det_one, mul_smul_comm, smul_mul_assoc,
        mul_one, one_mul]
    | add p q a b => simp only [map_add, mul_add, add_mul, a, b]
    | monomial j c a =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval β), Polynomial.aeval_X, Polynomial.aeval_X, rat_matrix_det_mul, rat_matrix_det_mul,
        ← mul_assoc, a, mul_assoc, h, mul_assoc]

theorem trace_divisibility_and_approximation : linear_map_compatibility_condition_transfer_structure_congruence_2 := fun D D' u u' v v' α w w' => by
  simp only [equiv_iff_gen_eq w.c, equiv_iff_gen_eq w'.c, equiv_iff_rational_matrix_eq w.c w'.c, equiv_on_submodule_iff w.c w'.c, equiv_iff_span_map w.c, equiv_iff_span_map w.symm.c]
  have t : ∀ U U' (β : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ), (∀ y ∈ sum_x_coords U, ad_mul_vec_swap_right v *ᵥ mod_p_map α *ᵥ y = mod_p_map β *ᵥ ad_mul_vec_swap_right u *ᵥ y) → (∀ y ∈ sum_x_coords U, ad_mul_vec_swap_right u *ᵥ y ∈ sum_x_coords U') →
      (∀ y ∈ sum_x_coords U', ad_mul_vec_swap_right u' *ᵥ y ∈ sum_x_coords U) → perm_agreeing_below v (U.map α.mulVecLin) (U'.map β.mulVecLin) ∧
        perm_agreeing_below v' (U'.map β.mulVecLin) (U.map α.mulVecLin) := fun U U' β h c c' => by
    refine ⟨equiv_of_gen_map w'.c ?_, equiv_of_gen_map w'.symm.c ?_⟩ <;> rintro _ ⟨x, p, rfl⟩ <;> rw [mulVecLin_apply, ← rat_matrix_mul_vec_embedding]
    · rw [h _ (dual_submodule_rational_iff.2 p)]; exact scalar_mul_maps_span (fun z q => Submodule.mem_map_of_mem (f := β.mulVecLin) q) (c _ (dual_submodule_rational_iff.2 p))
    · rw [← w.inv_apply_2 (semiconj_map x), ← h _ (c' _ (dual_submodule_rational_iff.2 p)), w'.symm.inv_apply_2]
      exact scalar_mul_maps_span (fun z q => Submodule.mem_map_of_mem (f := α.mulVecLin) q) (c' _ (dual_submodule_rational_iff.2 p))
  refine ⟨fun β h => ⟨?_, fun l x => matrix_cast_injective ?_⟩, fun U U' β h c => ⟨t U U' β h c, fun V i i' s => ?_⟩⟩
  · obtain ⟨a, b⟩ := t ⊤ ⊤ β (fun y _ => by rw [mulVec_mulVec, h, mulVec_mulVec]) (fun _ _ => dual_submodule_top_universal _) fun _ _ => dual_submodule_top_universal _
    rw [Submodule.map_top, Submodule.map_top] at a b
    exact le_antisymm (k D' v' v w'.symm _ _ b).1 (k D' v v' w' _ _ a).1
  · have e : mod_p_map β = ad_mul_vec_swap_right v * (mod_p_map α * ad_mul_vec_swap_right u') := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, w.i, Matrix.mul_one]
    have l' := of_commute_condition (L := D.L) (L' := D'.L) (g :=                 mod_p_map α) fun a => by rw [rat_matrix_mul_vec_embedding, ad_coe_int_to_rat, ad_coe_int_to_rat, ← rat_matrix_det_mul, ← rat_matrix_det_mul, l]
    rw [rat_matrix_det_mul, rat_matrix_det_mul, ← ad_coe_int_to_rat, ← ad_coe_int_to_rat, ← rat_matrix_mul_vec_embedding,           e, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      w.symm.h, ← Matrix.mul_assoc (mod_p_map α), l', Matrix.mul_assoc, ← Matrix.mul_assoc (ad_mul_vec_swap_right v), w'.h, Matrix.mul_assoc]
  · have c' := (conjugate_sandwich_eq_id w.i c (Nat.add_right_cancel ((Submodule.finrank_add_eq_of_isCompl i').trans
      (Submodule.finrank_add_eq_of_isCompl i).symm)).le).1
    have e : ∀ a ∈ U', (ad_mul_vec_swap_right v * mod_p_map α * ad_mul_vec_swap_right u') *ᵥ semiconj_map a = semiconj_map (β *ᵥ a) := fun a p => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (c' _ (dual_submodule_rational_iff.2 p)), w.inv_apply_2, rat_matrix_mul_vec_embedding]
    obtain ⟨β₁, f⟩ := rational_matrix_factorization_transfer_structure_congruence (g := ad_mul_vec_swap_right v * mod_p_map α * ad_mul_vec_swap_right u') fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (i'.sup_eq_top.ge (Submodule.mem_top (x := x)))
      obtain ⟨r, z, r'⟩ := s b q
      refine ⟨β *ᵥ a + z, ?_⟩
      rw [map_add, map_add, mulVec_add, e a p, ← r, ← mulVec_mulVec, w.symm.inv_apply_2, ← mulVec_mulVec, rat_matrix_mul_vec_embedding, r']
    exact ⟨β₁, by rw [← f, Matrix.mul_assoc, w.symm.i, Matrix.mul_one], fun a p => embedding_rat_injective (by rw [← rat_matrix_mul_vec_embedding, ← f, e a p])⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence
