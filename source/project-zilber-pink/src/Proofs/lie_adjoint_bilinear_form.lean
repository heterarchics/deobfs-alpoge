import Mathlib
import Proofs.adic_embedding_rigidity
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Matrix
open _root_.almost_complex_lattice_automorphic.Lie (commutator_x)

section
variable {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R]

theorem ad_additive_lie_adjoint_and_bilinear_forms (x x' : vec_2 n R) : ad L R (x + x') = ad L R x + ad L R x' := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_scalar_mul_lie_adjoint_and_bilinear_forms (a : R) (x : vec_2 n R) : ad L R (a • x) = a • ad L R x := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem ad_apply_eq_sum (x : vec_2 n R) (k j : Fin n) : ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem commutator_structure_constants (i j : Fin n) : (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
    (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
    ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

theorem ad_mul_expansion_lie_adjoint_and_bilinear_forms (x x' : vec_2 n R) : ad L R x * ad L R x' =
    ∑ i, ∑ j, (x i * x' j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
  unfold ad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

theorem ad_of_ad_mul_vec (x x' : vec_2 n R) : ad L R (ad L R x *ᵥ x') = ad L R x * ad L R x' - ad L R x' * ad L R x := by
  have e2 : ad L R x' * ad L R x = ∑ i, ∑ j, (x i * x' j) • ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    rw [ad_mul_expansion_lie_adjoint_and_bilinear_forms, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x' j)]
  have boolean_component_weight : ∀ k, (ad L R x *ᵥ x') k = ∑ i, ∑ j, x i * x' j * (L.c i k j : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, ad_apply_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [ad_mul_expansion_lie_adjoint_and_bilinear_forms, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, commutator_structure_constants, Finset.smul_sum, smul_smul]
  have hd : ∀ v : vec_2 n R, ad L R v = ∑ k, v k • (L.c k).map (Int.cast : ℤ → R) := fun v => rfl
  rw [hd (ad L R x *ᵥ x')]
  simp only [boolean_component_weight, Finset.sum_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem bilinear_form_trace_identity_lie_adjoint_and_bilinear_forms (x x' : vec_2 n R) : x ⬝ᵥ transpose_relation L R *ᵥ x' = (ad L R x * ad L R x').trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    simp [Matrix.trace, Matrix.mul_apply]
  rw [ad_mul_expansion_lie_adjoint_and_bilinear_forms]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  simp only [transpose_relation, Matrix.of_apply]
  ring

theorem bilinear_form_symmetric_lie_adjoint_and_bilinear_forms (x x' : vec_2 n R) : x ⬝ᵥ transpose_relation L R *ᵥ x' = x' ⬝ᵥ transpose_relation L R *ᵥ x := by
  rw [bilinear_form_trace_identity_lie_adjoint_and_bilinear_forms, bilinear_form_trace_identity_lie_adjoint_and_bilinear_forms, Matrix.trace_mul_comm]

theorem bilinear_form_ad_joint (x b c : vec_2 n R) : x ⬝ᵥ transpose_relation L R *ᵥ (ad L R b *ᵥ c) = (ad L R x *ᵥ b) ⬝ᵥ transpose_relation L R *ᵥ c := by
  rw [bilinear_form_trace_identity_lie_adjoint_and_bilinear_forms, bilinear_form_trace_identity_lie_adjoint_and_bilinear_forms, ad_of_ad_mul_vec, ad_of_ad_mul_vec]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (ad L R x) (ad L R c) (ad L R b)]
end

theorem bilinear_form_additive_lie_adjoint_and_bilinear_forms {n : ℕ} (L' : structure_alt_jac n) (v x x' : vec_2 n ℚ) : v ⬝ᵥ transpose_relation L' ℚ *ᵥ (x + x') = v ⬝ᵥ transpose_relation L' ℚ *ᵥ x + v ⬝ᵥ transpose_relation L' ℚ *ᵥ x' := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem map_to_rat_linear {n : ℕ} (p q r : ℤ) (bound_iterated k_leq_R_bound card_le_two_pow_T : vec_2 n ℤ) :
    cast_vec_int_to_rat (p • bound_iterated + q • k_leq_R_bound + r • card_le_two_pow_T) = (p : ℚ) • cast_vec_int_to_rat bound_iterated + (q : ℚ) • cast_vec_int_to_rat k_leq_R_bound + (r : ℚ) • cast_vec_int_to_rat card_le_two_pow_T := by
  ext i
  simp [cast_vec_int_to_rat]

theorem dim_product_orthogonal_subspaces (D : data_bundle_almost_complex_lattice_automorphic) (Z E U : nat_le_mul_class D.n) (N N' N'' : ℕ)
    (one_le_I_one : ∀ a ∈ Z, ∀ b ∈ E, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0) (one_le_two_pow_nat : ∀ a ∈ Z, ∀ b ∈ U, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0)
    (positive_definite_preserved_by : ∀ a ∈ E, ∀ b ∈ U, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0)
    (one_point_weighted_sum_probabilistic_independence_bounds : D.valuation_divisibility_property_bounded_integer_matrix_constructions Z N) (hE : D.valuation_divisibility_property_bounded_integer_matrix_constructions E N') (hU : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N'') : D.valuation_divisibility_property_bounded_integer_matrix_constructions (Z ⊔ E ⊔ U) (N * N' * N'') := by
  obtain ⟨p1, f1⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨p2, f2⟩ := hE
  obtain ⟨two_pow_le_ack_three, l_fixes_vector_c⟩ := hU
  have s1 : ∀ a ∈ E, ∀ b ∈ Z, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [bilinear_form_symmetric_lie_adjoint_and_bilinear_forms]; exact one_le_I_one b hb a ha
  have s2 : ∀ a ∈ U, ∀ b ∈ Z, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [bilinear_form_symmetric_lie_adjoint_and_bilinear_forms]; exact one_le_two_pow_nat b hb a ha
  have cancellation_mod_three : ∀ a ∈ U, ∀ b ∈ E, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [bilinear_form_symmetric_lie_adjoint_and_bilinear_forms]; exact positive_definite_preserved_by b hb a ha
  refine ⟨Nat.mul_pos (Nat.mul_pos p1 p2) two_pow_le_ack_three, fun a => ?_⟩
  obtain ⟨bound_iterated, m1, matrix_right_inverse⟩ := f1 a
  obtain ⟨k_leq_R_bound, double_poly_map, matrix_left_inverse⟩ := f2 a
  obtain ⟨card_le_two_pow_T, ad_J_is_idempotent_cubed, unit_shift_lemma⟩ := l_fixes_vector_c a
  refine ⟨((N' * N'' : ℕ) : ℤ) • bound_iterated + ((N * N'' : ℕ) : ℤ) • k_leq_R_bound + ((N * N' : ℕ) : ℤ) • card_le_two_pow_T, ?_, ?_⟩
  · rw [map_to_rat_linear]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left m1)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right double_poly_map))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right ad_J_is_idempotent_cubed))
  · intro x hx
    obtain ⟨y, hy, exp_to_GL, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨xz, hxz, idempotent_commutes_with_ad, hxe, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_to_rat_linear, bilinear_form_additive_lie_adjoint_and_bilinear_forms, bilinear_form_additive_lie_adjoint_and_bilinear_forms]
    have hz : (((N * N' * N'' : ℕ) : ℚ) • cast_vec_int_to_rat a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat bound_iterated + (((N * N'' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat k_leq_R_bound +
        (((N * N' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat card_le_two_pow_T)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ xz = 0 := by
      have h1 := matrix_right_inverse xz hxz
      have h2 := s1 _ double_poly_map _ hxz
      have h3 := s2 _ ad_J_is_idempotent_cubed _ hxz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N' : ℚ) * N'') * h1
    have he : (((N * N' * N'' : ℕ) : ℚ) • cast_vec_int_to_rat a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat bound_iterated + (((N * N'' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat k_leq_R_bound +
        (((N * N' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat card_le_two_pow_T)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ idempotent_commutes_with_ad = 0 := by
      have h1 := matrix_left_inverse idempotent_commutes_with_ad hxe
      have h2 := one_le_I_one _ m1 _ hxe
      have h3 := cancellation_mod_three _ ad_J_is_idempotent_cubed _ hxe
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N'') * h1
    have hu : (((N * N' * N'' : ℕ) : ℚ) • cast_vec_int_to_rat a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat bound_iterated + (((N * N'' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat k_leq_R_bound +
        (((N * N' : ℕ) : ℤ) : ℚ) • cast_vec_int_to_rat card_le_two_pow_T)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ exp_to_GL = 0 := by
      have h1 := unit_shift_lemma exp_to_GL hxu
      have h2 := one_le_two_pow_nat _ m1 _ hxu
      have h3 := positive_definite_preserved_by _ double_poly_map _ hxu
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N') * h1
    rw [hz, he, hu, add_zero, add_zero]

section
variable {n : ℕ}

def rat_to_real_linear_map_lie_adjoint_and_bilinear_forms (n : ℕ) : vec_2 n ℚ →ₗ[ℚ] vec_2 n ℝ where
  toFun := int_to_rat_coe
  map_add' x x' := by ext i; simp [int_to_rat_coe]
  map_smul' a x := by ext i; simp [int_to_rat_coe, Rat.smul_def]

theorem rat_to_real_map_apply (x : vec_2 n ℚ) : rat_to_real_linear_map_lie_adjoint_and_bilinear_forms n x = int_to_rat_coe x := rfl

theorem rat_to_real_as_algebra_map (x : vec_2 n ℚ) : int_to_rat_coe x = algebraMap ℚ ℝ ∘ x := by
  funext i
  simp [int_to_rat_coe]

theorem span_rational_to_real (s : Set (vec_2 n ℚ)) : real_span_lie (Submodule.span ℚ s) = Submodule.span ℝ (int_to_rat_coe '' s) := by
  unfold real_span_lie
  have h1 : (int_to_rat_coe '' (Submodule.span ℚ s : Set (vec_2 n ℚ))) = ((Submodule.span ℚ (rat_to_real_linear_map_lie_adjoint_and_bilinear_forms n '' s) : Submodule ℚ (vec_2 n ℝ)) : Set (vec_2 n ℝ)) := by
    rw [← Submodule.map_span]
    rfl
  rw [h1, Submodule.span_span_of_tower]
  try rfl

theorem finrank_preserved_under_extension (W : nat_le_mul_class n) : Module.finrank ℝ (real_span_lie W) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  let v : Fin (Module.finrank ℚ W) → vec_2 n ℚ := fun i => (b i : vec_2 n ℚ)
  have boolean_component_weight : LinearIndependent ℚ v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) := linearIndependent_algebraMap_comp_iff.mpr boolean_component_weight
  have hW : Submodule.span ℚ (Set.range v) = W := by
    have : Set.range v = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hr : real_span_lie W = Submodule.span ℝ (Set.range fun i => algebraMap ℚ ℝ ∘ v i) := by
    conv_lhs => rw [← hW]
    rw [span_rational_to_real, ← Set.range_comp]
    congr 1
  rw [hr, finrank_span_eq_card hv', Fintype.card_fin]

theorem extension_preserves_submodule_order {A B : nat_le_mul_class n} (h : A ≤ B) : real_span_lie A ≤ real_span_lie B :=
  Submodule.span_mono (Set.image_mono h)

theorem map_preserves_sup_lie_adjoint_and_bilinear_forms (A B : nat_le_mul_class n) : real_span_lie (A ⊔ B) = real_span_lie A ⊔ real_span_lie B := by
  refine le_antisymm ?_ (sup_le (extension_preserves_submodule_order le_sup_left) (extension_preserves_submodule_order le_sup_right))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [← rat_to_real_map_apply, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem map_preserves_inf_lie_adjoint_and_bilinear_forms (A B : nat_le_mul_class n) : real_span_lie (A ⊓ B) = real_span_lie A ⊓ real_span_lie B := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (extension_preserves_submodule_order inf_le_left) (extension_preserves_submodule_order inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (real_span_lie A) (real_span_lie B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← map_preserves_sup_lie_adjoint_and_bilinear_forms, finrank_preserved_under_extension, finrank_preserved_under_extension, finrank_preserved_under_extension] at h1
  rw [finrank_preserved_under_extension]
  omega

theorem map_preserves_top_lie_adjoint_and_bilinear_forms : real_span_lie (⊤ : nat_le_mul_class n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_preserved_under_extension, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
end

theorem subset_and_membership (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : D.Sub (D.minimal_sub_object y) ∧ y ∈ real_span_lie (D.minimal_sub_object y) := by
  let S : Set (nat_le_mul_class D.n) := {U | D.Sub U ∧ y ∈ real_span_lie U}
  have top : (⊤ : nat_le_mul_class D.n) ∈ S := ⟨fun _ _ _ _ => Submodule.mem_top, by rw [map_preserves_top_lie_adjoint_and_bilinear_forms]; exact Submodule.mem_top⟩
  obtain ⟨U₀, h0, exists_orthogonal_nilpotent_element⟩ := (wellFounded_lt (α := nat_le_mul_class D.n)).has_min S ⟨⊤, top⟩
  have key : ∀ U ∈ S, U₀ ≤ U := by
    intro U hU
    have hi : U₀ ⊓ U ∈ S := ⟨fun x hx x' hx' => ⟨h0.1 x hx.1 x' hx'.1, hU.1 x hx.2 x' hx'.2⟩,
      by rw [map_preserves_inf_lie_adjoint_and_bilinear_forms]; exact ⟨h0.2, hU.2⟩⟩
    have : ¬ U₀ ⊓ U < U₀ := exists_orthogonal_nilpotent_element _ hi
    have e : U₀ ⊓ U = U₀ := by
      by_contra kernel_nonzero
      exact this (lt_of_le_of_ne inf_le_left kernel_nonzero)
    rw [← e]
    exact inf_le_right
  have hm : D.minimal_sub_object y = U₀ := le_antisymm (sInf_le h0) (le_sInf key)
  rw [hm]
  exact h0

section
variable {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R]

theorem ad_antisymmetry_lie_adjoint_and_bilinear_forms (x x' : vec_2 n R) : ad L R x *ᵥ x' = -(ad L R x' *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_apply_eq_sum, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]
  push_cast
  ring
end

theorem ad_commutes_with_rational_embedding {n : ℕ} (L : structure_alt_jac n) (x x' : vec_2 n ℚ) :
    ad L ℂ (unit_conjugate (int_to_rat_coe x)) *ᵥ unit_conjugate (int_to_rat_coe x') = unit_conjugate (int_to_rat_coe (ad L ℚ x *ᵥ x')) := by
  ext k
  simp only [unit_conjugate, int_to_rat_coe, Matrix.mulVec, dotProduct, ad_apply_eq_sum]
  push_cast
  rfl

theorem rational_embedding_injective {n : ℕ} {x : vec_2 n ℚ} (h : unit_conjugate (int_to_rat_coe x) = 0) : x = 0 := by
  ext i
  have := congrFun h i
  simpa [unit_conjugate, int_to_rat_coe] using this

theorem orthogonal_complement_char_lie_adjoint_and_bilinear_forms {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} {z : vec_2 D.n ℚ} : z ∈ D.exists_commute U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  unfold data_bundle_almost_complex_lattice_automorphic.exists_commute
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem e_b_pairing_vanishes (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (e b : vec_2 D.n ℚ) (he : e ∈ D.exists_commute U) (hb : b ∈ D.shift_deriv U) :
    e ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 := by
  unfold data_bundle_almost_complex_lattice_automorphic.shift_deriv at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    rw [bilinear_form_ad_joint, ad_antisymmetry_lie_adjoint_and_bilinear_forms, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp he x hx, neg_zero]
    simp
  | zero => simp
  | add u v _ _ hu boolean_component_weight => rw [bilinear_form_additive_lie_adjoint_and_bilinear_forms, hu, boolean_component_weight, add_zero]
  | smul a u _ hu => rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]

theorem isotropic_complement_trivial_intersection (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (hU : splits_at_roots D.L (cons_bit U)) : U ⊓ D.exists_commute U = ⊥ := by
  have hz : ∀ a ∈ cons_bit U, ∀ b ∈ cons_bit (U ⊓ D.exists_commute U), commutator_x D.L ℂ a b = 0 := by
    intro a ha b hb
    unfold cons_bit at hb
    induction hb using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      unfold cons_bit at ha
      induction ha using Submodule.span_induction with
      | mem v boolean_component_weight =>
        obtain ⟨v, boolean_component_weight, rfl⟩ := boolean_component_weight
        show ad D.L ℂ _ *ᵥ _ = 0
        rw [ad_commutes_with_rational_embedding, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp hw.2 v boolean_component_weight]
        ext i
        simp [unit_conjugate, int_to_rat_coe]
      | zero => show ad D.L ℂ 0 *ᵥ _ = 0; simp [ad]
      | add u v _ _ hu boolean_component_weight =>
        show ad D.L ℂ (u + v) *ᵥ _ = 0
        rw [ad_additive_lie_adjoint_and_bilinear_forms, Matrix.add_mulVec]
        exact (congrArg₂ (· + ·) hu boolean_component_weight).trans (add_zero 0)
      | smul a u _ hu =>
        show ad D.L ℂ (a • u) *ᵥ _ = 0
        rw [ad_scalar_mul_lie_adjoint_and_bilinear_forms, Matrix.smul_mulVec]
        exact (congrArg _ hu).trans (smul_zero a)
    | zero => show ad D.L ℂ a *ᵥ 0 = 0; simp
    | add u v _ _ hu boolean_component_weight =>
      show ad D.L ℂ a *ᵥ (u + v) = 0
      rw [Matrix.mulVec_add]
      exact (congrArg₂ (· + ·) hu boolean_component_weight).trans (add_zero 0)
    | smul c u _ hu =>
      show ad D.L ℂ a *ᵥ (c • u) = 0
      rw [Matrix.mulVec_smul]
      exact (congrArg _ hu).trans (smul_zero c)
  have hle : cons_bit (U ⊓ D.exists_commute U) ≤ cons_bit U := Submodule.span_mono (Set.image_mono inf_le_left)
  have hI := hU.2 (cons_bit (U ⊓ D.exists_commute U)) hle (fun a ha b hb => by rw [hz a ha b hb]; exact Submodule.zero_mem _)
    (fun a ha b hb => hz a (hle ha) b hb)
  rw [eq_bot_iff]
  intro w hw
  have : unit_conjugate (int_to_rat_coe w) ∈ cons_bit (U ⊓ D.exists_commute U) := Submodule.subset_span ⟨w, hw, rfl⟩
  rw [hI] at this
  exact (Submodule.mem_bot ℚ).mpr (rational_embedding_injective ((Submodule.mem_bot ℂ).mp this))

theorem decomposition_bound (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (𝔢 U : nat_le_mul_class D.n) (hm' : D.minimal_sub_object y = twist_unit y ⊔ (𝔢 ⊔ U)) (h_sub_3 : D.Sub 𝔢)
    (hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0) : D.shift_deriv (D.minimal_sub_object y) ≤ 𝔢 ⊔ D.shift_deriv U := by
  have hW : 𝔢 ⊔ U ≤ D.minimal_sub_object y := by rw [hm']; exact le_sup_right
  have coeff_complex_height_bound : ∀ z ∈ twist_unit y, ∀ w ∈ D.minimal_sub_object y, ad D.L ℚ w *ᵥ z = 0 := fun z hz w hw =>
    orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp (Submodule.mem_inf.mp (show z ∈ D.minimal_sub_object y ⊓ D.exists_commute (D.minimal_sub_object y) from hz)).2 w hw
  have hB : ∀ w ∈ 𝔢 ⊔ U, ∀ w' ∈ 𝔢 ⊔ U, ad D.L ℚ w *ᵥ w' ∈ 𝔢 ⊔ D.shift_deriv U := by
    intro w hw w' hw'
    obtain ⟨e, he, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨e', coroot_commutes_with_other_e, u', hu', rfl⟩ := Submodule.mem_sup.mp hw'
    have h1 : ad D.L ℚ e *ᵥ u' = 0 := (hc e he u' hu').1
    have h2 : ad D.L ℚ u *ᵥ e' = 0 := (hc e' coroot_commutes_with_other_e u hu).2
    rw [ad_additive_lie_adjoint_and_bilinear_forms, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero, zero_add]
    exact Submodule.add_mem_sup (h_sub_3 e he e' coroot_commutes_with_other_e) (by unfold data_bundle_almost_complex_lattice_automorphic.shift_deriv; exact Submodule.subset_span ⟨u, hu, u', hu', rfl⟩)
  refine (Submodule.span_le.mpr ?_ : D.shift_deriv (D.minimal_sub_object y) ≤ _)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  rw [hm'] at hx hx'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z', hz', w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
  have a1 : ad D.L ℚ z *ᵥ (z' + w') = 0 := by
    rw [ad_antisymmetry_lie_adjoint_and_bilinear_forms, coeff_complex_height_bound z hz _ (by rw [hm']; exact Submodule.add_mem_sup hz' hw'), neg_zero]
  have a2 : ad D.L ℚ w *ᵥ z' = 0 := coeff_complex_height_bound z' hz' w (hW hw)
  rw [ad_additive_lie_adjoint_and_bilinear_forms, Matrix.add_mulVec, a1, zero_add, Matrix.mulVec_add, a2, zero_add]
  exact hB w hw w' hw'

theorem main_filtration_bound_lie_adjoint_and_bilinear_forms (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) (hr : D.minimal_sub_object y = twist_unit y ⊔ D.shift_deriv (D.minimal_sub_object y)) (𝔢 U : nat_le_mul_class D.n)
    (hd : structure_block_decomposition y U 𝔢) (hU : splits_at_roots D.L (cons_bit U)) (N N' N'' : ℕ) (h1 : D.valuation_divisibility_property_bounded_integer_matrix_constructions (twist_unit y) N) (h2 : D.valuation_divisibility_property_bounded_integer_matrix_constructions 𝔢 N')
    (h3 : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N'') : D.bound_predicate y (N * N' * N'') := by
  obtain ⟨hsub, hrs⟩ := subset_and_membership D y
  obtain ⟨hex, htU, hsum, center_eq_comap, -⟩ := hd
  obtain ⟨⟨⟨-, h_sub_3, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, term_zzvrwb, -⟩, -⟩ := htU
  have hm' : D.minimal_sub_object y = twist_unit y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have coeff_complex_height_bound : ∀ z ∈ twist_unit y, z ∈ D.exists_commute (D.minimal_sub_object y) := fun z hz =>
    (Submodule.mem_inf.mp (show z ∈ D.minimal_sub_object y ⊓ D.exists_commute (D.minimal_sub_object y) from hz)).2
  have he : 𝔢 ≤ D.shift_deriv (D.minimal_sub_object y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.shift_deriv (D.minimal_sub_object y) := by rw [← hsum]; exact le_sup_right
  have one_le_I_one : ∀ a ∈ twist_unit y, ∀ b ∈ 𝔢, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    e_b_pairing_vanishes D (D.minimal_sub_object y) a b (coeff_complex_height_bound a ha) (he hb)
  have one_le_two_pow_nat : ∀ a ∈ twist_unit y, ∀ b ∈ U, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    e_b_pairing_vanishes D (D.minimal_sub_object y) a b (coeff_complex_height_bound a ha) (hu hb)
  have hbot := isotropic_complement_trivial_intersection D U hU
  have hdU : D.shift_deriv U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact term_zzvrwb x hx x' hx')
  have positive_definite_preserved_by : ∀ a ∈ 𝔢, ∀ b ∈ U, a ⬝ᵥ transpose_relation D.L ℚ *ᵥ b = 0 := by
    intro a ha b hb
    have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨by rw [ad_antisymmetry_lie_adjoint_and_bilinear_forms, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp (center_eq_comap ha) b hb, neg_zero], orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp (center_eq_comap ha) b hb⟩
    have hb1 : b ∈ 𝔢 ⊔ D.shift_deriv U := decomposition_bound D y 𝔢 U hm' h_sub_3 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by
      have := Submodule.sub_mem U hb (hdU hq)
      simpa using this
    have hp0 : p = 0 := by
      have : p ∈ U ⊓ D.exists_commute U := Submodule.mem_inf.mpr ⟨hpU, center_eq_comap hp⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℚ).mp this
    rw [hp0, zero_add]
    exact e_b_pairing_vanishes D U a q (center_eq_comap ha) hq
  refine ⟨D.minimal_sub_object y, ⟨hy, hsub, hrs⟩, fun x hx x' hx' => hsub x hx x' hx', ?_⟩
  rw [show D.minimal_sub_object y = twist_unit y ⊔ 𝔢 ⊔ U by rw [sup_assoc]; exact hm']
  exact dim_product_orthogonal_subspaces D _ _ _ N N' N'' one_le_I_one one_le_two_pow_nat positive_definite_preserved_by h1 h2 h3

def h_decomposition_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, D.minimal_sub_object y = twist_unit y ⊔ D.shift_deriv (D.minimal_sub_object y)
def h_span_condition : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∃ c : ℕ, ∀ y ∈ D.X,
  cons_bit (twist_unit y) ≤ Submodule.span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)}
def h_decomposition_exists : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∃ 𝔢 U, structure_block_decomposition (D := D) y U 𝔢
def h_components_isotropic : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∀ 𝔢 U, structure_block_decomposition (D := D) y U 𝔢 → splits_at_roots D.L (cons_bit 𝔢) ∧ splits_at_roots D.L (cons_bit U)

theorem dirichlet_series_approximation_from_decomposition_chain : h_decomposition_property → h_span_condition → h_decomposition_exists → h_components_isotropic → domain_structural_conditions := by
  intro hr hz he hk D
  obtain ⟨c, hc⟩ := hz D
  exact ⟨c, fun y hy => ⟨he D y hy, hr D y hy, hc y hy, fun 𝔢 U hd => ⟨(hk D y hy 𝔢 U hd).1,
    (hk D y hy 𝔢 U hd).2, fun N N' N'' h1 h2 h3 =>
      main_filtration_bound_lie_adjoint_and_bilinear_forms D y hy (hr D y hy) 𝔢 U hd (hk D y hy 𝔢 U hd).2 N N' N'' h1 h2 h3⟩⟩⟩

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem dot_product_coe_commute (u v : vec_2 n ℚ) : int_to_rat_coe u ⬝ᵥ transpose_relation L ℝ *ᵥ int_to_rat_coe v = ((u ⬝ᵥ transpose_relation L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp only [int_to_rat_coe, transpose_relation, dotProduct, Matrix.mulVec, Matrix.of_apply]
  push_cast
  rfl

theorem ad_coe_commute_lie_adjoint_and_bilinear_forms (x x' : vec_2 n ℚ) : ad L ℝ (int_to_rat_coe x) *ᵥ int_to_rat_coe x' = int_to_rat_coe (ad L ℚ x *ᵥ x') := by
  ext k
  simp only [int_to_rat_coe, Matrix.mulVec, dotProduct, ad_apply_eq_sum]
  push_cast
  rfl

theorem ad_product_in_submodule (V W : nat_le_mul_class n) (T : Submodule ℝ (vec_2 n ℝ)) (h : ∀ x ∈ V, ∀ x' ∈ W, int_to_rat_coe (ad L ℚ x *ᵥ x') ∈ T) :
    ∀ a ∈ real_span_lie V, ∀ b ∈ real_span_lie W, ad L ℝ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold real_span_lie at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold real_span_lie at ha
    induction ha using Submodule.span_induction with
    | mem v boolean_component_weight =>
      obtain ⟨v, boolean_component_weight, rfl⟩ := boolean_component_weight
      rw [ad_coe_commute_lie_adjoint_and_bilinear_forms]
      exact h v boolean_component_weight w hw
    | zero => rw [show ad L ℝ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu boolean_component_weight => rw [ad_additive_lie_adjoint_and_bilinear_forms, Matrix.add_mulVec]; exact T.add_mem hu boolean_component_weight
    | smul c u _ hu => rw [ad_scalar_mul_lie_adjoint_and_bilinear_forms, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu boolean_component_weight => rw [Matrix.mulVec_add]; exact T.add_mem hu boolean_component_weight
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem ad_levi_identity (y a b : vec_2 n ℝ) : ad L ℝ y *ᵥ (ad L ℝ a *ᵥ b) =
    ad L ℝ a *ᵥ (ad L ℝ y *ᵥ b) + ad L ℝ (ad L ℝ y *ᵥ a) *ᵥ b := by
  rw [ad_of_ad_mul_vec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel
end

theorem orthogonal_element_is_zero (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) (V : nat_le_mul_class D.n)
    (hV : ∀ x ∈ real_span_lie V, ad D.L ℝ y *ᵥ x ∈ real_span_lie V) (u : vec_2 D.n ℚ) (hu : u ∈ V)
    (h0 : ∀ v ∈ V, u ⬝ᵥ transpose_relation D.L ℚ *ᵥ v = 0) : u = 0 := by
  have hP : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hpd⟩ := hP
  have h_linear_map : ∀ w ∈ real_span_lie V, int_to_rat_coe u ⬝ᵥ transpose_relation D.L ℝ *ᵥ w = 0 := by
    intro w hw
    unfold real_span_lie at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, boolean_component_weight, rfl⟩ := hw
      rw [dot_product_coe_commute, h0 v boolean_component_weight, Rat.cast_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  have hcu : int_to_rat_coe u ∈ real_span_lie V := Submodule.subset_span ⟨u, hu, rfl⟩
  have hw : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ int_to_rat_coe u ∈ real_span_lie V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (real_span_lie V).add_mem hcu ((real_span_lie V).smul_mem _ (hV _ (hV _ hcu)))
  by_contra kernel_nonzero
  have hx : int_to_rat_coe u ≠ 0 := by
    intro h
    apply kernel_nonzero
    ext i
    have := congrFun h i
    simpa [int_to_rat_coe] using this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, star_trivial, h_linear_map _ hw, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem eigenspace_ad_invariant (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : ∀ x ∈ real_span_lie (D.minimal_sub_object y), ad D.L ℝ y *ᵥ x ∈ real_span_lie (D.minimal_sub_object y) := by
  obtain ⟨hsub, hrs⟩ := subset_and_membership D y
  have h_vec_mul_zero_2 : ∀ x ∈ D.minimal_sub_object y, ∀ x' ∈ D.minimal_sub_object y, int_to_rat_coe (ad D.L ℚ x *ᵥ x') ∈ real_span_lie (D.minimal_sub_object y) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, hsub x hx x' hx', rfl⟩
  exact fun x hx => ad_product_in_submodule D.L _ _ (real_span_lie (D.minimal_sub_object y)) h_vec_mul_zero_2 y hrs x hx

theorem generalized_eigenspace_ad_invariant (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : ∀ x ∈ real_span_lie (D.shift_deriv (D.minimal_sub_object y)), ad D.L ℝ y *ᵥ x ∈ real_span_lie (D.shift_deriv (D.minimal_sub_object y)) := by
  set M := D.minimal_sub_object y with matrix_def_proof
  have h_eigenspace_inv := eigenspace_ad_invariant D y
  have shift_deriv_eq_span : D.shift_deriv M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hgd : ∀ x ∈ M, ∀ x' ∈ M, int_to_rat_coe (ad D.L ℚ x *ᵥ x') ∈ real_span_lie (D.shift_deriv M) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, (by rw [shift_deriv_eq_span]; exact Submodule.subset_span ⟨x, hx, x', hx', rfl⟩), rfl⟩
  intro x hx
  rw [shift_deriv_eq_span, span_rational_to_real] at hx
  rw [shift_deriv_eq_span, span_rational_to_real]
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hw
    rw [← ad_coe_commute_lie_adjoint_and_bilinear_forms, ad_levi_identity]
    have hca : int_to_rat_coe a ∈ real_span_lie M := Submodule.subset_span ⟨a, ha, rfl⟩
    have hcb : int_to_rat_coe b ∈ real_span_lie M := Submodule.subset_span ⟨b, hb, rfl⟩
    have e := span_rational_to_real (n := D.n) {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'}
    rw [← shift_deriv_eq_span] at e
    rw [← e]
    exact (real_span_lie (D.shift_deriv M)).add_mem (ad_product_in_submodule D.L M M _ hgd _ hca _ (h_eigenspace_inv _ hcb))
      (ad_product_in_submodule D.L M M _ hgd _ (h_eigenspace_inv _ hca) _ hcb)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu boolean_component_weight => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu boolean_component_weight
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem weight_space_in_generalized_eigenspace (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) : ∀ z ∈ twist_unit y, z ∈ D.exists_commute (D.minimal_sub_object y) := fun z hz =>
  (Submodule.mem_inf.mp (show z ∈ D.minimal_sub_object y ⊓ D.exists_commute (D.minimal_sub_object y) from hz)).2

theorem weight_and_generalized_eigenspace_trivial_intersection (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) : twist_unit y ⊓ D.shift_deriv (D.minimal_sub_object y) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  exact (Submodule.mem_bot ℚ).mpr (orthogonal_element_is_zero D y hy _ (generalized_eigenspace_ad_invariant D y) u hu2
    fun v boolean_component_weight => e_b_pairing_vanishes D (D.minimal_sub_object y) u v (weight_space_in_generalized_eigenspace D y u hu1) boolean_component_weight)

theorem decomposition_property_established : h_decomposition_property := by
  intro D y hy
  obtain ⟨hsub, hrs⟩ := subset_and_membership D y
  have h_eigenspace_inv := eigenspace_ad_invariant D y
  have h_extra_45 := weight_and_generalized_eigenspace_trivial_intersection D y hy
  set M := D.minimal_sub_object y with matrix_def_proof
  have shift_deriv_eq_span : D.shift_deriv M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have level_dvd_m : D.shift_deriv M ≤ M := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have house_bound_z : twist_unit y ≤ M := fun z hz => (Submodule.mem_inf.mp (show z ∈ D.minimal_sub_object y ⊓ D.exists_commute (D.minimal_sub_object y) from hz)).1
  let B := Matrix.toBilin' (transpose_relation D.L ℚ)
  have hK : M ⊓ B.orthogonal (D.shift_deriv M) ≤ twist_unit y := by
    intro u hu
    obtain ⟨h_u_in_m, huo⟩ := Submodule.mem_inf.mp hu
    have ho : ∀ v ∈ D.shift_deriv M, u ⬝ᵥ transpose_relation D.L ℚ *ᵥ v = 0 := by
      intro v boolean_component_weight
      have : Matrix.toBilin' (transpose_relation D.L ℚ) v u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp huo) v boolean_component_weight
      rw [Matrix.toBilin'_apply'] at this
      rw [bilinear_form_symmetric_lie_adjoint_and_bilinear_forms]
      exact this
    refine Submodule.mem_inf.mpr ⟨h_u_in_m, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mpr fun a ha => ?_⟩
    refine orthogonal_element_is_zero D y hy M h_eigenspace_inv _ (hsub a ha u h_u_in_m) fun b hb => ?_
    rw [ad_antisymmetry_lie_adjoint_and_bilinear_forms, neg_dotProduct, ← bilinear_form_ad_joint, ho _ (by rw [shift_deriv_eq_span]; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), neg_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = B.orthogonal (D.shift_deriv M) := ⟨_, rfl⟩
  have hK' : M ⊓ O ≤ twist_unit y := by rw [hO]; exact hK
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq (twist_unit y) (D.shift_deriv M)
  rw [h_extra_45, finrank_bot] at f1
  have f2 : Module.finrank ℚ ↥(M ⊔ O) + Module.finrank ℚ ↥(M ⊓ O) = Module.finrank ℚ ↥M + Module.finrank ℚ ↥O :=
    Submodule.finrank_sup_add_finrank_inf_eq M O
  have l_fixes_vector_c : D.n ≤ Module.finrank ℚ (D.shift_deriv M) + Module.finrank ℚ O := by
    rw [hO]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (D.shift_deriv M)
    rw [Module.finrank_fin_fun] at f
    exact le_of_le_of_eq (Nat.le_add_right _ _) f.symm
  have bracket_mul_vec_commute_phi : Module.finrank ℚ ↥(M ⊔ O) ≤ D.n := le_of_le_of_eq (Submodule.finrank_le (M ⊔ O)) (Module.finrank_fin_fun ℚ)
  have bracket_c_a_zero : Module.finrank ℚ ↥(M ⊓ O) ≤ Module.finrank ℚ ↥(twist_unit y) := Submodule.finrank_mono hK'
  have hle : twist_unit y ⊔ D.shift_deriv M ≤ M := sup_le house_bound_z level_dvd_m
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem ad_product_in_submodule_complex {n : ℕ} (L : structure_alt_jac n) (V W : nat_le_mul_class n) (T : Submodule ℂ (vec_2 n ℂ))
    (h : ∀ x ∈ V, ∀ x' ∈ W, unit_conjugate (int_to_rat_coe (ad L ℚ x *ᵥ x')) ∈ T) : ∀ a ∈ cons_bit V, ∀ b ∈ cons_bit W, ad L ℂ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold cons_bit at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold cons_bit at ha
    induction ha using Submodule.span_induction with
    | mem v boolean_component_weight =>
      obtain ⟨v, boolean_component_weight, rfl⟩ := boolean_component_weight
      rw [ad_commutes_with_rational_embedding]
      exact h v boolean_component_weight w hw
    | zero => rw [show ad L ℂ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu boolean_component_weight => rw [ad_additive_lie_adjoint_and_bilinear_forms, Matrix.add_mulVec]; exact T.add_mem hu boolean_component_weight
    | smul c u _ hu => rw [ad_scalar_mul_lie_adjoint_and_bilinear_forms, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu boolean_component_weight => rw [Matrix.mulVec_add]; exact T.add_mem hu boolean_component_weight
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem sub_is_lie_sub (D : data_bundle_almost_complex_lattice_automorphic) (V : nat_le_mul_class D.n) (hV : D.Sub V) : almost_complex_lattice_automorphic.Lie.Sub D.L (cons_bit V) := fun a ha b hb =>
  ad_product_in_submodule_complex D.L V V (cons_bit V) (fun x hx x' hx' => Submodule.subset_span ⟨_, hV x hx x' hx', rfl⟩) a ha b hb

def no_nontrivial_ideal_condition : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∀ 𝔢 U, structure_block_decomposition (D := D) y U 𝔢 →
  (∀ I ≤ cons_bit 𝔢, (∀ a ∈ cons_bit 𝔢, ∀ b ∈ I, commutator_x D.L ℂ a b ∈ I) → (∀ a ∈ I, commutes_with_all_tovs D.L a I) → I = ⊥) ∧
  (∀ I ≤ cons_bit U, (∀ a ∈ cons_bit U, ∀ b ∈ I, commutator_x D.L ℂ a b ∈ I) → (∀ a ∈ I, commutes_with_all_tovs D.L a I) → I = ⊥)

theorem no_ideal_implies_components_isotropic (h : no_nontrivial_ideal_condition) : h_components_isotropic := by
  intro D y hy 𝔢 U hd
  have h2 := h D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨⟨-, h_sub_3, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, term_zzvrwb, -⟩, -⟩ := htU
  exact ⟨⟨sub_is_lie_sub D 𝔢 h_sub_3, h2.1⟩, ⟨sub_is_lie_sub D U term_zzvrwb, h2.2⟩⟩

theorem final_conclusion_lie_adjoint_and_bilinear_forms (hz : h_span_condition) (he : h_decomposition_exists) (hk : no_nontrivial_ideal_condition) : domain_structural_conditions :=
  dirichlet_series_approximation_from_decomposition_chain decomposition_property_established hz he (no_ideal_implies_components_isotropic hk)

theorem ad_mul_vec_mem_submodule (D : data_bundle_almost_complex_lattice_automorphic) (V : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) (h : D.compatible_tau_lie V y) : ∀ x ∈ real_span_lie V, ad D.L ℝ y *ᵥ x ∈ real_span_lie V := by
  intro x hx
  unfold real_span_lie at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, boolean_component_weight, rfl⟩ := hw
    exact h.2.2 v boolean_component_weight
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu boolean_component_weight => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu boolean_component_weight
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem complement_inf_le_conditions (D : data_bundle_almost_complex_lattice_automorphic) (y : vec_2 D.n ℝ) (hy : y ∈ D.X) (𝔢 U : nat_le_mul_class D.n) (hd : structure_block_decomposition y U 𝔢) :
    U ⊓ D.exists_commute U = ⊥ ∧ 𝔢 ⊓ D.exists_commute 𝔢 = ⊥ ∧ U ≤ D.shift_deriv U ∧ 𝔢 ≤ D.shift_deriv 𝔢 := by
  have hr := decomposition_property_established D y hy
  have h_extra_45 := weight_and_generalized_eigenspace_trivial_intersection D y hy
  obtain ⟨hsub, -⟩ := subset_and_membership D y
  obtain ⟨hex, htU, hsum, center_eq_comap, -⟩ := hd
  obtain ⟨⟨⟨-, h_sub_3, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, term_zzvrwb, -⟩, -⟩ := htU
  have hm' : D.minimal_sub_object y = twist_unit y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have level_dvd_m : D.shift_deriv (D.minimal_sub_object y) ≤ D.minimal_sub_object y :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have he : 𝔢 ≤ D.shift_deriv (D.minimal_sub_object y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.shift_deriv (D.minimal_sub_object y) := by rw [← hsum]; exact le_sup_right
  have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
    ⟨by rw [ad_antisymmetry_lie_adjoint_and_bilinear_forms, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp (center_eq_comap ha) b hb, neg_zero], orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp (center_eq_comap ha) b hb⟩
  have key : ∀ c ∈ D.shift_deriv (D.minimal_sub_object y), (∀ a ∈ 𝔢, ad D.L ℚ a *ᵥ c = 0) → (∀ b ∈ U, ad D.L ℚ b *ᵥ c = 0) → c = 0 := by
    intro c hcd h1 h2
    have hcz : c ∈ twist_unit y := by
      refine Submodule.mem_inf.mpr ⟨level_dvd_m hcd, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mpr fun x hx => ?_⟩
      rw [hm'] at hx
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨e, coroot_commutes_with_other_e, u, hu', rfl⟩ := Submodule.mem_sup.mp hw
      have a0 : ad D.L ℚ z *ᵥ c = 0 := by
        rw [ad_antisymmetry_lie_adjoint_and_bilinear_forms, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp (weight_space_in_generalized_eigenspace D y z hz) c (level_dvd_m hcd), neg_zero]
      rw [ad_additive_lie_adjoint_and_bilinear_forms, ad_additive_lie_adjoint_and_bilinear_forms, Matrix.add_mulVec, Matrix.add_mulVec, a0, h1 e coroot_commutes_with_other_e, h2 u hu', add_zero, add_zero]
    have : c ∈ twist_unit y ⊓ D.shift_deriv (D.minimal_sub_object y) := Submodule.mem_inf.mpr ⟨hcz, hcd⟩
    rw [h_extra_45] at this
    exact (Submodule.mem_bot ℚ).mp this
  have param_bound : U ⊓ D.exists_commute U = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (hu hc1) (fun a ha => (hc a ha c hc1).1) (fun b hb => orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp norm_inv_two_complex_le_one b hb))
  have c_i_in_E : 𝔢 ⊓ D.exists_commute 𝔢 = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (he hc1) (fun a ha => orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mp norm_inv_two_complex_le_one a ha) (fun b hb => (hc c hc1 b hb).2))
  have hdU : D.shift_deriv U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact term_zzvrwb x hx x' hx')
  have d_le_e : D.shift_deriv 𝔢 ≤ 𝔢 := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_sub_3 x hx x' hx')
  refine ⟨param_bound, c_i_in_E, fun b hb => ?_, fun b hb => ?_⟩
  · have hb1 : b ∈ 𝔢 ⊔ D.shift_deriv U := decomposition_bound D y 𝔢 U hm' h_sub_3 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by simpa using Submodule.sub_mem U hb (hdU hq)
    have : p ∈ U ⊓ D.exists_commute U := Submodule.mem_inf.mpr ⟨hpU, center_eq_comap hp⟩
    rw [param_bound] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq
  · have exponential_inverse_for_level_two : D.minimal_sub_object y = twist_unit y ⊔ (U ⊔ 𝔢) := by rw [sup_comm U 𝔢]; exact hm'
    have norm_inv_two_complex_le_one : ∀ a ∈ U, ∀ b ∈ 𝔢, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨(hc b hb a ha).2, (hc b hb a ha).1⟩
    have hb1 : b ∈ U ⊔ D.shift_deriv 𝔢 := decomposition_bound D y U 𝔢 exponential_inverse_for_level_two term_zzvrwb norm_inv_two_complex_le_one (he hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have h_mul_ne_zero_2 : p ∈ 𝔢 := by simpa using Submodule.sub_mem 𝔢 hb (d_le_e hq)
    have : p ∈ 𝔢 ⊓ D.exists_commute 𝔢 := Submodule.mem_inf.mpr ⟨h_mul_ne_zero_2, orthogonal_complement_char_lie_adjoint_and_bilinear_forms.mpr fun a ha => (hc a ha p hp).1⟩
    rw [c_i_in_E] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq

def minimality_property : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, ∀ y ∈ D.X, ∀ V : nat_le_mul_class D.n, D.Sub V → (∀ x ∈ real_span_lie V, ad D.L ℝ y *ᵥ x ∈ real_span_lie V) →
  V ≤ D.shift_deriv V → V ⊓ D.exists_commute V = ⊥ → ∀ I ≤ cons_bit V, (∀ a ∈ cons_bit V, ∀ b ∈ I, commutator_x D.L ℂ a b ∈ I) → (∀ a ∈ I, commutes_with_all_tovs D.L a I) → I = ⊥

theorem minimality_implies_main (h : minimality_property) : no_nontrivial_ideal_condition := by
  intro D y hy 𝔢 U hd
  obtain ⟨param_bound, c_i_in_E, torus_element, pE⟩ := complement_inf_le_conditions D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨n_le_e, -⟩, -⟩ := hex
  obtain ⟨nonnegativity_bound, -⟩ := htU
  exact ⟨h D y hy 𝔢 n_le_e.2.1 (ad_mul_vec_mem_submodule D 𝔢 y n_le_e) pE c_i_in_E, h D y hy U nonnegativity_bound.2.1 (ad_mul_vec_mem_submodule D U y nonnegativity_bound) torus_element param_bound⟩

theorem combined_hypotheses_implies_result (hz : h_span_condition) (he : h_decomposition_exists) (hs : minimality_property) : domain_structural_conditions := final_conclusion_lie_adjoint_and_bilinear_forms hz he (minimality_implies_main hs)

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
