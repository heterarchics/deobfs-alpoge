import Proofs.int_rat_matrix_embedding
import Proofs.lie_subalgebra_classification

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem toR_preserves_matrix_mul (A B : real_matrix g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem lie_module_property (h5 : gram_matrix_determinant) {𝔩 : Lie g} {x : valuation_ring_structure g} (n : compatible_tau_lie 𝔩 x) {C : real_matrix g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z morphism_evaluation_at_points => by
    induction morphism_evaluation_at_points using Submodule.span_induction with
    | mem Z morphism_evaluation_at_points =>
      obtain ⟨Y, hY, rfl⟩ := morphism_evaluation_at_points
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← toR_preserves_matrix_mul, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def lie_algebra_special_pairs (𝔩 : Lie g) : Set ((real_matrix g ℚ →ₗ[ℚ] real_matrix g ℚ) × Submodule ℚ (real_matrix g ℚ)) :=
  {p | p = (symplectic_adjoint_linear_map g, ⊥) ∨ ∃ Y : real_matrix g ℤ, subring_second_projection_condition Y ∧ (int_to_rat_matrix Y ∈ 𝔩 ∧ p = (single_element (int_to_rat_matrix Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, int_to_rat_matrix Y * A = A * int_to_rat_matrix Y) ∧ p = (single_element (int_to_rat_matrix Y), ⊥))}
def not_of_pred (𝔩 : Lie g) : Submodule ℚ (real_matrix g ℚ) := ⨅ p ∈ lie_algebra_special_pairs 𝔩, p.2.comap p.1
theorem mem_lie_ideal_intersection_iff {𝔩 : Lie g} {A : real_matrix g ℚ} : A ∈ not_of_pred 𝔩 ↔ ∀ p ∈ lie_algebra_special_pairs 𝔩, p.1 A ∈ p.2 := by
  simp [not_of_pred, Submodule.mem_iInf]
theorem div_scalar_mem_submodule {U : Submodule ℚ (real_matrix g ℚ)} {D : ℕ} (hD : 0 < D) {A : real_matrix g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem commutator_in_lie_ideal (h5 : gram_matrix_determinant) {𝔩 : Lie g} {x : valuation_ring_structure g} (n : compatible_tau_lie 𝔩 x) {A B : real_matrix g ℚ} (hA : A ∈ not_of_pred 𝔩) (hB : B ∈ not_of_pred 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ not_of_pred 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := clear_denominator_for_vector Y
    have m : int_to_rat_matrix Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := mem_lie_ideal_intersection_iff.1 hC _ (Or.inr ⟨Y', anti_commutes_with_J_iff_rationalization.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine div_scalar_mem_submodule (U := 𝔩.toSubmodule) hD ?_
    rwa [commutator_map_eval, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := clear_denominator_for_vector B
  obtain ⟨C, hC, trace_in_valuation_subring⟩ := den B'
  have power_bound_formula : (N : ℚ) • int_to_rat_matrix B' ∈ not_of_pred 𝔩 := (not_of_pred 𝔩).smul_mem _ (e ▸ (not_of_pred 𝔩).smul_mem _ hB)
  have eisenstein_e2 : int_to_rat_matrix ((N : ℤ) • B' - C) = (N : ℚ) • int_to_rat_matrix B' - int_to_rat_matrix C := by rw [int_to_rat_sub, int_to_rat_smul, Int.cast_natCast]
  have subtype_s_mem_T : subring_second_projection_condition ((N : ℤ) • B' - C) := by
    rw [← anti_commutes_with_J_iff_rationalization, eisenstein_e2]
    have a : symplectic_adjoint_linear_map g ((N : ℚ) • int_to_rat_matrix B') = 0 := mem_lie_ideal_intersection_iff.1 power_bound_formula _ (Or.inl rfl)
    have b : symplectic_adjoint_linear_map g (int_to_rat_matrix C) = 0 := n.2.1 _ hC
    have : symplectic_adjoint_linear_map g ((N : ℚ) • int_to_rat_matrix B' - int_to_rat_matrix C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have mv_polynomial_C_valid : ∀ Y ∈ 𝔩, int_to_rat_matrix ((N : ℤ) • B' - C) * Y = Y * int_to_rat_matrix ((N : ℤ) • B' - C) := fun Y hY => by
    rw [eisenstein_e2, ← sub_eq_zero]
    refine lie_module_property h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ power_bound_formula Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := trace_in_valuation_subring _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • int_to_rat_matrix B' - int_to_rat_matrix C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : single_element (int_to_rat_matrix ((N : ℤ) • B' - C)) A = 0 := mem_lie_ideal_intersection_iff.1 hA _ (Or.inr ⟨_, subtype_s_mem_T, Or.inr ⟨mv_polynomial_C_valid, rfl⟩⟩)
  rw [commutator_map_eval, eisenstein_e2, e] at z
  refine div_scalar_mem_submodule (U := 𝔩.toSubmodule) hD (div_scalar_mem_submodule hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * int_to_rat_matrix C - int_to_rat_matrix C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem conjugation_scalar_rewrite {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (matrix_of_pair_index : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (valuation_one_iff_unit : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have left_inverse_2 : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, matrix_of_pair_index, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, matrix_of_pair_index, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, valuation_one_iff_unit, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, matrix_of_pair_index]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, matrix_of_pair_index, left_inverse_2,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem shifted_cl_index (h5 : gram_matrix_determinant) (eval_sum_result : field_descent_valuation) (c0 : valuation_etale_compatibility) (c2 : main_rank_bound) (matrix_divisibility_scaling_result : matrix_divisibility_scaling_matrix_quadratic_form_bounds) (matrix_divisibility_implies_subspace_preservation : ring_hom_commutes) : pigeonhole_height_bound_height_comparison_framework := by
  intro g M 𝒯 ρ x' x u 𝔩 coset_elem B l mk ht gen hx' carlson_lucks_image_in_E ht' mono
  obtain ⟨⟨u', mk', hu'⟩, jet_galois_equivariance_local⟩ := c0 g ρ x' x u mk
  have finsupp_sum_single : ∀ δ ∈ stab_u g M, H_det_one δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : multiplicative_submultiplicative g, approx_mod_integer N (u N * δ.1) (β.1 * u N) ∧
      galois_descent_data_galois_descent_framework (int_to_rat_matrix β.1) 𝔩 𝔩 ∧ ∀ z : real_matrix g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → int_to_rat_matrix β.1 * z = z * int_to_rat_matrix β.1 := by
    intro δ hδ hB N hN
    have primrec2_pair_fst : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := carlson_lucks_image_in_E _ primrec2_pair_fst _ hB
    obtain ⟨β, rfl, cβ⟩ := jet_galois_equivariance_local δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → approx_mod_integer K (u K * δ.1) (β.1 * u K) := fun K a b =>
      mod_equiv_trans (equiv_conj_mul (mod_equiv_symm (divisibility_transfer_along_sequence mk m₁ primrec2_pair_fst b c₁)) (mod_equiv_refl _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := equiv_mod_iff_map_eq.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := equiv_mod_iff_map_eq.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have phi_preserves_sum_condition : decode_index 4 β.1 = decode_index 4 (u 4) * decode_index 4 δ.1 * decode_index 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (congruence_mod_4 l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [equiv_mod_iff_map_eq] at h ⊢ <;> rw [phi_preserves_sum_condition, h] <;> simp [e2]
  have nat_index_eq : permutation_agreement_data u coset_elem.toSubmodule (not_of_pred 𝔩) := by
    intro N hN A hA
    have sc_from_ack_two : subring_second_projection_condition A := anti_commutes_with_J_iff_rationalization.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := common_denominator_exists_lie_ideal_classification_and_cocycle c
    have h_subring_proj : ∀ Y : real_matrix g ℤ, subring_second_projection_condition Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply intEmbed_injective
      simp only [embedding_finite_sum, int_to_rat_smul, int_to_rat_sub, int_to_rat_mul, ad _ (anti_commutes_with_J_iff_rationalization.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : real_matrix g ℤ, subring_second_projection_condition Y → ∀ K, 0 < K → ∃ β : Fin n → multiplicative_submultiplicative g, (∀ i, galois_descent_data_galois_descent_framework (int_to_rat_matrix (β i).1) 𝔩 𝔩 ∧
        ∀ z : real_matrix g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → int_to_rat_matrix (β i).1 * z = z * int_to_rat_matrix (β i).1) ∧ ∃ Z : real_matrix g ℤ,
        ((F * 2 : ℕ) : ℚ) • single_element (int_to_rat_matrix Y) (int_to_rat_matrix (u K * A * u' K)) - (K : ℚ) • int_to_rat_matrix Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (int_to_rat_matrix (β i).1 * int_to_rat_matrix Y * (int_to_rat_matrix (β i).1)⁻¹ - int_to_rat_matrix Y) := by
      intro Y hY K hK
      choose β hβ using fun i => finsupp_sum_single (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (decode_index K) (h_subring_proj _ (double_J_conjugate_satisfies_predicate (u' K * Y * u K)))
      have w : decode_index K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (decode_index K (u' K) * decode_index K Y * decode_index K (u K)) := by
        have j : decode_index K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := symplectic_form_map _
        have t : decode_index K (u' K * Y * u K)ᵀ = (decode_index K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (decode_index K) _ (J (Fin g) ℤ), map_mul (decode_index K) (J (Fin g) ℤ), j, t,
          J_conjugate_eq_self_under_predicate (approximation_preserves_predicate mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := conjugation_scalar_rewrite (decode_index K (u K)) (decode_index K (u' K)) (decode_index K A) (decode_index K Y) (fun i => decode_index K (δ i).1)
        (fun i => decode_index K (δ i)⁻¹.1) (fun i => decode_index K (β i).1) (fun i => decode_index K (β i)⁻¹.1) _ _
        (by simpa using equiv_mod_iff_map_eq.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, unit_inv_mul, map_one])
        (by simpa using equiv_mod_iff_map_eq.1 (hu' K hK).1) (fun i => by rw [← map_mul, unit_mul_inv, map_one])
        (fun i => by simpa using equiv_mod_iff_map_eq.1 (hβ i).1) e
      have cg : approx_mod_integer K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [equiv_mod_iff_map_eq]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, morphism_evaluation_at_points⟩ := division_property_of_embedding cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at morphism_evaluation_at_points ⊢
      simp only [embedding_finite_sum, int_to_rat_smul, int_to_rat_sub, int_to_rat_mul] at morphism_evaluation_at_points
      simp only [norm_inv_unit, commutator_map_eval]
      rw [← morphism_evaluation_at_points]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := of_target matrix_divisibility_scaling_result (lie_algebra_special_pairs 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => symplectic_adjoint_approximation (approximation_preserves_predicate mk hK (hu' K hK).2.1 sc_from_ack_two)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, norm_inv_unit, mul_assoc, ← int_to_rat_mul, unit_mul_inv, ring_hom_one_matrix_quadratic_form_bounds_2, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, constant_map_preserves_degree_bound⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, mem_lie_ideal_intersection_iff.2 hC, ?_⟩
    have a := equiv_conj_mul (equiv_conj_mul (mod_equiv_symm (mk.zmod_cast_compatibility N _ p d)) (mod_equiv_refl N A)) (rel_dvd_of_dvd d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact mod_equiv_trans (mod_equiv_symm a) (equiv_conj_mul constant_map_preserves_degree_bound (mod_equiv_symm (mk.zmod_cast_compatibility N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, constant_map_preserves_degree_bound⟩ := (matrix_divisibility_implies_subspace_preservation g u mk.zmod_cast_compatibility (exists_scalar_multiple_condition c0 mk) _ _ nat_index_eq).2.2 N hN A (((eval_sum_result g coset_elem x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, constant_map_preserves_degree_bound⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact commutator_in_lie_ideal h5 ht.1 ha hb

end poly_q
end matrix_quadratic_form_bounds
