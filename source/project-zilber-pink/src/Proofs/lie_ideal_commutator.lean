import Proofs.int_rat_matrix_embedding_2
import Proofs.lie_subalgebra_classification

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem toR_preserves_matrix_mul (A B : matrix_over g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem lie_module_property (h5 : gram_matrix_determinant) {𝔩 : Lie g} {x : triplet_structure g} (n : compatible_tau_lie 𝔩 x) {C : matrix_over g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
    induction one_point_weighted_sum_probabilistic_independence_bounds using Submodule.span_induction with
    | mem Z one_point_weighted_sum_probabilistic_independence_bounds =>
      obtain ⟨Y, hY, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← toR_preserves_matrix_mul, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def lie_algebra_special_pairs (𝔩 : Lie g) : Set ((matrix_over g ℚ →ₗ[ℚ] matrix_over g ℚ) × Submodule ℚ (matrix_over g ℚ)) :=
  {p | p = (symplectic_adjoint_linear_map g, ⊥) ∨ ∃ Y : matrix_over g ℤ, anti_commutes_with_J Y ∧ (omega_is_good Y ∈ 𝔩 ∧ p = (commutator_x (omega_is_good Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, omega_is_good Y * A = A * omega_is_good Y) ∧ p = (commutator_x (omega_is_good Y), ⊥))}
def q_nonneg (𝔩 : Lie g) : Submodule ℚ (matrix_over g ℚ) := ⨅ p ∈ lie_algebra_special_pairs 𝔩, p.2.comap p.1
theorem mem_lie_ideal_intersection_iff {𝔩 : Lie g} {A : matrix_over g ℚ} : A ∈ q_nonneg 𝔩 ↔ ∀ p ∈ lie_algebra_special_pairs 𝔩, p.1 A ∈ p.2 := by
  simp [q_nonneg, Submodule.mem_iInf]
theorem div_scalar_mem_submodule {U : Submodule ℚ (matrix_over g ℚ)} {D : ℕ} (hD : 0 < D) {A : matrix_over g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem commutator_in_lie_ideal (h5 : gram_matrix_determinant) {𝔩 : Lie g} {x : triplet_structure g} (n : compatible_tau_lie 𝔩 x) {A B : matrix_over g ℚ} (hA : A ∈ q_nonneg 𝔩) (hB : B ∈ q_nonneg 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ q_nonneg 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := rep_mul_integrable Y
    have m : omega_is_good Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := mem_lie_ideal_intersection_iff.1 hC _ (Or.inr ⟨Y', anti_commutes_with_J_iff_rationalization.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine div_scalar_mem_submodule (U := 𝔩.toSubmodule) hD ?_
    rwa [commutator_map_eval, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := rep_mul_integrable B
  obtain ⟨C, hC, ad_trace_zero⟩ := den B'
  have power_bound_formula : (N : ℚ) • omega_is_good B' ∈ q_nonneg 𝔩 := (q_nonneg 𝔩).smul_mem _ (e ▸ (q_nonneg 𝔩).smul_mem _ hB)
  have eisenstein_e2 : omega_is_good ((N : ℤ) • B' - C) = (N : ℚ) • omega_is_good B' - omega_is_good C := by rw [int_to_rat_sub, int_to_rat_smul, Int.cast_natCast]
  have right_block_submatrix : anti_commutes_with_J ((N : ℤ) • B' - C) := by
    rw [← anti_commutes_with_J_iff_rationalization, eisenstein_e2]
    have a : symplectic_adjoint_linear_map g ((N : ℚ) • omega_is_good B') = 0 := mem_lie_ideal_intersection_iff.1 power_bound_formula _ (Or.inl rfl)
    have b : symplectic_adjoint_linear_map g (omega_is_good C) = 0 := n.2.1 _ hC
    have : symplectic_adjoint_linear_map g ((N : ℚ) • omega_is_good B' - omega_is_good C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have countable_polynomial : ∀ Y ∈ 𝔩, omega_is_good ((N : ℤ) • B' - C) * Y = Y * omega_is_good ((N : ℤ) • B' - C) := fun Y hY => by
    rw [eisenstein_e2, ← sub_eq_zero]
    refine lie_module_property h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ power_bound_formula Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := ad_trace_zero _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • omega_is_good B' - omega_is_good C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : commutator_x (omega_is_good ((N : ℤ) • B' - C)) A = 0 := mem_lie_ideal_intersection_iff.1 hA _ (Or.inr ⟨_, right_block_submatrix, Or.inr ⟨countable_polynomial, rfl⟩⟩)
  rw [commutator_map_eval, eisenstein_e2, e] at z
  refine div_scalar_mem_submodule (U := 𝔩.toSubmodule) hD (div_scalar_mem_submodule hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * omega_is_good C - omega_is_good C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem conjugation_scalar_rewrite {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (matrix_of_pair_index : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (coprime_integer_valuation_unit : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have left_inverse : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, matrix_of_pair_index, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, matrix_of_pair_index, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, coprime_integer_valuation_unit, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, matrix_of_pair_index]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, matrix_of_pair_index, left_inverse,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem linear_bound_coefficient (h5 : gram_matrix_determinant) (eval_sum_result : field_descent_valuation) (c0 : eigenvalue_bound_set) (c2 : main_rank_bound) (matrix_divisibility_scaling_result : matrix_divisibility_scaling_matrix_quadratic_form_bounds) (abs_le_one_cases : ring_hom_commutes) : functor_preserves_fn := by
  intro g M 𝒯 ρ x' x u 𝔩 coset_elem B l mk ht gen hx' exists_subalgebra_with_measure_equality ht' mono
  obtain ⟨⟨u', mk', hu'⟩, lift_commute_and_matrix_identity⟩ := c0 g ρ x' x u mk
  have sum_single_finsupp : ∀ δ ∈ lift_matrix_invariance g M, multiplicative_action_instance δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : multiplicative_submultiplicative g, approx_mod_integer N (u N * δ.1) (β.1 * u N) ∧
      compatible_data (omega_is_good β.1) 𝔩 𝔩 ∧ ∀ z : matrix_over g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → omega_is_good β.1 * z = z * omega_is_good β.1 := by
    intro δ hδ hB N hN
    have pow_four_le_two_pow : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := exists_subalgebra_with_measure_equality _ pow_four_le_two_pow _ hB
    obtain ⟨β, rfl, cβ⟩ := lift_commute_and_matrix_identity δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → approx_mod_integer K (u K * δ.1) (β.1 * u K) := fun K a b =>
      mod_equiv_trans (matrix_congruence_mul_transitivity (mod_equiv_symm (divisibility_transfer_along_sequence mk m₁ pow_four_le_two_pow b c₁)) (mod_equiv_refl _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := equiv_mod_iff_map_eq.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := equiv_mod_iff_map_eq.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have g_inverse_lipschitz : gamma_existence_2 4 β.1 = gamma_existence_2 4 (u 4) * gamma_existence_2 4 δ.1 * gamma_existence_2 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (congruence_mod_4 l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [equiv_mod_iff_map_eq] at h ⊢ <;> rw [g_inverse_lipschitz, h] <;> simp [e2]
  have matrix_right_inverse : perm_agreeing_below u coset_elem.toSubmodule (q_nonneg 𝔩) := by
    intro N hN A hA
    have sc_from_ack_two : anti_commutes_with_J A := anti_commutes_with_J_iff_rationalization.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := rational_matrix_denominator_bound c
    have h_subring_proj : ∀ Y : matrix_over g ℤ, anti_commutes_with_J Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply intEmbed_injective
      simp only [embedding_finite_sum, int_to_rat_smul, int_to_rat_sub, int_to_rat_mul, ad _ (anti_commutes_with_J_iff_rationalization.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : matrix_over g ℤ, anti_commutes_with_J Y → ∀ K, 0 < K → ∃ β : Fin n → multiplicative_submultiplicative g, (∀ i, compatible_data (omega_is_good (β i).1) 𝔩 𝔩 ∧
        ∀ z : matrix_over g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → omega_is_good (β i).1 * z = z * omega_is_good (β i).1) ∧ ∃ Z : matrix_over g ℤ,
        ((F * 2 : ℕ) : ℚ) • commutator_x (omega_is_good Y) (omega_is_good (u K * A * u' K)) - (K : ℚ) • omega_is_good Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (omega_is_good (β i).1 * omega_is_good Y * (omega_is_good (β i).1)⁻¹ - omega_is_good Y) := by
      intro Y hY K hK
      choose β hβ using fun i => sum_single_finsupp (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (gamma_existence_2 K) (h_subring_proj _ (double_J_conjugate_satisfies_predicate (u' K * Y * u K)))
      have w : gamma_existence_2 K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (gamma_existence_2 K (u' K) * gamma_existence_2 K Y * gamma_existence_2 K (u K)) := by
        have j : gamma_existence_2 K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := symplectic_form_map _
        have t : gamma_existence_2 K (u' K * Y * u K)ᵀ = (gamma_existence_2 K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (gamma_existence_2 K) _ (J (Fin g) ℤ), map_mul (gamma_existence_2 K) (J (Fin g) ℤ), j, t,
          J_conjugate_eq_self_under_predicate (approximation_preserves_predicate mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := conjugation_scalar_rewrite (gamma_existence_2 K (u K)) (gamma_existence_2 K (u' K)) (gamma_existence_2 K A) (gamma_existence_2 K Y) (fun i => gamma_existence_2 K (δ i).1)
        (fun i => gamma_existence_2 K (δ i)⁻¹.1) (fun i => gamma_existence_2 K (β i).1) (fun i => gamma_existence_2 K (β i)⁻¹.1) _ _
        (by simpa using equiv_mod_iff_map_eq.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, unit_inv_mul, map_one])
        (by simpa using equiv_mod_iff_map_eq.1 (hu' K hK).1) (fun i => by rw [← map_mul, unit_mul_inv, map_one])
        (fun i => by simpa using equiv_mod_iff_map_eq.1 (hβ i).1) e
      have cg : approx_mod_integer K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [equiv_mod_iff_map_eq]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := division_property_of_embedding cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at one_point_weighted_sum_probabilistic_independence_bounds ⊢
      simp only [embedding_finite_sum, int_to_rat_smul, int_to_rat_sub, int_to_rat_mul] at one_point_weighted_sum_probabilistic_independence_bounds
      simp only [norm_inv_unit, commutator_map_eval]
      rw [← one_point_weighted_sum_probabilistic_independence_bounds]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := Z_satisfies_relation matrix_divisibility_scaling_result (lie_algebra_special_pairs 𝔩) (fun K => u K * A * u' K) (by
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
    obtain ⟨C, hC, C_map_subtype_commutes⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, mem_lie_ideal_intersection_iff.2 hC, ?_⟩
    have a := matrix_congruence_mul_transitivity (matrix_congruence_mul_transitivity (mod_equiv_symm (mk.galois_equivariant_pair_implies_approx_sequence N _ p d)) (mod_equiv_refl N A)) (rel_dvd_of_dvd d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact mod_equiv_trans (mod_equiv_symm a) (matrix_congruence_mul_transitivity C_map_subtype_commutes (mod_equiv_symm (mk.galois_equivariant_pair_implies_approx_sequence N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, C_map_subtype_commutes⟩ := (abs_le_one_cases g u mk.galois_equivariant_pair_implies_approx_sequence (exists_scalar_multiple_condition c0 mk) _ _ matrix_right_inverse).2.2 N hN A (((eval_sum_result g coset_elem x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, C_map_subtype_commutes⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact commutator_in_lie_ideal h5 ht.1 ha hb

end poly_q
end matrix_quadratic_form_bounds
