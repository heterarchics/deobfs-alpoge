import Proofs.integer_matrix_props
import Proofs.symplectic_embedding_props
import Proofs.diophantine_lie_ideal_bounds
import Proofs.lie_module_zeta_dependence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series IntermediateField
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le diophantine_approximation_and_covering and_of_null_sets primitive_root_exp_one_over_8M2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem polynomial_nat_bounded_by_power (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem equiv_mod_iff_map_eq {N : ℕ} {A B : matrix_over g ℤ} : approx_mod_integer N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem congruence_lifts_to_rational {N : ℕ} {A B : matrix_over g ℤ} (h : approx_mod_integer N A B) : ∃ K, is_integer_matrix_integer_matrix_properties K ∧ omega_is_good A = omega_is_good B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := equiv_mod_iff_map_eq.1 h
  exact ⟨matrix_int_cast K, int_matrix_to_rat_is_integer K, by rw [← rank_smul_nat]; exact rank_add _ _⟩
def galois_equivariance_relation (σ : ℂ ≃+* ℂ) (τ : triplet_structure g) : Prop := ∃ (τ' : triplet_structure g) (u : _) (γ : multiplicative_submultiplicative g), is_Galois_equivariant_pair σ τ τ' u ∧ multiplicative_action_instance γ.1 τ' = τ

theorem lift_map_ring_equiv_compat (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (a1 : self_referential_minimal_divisor) {σ : ℂ ≃+* ℂ} {τ : triplet_structure g} {u : ℕ → matrix_over g ℤ} (h : is_Galois_equivariant_pair σ τ τ u) {α : matrix_over g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → is_integer_matrix_integer_matrix_properties (α * omega_is_good (u N) * α⁻¹)) :
    galois_equivariance_relation σ (mobius_transform_matrix_quadratic_form_bounds α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, boolean_component_weight, -⟩ := a1 M hM dvd_rfl σ _ (equivariance_of_embedding choice_q_H_pi_bound hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := automorphism_symplectic_coherence_torus_fourier_theta_series l1 choice_q_H_pi_bound g σ τ τ τ' u v α hα h boolean_component_weight
  obtain ⟨w, -, hw⟩ := (equiv_iff_symplectic_conj.1 boolean_component_weight).2.2.action_preserves_membership (lattice_polarization_property l1 boolean_component_weight.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : is_integer_matrix_integer_matrix_properties δ := by
    obtain ⟨a, a0, complex_norm_bound⟩ := exists_n_smul_is_integer_matrix δ
    obtain ⟨b, index_three, map_to_V⟩ := exists_n_smul_is_integer_matrix α⁻¹
    have triangular_action_conditions : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ triangular_action_conditions ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, h_size_bound_11, e1⟩ := congruence_lifts_to_rational (hc _ triangular_action_conditions)
    obtain ⟨K', h_lift, e2⟩ := congruence_lifts_to_rational (zmod_matrix_equiv_iff.2 (((t_pow_r_eq _).map_mul _ _).trans ((hw _ triangular_action_conditions).2.trans (t_pow_r_eq _).map_one.symm)))
    rw [int_to_rat_mul, show omega_is_good (1 : matrix_over g ℤ) = 1 from rank_one_integer_matrix_properties] at e2
    rw [int_to_rat_mul, int_to_rat_mul, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have z_in_valuation_subring : is_integer_matrix_integer_matrix_properties (omega_is_good (w (D * (N₀ * (a * b))))) := int_matrix_to_rat_is_integer _
    generalize omega_is_good (v _) = x, omega_is_good (u _) = y, omega_is_good (w _) = x' at *
    have g_inverse_lipschitz : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have eventually_property_c_at_top : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [eventually_property_c_at_top, g_inverse_lipschitz]
    exact ((s.add (((complex_norm_bound.mul h_size_bound_11).mul map_to_V).smul _)).mul z_in_valuation_subring).sub_2 ((complex_norm_bound.mul h_lift).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (rank_injective_integer_matrix_properties ?_)⟩, boolean_component_weight, ?_⟩
  · rw [rank_mul, rank_mul, rank_ones_matrix]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(choice_q_H_pi_bound g).1, ← e]; exact ((((choice_q_H_pi_bound g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem field_extension_degree_bound_integer_matrix_properties {M : ℕ} {k : vector_field_and_frame_conditions} {τ : triplet_structure g} (h : monotone_predicate_le M k τ) : bounded_field_degree ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem degree_2 (base : matrix_quadratic_form_bounds.divisibility_base_property) (opaque_implication_3 : diophantine_approximation_and_covering) (g : ℕ) : chain_threshold_structure fun M => ∃ C : ℕ, ∀ (k : vector_field_and_frame_conditions) (τ : triplet_structure g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_equivariance_relation σ τ) → ∃ k₁, monotone_predicate_le M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, opaque_implication_3⟩ := opaque_implication_3 g M 1 𝒯 b hM
  have gamma_in_level3_implies : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional gamma_in_level3_implies
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := opaque_implication_3 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (witt_ideal : lie_ideal_nerette_bound) (base : matrix_quadratic_form_bounds.divisibility_base_property) (opaque_implication_3 : diophantine_approximation_and_covering) (matrix_product_linear_growth_bound : matrix_quadratic_form_bounds.trivial_spectrum) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : vector_field_and_frame_conditions) (τ : triplet_structure g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_equivariance_relation σ τ) →
      stewart_theorem_identity 𝔩 τ → 𝔩 ≤ matrix_quadratic_form_bounds.minimal_sub_object τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, valuation_divisibility_property_bounded_integer_matrix_constructions (𝔩 : Set (matrix_over g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := and_of_null_sets (degree_2 base opaque_implication_3 g) (matrix_product_linear_growth_bound g)
  obtain ⟨⟨C, dg⟩, a, b, tuple_x⟩ := H M hM dvd_rfl
  obtain ⟨e, witt_ideal⟩ := witt_ideal g
  obtain ⟨c, hc⟩ := polynomial_nat_bounded_by_power (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := tuple_x _ τ i.1 (field_extension_degree_bound_integer_matrix_properties i)
  obtain ⟨m1, double_poly_map⟩ := (choice_cp_log_q_bound g).2.2.2.2 τ i.1
  have n1 := ((lie_algebra_decomp g τ).2.1 _ h1).1
  have shift_two := ((lie_algebra_decomp g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → shifted_set x τ ⊆ shifted_set y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : shifted_set (matrix_quadratic_form_bounds.minimal_sub_object τ) τ = shifted_set 𝔥 τ := ((((galois_gl_finite_fiber_3 g _ τ shift_two).2.2.2.1 _ n1).2 (mono (double_poly_map _ h1.2.2))).2 h2.le)
  obtain ⟨w_lie_elem, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := (field_descent_valuation_3 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (field_descent_valuation_3 g w_lie_elem τ).2 one_le_two_pow_nat
  obtain ⟨-, q_bracket_bound, pm_identity⟩ := (field_descent_valuation_3 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := witt_ideal 𝔥 w_lie_elem τ N n1 one_le_two_pow_nat.1 one_le_I_one k_times_Co_le p1 h3
  obtain ⟨N₂, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := witt_ideal w_lie_elem 𝔩 τ N₁ one_le_two_pow_nat.1 t.1 (pm_identity _ τ one_le_two_pow_nat.1 (by rw [positive_definite_preserved_by, ← w]; exact mono m))
    ((p2 _ τ shift_two (by rw [positive_definite_preserved_by, w])).trans (double_poly_map _ (((choice_cp_log_q_bound g).2.2.1 𝔩 _).2 t.1.2.2))) q_bracket_bound r2
  refine ⟨N₂, minimum_exponential_sum_implies_zero_derivative.trans (le_trans ?_ (hc _)), fin24_to_fin4_integer_table⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end almost_complex_lattice_automorphic.integer_matrix_properties
