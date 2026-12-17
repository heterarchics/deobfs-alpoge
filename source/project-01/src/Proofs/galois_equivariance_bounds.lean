import Proofs.integer_matrix_props
import Proofs.symplectic_embedding_props
import Proofs.diophantine_lie_ideal_bounds
import Proofs.lie_module_zeta_dependence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.T_structure
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series IntermediateField
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations diophantine_approximation_and_covering inf_and_closed_under_conjunction primitive_root_exp_one_over_8M2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem power_basis_from_adjoin (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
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

theorem equiv_mod_iff_map_eq {N : ℕ} {A B : real_matrix g ℤ} : approx_mod_integer N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem congruence_lifts_to_rational {N : ℕ} {A B : real_matrix g ℤ} (h : approx_mod_integer N A B) : ∃ K, is_integer_matrix_integer_matrix_properties K ∧ int_to_rat_matrix A = int_to_rat_matrix B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := equiv_mod_iff_map_eq.1 h
  exact ⟨int_matrix_to_rat_integer_matrix_properties K, int_matrix_to_rat_is_integer K, by rw [← rank_smul_nat]; exact rank_add _ _⟩
def galois_equivariance_relation (σ : ℂ ≃+* ℂ) (τ : valuation_ring_structure g) : Prop := ∃ (τ' : valuation_ring_structure g) (u : _) (γ : multiplicative_submultiplicative g), is_Galois_equivariant_pair σ τ τ' u ∧ H_det_one γ.1 τ' = τ

theorem main_assembly (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (a1 : field_automorphism_compatibility) {σ : ℂ ≃+* ℂ} {τ : valuation_ring_structure g} {u : ℕ → real_matrix g ℤ} (h : is_Galois_equivariant_pair σ τ τ u) {α : real_matrix g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → is_integer_matrix_integer_matrix_properties (α * int_to_rat_matrix (u N) * α⁻¹)) :
    galois_equivariance_relation σ (mobius_transform_matrix_quadratic_form_bounds α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, ratio_le_sum_cross, -⟩ := a1 M hM dvd_rfl σ _ (equivariance_of_embedding sum_type_cardinality_bound hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := automorphism_symplectic_coherence_torus_fourier_theta_series l1 sum_type_cardinality_bound g σ τ τ τ' u v α hα h ratio_le_sum_cross
  obtain ⟨w, -, hw⟩ := (equiv_iff_symplectic_conj.1 ratio_le_sum_cross).2.2.inv_2 (lattice_polarization_property l1 ratio_le_sum_cross.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : is_integer_matrix_integer_matrix_properties δ := by
    obtain ⟨a, a0, complex_norm_bound⟩ := exists_n_smul_is_integer_matrix δ
    obtain ⟨b, index_three, integral_root_selector⟩ := exists_n_smul_is_integer_matrix α⁻¹
    have theta_nonvanishing_bound : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ theta_nonvanishing_bound ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, h_size_bound_10, e1⟩ := congruence_lifts_to_rational (hc _ theta_nonvanishing_bound)
    obtain ⟨K', h_lift, e2⟩ := congruence_lifts_to_rational (congruent_mod_iff_zmod_eq.2 (((sq_2 _).map_mul _ _).trans ((hw _ theta_nonvanishing_bound).2.trans (sq_2 _).map_one.symm)))
    rw [int_to_rat_mul, show int_to_rat_matrix (1 : real_matrix g ℤ) = 1 from rank_one_integer_matrix_properties] at e2
    rw [int_to_rat_mul, int_to_rat_mul, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have indicator_pair_gaussian_flat_zeta_2 : is_integer_matrix_integer_matrix_properties (int_to_rat_matrix (w (D * (N₀ * (a * b))))) := int_matrix_to_rat_is_integer _
    generalize int_to_rat_matrix (v _) = x, int_to_rat_matrix (u _) = y, int_to_rat_matrix (w _) = x' at *
    have phi_preserves_sum_condition : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have bounded_rational_projection_from_linear_map : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [bounded_rational_projection_from_linear_map, phi_preserves_sum_condition]
    exact ((s.add (((complex_norm_bound.mul h_size_bound_10).mul integral_root_selector).smul _)).mul indicator_pair_gaussian_flat_zeta_2).sub_2 ((complex_norm_bound.mul h_lift).smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (rank_injective_integer_matrix_properties ?_)⟩, ratio_le_sum_cross, ?_⟩
  · rw [rank_mul, rank_mul, rank_ones_matrix]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(sum_type_cardinality_bound g).1, ← e]; exact ((((sum_type_cardinality_bound g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

theorem field_extension_degree_bound_integer_matrix_properties {M : ℕ} {k : field_structure_def} {τ : valuation_ring_structure g} (h : closure_under_ops_analytic_closure_operations M k τ) : bounded_degree_ultraproduct_valuation_measure ⊥ M (Module.finrank ℚ k) τ := by
  have := h.2.1
  let L : IntermediateField (⊥ : Subfield ℂ) ℂ := k.toSubfield.toIntermediateField fun q => bot_le (a := k.toSubfield) q.2
  have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  exact ⟨L, Module.finite_of_finrank_pos (e ▸ Module.finrank_pos), e.ge, h.2.2.2⟩

theorem degree_2 (base : matrix_quadratic_form_bounds.base_transfer_along_lift) (symplectic_action_implies_matrix_en : diophantine_approximation_and_covering) (g : ℕ) : chain_threshold_structure fun M => ∃ C : ℕ, ∀ (k : field_structure_def) (τ : valuation_ring_structure g), FiniteDimensional ℚ k →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_equivariance_relation σ τ) → ∃ k₁, closure_under_ops_analytic_closure_operations M k₁ τ ∧ Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k := by
  obtain ⟨M₀, h0, H⟩ := base g 1 one_pos
  refine ⟨M₀, h0, fun M hM d => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM d
  obtain ⟨C, symplectic_action_implies_matrix_en⟩ := symplectic_action_implies_matrix_en g M 1 𝒯 b hM
  have integer_iterate : IsIntegral ℚ _ := ((primitive_root_exp_one_over_8M2 hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional integer_iterate
  refine ⟨Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C, fun k τ f h => ?_⟩
  obtain ⟨k₁, a, b⟩ := symplectic_action_implies_matrix_en τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance (le_sup_left (b := k) (mem_adjoin_simple_self _ _))
    fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := h σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  refine ⟨k₁, a, b.trans ?_⟩
  rw [Finset.card_singleton, mul_one, mul_right_comm]
  exact Nat.mul_le_mul_right _ (finrank_sup_le _ _)

theorem den (cp_log_q_times_H1_pi_le_q_times : analytic_coordinate_subalgebra) (galois_gl_finite_fiber_3 : galois_gl_finite_fiber) (field_descent_valuation_3 : field_descent_valuation) (lie_algebra_decomp : axiom_dimension_formula) (witt_ideal : lie_ideal_nerette_bound) (base : matrix_quadratic_form_bounds.base_transfer_along_lift) (symplectic_action_implies_matrix_en : diophantine_approximation_and_covering) (blockDiag_sign : matrix_quadratic_form_bounds.trivial_spectrum) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : field_structure_def) (τ : valuation_ring_structure g) (𝔩 : Lie g), FiniteDimensional ℚ k → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_equivariance_relation σ τ) →
      stewart_theorem_identity 𝔩 τ → 𝔩 ≤ matrix_quadratic_form_bounds.minimal_sub_object τ → ∃ N ≤ (Module.finrank ℚ k + 2) ^ c, is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N := by
  obtain ⟨M, hM, H⟩ := inf_and_closed_under_conjunction (degree_2 base symplectic_action_implies_matrix_en g) (blockDiag_sign g)
  obtain ⟨⟨C, dg⟩, a, b, tuple_x⟩ := H M hM dvd_rfl
  obtain ⟨e, witt_ideal⟩ := witt_ideal g
  obtain ⟨c, hc⟩ := power_basis_from_adjoin (((Polynomial.C a * (Polynomial.C C * Polynomial.X) ^ b + 2) ^ e + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c, fun k τ 𝔩 f s t m => ?_⟩
  obtain ⟨k₁, i, d⟩ := dg k τ f s
  obtain ⟨𝔥, N, h1, h2, h3, h4⟩ := tuple_x _ τ i.1 (field_extension_degree_bound_integer_matrix_properties i)
  obtain ⟨m1, rho_inv_mul_eq_one⟩ := (cp_log_q_times_H1_pi_le_q_times g).2.2.2.2 τ i.1
  have n1 := ((lie_algebra_decomp g τ).2.1 _ h1).1
  have real_combined_power_bound := ((lie_algebra_decomp g τ).2.1 _ m1).1
  have mono : ∀ {x y : Lie g}, x ≤ y → shifted_set x τ ⊆ shifted_set y τ := fun l _ p =>
    ⟨p.1, Submodule.span_mono (Set.image_mono l) p.2⟩
  have w : shifted_set (matrix_quadratic_form_bounds.minimal_sub_object τ) τ = shifted_set 𝔥 τ := ((((galois_gl_finite_fiber_3 g _ τ real_combined_power_bound).2.2.2.1 _ n1).2 (mono (rho_inv_mul_eq_one _ h1.2.2))).2 h2.le)
  obtain ⟨w_lie_elem, one_le_I1, one_le_two_pow_nat, one_le_Co_choice_cardinality_bounds_2, K_Co_le⟩ := (field_descent_valuation_3 g 𝔥 τ).1 n1
  obtain ⟨-, p1, p2⟩ := (field_descent_valuation_3 g w_lie_elem τ).2 one_le_two_pow_nat
  obtain ⟨-, field_extension_valuation_closure, existence_of_t_and_pi⟩ := (field_descent_valuation_3 g 𝔩 τ).2 t
  obtain ⟨N₁, r1, r2⟩ := witt_ideal 𝔥 w_lie_elem τ N n1 one_le_two_pow_nat.1 one_le_I1 K_Co_le p1 h3
  obtain ⟨N₂, real_inequality_convexity, zmod4_eval_ring_hom⟩ := witt_ideal w_lie_elem 𝔩 τ N₁ one_le_two_pow_nat.1 t.1 (existence_of_t_and_pi _ τ one_le_two_pow_nat.1 (by rw [one_le_Co_choice_cardinality_bounds_2, ← w]; exact mono m))
    ((p2 _ τ real_combined_power_bound (by rw [one_le_Co_choice_cardinality_bounds_2, w])).trans (rho_inv_mul_eq_one _ (((cp_log_q_times_H1_pi_le_q_times g).2.2.1 𝔩 _).2 t.1.2.2))) field_extension_valuation_closure r2
  refine ⟨N₂, real_inequality_convexity.trans (le_trans ?_ (hc _)), zmod4_eval_ring_hom⟩
  gcongr
  refine r1.trans ?_
  gcongr
  refine h4.trans ?_
  gcongr

end almost_complex_lattice_automorphic.T_structure
