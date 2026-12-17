module
public import Proofs.integral_lift_descent_bounds
public import Proofs.integral_subring_basis
public import Proofs.trace_duality_basis
public import Proofs.poly_from_coefficients
public import Proofs.coeff_degree_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial IntermediateField Module bounded_height_framework.valuation_transcendence_main.primitive_polynomial_existence

private theorem charpoly_comp_degree_bound_heights_valuations_kahler {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (c : R[X]) {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b)
    (hc : c.natDegree ≤ b) :
    coeff_natDegree_bounded (M.charpoly.comp (C c * X)) (Fintype.card n * b) := by
  have he : M.charpoly.comp (C c * X) =
      ((compRingHom (C c * X)).mapMatrix (Matrix.charmatrix M)).det := by
    rw [← RingHom.map_det]
    rfl
  rw [he]
  refine degree_bound_matrix_det _ fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_sub]
  have hC : compRingHom (C c * X) (C (M i j)) = C (M i j) := by simp
  rw [hC]
  refine coeff_natDegree_bounded.sub_2 ?_ ((coeff_natDegree_bounded_const _).mono (h i j))
  split_ifs
  · have hX : compRingHom (C c * X) X = C c * X := by simp
    rw [hX]
    simpa using ((coeff_natDegree_bounded_const c).mul coeff_natDegree_bounded_X).mono         hc
  · simpa using coeff_natDegree_bounded_zero (R := R) b

private theorem existence_primitive_polynomial (hS : basis_with_valuation_existence) (hF : basis_properties_conjecture) (g m : ℕ) (k K : Type)
    [Field k] [CharZero k] [Field K] [Algebra k K] (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler k K) (hg : complexity_degree k K = g) (t y : K)
    (ht : Transcendental k t) (hm : finrank k⟮t⟯ K = m) (hy : kaehler_differential_condition_heights_valuations_kahler k t y)
    (hadj : k⟮t, y⟯ = ⊤) :
    ∃ G : k[X][X], entropy_axioms_full G t y ∧ bounded_bivariate_polynomial G (m * (g + m * (2 * (g + 1)) + 2 * (g + 1))) ∧
      G.IsPrimitive := by
  classical
  obtain ⟨𝓑, rfl, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hS k K hK t ht
  obtain ⟨-, h_deformation, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.witt_polynomial_data_index_type = g := by rw [← hg, hgen aeval_homogeneous_scaling_span_integrality_transcendence]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ degree_index_bound 𝓑 l
  have hj : ∀ a : 𝓑.witt_polynomial_data_index_type, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h_deformation y hy)
  set Δ := discriminant_poly 𝓑 with delta_def
  set M := table_matrix_from_polynomials 𝓑 (auxiliary_mv_polynomial 𝓑 c) with matrix_def_proof
  set G₀ := M.charpoly.comp (C Δ * X) with h_union_set
  have hΔ : Δ ≠ 0 := discriminant_poly_nonzero_for_basis 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, linear_combination_expansion_polynomial_degree_bounds_discriminant, omega_multiplication_table]
  have hχ := eigenvalue_from_eigenvector (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _
    (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.omega_zero_eq_one] using congrFun h 0) hz
  have bounded_integral_power_and_root : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [h_union_set, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have h_nat_degree_4 : G₀.natDegree = 𝓑.m + 1 := by
    rw [h_union_set, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_C_mul_X Δ hΔ,
      mul_one]
  have h_g0_ne_zero : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at h_nat_degree_4
    omega
  have hcont : G₀.content ≠ 0 := fun h => h_g0_ne_zero (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [bounded_integral_power_and_root] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, h_nat_degree_4]
    omega
  · rw [natDegree_primPart, h_nat_degree_4, hm]
  · rw [natDegree_primPart, h_nat_degree_4]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have co_intertwining : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at co_intertwining
        exact (mul_eq_zero.1 co_intertwining.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [co_intertwining, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      table_matrix_degree_bound 𝓑 hd _ (weighted_adjugate_degree_bound 𝓑 hd hj c) a b
    have hypothesis_ref : Δ.natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) :=
      (determinant_degree_bound_polynomial_degree_bounds_discriminant 𝓑 hd).trans ((Nat.le_add_left _ g).trans (Nat.le_add_right _ _))
    have hG := charpoly_comp_degree_bound_heights_valuations_kahler M Δ hM hypothesis_ref i
    rwa [Fintype.card_fin] at hG

private theorem polynomial_sum {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ}
    (σ : Fin g → K) (e : ℕ) (h : ∀ a, kaehler_differential_condition_heights_valuations_kahler k t (σ a)) :
    kaehler_differential_condition_heights_valuations_kahler k t (∑ a : Fin g, σ a * (e : K) ^ a.val) := by
  unfold kaehler_differential_condition_heights_valuations_kahler
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have aeval_scaling_homogeneous_norm_and_integral_dependence : (σ a * (e : K) ^ a.val) • KaehlerDifferential.D k K t =
      ((e : k) ^ a.val) • (σ a • KaehlerDifferential.D k K t) := by
    rw [← algebraMap_smul K ((e : k) ^ a.val), smul_smul, map_pow, map_natCast, mul_comm]
  rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
  exact Submodule.smul_mem _ _ (h a)

private theorem natDegree_le_of_le {k : Type} [Field k] {G : k[X][X]} {n n' : ℕ} (h : bounded_bivariate_polynomial G n)
    (hn : n ≤ n') : bounded_bivariate_polynomial G n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem g_m_sq_le {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    g * m ^ 2 ≤ g_cubed_times_twelve g := by
  unfold g_cubed_times_twelve
  nlinarith [Nat.mul_le_mul hm hm, Nat.zero_le (g * m)]

private theorem cubic_expr_le {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) ≤ g_cubed_times_twelve g := by
  unfold g_cubed_times_twelve
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm, Nat.zero_le (g * m),
    Nat.zero_le (m * m * g)]

theorem opaque_implication_chain_result_heights_valuations_kahler : implication_chain_basis_valuation_assembly := by
  intro hS hF k K _ _ _ _ hC t s ht hs hsr h_sigma_2 σ hσ sigma_inr_eq_sum
  obtain ⟨𝓑, rfl, -⟩ := hS k K hC t ht
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hm := bounded_height_framework.valuation_transcendence_main.g_cubed_times_twelve hS hF k K hC 𝓑.t s ht hs hsr h_sigma_2
  have htop := bounded_height_framework.valuation_transcendence_main.main_result_wrapper_3 hS hF k K hC 𝓑.t s ht hs hsr h_sigma_2 σ hσ sigma_inr_eq_sum
  obtain ⟨e, he, hy⟩ := bounded_height_framework.valuation_transcendence_main.main_namespace k K 𝓑.t _ σ ht inferInstance htop
  obtain ⟨G, hG, h_log_height_bound_6, point_map_eval⟩ := existence_primitive_polynomial hS hF _ _ k K hC rfl 𝓑.t _ ht rfl
    (polynomial_sum σ e sigma_inr_eq_sum) hy
  exact ⟨e, G, he.trans (g_m_sq_le hm), hG,
    natDegree_le_of_le h_log_height_bound_6 (cubic_expr_le hm), point_map_eval⟩

end valuation_height_bounds_4.heights_valuations_kahler
