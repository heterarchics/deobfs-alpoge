module
public import Proofs.cone_polynomial_bound
public import Proofs.perturbed_var_map_bounds
public import Proofs.finite_place_height_bound_3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

private theorem coeff_in_reduction_ring {g d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {l : HeightOneSpectrum (𝓞 X.F)}
    (r : reduction_data_structure_linear_recurrence_and_polynomial_bounds X.K X.convex_closure X.L l) {p : X.F[X]} {q : r.reduction.base_valuation_subring[X]}
    (hpq : q.map (algebraMap _ X.convex_closure) = p.map (algebraMap X.F X.convex_closure)) (i : ℕ) :
    algebraMap X.F X.L (p.coeff i) ∈ r.reduction.W := by
  have h := congrArg (fun t => t.coeff i) hpq
  simp only [coeff_map] at h
  rw [IsScalarTower.algebraMap_apply X.F X.convex_closure X.L, ← h]
  exact ValuationSubring.mem_comap.1 (q.coeff i).2

private theorem aeval_in_valuation_subring_perturbed_var_map_bounds {g d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {W : ValuationSubring X.L} {x : X.K}
    (hx : algebraMap X.K X.L x ∈ W) {p : X.F[X]} (hp : ∀ i, algebraMap X.F X.L (p.coeff i) ∈ W) :
    algebraMap X.K X.L (aeval x p) ∈ W := by
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (hp i) (pow_mem hx _)

private theorem div_unit_in_valuation_subring {L : Type} [Field L] (W : ValuationSubring L) {a b : L} (ha : a ∈ W)
    (hb : W.valuation b = 1) : a / b ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rw [map_div₀, hb, div_one]
  exact ha

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {C : global_covering_structure la X e}
  {f : fiber_index_type s.σ.g → X.K} {b : coefficient_data s X.F} {P : pair_data_linear_recurrence_and_polynomial_bounds X.F} {J : ℝ} (he : X.generating_condition_with_local J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem structure_degree_aeval_condition.entry_le_one {N : X.F[X][Y]} {u : X.K} (h : C.structure_degree_aeval_condition (C.pair l).1 N u)
    (hu : algebraMap X.K X.L u ∈ (X.place l hl).reduction.W) : ∀ z ∈ bivariate_coeff_range N, FinitePlace.mk l z ≤ 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [finite_place_mk_le_one_iff_valuation_le_one]
  by_cases hN : N = 0
  · simp [hN]
  have hg := C.valuation_membership_property_perturbed_var_map_bounds he hl
  have total_coeff_degree : N.natDegree < (C.build_frame (.inl (C.pair l).1)).intermediate_bound := by
    rw [C.equals_sigma_times, graph_data_with_weight_condition.weight_map_extended_vertex_fiber_types, Sum.elim_inl, mul_one]
    exact (natDegree_lt_iff_degree_lt hN).2 h.degree_lt
  have hmem : aevalAeval (C.build_frame (.inl (C.pair l).1)).T (C.eval2_at_gamma (C.pair l).1) N ∈
      (X.place l hl).reduction.W.comap (algebraMap X.K X.L) := by
    change algebraMap X.K X.L (aevalAeval (C.eval_at_gamma (C.pair l).1) (C.eval2_at_gamma (C.pair l).1) N) ∈
      (X.place l hl).reduction.W
    rw [h.eq]
    exact hu
  exact hg.valuation_subring_cond N total_coeff_degree hmem j i

theorem structure_main_properties.entry_le_one (h : C.structure_main_properties (C.pair l).1 (C.pair l).2 P) (hb : C.branch_consistency_condition f b)
    (hf : ∀ i, f i ∈ X.closure_system_sublattice l hl i.1.1) (hU : FinitePlace.mk l b.U ≤ 1) :
    ∀ z ∈ P.curry_at_pair b (C.pair l).1 s.four_sigma_squared, FinitePlace.mk l z ≤ 1 := by
  obtain ⟨e', G, G', coroot_commutes_with_other_e, hG, -, -⟩ := C.setoid_ker_on_subset l hl
  have hr := C.distance_is_little_o he hl (C.pair l).1 coroot_commutes_with_other_e hG
  have hp := C.pair_property_holds_perturbed_var_map_bounds he hl
  obtain ⟨m, n, hm, hmn, hmm, hnn⟩ := hp.coprime
  have key : ∀ z : X.F, algebraMap X.F X.L z ∈ (X.place l hl).reduction.W → FinitePlace.mk l z ≤ 1 :=
    fun z hz => (finite_place_mk_le_one_iff_valuation_le_one l z).2 (((X.place l hl).liesOver z).1 hz)
  have measurable_smul_g : algebraMap X.K X.L (C.derivative_aeval_at_gamma (C.pair l).1) ∈ (X.place l hl).reduction.W :=
    (ValuationSubring.valuation_le_one_iff _ _).1 hr.valuation_map_eq_one.le
  have hX : algebraMap X.K X.L (C.eval_at_gamma (C.pair l).1) ∈ (X.place l hl).reduction.W := hr.isPrimitive.mem
  have map_convex_closure : (n ^ s.four_sigma_squared).map (algebraMap _ X.convex_closure) = P.n.map (algebraMap X.F X.convex_closure) := by
    rw [h.n_eq, Polynomial.map_pow, Polynomial.map_pow, hnn]
  have h_map_four_sigma : (m ^ s.four_sigma_squared).map (algebraMap _ X.convex_closure) =
      (P.def_pushforward_compose_group ^ s.four_sigma_squared).map (algebraMap X.F X.convex_closure) := by
    rw [h.cone_projection_eq, Polynomial.map_pow, Polynomial.map_pow, hmm]
  have hn := coeff_in_reduction_ring (X.place l hl) map_convex_closure
  have hpn := coeff_in_reduction_ring (X.place l hl) h_map_four_sigma
  have h_ratio_in_oval (j : Fin 3) : algebraMap X.K X.L (C.ratio_of_coefficients (C.pair l).1 (C.pair l).2 j * C.derivative_aeval_at_gamma (C.pair l).1) ∈
      (X.place l hl).reduction.W := by
    rw [map_mul]
    exact mul_mem (hp.frobenius_cancellation_in_valuation_subring j) measurable_smul_g
  intro z hz
  simp only [pair_data_linear_recurrence_and_polynomial_bounds.curry_at_pair, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
  · exact hU
  · obtain ⟨⟨i, j⟩, rfl⟩ := hz
    rw [hb.eqn_poly]
    exact key _ (hr.coeff_mem j i)
  · exact h.num.entry_le_one he hl (h_ratio_in_oval 1) z hz
  · exact h.den.entry_le_one he hl (h_ratio_in_oval 0) z hz
  · refine h.polar.entry_le_one he hl ?_ z hz
    rw [map_div₀]
    refine div_unit_in_valuation_subring _ (aeval_in_valuation_subring_perturbed_var_map_bounds hX hn) ?_
    rw [map_pow, map_pow, hr.valuation_map_eq_one, one_pow]
  · refine h.wronskian.entry_le_one he hl ?_ z hz
    rw [map_div₀]
    refine div_unit_in_valuation_subring _ ?_ ?_
    · rw [map_mul, map_mul]
      exact mul_mem (aeval_in_valuation_subring_perturbed_var_map_bounds hX hn) (aeval_in_valuation_subring_perturbed_var_map_bounds hX hpn)
    · rw [aeval_factorization_perturbed_var_map_bounds C _ _ h.num h.den]
      simp only [map_mul, map_pow]
      rw [hr.valuation_map_eq_one, hp.h_ratio_2, hp.valuation_exponential_formula]
      simp
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hn i)
  · obtain ⟨i, rfl⟩ := hz
    have hd : (m ^ s.four_sigma_squared).map (algebraMap _ X.convex_closure) ∣
        1 - P.a.map (algebraMap X.F X.convex_closure) * (n ^ s.four_sigma_squared).map (algebraMap _ X.convex_closure) := by
      rw [h_map_four_sigma, map_convex_closure]
      simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap X.F X.convex_closure) h.bezout_identity_for_norm_derivative
    have total_coeff_degree : (P.a.map (algebraMap X.F X.convex_closure)).degree < ((m ^ s.four_sigma_squared).map (algebraMap _ X.convex_closure)).degree := by
      rw [h_map_four_sigma, degree_map, degree_map]
      exact h.degree_lt
    obtain ⟨c, hc⟩ := coefficients_in_range_of_coprime_monic_polys (algebraMap _ X.convex_closure) (hm.pow _) hmn.pow total_coeff_degree hd i
    rw [coeff_map] at hc
    apply key
    rw [IsScalarTower.algebraMap_apply X.F X.convex_closure X.L, ← hc]
    exact ValuationSubring.mem_comap.1 c.2
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hpn i)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hz
    rw [hb.eqn_poly]
    have h_main_bound_3 := C.mod_G_satisfies (C.pair l).1 (b.num_poly (C.pair l).1 (s.basis i))
    refine key _ ((hr.homogeneous_system_solution_existence.approximation_polynomial_coefficient_criterion X.transcendental (X.place l hl).isPrimitive
      hr.isPrimitive (y := C.derivative_aeval_at_gamma (C.pair l).1 ^ (i.1.1 * s.σ.degree_param_map_ring_hom_group)) ?_ (hf i).1 h_main_bound_3.degree_lt ?_).1 (hf i) k j)
    · rw [map_pow, map_pow, hr.valuation_map_eq_one, one_pow]
    · rw [h_main_bound_3.eq, hb.num_poly]

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
