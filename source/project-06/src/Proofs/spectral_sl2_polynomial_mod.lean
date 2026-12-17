import Proofs.irreducibility_degree_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open bounded_height_framework.D hiding polynomial_system_hypotheses cost_structure ceiling_quotient_formula arithmetic_expression_p_a_N closure_properties_root_height_bounds_3 nondivisibility_under_bound matrix_column_space existence_with_degree_constraints nonvanishing_factorization coefficient_congruence_refinement
open Polynomial

section
variable {K : Type} [Field K]

private theorem congr_degree {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : nnreal_weighted_index a n u) : nnreal_weighted_index a m u := h ▸ hu

private theorem mod_sub_divisible {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem eval_mod_eq_eval {G : K[X][X]} {t0 s0 : K} (h0 : eval_polynomial_at_pair G t0 s0 = 0) (u : K[X][X]) :
    eval_polynomial_at_pair (u %ₘ G) t0 s0 = eval_polynomial_at_pair u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [eval_polynomial_at_pair, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem polynomial_mod_reduction {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs vanishing_of_t_entries R R' : K[X][X]}
    (h : homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries R R') : homogeneous_eval_membership_relation p G b c Δ q qs vanishing_of_t_entries (R %ₘ G) (R' %ₘ G) := by
  unfold D.homogeneous_eval_membership_relation at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (mod_sub_divisible R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (mod_sub_divisible R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem coeffwise_mod_decomposition (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have log_height_division_bound : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have infimum_related_value : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, infimum_related_value⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, log_height_division_bound, infimum_related_value]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem coeffwise_mod_degree_bound {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : nnreal_weighted_index a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have epsilon_bound_v2 : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have total_coeff_degree : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a epsilon_bound_v2
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem norm_invertibility {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem coprime_modular_inverse {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ lattice_reindexing_linear_maps : K[X][X], G ∣ C h - H * lattice_reindexing_linear_maps := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := norm_invertibility pb.basis (AdjoinRoot.mk G H)
    obtain ⟨lattice_reindexing_linear_maps, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨lattice_reindexing_linear_maps, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem composition_degree (h0 : auxiliary_weight_bounds) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : nnreal_weighted_index a (a * N) G) (hu : nnreal_weighted_index a n u) :
    nnreal_weighted_index a (n + a * N - a - 1) (wronskian_like_expression_root_height_bounds_3_3 G u) := by
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, -, hdt, homogeneous_poly_deriv_at_zero, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (homogeneous_poly_deriv_at_zero _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (homogeneous_poly_deriv_at_zero _ _ hu)
  exact (bound_add_diophantine_approximation_bounds_7 _ _ _ (congr_degree (by ring) e1) (congr_degree (by ring) e2)).2

private theorem remainder_degree_bound_root_height_bounds_3 (h0 : auxiliary_weight_bounds) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : nnreal_weighted_index a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : nnreal_weighted_index a n X) :
    nnreal_weighted_index a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, infimum_related_value, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (infimum_related_value N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (congr_degree (by ring) hw)

end

theorem main_theorem_29 (h0 : auxiliary_weight_bounds) (h2 : existence_with_degree_constraints) (h3 : closure_properties_root_height_bounds_3) (h4 : nondivisibility_under_bound) : nonvanishing_factorization := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 h_min_spec hΔ
  obtain ⟨hmul, bound_add_diophantine_approximation_bounds_7, hmono, -, homogeneous_poly_deriv_at_zero, -, -, h_nat_degree_bound_2⟩ := h0 K a
  obtain ⟨q, qs, vanishing_of_t_entries, R, R', hrep, ⟨h_partial_choice, vanishing_pair⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨moller_character_formula, h_linear_map_3, hsum, house_one_le_one_house_function_and_theta_polynomials⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have imaginary_part_inequality : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
  have h_orthogonal_nilpotent : (p : ℤ) ≤ degree_shift_bound_irreducibility_height_bounds p N := by exact_mod_cast Nat.le_add_right p _
  have hk : ((ceiling_quotient_formula p N + 2 * a * N : ℕ) : ℤ) = (ceiling_quotient_formula p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have specialized_vector : nnreal_weighted_index a (a * N - a) (derivative G) := homogeneous_poly_deriv_at_zero _ _ hA.coeff_of_eval2_result
  have ad_Z_nilpotent_and_orthogonality : nnreal_weighted_index a ((p - 1 : ℕ) : ℤ) (point_to_local_hom p : K[X][X]) := by
    have := h_nat_degree_bound_2 (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have dioph_bound := (bound_add_diophantine_approximation_bounds_7 _ _ _ (composition_degree h0 hA.coeff_of_eval2_result h_partial_choice)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ specialized_vector ad_Z_nilpotent_and_orthogonality) vanishing_pair))).2
  have composition_degree_eq := composition_degree h0 hA.coeff_of_eval2_result vanishing_pair
  obtain ⟨h, hh, lattice_reindexing_linear_maps, hHs⟩ := coprime_modular_inverse hA.monic hA.irreducible_of_monic_mod_maximal hH
  obtain ⟨A1, h_a1_exists⟩ : ∃ A1, A1 = (C (Δ ^ p) * lattice_reindexing_linear_maps * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, h_a2_eq⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * lattice_reindexing_linear_maps * wronskian_like_expression_root_height_bounds_3_3 G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, product_triple_le, hA1, rho_cont_diff⟩ := coeffwise_mod_decomposition h A1
  obtain ⟨double_poly_map, rho_eq_s_on_G2, hA2, h_pow_bound_4⟩ := coeffwise_mod_decomposition h A2
  have wronskian_valuation_bounds_2 : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have h_nat_degree_lt_n : A1.natDegree < N := by
    rw [h_a1_exists, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic wronskian_valuation_bounds_2
  have nat_degree_lt_n : A2.natDegree < N := by
    rw [h_a2_eq, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic wronskian_valuation_bounds_2
  have coeff_mod_bound := coeffwise_mod_degree_bound (a := a) hh h_nat_degree_lt_n rho_cont_diff
  have h_coeff_bound_11 := coeffwise_mod_degree_bound (a := a) hh nat_degree_lt_n h_pow_bound_4
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * lattice_reindexing_linear_maps * R' := by
    rw [h_a1_exists]
    exact mod_sub_divisible _
  have d2 : G ∣ A2 + C (Δ ^ p) * lattice_reindexing_linear_maps * wronskian_like_expression_root_height_bounds_3_3 G R' := by
    rw [h_a2_eq, ← sub_neg_eq_add]
    exact mod_sub_divisible _
  have moller_formula := moller_character_formula q qs vanishing_of_t_entries R R' hrep
  have poly_f := polynomial_mod_reduction (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ house_one_le_one_house_function_and_theta_polynomials (h_linear_map_3 (-m1) _ _ _ _ _ moller_formula))
    (h_linear_map_3 (-double_poly_map) _ _ _ _ _ hrep))
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') + -double_poly_map * R) -
      (product_triple_le * (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') + rho_eq_s_on_G2 * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') + -double_poly_map * R) -
        (product_triple_le * (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') + rho_eq_s_on_G2 * R) =
        C (Δ ^ p) * (C h - (R' * wronskian_like_expression_root_height_bounds_3_3 G R - R * wronskian_like_expression_root_height_bounds_3_3 G R' - derivative G * point_to_local_hom p * R' ^ 2) * lattice_reindexing_linear_maps) -
          (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') * (A1 - C (Δ ^ p) * lattice_reindexing_linear_maps * R') -
          R * (A2 + C (Δ ^ p) * lattice_reindexing_linear_maps * wronskian_like_expression_root_height_bounds_3_3 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have formalDerivative2 : G ∣ C h * (0 + -m1 * wronskian_like_expression_root_height_bounds_3_3 G R' + -double_poly_map * R') - (product_triple_le * wronskian_like_expression_root_height_bounds_3_3 G R' + rho_eq_s_on_G2 * R') := by
    have e : C h * (0 + -m1 * wronskian_like_expression_root_height_bounds_3_3 G R' + -double_poly_map * R') - (product_triple_le * wronskian_like_expression_root_height_bounds_3_3 G R' + rho_eq_s_on_G2 * R') =
        -(wronskian_like_expression_root_height_bounds_3_3 G R' * (A1 - C (Δ ^ p) * lattice_reindexing_linear_maps * R')) - R' * (A2 + C (Δ ^ p) * lattice_reindexing_linear_maps * wronskian_like_expression_root_height_bounds_3_3 G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have h_approx_bound_14 := (bound_add_diophantine_approximation_bounds_7 _ _ _ (hmul _ _ _ _ coeff_mod_bound dioph_bound) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_coeff_bound_11 h_partial_choice))).1
  have h_bound_47 := (bound_add_diophantine_approximation_bounds_7 _ _ _ (hmul _ _ _ _ coeff_mod_bound composition_degree_eq) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_coeff_bound_11 vanishing_pair))).1
  have h_degree_bound_15 := remainder_degree_bound_root_height_bounds_3 h0 hA.monic hA.deg hA.coeff_of_eval2_result hh dX h_approx_bound_14
  have remainder_degree_bound := remainder_degree_bound_root_height_bounds_3 h0 hA.monic hA.deg hA.coeff_of_eval2_result hh formalDerivative2 h_bound_47
  by_cases boolean_component_weight : eval_polynomial_at_pair R t0 s0 + eval_polynomial_at_pair R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, vanishing_of_t_entries, R, R', hrep, And.intro (hmono _ _ _ (by linarith) h_partial_choice) (hmono _ _ _ (by linarith) vanishing_pair), boolean_component_weight⟩
  by_cases h_forall_k_j : eval_polynomial_at_pair (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') t0 s0 + eval_polynomial_at_pair (wronskian_like_expression_root_height_bounds_3_3 G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, moller_formula, And.intro (hmono _ _ _ (by linarith) dioph_bound) (hmono _ _ _ (by linarith) composition_degree_eq), h_forall_k_j⟩
  refine ⟨_, _, _, _, _, poly_f, And.intro (hmono _ _ _ (by linarith) h_degree_bound_15) (hmono _ _ _ (by linarith) remainder_degree_bound), ?_⟩
  rw [eval_mod_eq_eval h_min_spec, eval_mod_eq_eval h_min_spec]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [eval_polynomial_at_pair, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz boolean_component_weight h_forall_k_j
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_forall_k_j + ((double_poly_map.eval (C s0)).eval t0) * boolean_component_weight

end bounded_height_framework.irreducibility_height_bounds
