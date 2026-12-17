import Proofs.irreducibility_degree_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open bounded_height_framework.D hiding polynomial_system_hypotheses cost_structure ceiling_quotient_formula arithmetic_expression_p_a_N closure_properties_root_height_bounds_3 nondivisibility_under_bound matrix_column_space existence_with_degree_constraints nonvanishing_factorization coefficient_congruence_refinement
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem derivative_coeff_root_height_bounds_3_4 (u : K[X][X]) (n : ℕ) : (coeff_derivative_sum u).coeff n = derivative (u.coeff n) := by
  unfold coeff_derivative_sum
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem derivative_additive_root_height_bounds_3_4 (u v : K[X][X]) : coeff_derivative_sum (u + v) = coeff_derivative_sum u + coeff_derivative_sum v := by
  ext1 n; simp only [derivative_coeff_root_height_bounds_3_4, coeff_add, derivative_add]

private theorem derivative_neg_2 (u : K[X][X]) : coeff_derivative_sum (-u) = -coeff_derivative_sum u := by
  ext1 n; simp only [derivative_coeff_root_height_bounds_3_4, coeff_neg, derivative_neg]

private theorem derivative_levniz_rule_root_height_bounds_3 (u v : K[X][X]) : coeff_derivative_sum (u * v) = coeff_derivative_sum u * v + u * coeff_derivative_sum v := by
  ext1 n
  simp only [derivative_coeff_root_height_bounds_3_4, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem derivative_of_constant_root_height_bounds_3 (f : K[X]) : coeff_derivative_sum (C f) = C (derivative f) := by
  ext1 n; rw [derivative_coeff_root_height_bounds_3_4, coeff_C, coeff_C]; split_ifs <;> simp

private theorem frobenius_additive_root_height_bounds_3 (G u v : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u + v) = wronskian_like_expression_root_height_bounds_3_3 G u + wronskian_like_expression_root_height_bounds_3_3 G v := by
  simp only [wronskian_like_expression_root_height_bounds_3_3, derivative_additive_root_height_bounds_3_4, derivative_add]; ring

private theorem frobenius_subtractive (G u v : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u - v) = wronskian_like_expression_root_height_bounds_3_3 G u - wronskian_like_expression_root_height_bounds_3_3 G v := by
  simp only [wronskian_like_expression_root_height_bounds_3_3, sub_eq_add_neg, derivative_additive_root_height_bounds_3_4, derivative_neg_2, derivative_add, derivative_neg]; ring

private theorem frobenius_map_zero_root_height_bounds_3 (G : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G 0 = 0 := by
  have h := frobenius_additive_root_height_bounds_3 G 0 0
  rw [add_zero] at h
  linear_combination -h

private theorem frobenius_map_finset_sum (G : K[X][X]) (s : Finset ℕ) (f : ℕ → K[X][X]) :
    wronskian_like_expression_root_height_bounds_3_3 G (∑ i ∈ s, f i) = ∑ i ∈ s, wronskian_like_expression_root_height_bounds_3_3 G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, frobenius_map_zero_root_height_bounds_3]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, frobenius_additive_root_height_bounds_3, ih]

private theorem frobenius_levniz_rule (G u v : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u * v) = wronskian_like_expression_root_height_bounds_3_3 G u * v + u * wronskian_like_expression_root_height_bounds_3_3 G v := by
  simp only [wronskian_like_expression_root_height_bounds_3_3, derivative_levniz_rule_root_height_bounds_3, derivative_mul]; ring

private theorem frobenius_of_self_is_zero (G : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G G = 0 := by
  simp only [wronskian_like_expression_root_height_bounds_3_3]; ring

private theorem frobenius_map_constant (G : K[X][X]) (f : K[X]) : wronskian_like_expression_root_height_bounds_3_3 G (C f) = derivative G * C (derivative f) := by
  simp only [wronskian_like_expression_root_height_bounds_3_3, derivative_of_constant_root_height_bounds_3, derivative_C, mul_zero, sub_zero]

private theorem frobenius_power_rule (G u : K[X][X]) (k : ℕ) :
    wronskian_like_expression_root_height_bounds_3_3 G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * wronskian_like_expression_root_height_bounds_3_3 G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, frobenius_levniz_rule, ih]; push_cast; ring

private theorem frobenius_pth_power_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have h0 : ((k + 1 : ℕ) : K[X][X]) = 0 := by rw [← hk]; exact CharP.cast_eq_zero _ p
  rw [hk, frobenius_power_rule, h0, zero_mul, zero_mul]

private theorem frobenius_map_divisibility_root_height_bounds_3 (G w : K[X][X]) (h : G ∣ w) : G ∣ wronskian_like_expression_root_height_bounds_3_3 G w := by
  obtain ⟨v, rfl⟩ := h
  rw [frobenius_levniz_rule, frobenius_of_self_is_zero, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem frobenius_map_const_times_x_pow_p (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X]) (f : K[X]) (i : ℕ) :
    wronskian_like_expression_root_height_bounds_3_3 G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [frobenius_levniz_rule, frobenius_map_constant, show (X : K[X][X]) ^ (p * i) = (X ^ i) ^ p from pow_mul' _ _ _, frobenius_pth_power_zero p]
  ring

end Derivation

private theorem derivative_ne_x_pow_p_mul_m_pow_p {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m : K[X]) (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (fun q => q.coeff (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ]
    refine (CharP.cast_eq_zero_iff K p _).2 ⟨m.natDegree + 1, ?_⟩
    zify [hp1]; ring
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem irreducible_poly_quotient_ring_structure {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ)
    (G : K[X][X]) (h_nat_degree_bound_2 : G.Monic) (total_coeff_degree : G.natDegree = N) (hirr : Irreducible G) (hN : 0 < N)
    (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let quasi_regular_sequence : F[X] := G.map φ
  have h_quasi_regular : quasi_regular_sequence.Monic := h_nat_degree_bound_2.map φ
  have nat_degree_eq_n : quasi_regular_sequence.natDegree = N := by rw [h_nat_degree_bound_2.natDegree_map]; exact total_coeff_degree
  have h_irreducible_3 : Irreducible quasi_regular_sequence := (h_nat_degree_bound_2.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible quasi_regular_sequence) := ⟨h_irreducible_3⟩
  have h_seq_ne_zero : quasi_regular_sequence ≠ 0 := h_quasi_regular.ne_zero
  let L := AdjoinRoot quasi_regular_sequence
  let ι : K[X][X] →+* L := (AdjoinRoot.mk quasi_regular_sequence).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := by
    intro w
    change AdjoinRoot.mk quasi_regular_sequence (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ h_nat_degree_bound_2
  have iota_map_commutes : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := by
    intro h
    change AdjoinRoot.mk quasi_regular_sequence ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have h_root_eq : ι X = AdjoinRoot.root quasi_regular_sequence := by
    change AdjoinRoot.mk quasi_regular_sequence ((X : K[X][X]).map φ) = _
    rw [map_X, AdjoinRoot.mk_X]
  have homogeneous_poly_deriv_at_zero : derivative quasi_regular_sequence ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hsep : quasi_regular_sequence.Separable := (separable_iff_derivative_ne_zero h_irreducible_3).2 homogeneous_poly_deriv_at_zero
  let s : L := AdjoinRoot.root quasi_regular_sequence
  have exists_orthogonal_nilpotent_element : minpoly F s = quasi_regular_sequence :=
    (minpoly.eq_of_irreducible_of_monic h_irreducible_3 (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) h_quasi_regular).symm
  have h_is_separable : IsSeparable F s := by unfold IsSeparable; rw [exists_orthogonal_nilpotent_element]; exact hsep
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L h_is_separable p]
    exact IntermediateField.adjoin_root_eq_top quasi_regular_sequence
  let pb := AdjoinRoot.powerBasis h_seq_ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, nat_degree_eq_n]
  have h_sigma_8 : IsIntegral F (s ^ p) := IsIntegral.of_finite F _
  have h_last_obtained : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank h_sigma_8, htop, IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) := by
    have := linearIndependent_pow (K := F) (s ^ p)
    rw [h_last_obtained] at this; exact this
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_sum_image : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := by
    intro f
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, iota_map_commutes, h_root_eq, Algebra.smul_def, pow_mul]
  have h_deformation : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) (fun i : Fin N => B.repr y i)
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [h_sum_image]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨b, hb, f, hf⟩ := h_deformation (ι u)
    refine ⟨b, hb, f, (hι _).1 ?_⟩
    rw [map_sub, map_mul, iota_map_commutes, hf, sub_self]
  · intro f hf i hi
    rw [← hι, h_sum_image] at hf
    have := Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩
    exact hφ (this.trans (map_zero φ).symm)
  · intro R' hR'
    have kernel_nonzero : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := h_deformation (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, iota_map_commutes, ← hf, mul_left_comm, mul_inv_cancel₀ kernel_nonzero, mul_one, sub_self]

theorem nondivisibility_under_bound_holds : nondivisibility_under_bound := by
  intro K _ _ p _ _ a N G b c Δ hA hp R R' hR' log_height_division_bound
  have hpp : p.Prime := Fact.out
  have valuation_bound_submodule_2 : 0 < N := by have := hA.N2; omega
  have h_intro_26 : N < p := by
    have h1 := hA.a1
    have h2 : N ≤ 30 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 30 * a * (N * N) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) (Nat.le_mul_of_pos_left N valuation_bound_submodule_2)
        _ = 30 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff (N - 1)) h0
    simp only [coeff_derivative, coeff_zero] at h1
    have hN1 : N - 1 + 1 = N := by omega
    have hc : ((N - 1 : ℕ) : K[X]) + 1 = (N : K[X]) := by rw [← Nat.cast_succ]; exact congrArg Nat.cast hN1
    rw [hN1, hc, ← hA.deg, hA.monic.coeff_natDegree, one_mul, hA.deg] at h1
    have hdvd : p ∣ N := (CharP.cast_eq_zero_iff K[X] p N).1 h1
    exact absurd (Nat.le_of_dvd valuation_bound_submodule_2 hdvd) (by omega)
  have h_thousand_le : ¬ G ∣ derivative G := by
    intro h
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.deg]; omega)
    omega
  have point_map_eval : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible_of_monic_mod_maximal
  obtain ⟨h_deformation, hind, hinv⟩ := irreducible_poly_quotient_ring_structure p N G hA.monic hA.deg hA.irreducible_of_monic_mod_maximal valuation_bound_submodule_2 hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have from_membership : p - 1 = k + 1 := by omega
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : wronskian_like_expression_root_height_bounds_3_3 G u = S ^ p * R' ^ k * (R' * wronskian_like_expression_root_height_bounds_3_3 G R - R * wronskian_like_expression_root_height_bounds_3_3 G R') := by
    rw [hu, from_membership, frobenius_levniz_rule, frobenius_pth_power_zero p, frobenius_levniz_rule, frobenius_power_rule]
    linear_combination (R * R' ^ k * wronskian_like_expression_root_height_bounds_3_3 G R' * S ^ p) * hcast
  have cross_product_proportionality : G ∣ wronskian_like_expression_root_height_bounds_3_3 G u - derivative G * point_to_local_hom p * C n ^ p := by
    have e : wronskian_like_expression_root_height_bounds_3_3 G u - derivative G * point_to_local_hom p * C n ^ p =
        S ^ p * R' ^ k * (R' * wronskian_like_expression_root_height_bounds_3_3 G R - R * wronskian_like_expression_root_height_bounds_3_3 G R' - derivative G * point_to_local_hom p * R' ^ 2) +
          derivative G * point_to_local_hom p * ((R' * S) ^ p - C n ^ p) := by
      have h_submodule_pow_le : R' ^ p = R' ^ k * R' ^ 2 := by rw [hk, pow_add]
      rw [hdu, mul_pow, h_submodule_pow_le]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right log_height_division_bound _)
      (dvd_mul_of_dvd_right (dvd_trans hSn (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := h_deformation u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have graded_eigenvector_fixed : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl (fun i _ => ?_))
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have divisibility : G ∣ C (h ^ p) * wronskian_like_expression_root_height_bounds_3_3 G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have h_aeval_eq_2 : wronskian_like_expression_root_height_bounds_3_3 G (C (h ^ p)) = 0 := by rw [map_pow]; exact frobenius_pth_power_zero p G _
    have := frobenius_map_divisibility_root_height_bounds_3 G _ graded_eigenvector_fixed
    rwa [frobenius_subtractive, frobenius_levniz_rule, frobenius_map_finset_sum, h_aeval_eq_2, zero_mul, zero_add,
      Finset.sum_congr rfl (fun i _ => frobenius_map_const_times_x_pow_p p G (f' i) i)] at this
  have h_g_dvd_deriv : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (wronskian_like_expression_root_height_bounds_3_3 G u - derivative G * point_to_local_hom p * C n ^ p) -
          (C (h ^ p) * wronskian_like_expression_root_height_bounds_3_3 G u - ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]; simp only [point_to_local_hom, map_mul, map_pow]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right cross_product_proportionality _) divisibility
  have coprime_wronskian_contradiction := (point_map_eval.dvd_or_dvd h_g_dvd_deriv).resolve_left h_thousand_le
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i => if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p
    else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) - C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ coprime_wronskian_contradiction) 0 valuation_bound_submodule_2
  simp only [e, ↓reduceIte] at h0
  have k_nonneg : derivative (f' 0) = X ^ (p - 1) * (h * n) ^ p := by
    rw [mul_pow]; linear_combination h0
  exact derivative_ne_x_pow_p_mul_m_pow_p p (h * n) (mul_ne_zero hh hn) (f' 0) k_nonneg

end bounded_height_framework.irreducibility_height_bounds
