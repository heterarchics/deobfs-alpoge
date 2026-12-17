import Proofs.charpoly_x_action_invariant

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial Module

section
variable {K : Type} [Field K]

private def def_coeff_mod_compose (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

private theorem theorem_coeff_mod_compose_eval (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    def_coeff_mod_compose G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [def_coeff_mod_compose]

private def def_remainder_sum (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (def_coeff_mod_compose G E i x)

private def def_quotient_sum (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

private theorem theorem_polynomial_decomposition {G : K[X][X]} (hG : G.Monic) {N : ℕ}
    (hN : G.natDegree = N) (valuation_bound_submodule_2 : N ≠ 0) (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * def_quotient_sum G E N x + def_remainder_sum G E N x := by
  have wronskian_valuation_bounds_2 : G ≠ 1 := by
    rintro rfl
    exact valuation_bound_submodule_2 (by simpa using hN.symm)
  have h : x %ₘ G = C E * def_quotient_sum G E N x + def_remainder_sum G E N x := by
    rw [as_sum_range' (x %ₘ G) N (hN ▸ natDegree_modByMonic_lt x hG wronskian_valuation_bounds_2), def_quotient_sum, def_remainder_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [theorem_coeff_mod_compose_eval, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div]
  linear_combination -(modByMonic_add_div x G) + h

private theorem theorem_remainder_sum_coeff (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (def_remainder_sum G E N x).coeff i = if i < N then def_coeff_mod_compose G E i x else 0 := by
  simp [def_remainder_sum, coeff_monomial]

private def def_monomial_embedding (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N,
    ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

private theorem theorem_monomial_embedding_eval (N M : ℕ) (v : Fin N → degreeLT K M) :
    def_monomial_embedding N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [def_monomial_embedding, LinearMap.sum_apply]

private def def_adjoin_root_quotient_map (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq',
        RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h,
      Ideal.Quotient.mk_algebraMap]

private theorem theorem_adjoin_root_quotient_map_eval (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    def_adjoin_root_quotient_map G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

private theorem theorem_exists_nonzero_outside_functionals {ι D Q : Type} [Fintype ι] [AddCommGroup D]
    [Module K D] [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K)
    (φ : D →ₗ[K] Q) (h : Fintype.card ι < finrank K (LinearMap.range φ)) :
    ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := fun v boolean_component_weight => by
    rw [LinearMap.mem_ker] at boolean_component_weight ⊢
    by_contra kernel_nonzero
    exact hcon ⟨v, fun j => by simpa using congrFun boolean_component_weight j, kernel_nonzero⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

private theorem theorem_nat_degree_bound_from_trailing_zeros {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

private theorem theorem_sigma_fin_cardinality (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring

private theorem arithmetic_bound_for_height_estimate {p a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N)
    (hp : 12 * a * N ^ 2 < p) :
    2 * (N * (ceil_ratio_p_over_4N p N + 2 * a * N)) + N * (2 * p) + a * (N * (N - 1)) <
      p * (2 * N + 1) := by
  have hk : ceil_ratio_p_over_4N p N * (4 * N) + 1 ≤ p + 4 * N := by
    have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
    unfold ceil_ratio_p_over_4N
    omega
  have hT : a * (N * (N - 1)) ≤ a * (N * N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have four_n_le_bound : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
  have hp' : 12 * (a * (N * N)) < p := by nlinarith
  nlinarith

end

theorem existence_of_factorization_with_irreducible_remainder {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : setup_conditions_root_height_bound_homogenization p a N G b c Δ) (hp : 12 * a * N ^ 2 < p) :
    ∃ q qs vanishing_of_t_entries R R' : K[X][X], divisibility_pair p G b c Δ q qs vanishing_of_t_entries R R' ∧
      degree_bound_pair p a N ((ceil_ratio_p_over_4N p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G
        ∣ R' := by
  have valuation_bound_submodule_2 : N ≠ 0 := by have := hA.two_le; omega
  have hδ : 0 < p * (a * N * (N - 1)) := Nat.mul_pos (Fact.out : p.Prime).pos
    (Nat.mul_pos (Nat.mul_pos hA.one_le (by omega)) (by have := hA.two_le; omega))
  have h_ne_zero_right : Δ ≠ 0 := by
    rintro rfl
    have h := hA.h_nat_degree_eq
    rw [natDegree_zero] at h
    exact hδ.ne' (by rw [← h, mul_zero])
  set E := Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹ with hE
  set w := (leadingCoeff (Δ ^ p))⁻¹
  have he_exists : E.Monic := monic_mul_leadingCoeff_inv (pow_ne_zero _ h_ne_zero_right)
  have hM : E.natDegree = p * (a * N * (N - 1)) := by
    rw [hE, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h_ne_zero_right))),
      natDegree_pow, hA.h_nat_degree_eq]
  have fourier_parity : E ≠ 1 := by
    rintro h
    rw [h, natDegree_one] at hM
    exact hδ.ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp
      hA.irreducible)
  have adjoin_root_factor : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.divisibility_condition
  have corollary_Q : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, adjoin_root_factor, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 h_ne_zero_right)
    rw [natDegree_C, hA.natDegree_eq] at h2
    exact valuation_bound_submodule_2 (Nat.le_zero.1 h2)
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := fun z => by
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hE, map_mul, map_pow, adjoin_root_factor]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, def_coeff_mod_compose G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, theorem_coeff_mod_compose_eval, ← degree_eq_natDegree he_exists.ne_zero]
    exact degree_modByMonic_lt _ he_exists
  have hlt : ∀ i x, (def_coeff_mod_compose G E i x).natDegree < E.natDegree := fun i x => by
    rw [theorem_coeff_mod_compose_eval]
    exact natDegree_modByMonic_lt _ he_exists fourier_parity
  set S := def_monomial_embedding N E.natDegree (K := K)
  have hsurj : LinearMap.range ((def_adjoin_root_quotient_map G I).comp S) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨def_coeff_mod_compose G E i x, hmem i x⟩, ?_⟩
    have h1 : S (fun i => ⟨def_coeff_mod_compose G E i x, hmem i x⟩) = def_remainder_sum G E N x := by
      rw [theorem_monomial_embedding_eval, def_remainder_sum]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (def_coeff_mod_compose G E i x)) N
    have hx := theorem_polynomial_decomposition hA.monic hA.natDegree_eq valuation_bound_submodule_2 E x
    rw [LinearMap.comp_apply, h1, theorem_adjoin_root_quotient_map_eval, Ideal.Quotient.eq, ← map_sub,
      show def_remainder_sum G E N x - x = -(C E * def_quotient_sum G E N x) - G * (x /ₘ G) by
        linear_combination -hx,
      map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  set φ := (LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (formal_derivative_x G ^ p)))).comp
    ((def_adjoin_root_quotient_map G I).comp S)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range φ) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact main_finrank_bound_trivial K p a N G b c Δ hA hp
  set k := ceil_ratio_p_over_4N p N + 2 * a * N
  set w_second := fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
    ((def_coeff_mod_compose G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp S))
  set z_second := fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) =>
    (lcoeff K (E.natDegree - 1 - j.2)).comp
      ((def_coeff_mod_compose G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * formal_derivative_x G ^ p))).comp S))
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕
      (Σ i : Fin N, Fin (k + 2 * p + a * i))) < p * (2 * N + 1) := by
    rw [theorem_sigma_fin_cardinality]
    exact arithmetic_bound_for_height_estimate hA.one_le hA.two_le hp
  obtain ⟨v, boolean_component_weight, hφ⟩ :=
    theorem_exists_nonzero_outside_functionals (Sum.elim w_second z_second) φ (hcard.trans_le hrank)
  set qs := S v
  have forall_index_bound : ∀ i (hi : i < N), ∀ m < k + a * i,
      (def_coeff_mod_compose G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => boolean_component_weight (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have h_forall_bound : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (def_coeff_mod_compose G E i (-(b ^ p * formal_derivative_x G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 :=
    fun i hi m hm => boolean_component_weight (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
  have hx1 := theorem_polynomial_decomposition hA.monic hA.natDegree_eq valuation_bound_submodule_2 E (-(b ^ p * c) * qs)
  have hx2 := theorem_polynomial_decomposition hA.monic hA.natDegree_eq valuation_bound_submodule_2 E
    (-(b ^ p * formal_derivative_x G ^ p) * qs)
  have h_c_factorization : C E = C (Δ ^ p) * C (C w) := by rw [hE, map_mul]
  rw [h_c_factorization] at hx1 hx2
  set vanishing_of_t_entries := -(C (C w) * def_quotient_sum G E N (-(b ^ p * formal_derivative_x G ^ p) * qs))
  set R' := def_remainder_sum G E N (-(b ^ p * formal_derivative_x G ^ p) * qs)
  have h_divisibility_5 : G ∣ C (Δ ^ p) * vanishing_of_t_entries - b ^ p * formal_derivative_x G ^ p * qs - R' :=
    ⟨(-(b ^ p * formal_derivative_x G ^ p) * qs) /ₘ G, by linear_combination hx2⟩
  have h_inv_weight_sq : ∀ (x : K[X][X]) (j : ℕ),
      (∀ i (hi : i < N), ∀ m < k + j + a * i,
        (def_coeff_mod_compose G E i x).coeff (E.natDegree - 1 - m) = 0) →
      weighted_degree_bound_root_height_bound_homogenization_3 a ((p * (a * N * (N - 1)) : ℕ) - (k : ℤ) - j) (def_remainder_sum G E N x) := by
    intro x j hc i hi
    rw [theorem_remainder_sum_coeff] at hi ⊢
    split_ifs at hi ⊢ with epsilon_bound_v2
    · have h := theorem_nat_degree_bound_from_trailing_zeros (hlt _ _) (hc i epsilon_bound_v2) hi
      rw [hM] at h
      have h' : ((def_coeff_mod_compose G E i x).natDegree + (k + j + a * i) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      linarith
    · exact absurd rfl hi
  refine ⟨-(C (C w) * def_quotient_sum G E N (-(b ^ p * c) * qs)), qs, vanishing_of_t_entries,
    def_remainder_sum G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, h_divisibility_5⟩,
    ⟨by simpa using h_inv_weight_sq _ 0 (by simpa using forall_index_bound),
      by simpa [R'] using h_inv_weight_sq _ (2 * p) h_forall_bound⟩, ?_⟩
  intro hdvd
  apply hφ
  have h4 := AdjoinRoot.mk_eq_mk.mpr (by simpa using dvd_add h_divisibility_5 hdvd :
    G ∣ C (Δ ^ p) * vanishing_of_t_entries - b ^ p * formal_derivative_x G ^ p * qs)
  have h5 : AdjoinRoot.mk G (formal_derivative_x G ^ p * qs) =
      AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G vanishing_of_t_entries := by
    apply mul_left_cancel₀ (pow_ne_zero p corollary_Q)
    simp only [map_mul, map_pow, adjoin_root_factor] at h4 ⊢
    linear_combination -h4
  simp only [φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, theorem_adjoin_root_quotient_map_eval]
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end multivariate_polynomial_homogeneous.heights_valuations_kahler
