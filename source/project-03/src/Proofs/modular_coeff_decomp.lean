import Proofs.charpoly_coefficient_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial Module

section
variable {K : Type} [Field K]

def composed_modular_coefficient_map (G : K[X][X]) (E : K[X]) (i : ℕ) : K[X][X] →ₗ[K] K[X] :=
  (modByMonicHom E).comp (((lcoeff K[X] i).comp (modByMonicHom G)).restrictScalars K)

theorem coeff_mod_div_mod (G : K[X][X]) (E : K[X]) (i : ℕ) (x : K[X][X]) :
    composed_modular_coefficient_map G E i x = (x %ₘ G).coeff i %ₘ E := by
  simp [composed_modular_coefficient_map]

def remainder_sum (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i (composed_modular_coefficient_map G E i x)

def quotient_sum (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i /ₘ E)

theorem polynomial_decomposition_root_height_bounds_3 {G : K[X][X]} (hG : G.Monic) {N : ℕ} (hN : G.natDegree = N) (valuation_bound_submodule_2 : N ≠ 0)
    (E : K[X]) (x : K[X][X]) :
    x = G * (x /ₘ G) + C E * quotient_sum G E N x + remainder_sum G E N x := by
  have wronskian_valuation_bounds_2 : G ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hN
    exact valuation_bound_submodule_2 hN.symm
  have h2 : x %ₘ G = ∑ i ∈ Finset.range N, monomial i ((x %ₘ G).coeff i) :=
    as_sum_range' _ _ (by rw [← hN]; exact natDegree_modByMonic_lt x hG wronskian_valuation_bounds_2)
  have h4 : x %ₘ G = C E * quotient_sum G E N x + remainder_sum G E N x := by
    conv_lhs => rw [h2]
    rw [quotient_sum, remainder_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mod_div_mod, C_mul_monomial, ← map_add, add_comm, modByMonic_add_div ((x %ₘ G).coeff i) E]
  linear_combination -(modByMonic_add_div x G) + h4

theorem remainder_sum_coeff (G : K[X][X]) (E : K[X]) (N : ℕ) (x : K[X][X]) (i : ℕ) :
    (remainder_sum G E N x).coeff i = if i < N then composed_modular_coefficient_map G E i x else 0 := by
  simp [remainder_sum, coeff_monomial]

def monomial_basis_map (N M : ℕ) : (Fin N → degreeLT K M) →ₗ[K] K[X][X] :=
  ∑ i : Fin N, ((monomial (i : ℕ)).restrictScalars K).comp ((degreeLT K M).subtype.comp (LinearMap.proj i))

theorem monomial_basis_map_eval (N M : ℕ) (v : Fin N → degreeLT K M) :
    monomial_basis_map N M v = ∑ i : Fin N, monomial (i : ℕ) (v i : K[X]) := by
  simp [monomial_basis_map, LinearMap.sum_apply]

def adjoin_root_quotient_map (G : K[X][X]) (I : Ideal (AdjoinRoot G)) : K[X][X] →ₗ[K] AdjoinRoot G ⧸ I where
  toFun x := Ideal.Quotient.mk I (AdjoinRoot.mk G x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    have h : AdjoinRoot.mk G (algebraMap K K[X][X] r) = algebraMap K (AdjoinRoot G) r := by
      rw [Polynomial.algebraMap_apply, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq', RingHom.comp_apply]
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, h, Ideal.Quotient.mk_algebraMap]

theorem exists_nonvanishing_vector_root_height_bounds_3 {ι D Q : Type} [Fintype ι] [AddCommGroup D] [Module K D]
    [FiniteDimensional K D] [AddCommGroup Q] [Module K Q] (ℓ : ι → D →ₗ[K] K) (φ : D →ₗ[K] Q)
    (h : Fintype.card ι < finrank K (LinearMap.range φ)) : ∃ v, (∀ j, ℓ j v = 0) ∧ φ v ≠ 0 := by
  by_contra hcon
  have hle : LinearMap.ker (LinearMap.pi ℓ) ≤ LinearMap.ker φ := by
    intro v boolean_component_weight
    rw [LinearMap.mem_ker] at boolean_component_weight ⊢
    by_contra kernel_nonzero
    exact hcon ⟨v, fun j => by simpa using congrFun boolean_component_weight j, kernel_nonzero⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 := Submodule.finrank_mono hle
  have h4 : finrank K (LinearMap.range (LinearMap.pi ℓ)) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card K).le
  omega

theorem nat_degree_trailing_zero_bound {r : K[X]} {M T : ℕ} (hr : r.natDegree < M)
    (h : ∀ m < T, r.coeff (M - 1 - m) = 0) (hr0 : r ≠ 0) : r.natDegree + T ≤ M := by
  by_contra hlt
  have h' := h (M - 1 - r.natDegree) (by omega)
  rw [show M - 1 - (M - 1 - r.natDegree) = r.natDegree by omega, coeff_natDegree] at h'
  exact hr0 (leadingCoeff_eq_zero.1 h')

theorem sigma_sum_cardinality (N k a q : ℕ) :
    Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + q + a * i))) =
      2 * (N * k) + N * q + a * (N * (N - 1)) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => k + a * i) N,
    Fin.sum_univ_eq_sum_range (fun i => k + q + a * i) N, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← Finset.sum_range_id_mul_two N, ← Finset.mul_sum]
  ring


theorem adjoin_root_quotient_map_apply (G : K[X][X]) (I : Ideal (AdjoinRoot G)) (x : K[X][X]) :
    adjoin_root_quotient_map G I x = Ideal.Quotient.mk I (AdjoinRoot.mk G x) := rfl

theorem monic_power_with_scalar {Δ : K[X]} (h : Δ ≠ 0) (p : ℕ) :
    ∃ E : K[X], E.Monic ∧ E.natDegree = p * Δ.natDegree ∧ ∃ w : K, E = Δ ^ p * C w :=
  ⟨Δ ^ p * C (leadingCoeff (Δ ^ p))⁻¹, monic_mul_leadingCoeff_inv (pow_ne_zero _ h),
    by rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (pow_ne_zero _ h))), natDegree_pow], _, rfl⟩

end

theorem rank_bound_implies_factorization (hS1 : matrix_column_space) : existence_factorization_nondivisible := by
  intro K _ _ p _ _ a N G b c Δ hA hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha := hA.a1
  have hN := hA.N2
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  have hδ : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  have h_ne_zero_right : Δ ≠ 0 := by
    intro h
    have h' := hA.nat_degree_eq_2
    rw [h, natDegree_zero] at h'
    omega
  obtain ⟨E, he_exists, finrank_bound_3, w, monic_power_data⟩ := monic_power_with_scalar h_ne_zero_right p
  have hM : E.natDegree = p * (a * N * (N - 1)) := by rw [finrank_bound_3, hA.nat_degree_eq_2]
  have fourier_parity : E ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hM
    exact (Nat.mul_pos hp0 hδ).ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.irreducible_of_monic_mod_maximal)
  have adjoin_root_factor : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hb
  have corollary_Q : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, adjoin_root_factor, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 h_ne_zero_right)
    rw [natDegree_C, hA.deg] at h2
    omega
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)} with hI
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := by
    intro z
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [monic_power_data, map_mul, map_pow, adjoin_root_factor]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) := Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, composed_modular_coefficient_map G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, coeff_mod_div_mod, ← degree_eq_natDegree he_exists.ne_zero]
    exact degree_modByMonic_lt _ he_exists
  have hlt : ∀ i x, (composed_modular_coefficient_map G E i x).natDegree < E.natDegree := fun i x => by
    rw [coeff_mod_div_mod]
    exact natDegree_modByMonic_lt _ he_exists fourier_parity
  have hsurj : LinearMap.range ((adjoin_root_quotient_map G I).comp (monomial_basis_map N E.natDegree)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨composed_modular_coefficient_map G E i x, hmem i x⟩, ?_⟩
    have h1 : monomial_basis_map N E.natDegree (fun i => ⟨composed_modular_coefficient_map G E i x, hmem i x⟩) = remainder_sum G E N x := by
      rw [monomial_basis_map_eval, remainder_sum]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (composed_modular_coefficient_map G E i x)) N
    rw [LinearMap.comp_apply, h1, adjoin_root_quotient_map_apply, Ideal.Quotient.eq, ← map_sub]
    have hx := polynomial_decomposition_root_height_bounds_3 hA.monic hA.deg valuation_bound_submodule_2 E x
    have h2 : remainder_sum G E N x - x = -(C E * quotient_sum G E N x) - G * (x /ₘ G) := by linear_combination -hx
    rw [h2, map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  have hrank : p * (2 * N + 1) ≤ finrank K (LinearMap.range
      ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (coeff_derivative_sum G ^ p)))).comp
        ((adjoin_root_quotient_map G I).comp (monomial_basis_map N E.natDegree)))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact hS1 K p a N G b c Δ hA hp
  obtain ⟨k, hk⟩ : ∃ k, k = ceiling_quotient_formula p N + 2 * a * N := ⟨_, rfl⟩
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + 2 * p + a * i))) <
      p * (2 * N + 1) := by
    rw [sigma_sum_cardinality]
    have from_membership : ceiling_quotient_formula p N * (4 * N) + 1 ≤ p + 4 * N := by
      have h := Nat.div_mul_le_self (p + 4 * N - 1) (4 * N)
      change (p + 4 * N - 1) / (4 * N) * (4 * N) + 1 ≤ p + 4 * N
      generalize (p + 4 * N - 1) / (4 * N) * (4 * N) = Z at h ⊢
      omega
    have hT : a * (N * (N - 1)) ≤ a * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have four_n_le_bound : 4 * N ≤ 2 * (a * (N * N)) := by nlinarith
    have hp' : 12 * (a * (N * N)) < p := by nlinarith [hp]
    subst hk
    nlinarith
  obtain ⟨v, boolean_component_weight, hφ⟩ := exists_nonvanishing_vector_root_height_bounds_3
    (Sum.elim
      (fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((composed_modular_coefficient_map G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp (monomial_basis_map N E.natDegree))))
      (fun j : Σ i : Fin N, Fin (k + 2 * p + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((composed_modular_coefficient_map G E j.1).comp
          ((LinearMap.mulLeft K (-(b ^ p * coeff_derivative_sum G ^ p))).comp (monomial_basis_map N E.natDegree)))))
    ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (coeff_derivative_sum G ^ p)))).comp
        ((adjoin_root_quotient_map G I).comp (monomial_basis_map N E.natDegree)))
    (hcard.trans_le hrank)
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = monomial_basis_map N E.natDegree v := ⟨_, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, adjoin_root_quotient_map_apply, ← hqs] at hφ
  have forall_index_bound : ∀ i (hi : i < N), ∀ m < k + a * i,
      (composed_modular_coefficient_map G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := boolean_component_weight (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inl, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have h_forall_bound : ∀ i (hi : i < N), ∀ m < k + 2 * p + a * i,
      (composed_modular_coefficient_map G E i (-(b ^ p * coeff_derivative_sum G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := boolean_component_weight (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inr, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hx1 := polynomial_decomposition_root_height_bounds_3 hA.monic hA.deg valuation_bound_submodule_2 E (-(b ^ p * c) * qs)
  have hx2 := polynomial_decomposition_root_height_bounds_3 hA.monic hA.deg valuation_bound_submodule_2 E (-(b ^ p * coeff_derivative_sum G ^ p) * qs)
  have h_c_eq_2 : C E = C (Δ ^ p) * C (C w) := by rw [monic_power_data, map_mul]
  rw [h_c_eq_2] at hx1 hx2
  obtain ⟨vanishing_of_t_entries, hqt⟩ : ∃ vanishing_of_t_entries, vanishing_of_t_entries = -(C (C w) * quotient_sum G E N (-(b ^ p * coeff_derivative_sum G ^ p) * qs)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = remainder_sum G E N (-(b ^ p * coeff_derivative_sum G ^ p) * qs) := ⟨_, rfl⟩
  have h_divisibility_8 : G ∣ C (Δ ^ p) * vanishing_of_t_entries - b ^ p * coeff_derivative_sum G ^ p * qs - R' :=
    ⟨(-(b ^ p * coeff_derivative_sum G ^ p) * qs) /ₘ G, by rw [hqt, hR']; linear_combination hx2⟩
  refine ⟨-(C (C w) * quotient_sum G E N (-(b ^ p * c) * qs)), qs, vanishing_of_t_entries, remainder_sum G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, h_divisibility_8⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [remainder_sum_coeff] at hi ⊢
    split_ifs at hi ⊢ with epsilon_bound_v2
    · have h := nat_degree_trailing_zero_bound (hlt _ _) (forall_index_bound i epsilon_bound_v2) hi
      rw [hM, hk] at h
      have h' : (((composed_modular_coefficient_map G E i (-(b ^ p * c) * qs)).natDegree + (ceiling_quotient_formula p N + 2 * a * N + a * i) : ℕ) : ℤ) ≤
          ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro i hi
    rw [hR', remainder_sum_coeff] at hi
    rw [hR', remainder_sum_coeff]
    split_ifs at hi ⊢ with epsilon_bound_v2
    · have h := nat_degree_trailing_zero_bound (hlt _ _) (h_forall_bound i epsilon_bound_v2) hi
      rw [hM, hk] at h
      have h' : (((composed_modular_coefficient_map G E i (-(b ^ p * coeff_derivative_sum G ^ p) * qs)).natDegree + (ceiling_quotient_formula p N + 2 * a * N + 2 * p + a * i) :
          ℕ) : ℤ) ≤ ((p * (a * N * (N - 1)) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro hdvd
    apply hφ
    have h3 : G ∣ C (Δ ^ p) * vanishing_of_t_entries - b ^ p * coeff_derivative_sum G ^ p * qs := by
      have h := dvd_add h_divisibility_8 hdvd
      rwa [sub_add_cancel] at h
    have h4 := AdjoinRoot.mk_eq_mk.mpr h3
    have h5 : AdjoinRoot.mk G (coeff_derivative_sum G ^ p * qs) = AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G vanishing_of_t_entries := by
      apply mul_left_cancel₀ (pow_ne_zero p corollary_Q)
      simp only [map_mul, map_pow, adjoin_root_factor] at h4 ⊢
      linear_combination -h4
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end bounded_height_framework.D
