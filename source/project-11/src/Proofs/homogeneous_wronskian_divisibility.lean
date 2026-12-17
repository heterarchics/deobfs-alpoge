import Mathlib
import Proofs.wronskian_coeff_derivative

noncomputable section

namespace multivariate_polynomial_homogeneous

open Polynomial

section
variable {K : Type} [Field K] {G : K[X][X]}

theorem divisibility_mul_product_multivariate_polynomial_homogeneous {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G x - (a : K[X][X]) * x * wronskian_like_multivariate_polynomial_homogeneous G
      (derivative G))
    (hy : G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G y - (b : K[X][X]) * y * wronskian_like_multivariate_polynomial_homogeneous G
      (derivative G)) :
    G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) *
      wronskian_like_multivariate_polynomial_homogeneous G (derivative G) := by
  have h : derivative G * wronskian_like_multivariate_polynomial_homogeneous G (x * y) -
      ((a + b : ℕ) : K[X][X]) * (x * y) * wronskian_like_multivariate_polynomial_homogeneous G (derivative G) =
      (derivative G * wronskian_like_multivariate_polynomial_homogeneous G x - (a : K[X][X]) * x * wronskian_like_multivariate_polynomial_homogeneous G
        (derivative G)) * y + x * (derivative G * wronskian_like_multivariate_polynomial_homogeneous G y -
          (b : K[X][X]) * y * wronskian_like_multivariate_polynomial_homogeneous G (derivative G)) := by
    rw [pseudo_division_mul_leibniz]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem divisibility_pow_multivariate_polynomial_homogeneous {x : K[X][X]}
    (hx : G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G x - ((1 : ℕ) : K[X][X]) * x * wronskian_like_multivariate_polynomial_homogeneous G
      (derivative G)) (k : ℕ) :
    G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G (x ^ k) - (k : K[X][X]) * x ^ k * wronskian_like_multivariate_polynomial_homogeneous G
      (derivative G) := by
  induction k with
  | zero => simp [pseudo_division_one_is_zero]
  | succ k ih => rw [pow_succ]; exact divisibility_mul_product_multivariate_polynomial_homogeneous ih hx

end

section
variable {K : Type} [Field K]

def homogeneous_form_sum (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem divisibility_preserved_under_transform {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G u - u * wronskian_like_multivariate_polynomial_homogeneous G (derivative G))
    (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ homogeneous_form_sum N u (derivative G) Q) :
    G ∣ homogeneous_form_sum N u (derivative G) (bidegree_preserved_under_coefficient_derivative Q) := by
  set g := derivative G
  have hu : G ∣ g * wronskian_like_multivariate_polynomial_homogeneous G u - ((1 : ℕ) : K[X][X]) * u * wronskian_like_multivariate_polynomial_homogeneous G g := by
    simpa using hD
  have h_approx_bound_5 : G ∣ g * wronskian_like_multivariate_polynomial_homogeneous G g - ((1 : ℕ) : K[X][X]) * g * wronskian_like_multivariate_polynomial_homogeneous G g := by
    simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ g * wronskian_like_multivariate_polynomial_homogeneous G (u ^ i * g ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * g ^ (N - i)) * wronskian_like_multivariate_polynomial_homogeneous G g := by
    intro i hi
    have h := divisibility_mul_product_multivariate_polynomial_homogeneous (divisibility_pow_multivariate_polynomial_homogeneous hu i) (divisibility_pow_multivariate_polynomial_homogeneous h_approx_bound_5 (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ wronskian_like_multivariate_polynomial_homogeneous G (homogeneous_form_sum N u g Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, pseudo_division_mul_leibniz, pseudo_division_self_is_zero, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : g ^ 2 * homogeneous_form_sum N u g (bidegree_preserved_under_coefficient_derivative Q) =
      g * wronskian_like_multivariate_polynomial_homogeneous G (homogeneous_form_sum N u g Q) -
        (N : K[X][X]) * homogeneous_form_sum N u g Q * wronskian_like_multivariate_polynomial_homogeneous G g -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (g * wronskian_like_multivariate_polynomial_homogeneous G (u ^ i * g ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * g ^ (N - i)) * wronskian_like_multivariate_polynomial_homogeneous G g) := by
    simp only [homogeneous_form_sum, pseudo_division_finset_sum, coeff_derivative_coeff_multivariate_polynomial_homogeneous, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pseudo_division_mul_leibniz G (C (Q.coeff i)), pseudo_division_of_constant]
    ring
  have h2 : G ∣ g ^ 2 * homogeneous_form_sum N u g (bidegree_preserved_under_coefficient_derivative Q) := by
    rw [key]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _))
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
  exact (hP.dvd_or_dvd h2).resolve_left fun h => hg (hP.dvd_of_dvd_pow h)

theorem field_fraction_power_identity {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem eval_transform_formula {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X])
    (hg : φ g ≠ 0) (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (homogeneous_form_sum N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [homogeneous_form_sum, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← field_fraction_power_identity (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem root_preserved_under_derivative {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G u - u * wronskian_like_multivariate_polynomial_homogeneous G (derivative G))
    (Q : K[X][X]) (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (bidegree_preserved_under_coefficient_derivative Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ homogeneous_form_sum Q.natDegree u (derivative G) Q := by
    rw [← hφ, eval_transform_formula φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (divisibility_preserved_under_transform hP hg hD _ Q h1)
  rw [eval_transform_formula φ u _ _ hg0 _ (coeff_derivative_degree_bound Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end

section

theorem algebraic_closure_const_solution {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G u - u * wronskian_like_multivariate_polynomial_homogeneous G (derivative G))
    (hex : ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    ∃ c : K, G ∣ u - C (C c) * derivative G := by
  classical
  set e := φ u / φ (derivative G) with he
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have hS : ∃ m, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ (φ.comp C) e = 0 := by
    obtain ⟨Q, hQ, boolean_component_weight⟩ := hex
    exact ⟨_, Q, hQ, rfl, boolean_component_weight⟩
  have exists_orthogonal_nilpotent_element : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (φ.comp C) e = 0 → Nat.find hS ≤ Q.natDegree :=
    fun Q hQ boolean_component_weight => Nat.find_min' hS ⟨Q, hQ, rfl, boolean_component_weight⟩
  have hT : ∃ k, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = Nat.find hS ∧ Q.eval₂ (φ.comp C) e = 0 ∧
      Q.leadingCoeff.natDegree = k := by
    obtain ⟨Q, hQ, hd, boolean_component_weight⟩ := Nat.find_spec hS
    exact ⟨_, Q, hQ, hd, boolean_component_weight, rfl⟩
  obtain ⟨Q, hQ, hd, boolean_component_weight, hk⟩ := Nat.find_spec hT
  have h_moller : bidegree_preserved_under_coefficient_derivative Q = 0 := by
    by_contra h
    have hv' := root_preserved_under_derivative φ hφ hP hg hD Q boolean_component_weight
    have hd' : (bidegree_preserved_under_coefficient_derivative Q).natDegree = Nat.find hS :=
      le_antisymm ((coeff_derivative_degree_bound Q).trans hd.le) (exists_orthogonal_nilpotent_element _ h hv')
    have hlc : (bidegree_preserved_under_coefficient_derivative Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, coeff_derivative_coeff_multivariate_polynomial_homogeneous]
    have kernel_nonzero : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      kernel_nonzero (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := Nat.find_min' hT ⟨_, h, hd', hv', rfl⟩
    rw [hlc] at h4
    omega
  obtain ⟨P, hQP⟩ : ∃ P : K[X], Q = P.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      have h : derivative (Q.coeff i) = 0 := by rw [← coeff_derivative_coeff_multivariate_polynomial_homogeneous, h_moller, coeff_zero]
      rw [coeff_map, coeff_map, constantCoeff_apply,
        ← eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)]⟩
  subst hQP
  rw [natDegree_map_eq_of_injective C_injective] at hd
  rw [eval₂_map] at boolean_component_weight
  have hpos : 0 < Nat.find hS := by
    refine Nat.pos_of_ne_zero fun h0 => hQ ?_
    rw [h0] at hd
    rw [eq_C_of_natDegree_eq_zero hd, eval₂_C] at boolean_component_weight
    rw [eq_C_of_natDegree_eq_zero hd, hC _ ((hφ _).mp boolean_component_weight), Polynomial.map_zero]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp (hd ▸ hpos)).ne'
  have hfac := mul_divByMonic_eq_iff_isRoot.mpr hr
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at boolean_component_weight
  rcases mul_eq_zero.mp boolean_component_weight with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    rw [map_sub, map_mul, sub_eq_zero, ← div_eq_iff hg0, ← he]
    exact sub_eq_zero.mp h
  · have hP1 : P /ₘ (X - C r) ≠ 0 := fun h1 =>
      hQ (by rw [← hfac, h1, mul_zero, Polynomial.map_zero])
    have h5 := exists_orthogonal_nilpotent_element _ ((Polynomial.map_ne_zero_iff C_injective).mpr hP1) (by rwa [eval₂_map])
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have reduction_coordinate_height_dichotomy := natDegree_divByMonic P (monic_X_sub_C r)
    rw [natDegree_X_sub_C] at reduction_coordinate_height_dichotomy
    omega

theorem adjoin_root_nonzero_ratio_root {K : Type} [Field K] {G : K[X][X]} (h_nat_degree_bound : G.Monic)
    {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' h_nat_degree_bound
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G :=
    fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have not_lin_indep : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp not_lin_indep
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using congrArg (coeff · (i₀ : ℕ)) h
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have hsum := congrArg α hc
    simp only [map_sum, map_zero, v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul,
      map_pow] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, field_fraction_power_identity hb (Nat.lt_succ_iff.mp i.is_lt), AdjoinRoot.mk_C]

end

theorem main_irreducible_monic_divisibility :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
      G ∣ derivative G * wronskian_like_multivariate_polynomial_homogeneous G u - u * wronskian_like_multivariate_polynomial_homogeneous G (derivative G) →
        ∃ c : K, G ∣ u - C (C c) * derivative G := by
  intro K _ _ _ G u h_nat_degree_bound hirr hD
  have hP : Prime G := hirr.prime
  have total_coeff_degree : G.natDegree ≠ 0 := fun h => hirr.not_isUnit <| by
    rw [eq_C_of_natDegree_eq_zero h, ← h, h_nat_degree_bound.coeff_natDegree, C_1]
    exact isUnit_one
  have hg : ¬ G ∣ derivative G := fun h => by
    have h1 := natDegree_le_of_dvd h fun h0 => total_coeff_degree (derivative_eq_zero.mp h0)
    have h2 := natDegree_derivative_lt total_coeff_degree
    omega
  have hC : ∀ q : K[X], G ∣ C q → q = 0 := fun q h => by
    by_contra hq
    have h1 := natDegree_le_of_dvd h (C_ne_zero.mpr hq)
    rw [natDegree_C] at h1
    omega
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hP
  let α : AdjoinRoot G →+* FractionRing (AdjoinRoot G) := algebraMap _ _
  have hφ : ∀ x, (α.comp (AdjoinRoot.mk G)) x = 0 ↔ G ∣ x := fun x => by
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _),
      AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact algebraic_closure_const_solution _ hφ hP hg hC hD (adjoin_root_nonzero_ratio_root h_nat_degree_bound α u _ hg0)

end multivariate_polynomial_homogeneous
