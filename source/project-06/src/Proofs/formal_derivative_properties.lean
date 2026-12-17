import Proofs.root_height_complexity_bound

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section auxiliary_system_monotonicity
variable {K : Type} [Field K]

theorem derivative_coeff_root_height_bounds_3_2 (u : K[X][X]) (n : ℕ) : (formal_derivative_coeffwise u).coeff n = derivative (u.coeff n) := by
  simp only [formal_derivative_coeffwise, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

theorem formal_derivative_zero : formal_derivative_coeffwise (0 : K[X][X]) = 0 :=
  Polynomial.ext fun n => by rw [derivative_coeff_root_height_bounds_3_2, coeff_zero, derivative_zero]

theorem formal_derivative_add_root_height_bounds_3 (a b : K[X][X]) : formal_derivative_coeffwise (a + b) = formal_derivative_coeffwise a + formal_derivative_coeffwise b :=
  Polynomial.ext fun n => by simp only [derivative_coeff_root_height_bounds_3_2, coeff_add, derivative_add]

theorem formal_derivative_mul (a b : K[X][X]) : formal_derivative_coeffwise (a * b) = formal_derivative_coeffwise a * b + a * formal_derivative_coeffwise b :=
  Polynomial.ext fun n => by
    simp only [derivative_coeff_root_height_bounds_3_2, coeff_add, coeff_mul, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem derivative_map_C (q : K[X]) : formal_derivative_coeffwise (C q) = C (derivative q) :=
  Polynomial.ext fun n => by
    rw [derivative_coeff_root_height_bounds_3_2, coeff_C, coeff_C]
    split_ifs <;> simp

theorem derivative_map_natDegree_bound (Q : K[X][X]) : (formal_derivative_coeffwise Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [derivative_coeff_root_height_bounds_3_2, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

variable (G : K[X][X])

theorem derivative_G_add (a b : K[X][X]) : wronskian_like_expression_root_height_bounds_3_2 G (a + b) = wronskian_like_expression_root_height_bounds_3_2 G a + wronskian_like_expression_root_height_bounds_3_2 G b := by
  simp only [wronskian_like_expression_root_height_bounds_3_2, formal_derivative_add_root_height_bounds_3, derivative_add]; ring

theorem derivative_G_finset_sum {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    wronskian_like_expression_root_height_bounds_3_2 G (∑ i ∈ s, f i) = ∑ i ∈ s, wronskian_like_expression_root_height_bounds_3_2 G (f i) :=
  map_sum (AddMonoidHom.mk' (wronskian_like_expression_root_height_bounds_3_2 G) (derivative_G_add G)) f s

theorem derivative_G_mul (a b : K[X][X]) : wronskian_like_expression_root_height_bounds_3_2 G (a * b) = wronskian_like_expression_root_height_bounds_3_2 G a * b + a * wronskian_like_expression_root_height_bounds_3_2 G b := by
  simp only [wronskian_like_expression_root_height_bounds_3_2, formal_derivative_mul, derivative_mul]; ring

theorem derivative_G_C (q : K[X]) : wronskian_like_expression_root_height_bounds_3_2 G (C q) = derivative G * C (derivative q) := by
  simp only [wronskian_like_expression_root_height_bounds_3_2, derivative_map_C, derivative_C]; ring

theorem derivative_G_one : wronskian_like_expression_root_height_bounds_3_2 G 1 = 0 := by
  simpa using derivative_G_C G 1

theorem derivative_G_G : wronskian_like_expression_root_height_bounds_3_2 G G = 0 := by
  simp only [wronskian_like_expression_root_height_bounds_3_2]; ring

variable {G}

theorem derivative_G_mul_divisibility {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G x - (a : K[X][X]) * x * wronskian_like_expression_root_height_bounds_3_2 G (derivative G))
    (hy : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G y - (b : K[X][X]) * y * wronskian_like_expression_root_height_bounds_3_2 G (derivative G)) :
    G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) := by
  have h : derivative G * wronskian_like_expression_root_height_bounds_3_2 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) =
      (derivative G * wronskian_like_expression_root_height_bounds_3_2 G x - (a : K[X][X]) * x * wronskian_like_expression_root_height_bounds_3_2 G (derivative G)) * y +
        x * (derivative G * wronskian_like_expression_root_height_bounds_3_2 G y - (b : K[X][X]) * y * wronskian_like_expression_root_height_bounds_3_2 G (derivative G)) := by
    rw [derivative_G_mul]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem derivative_G_pow_divisibility {x : K[X][X]}
    (hx : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G x - ((1 : ℕ) : K[X][X]) * x * wronskian_like_expression_root_height_bounds_3_2 G (derivative G)) (k : ℕ) :
    G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G (x ^ k) - (k : K[X][X]) * x ^ k * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) := by
  induction k with
  | zero => simp [derivative_G_one]
  | succ k ih => rw [pow_succ]; exact derivative_G_mul_divisibility ih hx

end auxiliary_system_monotonicity

section Homogenize
variable {K : Type} [Field K]

def homogeneous_form_sum (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem homogeneous_form_derivative_preserves_divisibility {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G u - u * wronskian_like_expression_root_height_bounds_3_2 G (derivative G)) (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ homogeneous_form_sum N u (derivative G) Q) :
    G ∣ homogeneous_form_sum N u (derivative G) (formal_derivative_coeffwise Q) := by
  have hu : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G u - ((1 : ℕ) : K[X][X]) * u * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) := by
    simpa using hD
  have h_approx_bound_10 : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) -
      ((1 : ℕ) : K[X][X]) * derivative G * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) := by simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G (u ^ i * derivative G ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) := by
    intro i hi
    have h := derivative_G_mul_divisibility (derivative_G_pow_divisibility hu i) (derivative_G_pow_divisibility h_approx_bound_10 (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ wronskian_like_expression_root_height_bounds_3_2 G (homogeneous_form_sum N u (derivative G) Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, derivative_G_mul, derivative_G_G, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : derivative G ^ 2 * homogeneous_form_sum N u (derivative G) (formal_derivative_coeffwise Q) =
      derivative G * wronskian_like_expression_root_height_bounds_3_2 G (homogeneous_form_sum N u (derivative G) Q) -
        (N : K[X][X]) * homogeneous_form_sum N u (derivative G) Q * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (derivative G * wronskian_like_expression_root_height_bounds_3_2 G (u ^ i * derivative G ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * wronskian_like_expression_root_height_bounds_3_2 G (derivative G)) := by
    simp only [homogeneous_form_sum, derivative_G_finset_sum, derivative_coeff_root_height_bounds_3_2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivative_G_mul G (C (Q.coeff i)), derivative_G_C]
    ring
  have h2 : G ∣ derivative G ^ 2 * homogeneous_form_sum N u (derivative G) (formal_derivative_coeffwise Q) := by
    rw [key]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _) ?_)
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _
  rcases hP.dvd_or_dvd h2 with h | h
  · exact absurd (hP.dvd_of_dvd_pow h) hg
  · exact h

theorem field_power_fraction_identity {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  have hn : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hn, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem homogeneous_form_eval_ring_hom {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X]) (hg : φ g ≠ 0)
    (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (homogeneous_form_sum N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [homogeneous_form_sum, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← field_power_fraction_identity (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem derivative_preserves_root_under_hom {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G u - u * wronskian_like_expression_root_height_bounds_3_2 G (derivative G)) (Q : K[X][X])
    (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (formal_derivative_coeffwise Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ homogeneous_form_sum Q.natDegree u (derivative G) Q := by
    rw [← hφ, homogeneous_form_eval_ring_hom φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (homogeneous_form_derivative_preserves_divisibility hP hg hD _ Q h1)
  rw [homogeneous_form_eval_ring_hom φ u _ (formal_derivative_coeffwise Q) hg0 _ (derivative_map_natDegree_bound Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end Homogenize

section Kernel

theorem existence_of_constant_for_wronskian {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G u - u * wronskian_like_expression_root_height_bounds_3_2 G (derivative G))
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
  have min_poly_eval_zero : ∀ Q' : K[X][X], Q' ≠ 0 → Q'.natDegree = Nat.find hS → Q'.eval₂ (φ.comp C) e = 0 →
      Nat.find hT ≤ Q'.leadingCoeff.natDegree :=
    fun Q' h1 h2 h3 => Nat.find_min' hT ⟨Q', h1, h2, h3, rfl⟩
  have h_moller : formal_derivative_coeffwise Q = 0 := by
    by_contra h
    have hv' := derivative_preserves_root_under_hom φ hφ hP hg hD Q boolean_component_weight
    have hd' : (formal_derivative_coeffwise Q).natDegree = Nat.find hS :=
      le_antisymm ((derivative_map_natDegree_bound Q).trans hd.le) (exists_orthogonal_nilpotent_element _ h hv')
    have hlc : (formal_derivative_coeffwise Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, derivative_coeff_root_height_bounds_3_2]
    have kernel_nonzero : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      kernel_nonzero (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := min_poly_eval_zero _ h hd' hv'
    rw [hlc] at h4
    omega
  have hconst : ∀ i, Q.coeff i = C ((Q.coeff i).coeff 0) := fun i => by
    have h : derivative (Q.coeff i) = 0 := by rw [← derivative_coeff_root_height_bounds_3_2, h_moller, coeff_zero]
    exact eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)
  obtain ⟨P0, hQP⟩ : ∃ P0 : K[X], Q = P0.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      rw [coeff_map, coeff_map, constantCoeff_apply, ← hconst]⟩
  have hP0 : P0 ≠ 0 := by
    rintro rfl
    exact hQ (by rw [hQP, Polynomial.map_zero])
  have total_coeff_degree : P0.natDegree = Nat.find hS := by
    rw [← hd, hQP, natDegree_map_eq_of_injective C_injective]
  have cons_le_sum_pairs : P0.eval₂ ((φ.comp C).comp C) e = 0 := by
    rw [← eval₂_map, ← hQP]
    exact boolean_component_weight
  have hpos : 0 < Nat.find hS := by
    by_contra h0
    have h_val_bound_8 : Q.natDegree = 0 := by omega
    have hc := boolean_component_weight
    rw [eq_C_of_natDegree_eq_zero h_val_bound_8, eval₂_C] at hc
    exact hQ (by rw [eq_C_of_natDegree_eq_zero h_val_bound_8, hC _ ((hφ _).mp hc), map_zero])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P0 (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hfac : (X - C r) * (P0 /ₘ (X - C r)) = P0 := mul_divByMonic_eq_iff_isRoot.mpr hr
  set valuation_subring_matrix_transfer := P0 /ₘ (X - C r)
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at cons_le_sum_pairs
  rcases mul_eq_zero.mp cons_le_sum_pairs with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    have coroot_commutes_with_other_e : e = φ (C (C r)) := sub_eq_zero.mp h
    rw [he, div_eq_iff hg0] at coroot_commutes_with_other_e
    rw [map_sub, map_mul, sub_eq_zero]
    exact coroot_commutes_with_other_e
  · exfalso
    have hP1 : valuation_subring_matrix_transfer ≠ 0 := fun h1 => hP0 (by rw [← hfac, h1, mul_zero])
    have h_q_plus_one_bound : valuation_subring_matrix_transfer.map C ≠ 0 := fun h1 =>
      hP1 (Polynomial.map_injective _ C_injective (by rw [h1, Polynomial.map_zero]))
    have hv1 : (valuation_subring_matrix_transfer.map C).eval₂ (φ.comp C) e = 0 := by
      rw [eval₂_map]
      exact h
    have h5 := exists_orthogonal_nilpotent_element _ h_q_plus_one_bound hv1
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have reduction_coordinate_height_dichotomy : P0.natDegree = valuation_subring_matrix_transfer.natDegree + 1 := by
      rw [← hfac, natDegree_mul (X_sub_C_ne_zero r) hP1, natDegree_X_sub_C]
      omega
    omega

theorem adjoin_root_quotient_is_integral_element {K : Type} [Field K] {G : K[X][X]} (h_nat_degree_bound_2 : G.Monic) {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' h_nat_degree_bound_2
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G := fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have not_lin_indep : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp not_lin_indep
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · have h1 := congrArg (fun p : K[X][X] => p.coeff (i₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using h1
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have log_height_bound_2 : ∀ i : Fin (pb.dim + 1), α (c i • v i) =
        α (AdjoinRoot.mk G (C (c i))) * (α (AdjoinRoot.mk G a) ^ (i : ℕ) *
          α (AdjoinRoot.mk G b) ^ (pb.dim - i)) := fun i => by
      simp only [v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow, AdjoinRoot.mk_C]
    have hsum := congrArg α hc
    rw [map_sum, map_zero] at hsum
    simp only [log_height_bound_2] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, field_power_fraction_identity hb (Nat.lt_succ_iff.mp i.is_lt)]

theorem irreducible_separability_statement_root_height_bounds_3_3 : irreducible_separability_statement_root_height_bounds_3_2 := by
  intro K _ _ _ G u h_nat_degree_bound_2 hirr hD
  have hP : Prime G := hirr.prime
  have total_coeff_degree : G.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero h, ← h, Polynomial.Monic.coeff_natDegree h_nat_degree_bound_2, C_1]
      exact isUnit_one)
  have hg : ¬ G ∣ derivative G := fun h => by
    have kernel_nonzero : derivative G ≠ 0 := fun h0 => total_coeff_degree (derivative_eq_zero.mp h0)
    have h1 := natDegree_le_of_dvd h kernel_nonzero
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
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _), AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact existence_of_constant_for_wronskian _ hφ hP hg hC hD (adjoin_root_quotient_is_integral_element h_nat_degree_bound_2 α u _ hg0)

end Kernel

end bounded_height_framework.D
