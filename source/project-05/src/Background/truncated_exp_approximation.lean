import Mathlib
import Background.differential_ideal_closure
import Background.truncated_taylor_sum

namespace ideal_sheaf_smooth_resolution

section Stability

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]

theorem iterated_derivation_in_ideal_power (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (D : Derivation k S S) (J : Ideal S) {g : S} (hg : g ∈ J) (j : ℕ) :
    (⇑D)^[j] g ∈ jacobic_iterate k j J := by
  induction j with
  | zero => exact hg
  | succ j ih =>
      rw [Function.iterate_succ_apply', jacobic_iterate_succ]
      exact derivation_maps_into_differential_ideal k (jacobic_iterate k j J) D ih

private theorem derivation_power_commutation {k : Type*} [CommRing k] {S : Type*}
    [CommRing S] [Algebra k S] (Δ : Derivation k S S) (b : S) (n : ℕ) :
    ∃ c : S, b * Δ (b ^ n) = b ^ n * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + Δ b, ?_⟩
      have uniform_height_bound_for_large_k : b ^ (m + 1) = b * b ^ m := by ring
      have hl : Δ (b * b ^ m) = b * Δ (b ^ m) + b ^ m * Δ b := by
        simp
      rw [uniform_height_bound_for_large_k, hl]
      linear_combination b * hc

theorem derivation_ideal_stability (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (M J : Ideal S) (Δ : Derivation k S S) (b : S)
    (h_main_3 : M * derivation_closure_ideal k J ≤ J) (hb : b ∈ M) :
    ∀ (j : ℕ) (g : S), g ∈ J → b ^ j * (⇑Δ)^[j] g ∈ J := by
  intro j
  induction j with
  | zero =>
      intro g hg
      simpa using hg
  | succ j ih =>
      intro g hg
      have h_bounded_growth_3 : b ^ j * (⇑Δ)^[j] g ∈ J := ih g hg
      have v_le_bound_expr : b * Δ (b ^ j * (⇑Δ)^[j] g) ∈ J :=
        h_main_3 (Ideal.mul_mem_mul hb (derivation_maps_into_differential_ideal k J Δ h_bounded_growth_3))
      obtain ⟨c, hc⟩ := derivation_power_commutation Δ b j
      have h_q_prime_def : Δ (b ^ j * (⇑Δ)^[j] g)
          = b ^ j * Δ ((⇑Δ)^[j] g) + (⇑Δ)^[j] g * Δ (b ^ j) := by
        simp
      have tower_growth_result : (⇑Δ)^[j + 1] g = Δ ((⇑Δ)^[j] g) := Function.iterate_succ_apply' (⇑Δ) j g
      have q_exists : b ^ (j + 1) * (⇑Δ)^[j + 1] g
          = b * Δ (b ^ j * (⇑Δ)^[j] g) - c * (b ^ j * (⇑Δ)^[j] g) := by
        rw [tower_growth_result, h_q_prime_def]
        linear_combination (-((⇑Δ)^[j] g)) * hc
      rw [q_exists]
      exact Submodule.sub_mem J v_le_bound_expr (Ideal.mul_mem_left J c h_bounded_growth_3)

end Stability

section Evaluation

variable {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra ℚ S]

theorem truncated_exp_at_one (σ : R →+* S) (D : Derivation A R R) (β : S) (f : R) :
    graded_valuation_witt_vectors.truncated_taylor_sum σ D β 1 f = σ f := by
  simp [graded_valuation_witt_vectors.truncated_taylor_sum_unfold]

theorem truncated_exp_second_order (σ : R →+* S) (D : Derivation A R R) (β : S) (N : ℕ)
    (hN : 2 ≤ N) (f : R) (hf : D (D f) = 0) :
    graded_valuation_witt_vectors.truncated_taylor_sum σ D β N f = σ f + σ (D f) * β := by
  have h2 : (⇑D)^[2] f = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply]
    simp [hf]
  have h_homogeneous_in_set : ∀ j : ℕ, 2 ≤ j → (⇑D)^[j] f = 0 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Function.iterate_add_apply, h2]
    exact Function.iterate_fixed (by simp) m
  have hsub : Finset.range 2 ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hN)
  have hsum : ∑ j ∈ Finset.range 2,
        algebraMap ℚ S ((j.factorial : ℚ)⁻¹) * σ ((⇑D)^[j] f) * β ^ j
      = ∑ j ∈ Finset.range N,
        algebraMap ℚ S ((j.factorial : ℚ)⁻¹) * σ ((⇑D)^[j] f) * β ^ j := by
    refine Finset.sum_subset hsub ?_
    intro j _ hj
    have hj2 : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with h | h
      · exact absurd (Finset.mem_range.mpr h) hj
      · exact h
    rw [h_homogeneous_in_set j hj2]
    simp
  rw [graded_valuation_witt_vectors.truncated_taylor_sum_unfold, ← hsum]
  simp [Finset.sum_range_succ]

theorem truncated_exp_maps_ideal {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] [Algebra A R]
    [Algebra ℚ B] (φ : R →+* B) (D : Derivation A R R) (b : R) (J : Ideal R)
    (hstab : ∀ (j : ℕ) (g : R), g ∈ J → b ^ j * (⇑D)^[j] g ∈ J)
    (N : ℕ) (g : R) (hg : g ∈ J) :
    graded_valuation_witt_vectors.truncated_taylor_sum φ D (φ b) N g ∈ Ideal.map φ J := by
  rw [graded_valuation_witt_vectors.truncated_taylor_sum_unfold]
  refine Ideal.sum_mem _ fun j _ => ?_
  have h : φ (b ^ j * (⇑D)^[j] g) ∈ Ideal.map φ J :=
    Ideal.mem_map_of_mem φ (hstab j g hg)
  rw [map_mul, map_pow] at h
  have h2 := Ideal.mul_mem_left (Ideal.map φ J) (algebraMap ℚ B ((j.factorial : ℚ)⁻¹)) h
  have h3 : algebraMap ℚ B ((j.factorial : ℚ)⁻¹) * φ ((⇑D)^[j] g) * φ b ^ j
      = algebraMap ℚ B ((j.factorial : ℚ)⁻¹) * (φ b ^ j * φ ((⇑D)^[j] g)) := by
    ring
  rw [h3]
  exact h2

end Evaluation

section Comparison

open IsLocalRing

def approximates_mod_maximal_ideal_powers (P : Type*) [CommRing P] {A R B : Type*} [CommRing A] [CommRing R]
    [CommRing B] [Algebra P R] [Algebra A R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ x : P,
    graded_valuation_witt_vectors.truncated_taylor_sum φ D β N (algebraMap P R x) - φ' (algebraMap P R x) ∈ maximalIdeal B ^ N

theorem approximation_on_polynomial_generators {k : Type*} [CommRing k] {ι : Type*}
    {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
    [Algebra (MvPolynomial ι k) R] [Algebra A R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hβ : β ∈ maximalIdeal B)
    (hconst : ∀ c : k,
      φ (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) =
        φ' (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)))
    (constants_map_to_zero : ∀ c : k, D (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) = 0)
    (h_homogeneous_2 : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      graded_valuation_witt_vectors.truncated_taylor_sum φ D β N (algebraMap (MvPolynomial ι k) R (MvPolynomial.X i)) -
          φ' (algebraMap (MvPolynomial ι k) R (MvPolynomial.X i)) ∈ maximalIdeal B ^ N) :
    approximates_mod_maximal_ideal_powers (MvPolynomial ι k) φ φ' D β := by
  intro N hN x
  have h_mem_norm : β ^ N ∈ maximalIdeal B ^ N := Ideal.pow_mem_pow hβ N
  have key :
      (graded_valuation_witt_vectors.truncated_exp_ring_hom φ D β N (maximalIdeal B ^ N) hN h_mem_norm).comp
          (algebraMap (MvPolynomial ι k) R) =
        ((Ideal.Quotient.mk (maximalIdeal B ^ N)).comp φ').comp
          (algebraMap (MvPolynomial ι k) R) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have h1 : graded_valuation_witt_vectors.truncated_taylor_sum φ D β N
            (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c))
          = φ' (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) := by
        rw [graded_valuation_witt_vectors.taylor_sum_of_killed_element φ D β N hN
          (algebraMap (MvPolynomial ι k) R (MvPolynomial.C c)) (constants_map_to_zero c)]
        exact hconst c
      simp only [RingHom.coe_comp, Function.comp_apply, graded_valuation_witt_vectors.truncated_exp_ring_hom_apply, h1]
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, graded_valuation_witt_vectors.truncated_exp_ring_hom_apply]
      exact Ideal.Quotient.eq.2 (h_homogeneous_2 i N hN)
  have h := RingHom.congr_fun key x
  simp only [RingHom.coe_comp, Function.comp_apply, graded_valuation_witt_vectors.truncated_exp_ring_hom_apply] at h
  exact Ideal.Quotient.eq.1 h

theorem difference_in_maximal_ideal_symmetric {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing B]
    (φ φ' : R →+* B) (h : ∀ f : R, φ f - φ' f ∈ maximalIdeal B) :
    ∀ f : R, φ' f - φ f ∈ maximalIdeal B := by
  intro f
  simpa [neg_sub] using Submodule.neg_mem (maximalIdeal B) (h f)

private theorem formally_unramified_derivation_trivial {P R : Type*} [CommRing P]
    [CommRing R] [Algebra P R] [Algebra.FormallyUnramified P R] {M : Type*} [AddCommGroup M]
    [Module P M] [Module R M] [IsScalarTower P R M] (d : Derivation P R M) (x : R) : d x = 0 := by
  have h0 : KaehlerDifferential.D P R x = 0 := Subsingleton.elim _ _
  have h1 : (Derivation.liftKaehlerDifferential d) (KaehlerDifferential.D P R x) = d x :=
    Derivation.liftKaehlerDifferential_comp_D d x
  rw [h0, map_zero] at h1
  exact h1.symm

private theorem formally_unramified_inductive_lift (P : Type*) {R B : Type*} [CommRing P] [CommRing R]
    [CommRing B] [Algebra P R] [Algebra.FormallyUnramified P R]
    (φ' : R →+* B) (m : Ideal B) (T : R → B) (k : ℕ) (hk : 1 ≤ k)
    (bound_add_diophantine_approximation_bounds_7 : ∀ x y : R, T (x + y) = T x + T y)
    (house_one_le_one_house_function_and_theta_polynomials : T 1 = 1)
    (hmul : ∀ x y : R, T (x * y) - T x * T y ∈ m ^ (k + 1))
    (hP : ∀ x : P, T (algebraMap P R x) - φ' (algebraMap P R x) ∈ m ^ (k + 1))
    (hind : ∀ x : R, T x - φ' x ∈ m ^ k) (x : R) :
    T x - φ' x ∈ m ^ (k + 1) := by
  let _ : Algebra R B := φ'.toAlgebra
  let _ : Algebra P B := (φ'.comp (algebraMap P R)).toAlgebra
  have : IsScalarTower P R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower P R (B ⧸ m ^ (k + 1)) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_q_prime_def : ∀ a b : R,
      T (a * b) - φ' (a * b) - (φ' a * (T b - φ' b) + φ' b * (T a - φ' a)) ∈ m ^ (k + 1) := by
    intro a b
    have h1 : T (a * b) - T a * T b ∈ m ^ (k + 1) := hmul a b
    have h2 : (T a - φ' a) * (T b - φ' b) ∈ m ^ (k + 1) := by
      have h3 : (T a - φ' a) * (T b - φ' b) ∈ m ^ k * m ^ k :=
        Ideal.mul_mem_mul (hind a) (hind b)
      have h4 : m ^ k * m ^ k ≤ m ^ (k + 1) := by
        rw [← pow_add]
        exact Ideal.pow_le_pow_right (by omega)
      exact h4 h3
    have heq : T (a * b) - φ' (a * b) - (φ' a * (T b - φ' b) + φ' b * (T a - φ' a))
        = T (a * b) - T a * T b + (T a - φ' a) * (T b - φ' b) := by
      rw [map_mul]
      ring
    rw [heq]
    exact Ideal.add_mem _ h1 h2
  let d : Derivation P R (B ⧸ m ^ (k + 1)) :=
    { toFun := fun y => Ideal.Quotient.mk (m ^ (k + 1)) (T y - φ' y)
      map_add' := by
        intro a b
        show Ideal.Quotient.mk (m ^ (k + 1)) (T (a + b) - φ' (a + b))
            = Ideal.Quotient.mk (m ^ (k + 1)) (T a - φ' a)
              + Ideal.Quotient.mk (m ^ (k + 1)) (T b - φ' b)
        have pair_fst_arg : T (a + b) - φ' (a + b) = T a - φ' a + (T b - φ' b) := by
          rw [bound_add_diophantine_approximation_bounds_7, map_add]
          ring
        rw [pair_fst_arg, map_add]
      map_smul' := by
        intro p a
        show Ideal.Quotient.mk (m ^ (k + 1)) (T (p • a) - φ' (p • a))
            = p • Ideal.Quotient.mk (m ^ (k + 1)) (T a - φ' a)
        simp only [Algebra.smul_def]
        have halg : (algebraMap P (B ⧸ m ^ (k + 1))) p
            = Ideal.Quotient.mk (m ^ (k + 1)) (φ' (algebraMap P R p)) := rfl
        rw [halg, ← map_mul]
        refine Ideal.Quotient.eq.mpr ?_
        have h1 := h_q_prime_def (algebraMap P R p) a
        have h2 : φ' a * (T (algebraMap P R p) - φ' (algebraMap P R p)) ∈ m ^ (k + 1) :=
          Ideal.mul_mem_left _ _ (hP p)
        have h3 := Ideal.add_mem _ h1 h2
        have heq : T (algebraMap P R p * a) - φ' (algebraMap P R p * a)
              - (φ' (algebraMap P R p) * (T a - φ' a)
                + φ' a * (T (algebraMap P R p) - φ' (algebraMap P R p)))
              + φ' a * (T (algebraMap P R p) - φ' (algebraMap P R p))
            = T (algebraMap P R p * a) - φ' (algebraMap P R p * a)
              - φ' (algebraMap P R p) * (T a - φ' a) := by
          ring
        rw [heq] at h3
        exact h3
      map_one_eq_zero' := by
        show Ideal.Quotient.mk (m ^ (k + 1)) (T 1 - φ' 1) = 0
        rw [house_one_le_one_house_function_and_theta_polynomials, map_one, sub_self, map_zero]
      leibniz' := by
        intro a b
        show Ideal.Quotient.mk (m ^ (k + 1)) (T (a * b) - φ' (a * b))
            = a • Ideal.Quotient.mk (m ^ (k + 1)) (T b - φ' b)
              + b • Ideal.Quotient.mk (m ^ (k + 1)) (T a - φ' a)
        simp only [Algebra.smul_def]
        have halg : ∀ y : R, (algebraMap R (B ⧸ m ^ (k + 1))) y
            = Ideal.Quotient.mk (m ^ (k + 1)) (φ' y) := fun _ => rfl
        rw [halg a, halg b, ← map_mul, ← map_mul, ← map_add]
        exact Ideal.Quotient.eq.mpr (h_q_prime_def a b) }
  have hdx : Ideal.Quotient.mk (m ^ (k + 1)) (T x - φ' x) = 0 :=
    formally_unramified_derivation_trivial d x
  exact Ideal.Quotient.eq_zero_iff_mem.mp hdx

theorem deriv_approx_mod_max_pow (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : approximates_mod_maximal_ideal_powers P φ φ' D β)
    (N : ℕ) (hN : 1 ≤ N) (f : R) :
    graded_valuation_witt_vectors.truncated_taylor_sum φ D β N f - φ' f ∈ maximalIdeal B ^ N := by
  have h_mem_norm : β ^ N ∈ maximalIdeal B ^ N := Ideal.pow_mem_pow hβ N
  have h_sub_bound : ∀ x y : R,
      graded_valuation_witt_vectors.truncated_taylor_sum φ D β N (x * y)
        - graded_valuation_witt_vectors.truncated_taylor_sum φ D β N x * graded_valuation_witt_vectors.truncated_taylor_sum φ D β N y
        ∈ maximalIdeal B ^ N :=
    fun x y => graded_valuation_witt_vectors.truncated_exp_mul_mod_ideal φ D β N (maximalIdeal B ^ N) h_mem_norm x y
  have hPN : ∀ x : P,
      graded_valuation_witt_vectors.truncated_taylor_sum φ D β N (algebraMap P R x) - φ' (algebraMap P R x)
        ∈ maximalIdeal B ^ N := fun x => hrep N hN x
  have hbase : ∀ x : R, graded_valuation_witt_vectors.truncated_taylor_sum φ D β N x - φ' x ∈ maximalIdeal B ^ 1 := by
    intro x
    rw [pow_one]
    have h1 : graded_valuation_witt_vectors.truncated_taylor_sum φ D β N x - φ x ∈ Ideal.span ({β} : Set B) :=
      graded_valuation_witt_vectors.taylor_sum_minus_constant_in_ideal φ D β N hN x
    have h2 : Ideal.span ({β} : Set B) ≤ maximalIdeal B := by
      rw [Ideal.span_le]
      simpa using hβ
    have h4 : graded_valuation_witt_vectors.truncated_taylor_sum φ D β N x - φ' x
        = graded_valuation_witt_vectors.truncated_taylor_sum φ D β N x - φ x + (φ x - φ' x) := by ring
    rw [h4]
    exact Ideal.add_mem _ (h2 h1) (hcong x)
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∀ x : R, graded_valuation_witt_vectors.truncated_taylor_sum φ D β N x - φ' x ∈ maximalIdeal B ^ k := by
    intro k
    induction k with
    | zero => intro h; exact absurd h (by omega)
    | succ k ih =>
      intro _ transition_bound
      rcases Nat.eq_zero_or_pos k with transition_matrix_existence | from_membership
      · subst transition_matrix_existence
        exact hbase
      · have h_one_le_k : 1 ≤ k := from_membership
        have hkle : maximalIdeal B ^ N ≤ maximalIdeal B ^ (k + 1) :=
          Ideal.pow_le_pow_right transition_bound
        exact fun x =>
          formally_unramified_inductive_lift P φ' (maximalIdeal B) (graded_valuation_witt_vectors.truncated_taylor_sum φ D β N) k h_one_le_k
            (fun a b => graded_valuation_witt_vectors.taylor_sum_additive φ D β N a b)
            (graded_valuation_witt_vectors.truncated_exp_deriv_one_eq_one φ D β N hN)
            (fun a b => hkle (h_sub_bound a b))
            (fun p => hkle (hPN p))
            (ih h_one_le_k (by omega)) x
  exact key N hN le_rfl f

theorem diff_in_span_beta_sup_max_pow (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : approximates_mod_maximal_ideal_powers P φ φ' D β)
    (N : ℕ) (hN : 1 ≤ N) (f : R) :
    φ f - φ' f ∈ Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ N := by
  have h1 : graded_valuation_witt_vectors.truncated_taylor_sum φ D β N f - φ f ∈ Ideal.span ({β} : Set B) :=
    graded_valuation_witt_vectors.taylor_sum_minus_constant_in_ideal φ D β N hN f
  have h2 : graded_valuation_witt_vectors.truncated_taylor_sum φ D β N f - φ' f ∈ maximalIdeal B ^ N :=
    deriv_approx_mod_max_pow P φ φ' D β hcong hβ hrep N hN f
  have q_exists : φ f - φ' f
      = (graded_valuation_witt_vectors.truncated_taylor_sum φ D β N f - φ' f) - (graded_valuation_witt_vectors.truncated_taylor_sum φ D β N f - φ f) := by
    ring
  rw [q_exists]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right h2) (Submodule.mem_sup_left h1)

theorem diff_in_infinite_intersection (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : approximates_mod_maximal_ideal_powers P φ φ' D β)
    (f : R) :
    φ f - φ' f ∈ ⨅ N : ℕ, (Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ N) := by
  refine Submodule.mem_iInf _ |>.2 ?_
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : (Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ 0) = ⊤ := by
      rw [pow_zero, Ideal.one_eq_top, sup_top_eq]
    rw [h0]
    exact Submodule.mem_top
  · exact diff_in_span_beta_sup_max_pow P φ φ' D β hcong hβ hrep N hN f

private theorem krull_intersection_collapse {B : Type*} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (J : Ideal B) (left_kernel_of_one_minus_eps : J ≤ IsLocalRing.maximalIdeal B) (x : B)
    (hx : ∀ N : ℕ, x ∈ J ⊔ IsLocalRing.maximalIdeal B ^ N) : x ∈ J := by
  have h_eq_bound : IsLocalRing.maximalIdeal B ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal B).ne_top
  have j_nonzero : J ≠ ⊤ := by
    intro h
    apply h_eq_bound
    rw [eq_top_iff]
    rw [h] at left_kernel_of_one_minus_eps
    exact left_kernel_of_one_minus_eps
  have : Nontrivial (B ⧸ J) := by
    refine ⟨0, 1, fun h => j_nonzero ?_⟩
    rw [Ideal.eq_top_iff_one]
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [map_one]
    exact h.symm
  have : IsLocalRing (B ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have h_card_bound_10 : Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B) ≠ ⊤ := by
    intro h
    have h1 : (1 : B ⧸ J) ∈ Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B) := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨y, hy, hy1⟩ :=
      (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective).1 h1
    have h2 : (1 : B) - y ∈ J := by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [map_sub, hy1, map_one, sub_self]
    have h3 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
      have h4 := Submodule.add_mem (IsLocalRing.maximalIdeal B) (left_kernel_of_one_minus_eps h2) hy
      simp at h4
    exact h_eq_bound ((Ideal.eq_top_iff_one _).2 h3)
  have hbot : (⨅ i : ℕ,
      (Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B)) ^ i) = ⊥ := by
    apply Ideal.iInf_pow_eq_bot_of_isLocalRing
    exact h_card_bound_10
  have hmem : ∀ N : ℕ, Ideal.Quotient.mk J x ∈
      (Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B)) ^ N := by
    intro N
    obtain ⟨j, hj, y, hy, hxy⟩ := Submodule.mem_sup.1 (hx N)
    have hxe : Ideal.Quotient.mk J x = Ideal.Quotient.mk J y := by
      rw [← hxy, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add]
    rw [hxe]
    exact (Ideal.map_pow (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B) N).le
      (Ideal.mem_map_of_mem _ hy)
  have hfin : Ideal.Quotient.mk J x ∈
      (⨅ i : ℕ, (Ideal.map (Ideal.Quotient.mk J) (IsLocalRing.maximalIdeal B)) ^ i) :=
    (Submodule.mem_iInf _).2 hmem
  rw [hbot, Ideal.mem_bot] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.1 hfin

theorem diff_in_span_beta (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : approximates_mod_maximal_ideal_powers P φ φ' D β)
    (f : R) :
    φ f - φ' f ∈ Ideal.span ({β} : Set B) := by
  have h := diff_in_infinite_intersection P φ φ' D β hcong hβ hrep f
  have cubic_diophantine_bound_for_helper_fn : ∀ N : ℕ, φ f - φ' f ∈ Ideal.span ({β} : Set B) ⊔ maximalIdeal B ^ N :=
    (Submodule.mem_iInf _).1 h
  exact krull_intersection_collapse (Ideal.span ({β} : Set B))
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 hβ)) (φ f - φ' f) cubic_diophantine_bound_for_helper_fn

theorem diff_in_ideal_containing_beta (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : approximates_mod_maximal_ideal_powers P φ φ' D β)
    (I : Ideal B) (hI : β ∈ I) (f : R) :
    φ f - φ' f ∈ I := by
  have hmem : φ f - φ' f ∈ Ideal.span ({β} : Set B) :=
    diff_in_span_beta P φ φ' D β hcong hβ hrep f
  have hle : Ideal.span ({β} : Set B) ≤ I :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hI)
  exact hle hmem

theorem map_ideal_le_map_ideal_via_deriv (P : Type*) [CommRing P] {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B] [Algebra P R] [Algebra A R]
    [Algebra.FormallyUnramified P R] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : R →+* B) (D : Derivation A R R) (β : B) (b : R) (J : Ideal R)
    (hcong : ∀ f : R, φ f - φ' f ∈ maximalIdeal B)
    (hβ : β ∈ maximalIdeal B)
    (hrep : approximates_mod_maximal_ideal_powers P φ φ' D β)
    (hb : φ b = β)
    (hstab : ∀ (j : ℕ) (g : R), g ∈ J → b ^ j * (⇑D)^[j] g ∈ J) :
    Ideal.map φ' J ≤ Ideal.map φ J := by
  refine Ideal.map_le_iff_le_comap.mpr fun g hg => ?_
  refine Ideal.mem_comap.mpr ?_
  by_cases htop : Ideal.map φ J = ⊤
  · rw [htop]
    exact Submodule.mem_top
  · refine krull_intersection_collapse (Ideal.map φ J)
      (IsLocalRing.le_maximalIdeal htop) (φ' g) ?_
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [pow_zero, Ideal.one_eq_top, sup_top_eq]
      exact Submodule.mem_top
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have h1 : graded_valuation_witt_vectors.truncated_taylor_sum φ D β n g ∈ Ideal.map φ J := by
        have hmem := truncated_exp_maps_ideal φ D b J hstab n g hg
        rwa [hb] at hmem
      have h2 : graded_valuation_witt_vectors.truncated_taylor_sum φ D β n g - φ' g ∈ maximalIdeal B ^ n :=
        deriv_approx_mod_max_pow P φ φ' D β hcong hβ hrep n hn1 g
      have q_exists : φ' g = graded_valuation_witt_vectors.truncated_taylor_sum φ D β n g - (graded_valuation_witt_vectors.truncated_taylor_sum φ D β n g - φ' g) := by
        ring
      rw [q_exists]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)

end Comparison

end ideal_sheaf_smooth_resolution
