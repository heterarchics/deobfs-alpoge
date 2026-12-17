import Proofs.bivariate_height_bound

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
open Polynomial

variable {R : Type} [CommRing R]

def homogeneous_part (G : MvPolynomial (Fin 2) R) (N : ℕ) : R[X] :=
  ∑ d ∈ G.support, if d 0 + d 1 = N then monomial (d 0) (G.coeff d) else 0

def linear_2 (a c : R) : R[X][X] := C (C a * X) + C (C c) * X

def tail_sum_nnreal (a c : R) (p : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range p, linear_2 a c ^ i * (C (C c) * X) ^ (p - 1 - i)

def term (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (d : Fin 2 →₀ ℕ) : R[X][X] :=
  if d 0 + d 1 < N then C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1)))) * linear_2 a c ^ d 0 * X ^ d 1
  else C (C (G.coeff d) * X) * tail_sum_nnreal a c (d 0) * X ^ d 1

def shear_map (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) : R[X][X] :=
  X ^ N + ∑ d ∈ G.support, term G N a c d

theorem binomial_power_identity (a c : R) (p : ℕ) : tail_sum_nnreal a c p * C (C a * X) + (C (C c) * X) ^ p = linear_2 a c ^ p :=
  geom_sum₂_mul_add _ _ p

theorem support_degree_bound_fin2 {G : MvPolynomial (Fin 2) R} {N : ℕ} (hG : G.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) : d 0 + d 1 ≤ N := by
  have h := (MvPolynomial.le_totalDegree hd).trans hG
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

def bounded_coefficient_degree (A : R[X][X]) (e : ℕ) : Prop := ∀ j, (A.coeff j).natDegree ≤ e - j ∧ (e < j → A.coeff j = 0)

theorem bounded_coefficient_degree.step_integral {A : R[X][X]} {e : ℕ} (h : bounded_coefficient_degree A e) : energy_sum_def A e := fun j hj ↦ by
  have h1 := (h j).1
  have h2 : j ≤ e := by
    by_contra h'
    exact hj ((h j).2 (by omega))
  omega

theorem bounded_coefficient_degree.mono {A : R[X][X]} {e f : ℕ} (h : bounded_coefficient_degree A e) (he : e ≤ f) : bounded_coefficient_degree A f := fun j ↦
  ⟨(h j).1.trans (by omega), fun hj ↦ (h j).2 (by omega)⟩

theorem zero_diophantine_approximation_core (e : ℕ) : bounded_coefficient_degree (0 : R[X][X]) e := fun j ↦ by simp

theorem bounded_coefficient_degree.add {A B : R[X][X]} {e : ℕ} (ha : bounded_coefficient_degree A e) (hb : bounded_coefficient_degree B e) : bounded_coefficient_degree (A + B) e := fun j ↦ by
  rw [coeff_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (ha j).1 (hb j).1),
    fun hj ↦ by rw [(ha j).2 hj, (hb j).2 hj, add_zero]⟩

theorem bounded_coefficient_degree.mul {A B : R[X][X]} {e f : ℕ} (ha : bounded_coefficient_degree A e) (hb : bounded_coefficient_degree B f) : bounded_coefficient_degree (A * B) (e + f) := fun j ↦ by
  rw [coeff_mul]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · by_cases h2 : x.2 ≤ f
      · have h3 := (ha x.1).1
        have h4 := (hb x.2).1
        exact natDegree_mul_le.trans (by omega)
      · rw [(hb x.2).2 (by omega), mul_zero, natDegree_zero]
        exact Nat.zero_le _
    · rw [(ha x.1).2 (by omega), zero_mul, natDegree_zero]
      exact Nat.zero_le _
  · intro hj
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · rw [(hb x.2).2 (by omega), mul_zero]
    · rw [(ha x.1).2 (by omega), zero_mul]

theorem C_of_natDegree_le (p : R[X]) {e : ℕ} (hp : p.natDegree ≤ e) : bounded_coefficient_degree (C p) e := fun j ↦ by
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact ⟨by simpa using hp, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem X_diophantine_approximation_core : bounded_coefficient_degree (X : R[X][X]) 1 := fun j ↦ by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simp
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem bounded_coefficient_degree.pow {A : R[X][X]} {e : ℕ} (ha : bounded_coefficient_degree A e) (n : ℕ) : bounded_coefficient_degree (A ^ n) (n * e) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact C_of_natDegree_le _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem bounded_coefficient_degree.eval_finset_sum_valuation_height_bounds_5 {ι : Type*} {e : ℕ} (s : Finset ι) (F : ι → R[X][X]) (h : ∀ i ∈ s, bounded_coefficient_degree (F i) e) :
    bounded_coefficient_degree (∑ i ∈ s, F i) e :=
  Finset.sum_induction F (fun A ↦ bounded_coefficient_degree A e) (fun _ _ ha hb ↦ ha.add hb) (zero_diophantine_approximation_core e) h

theorem C_mul_X_natDegree_le_one (a : R[X]) : (C a * X : R[X][X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem C_C_mul_X (c : R) : bounded_coefficient_degree (C (C c) * X : R[X][X]) 1 := by
  have h := (C_of_natDegree_le (C c) (e := 0) (natDegree_C c).le).mul X_diophantine_approximation_core
  rwa [zero_add] at h

theorem unnamed_diophantine_approximation_core_2 (a c : R) : bounded_coefficient_degree (linear_2 a c) 1 :=
  (C_of_natDegree_le _ ((natDegree_C_mul_le a X).trans natDegree_X_le)).add (C_C_mul_X c)

theorem unnamed_diophantine_approximation_core_3 (a c : R) (p : ℕ) : bounded_coefficient_degree (tail_sum_nnreal a c p) (p - 1) :=
  bounded_coefficient_degree.eval_finset_sum_valuation_height_bounds_5 _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact (((unnamed_diophantine_approximation_core_2 a c).pow i).mul ((C_C_mul_X c).pow (p - 1 - i))).mono (by omega)

theorem unnamed_diophantine_approximation_core_4 (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hG : G.totalDegree ≤ N) :
    energy_sum_def (shear_map G N a c) N := by
  refine bounded_coefficient_degree.step_integral (bounded_coefficient_degree.add ?_ (bounded_coefficient_degree.eval_finset_sum_valuation_height_bounds_5 _ _ fun d hd ↦ ?_))
  · have h := (X_diophantine_approximation_core (R := R)).pow N
    rwa [mul_one] at h
  · have hs := support_degree_bound_fin2 hG hd
    unfold term
    split_ifs with h
    · exact (((C_of_natDegree_le _ (natDegree_C _).le).mul ((unnamed_diophantine_approximation_core_2 a c).pow _)).mul (X_diophantine_approximation_core.pow _)).mono (by omega)
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rw [h0, show tail_sum_nnreal a c 0 = 0 by simp [tail_sum_nnreal], mul_zero, zero_mul]
        exact zero_diophantine_approximation_core N
      · exact (((C_of_natDegree_le _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).mul (unnamed_diophantine_approximation_core_3 a c _)).mul
          (X_diophantine_approximation_core.pow _)).mono (by omega)

theorem linear_form_natDegree_le_one (a c : R) : (linear_2 a c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) (C_mul_X_natDegree_le_one _))

theorem natDegree_le_diophantine_approximation_core (a c : R) (p : ℕ) : (tail_sum_nnreal a c p).natDegree ≤ p - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 := natDegree_pow_le_of_le i (linear_form_natDegree_le_one a c)
    have h2 := natDegree_pow_le_of_le (p - 1 - i) (C_mul_X_natDegree_le_one (C c))
    exact natDegree_mul_le.trans (by omega)

theorem monic_polynomial_degree_N [Nontrivial R] (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) :
    (shear_map G N a c).Monic ∧ (shear_map G N a c).natDegree = N := by
  have htail : (∑ d ∈ G.support, term G N a c d).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hs := support_degree_bound_fin2 hG hd
      unfold term
      split_ifs with h
      · have h1 := natDegree_pow_le_of_le (d 0) (linear_form_natDegree_le_one a c)
        have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
        have h3 := natDegree_C (R := R[X]) (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))
        refine natDegree_mul_le.trans ?_
        have h4 := (natDegree_mul_le (p := C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))) (q := linear_2 a c ^ d 0))
        omega
      · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
        · rw [h0, show tail_sum_nnreal a c 0 = 0 by simp [tail_sum_nnreal], mul_zero, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        · have h1 := natDegree_le_diophantine_approximation_core a c (d 0)
          have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
          have h3 := natDegree_C (R := R[X]) (C (G.coeff d) * X)
          refine natDegree_mul_le.trans ?_
          have h4 := (natDegree_mul_le (p := C (C (G.coeff d) * X)) (q := tail_sum_nnreal a c (d 0)))
          omega
  have total_coeff_degree : (∑ d ∈ G.support, term G N a c d).degree < (N : WithBot ℕ) :=
    (degree_le_of_natDegree_le htail).trans_lt (by exact_mod_cast (by omega : N - 1 < N))
  refine ⟨monic_X_pow_add total_coeff_degree, ?_⟩
  rw [shear_map, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem eval_ring_homomorphism_identity {L : Type*} [CommRing L] (φ : R →+* L) (G : MvPolynomial (Fin 2) R) (N : ℕ) (c : R)
    (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) (t y : L) :
    φ ((homogeneous_part G N).eval c) * (shear_map G N ((homogeneous_part G N).eval c) c).eval₂ (eval₂RingHom φ t) (φ ((homogeneous_part G N).eval c) * y)
      = φ ((homogeneous_part G N).eval c) ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by
  set a := (homogeneous_part G N).eval c with ha
  set A := φ a with hA
  set ev : R[X][X] →+* L := eval₂RingHom (eval₂RingHom φ t) (A * y) with homogeneous_form_eval_diophantine_approximation_main_2
  change A * ev (shear_map G N a c) = _
  have intro_hypothesis_4 : ∀ x, ev (C (C x)) = φ x := fun x ↦ by simp [ev]
  have hCX : ∀ x, ev (C (C x * X)) = φ x * t := fun x ↦ by simp [ev]
  have hX : ev X = A * y := by simp [ev]
  have c_le_x : ev (C (C c) * X) = φ c * (A * y) := by rw [map_mul, intro_hypothesis_4, hX]
  have h_linear_map_3 : ev (linear_2 a c) = A * (t + φ c * y) := by
    rw [linear_2, map_add, hCX, c_le_x]
    ring
  have htail : ∀ p, ev (tail_sum_nnreal a c p) * (A * t) = (A * (t + φ c * y)) ^ p - (φ c * (A * y)) ^ p := fun p ↦ by
    have h := congrArg ev (binomial_power_identity a c p)
    rw [map_add, map_mul, map_pow, map_pow, hCX, c_le_x, h_linear_map_3] at h
    linear_combination h
  have log_height_bound_2 : ∀ d ∈ G.support, A * ev (term G N a c d) = A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
      - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0) := by
    intro d hd
    have hs := support_degree_bound_fin2 hG hd
    unfold term
    split_ifs with h1 h2 h2
    · omega
    · rw [map_mul, map_mul, map_pow, map_pow, h_linear_map_3, intro_hypothesis_4, hX, map_mul, map_pow]
      have hN' : N = (N - 1 - (d 0 + d 1)) + d 0 + d 1 + 1 := by omega
      generalize N - 1 - (d 0 + d 1) = k at hN' ⊢
      rw [← hA, hN']
      simp only [mul_pow]
      ring
    · rw [map_mul, map_mul, map_pow, hX, hCX]
      have h := htail (d 0)
      rw [← h2]
      simp only [mul_pow] at h ⊢
      linear_combination (φ (G.coeff d) * (A * y) ^ d 1) * h
    · omega
  have htop : A = ∑ d ∈ G.support, if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0 := by
    rw [hA, ha, homogeneous_part, eval_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_group : MvPolynomial.eval₂ φ ![t + φ c * y, y] G =
      ∑ d ∈ G.support, φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1) := by
    rw [MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  calc A * ev (shear_map G N a c) = A * (A * y) ^ N + ∑ d ∈ G.support, A * ev (term G N a c d) := by
        rw [shear_map, map_add, map_pow, hX, map_sum, mul_add, Finset.mul_sum]
    _ = A * (A * y) ^ N + ∑ d ∈ G.support, (A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
          - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0)) := by
        rw [Finset.sum_congr rfl log_height_bound_2]
    _ = A * (A * y) ^ N + A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G - A ^ N * y ^ N * A := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← htop, h_group]
        ring
    _ = A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by ring

end bounded_height_framework.irreducibility_height_bounds.main_bivariate_statement
