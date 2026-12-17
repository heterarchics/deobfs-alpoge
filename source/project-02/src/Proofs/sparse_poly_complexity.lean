module
public import Proofs.valuation_size_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace subadditive_monotone_functional

variable {R S : Type*} [CommRing R] [CommRing S] (ν : subadditive_monotone_functional R)

def sparse_poly_repr (N : ℕ) (p : R[X]) : Prop :=
  ∃ l : List (ℕ × R), l.length ≤ 2 ^ N ∧ (∀ t ∈ l, ν.size t.2 + t.1 ≤ N) ∧
    p = (l.map fun t => monomial t.1 t.2).sum

def sparse_complexity (p : R[X]) : ℕ := sInf {N | ν.sparse_poly_repr N p}

private theorem sparse_repr_monotone {N M : ℕ} {p : R[X]} (h : ν.sparse_poly_repr N p) (hNM : N ≤ M) :
    ν.sparse_poly_repr M p := by
  obtain ⟨l, hl, hs, e⟩ := h
  exact ⟨l, hl.trans (Nat.pow_le_pow_right (by norm_num) hNM), fun t ht => (hs t ht).trans hNM, e⟩

private theorem finset_sum_eq_list_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private theorem sparse_repr_from_degree_and_coeff_bound {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a)
    (hc : ∀ k, ν.size (p.coeff k) ≤ c) : ν.sparse_poly_repr (a + c) p := by
  refine ⟨(List.range (a + 1)).map fun k => (k, p.coeff k), ?_, ?_, ?_⟩
  · rw [List.length_map, List.length_range]
    calc a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
      _ ≤ 2 ^ (a + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    have h₁ := List.mem_range.1 hk
    have h₂ := hc k
    dsimp only
    omega
  · rw [List.map_map, ← finset_sum_eq_list_sum]
    exact p.as_sum_range' (a + 1) (by omega)

private theorem sparse_repr_exists (p : R[X]) : ∃ N, ν.sparse_poly_repr N p :=
  ⟨_, sparse_repr_from_degree_and_coeff_bound ν (c := ∑ k ∈ Finset.range (p.natDegree + 1), ν.size (p.coeff k)) le_rfl fun k => by
    by_cases hk : k ≤ p.natDegree
    · exact Finset.single_le_sum (f := fun k => ν.size (p.coeff k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ν.size_zero]; exact Nat.zero_le _⟩

private theorem monomial_sum_neg (l : List (ℕ × R)) :
    ((l.map fun t => (t.1, -t.2)).map fun t => monomial t.1 t.2).sum =
      -(l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, neg_add, map_neg]

private theorem monomial_sum_mul_monomial (s : ℕ × R) (l : List (ℕ × R)) :
    ((l.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      monomial s.1 s.2 * (l.map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih, mul_add, monomial_mul_monomial]

private theorem monomial_sum_product (l₁ l₂ : List (ℕ × R)) :
    ((l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).map fun t => monomial t.1 t.2).sum =
      (l₁.map fun t => monomial t.1 t.2).sum * (l₂.map fun t => monomial t.1 t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, monomial_sum_mul_monomial, List.map_cons,
      List.sum_cons, add_mul]

private theorem flatMap_length_mul (l₁ l₂ : List (ℕ × R)) :
    (l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2)).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp
  | cons s l₁ ih => rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]; ring

private theorem monomial_sum_coeff (l : List (ℕ × R)) (k : ℕ) :
    (l.map fun t => monomial t.1 t.2).sum.coeff k = (l.map fun t => if t.1 = k then t.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, coeff_add, coeff_monomial, ih]

private theorem size_list_sum_bound (μ : subadditive_monotone_functional S) {a : ℕ} (l : List S) (h : ∀ x ∈ l, μ.size x ≤ a) :
    μ.size l.sum ≤ l.length * (a + 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.sum_cons, List.length_cons, add_one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    have := μ.size_add_le_max x l.sum
    omega

private theorem monomial_sum_map_ring_hom (f : R →+* S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.map f =
      ((l.map fun t => (t.1, f t.2)).map fun t => monomial t.1 t.2).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, Polynomial.map_add, map_monomial, ih]

private theorem monomial_sum_eval2 (f : R →+* S) (y : S) (l : List (ℕ × R)) :
    (l.map fun t => monomial t.1 t.2).sum.eval₂ f y = (l.map fun t => f t.2 * y ^ t.1).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, eval₂_add, eval₂_monomial, ih]

theorem sparse_complexity_le_iff {N : ℕ} {p : R[X]} : ν.sparse_complexity p ≤ N ↔ ν.sparse_poly_repr N p := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := ν.sparse_repr_exists p
    exact sparse_repr_monotone ν (Nat.sInf_mem (s := {N | ν.sparse_poly_repr N p}) ⟨M, hM⟩) h
  · exact fun h => Nat.sInf_le h

theorem sparse_complexity_zero : ν.sparse_complexity 0 = 0 := by
  exact Nat.le_zero.1 (ν.sparse_complexity_le_iff.2 ⟨[], by simp, by simp, by simp⟩)

theorem height_zero_eq_zero_monomial_size_bound_group : ν.sparse_complexity 1 = 0 := by
  exact Nat.le_zero.1 (ν.sparse_complexity_le_iff.2 ⟨[(0, 1)], by simp, by simp, by simp⟩)

private theorem height_neg_le_monomial_size_bound_group (p : R[X]) : ν.sparse_complexity (-p) ≤ ν.sparse_complexity p := by
  obtain ⟨l, hl, hs, e⟩ := ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity p))
  refine ν.sparse_complexity_le_iff.2 ⟨l.map fun t => (t.1, -t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    simpa using hs u hu
  · rw [monomial_sum_neg, e]

theorem weighted_poly_size_neg (p : R[X]) : ν.sparse_complexity (-p) = ν.sparse_complexity p := by
  exact le_antisymm (ν.height_neg_le_monomial_size_bound_group p) (by simpa using ν.height_neg_le_monomial_size_bound_group (-p))

theorem weighted_poly_size_mul_le (p q : R[X]) : ν.sparse_complexity (p * q) ≤ ν.sparse_complexity p + ν.sparse_complexity q := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ := ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity p))
  obtain ⟨l₂, h₂, s₂, e₂⟩ := ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity q))
  refine ν.sparse_complexity_le_iff.2 ⟨l₁.flatMap fun s => l₂.map fun t => (s.1 + t.1, s.2 * t.2), ?_, ?_, ?_⟩
  · rw [flatMap_length_mul, pow_add]; exact Nat.mul_le_mul h₁ h₂
  · intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := ν.size_mul s.2 u.2
    have := s₁ s hs
    have := s₂ u hu
    dsimp only
    omega
  · rw [monomial_sum_product, ← e₁, ← e₂]

theorem weighted_poly_size_add_le (p q : R[X]) : ν.sparse_complexity (p + q) ≤ max (ν.sparse_complexity p) (ν.sparse_complexity q) + 1 := by
  obtain ⟨l₁, h₁, s₁, e₁⟩ :=
    sparse_repr_monotone ν (ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity p))) (le_max_left _ (ν.sparse_complexity q))
  obtain ⟨l₂, h₂, s₂, e₂⟩ :=
    sparse_repr_monotone ν (ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity q))) (le_max_right (ν.sparse_complexity p) _)
  refine ν.sparse_complexity_le_iff.2 ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
  · rw [List.length_append, pow_succ]; omega
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact (s₁ t ht).trans (Nat.le_succ _)
    · exact (s₂ t ht).trans (Nat.le_succ _)
  · rw [List.map_append, List.sum_append, ← e₁, ← e₂]

def product_ball : subadditive_monotone_functional R[X] where
  size := ν.sparse_complexity
  size_zero := ν.sparse_complexity_zero
  size_one := ν.height_zero_eq_zero_monomial_size_bound_group
  size_neg := ν.weighted_poly_size_neg
  size_mul := ν.weighted_poly_size_mul_le
  size_add_le_max p q := (ν.weighted_poly_size_add_le p q).trans (by omega)

abbrev half_module : subadditive_monotone_functional R[X][Y] := ν.product_ball.product_ball

theorem poly_height_add_le_max_plus_one (p q : R[X]) : ν.product_ball.size (p + q) ≤ max (ν.product_ball.size p) (ν.product_ball.size q) + 1 :=
  ν.weighted_poly_size_add_le p q

theorem natDegree_le_height (p : R[X]) : p.natDegree ≤ ν.product_ball.size p := by
  show p.natDegree ≤ ν.sparse_complexity p
  obtain ⟨l, -, hs, e⟩ := ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity p))
  generalize ν.sparse_complexity p = N at hs ⊢
  subst e
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [monomial_sum_coeff]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  have := hs t ht
  split_ifs with h
  · omega
  · rfl

theorem coeff_size_bound (p : R[X]) (k : ℕ) : ν.size (p.coeff k) ≤ 2 ^ ν.product_ball.size p * (ν.product_ball.size p + 1) := by
  show _ ≤ 2 ^ ν.sparse_complexity p * (ν.sparse_complexity p + 1)
  obtain ⟨l, hl, hs, e⟩ := ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity p))
  generalize ν.sparse_complexity p = N at hl hs ⊢
  subst e
  rw [monomial_sum_coeff]
  refine (size_list_sum_bound ν (a := N) _ fun x hx => ?_).trans ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have := hs t ht
    split_ifs
    · omega
    · rw [ν.size_zero]; exact Nat.zero_le _
  · rw [List.length_map]; exact Nat.mul_le_mul_right _ hl

theorem height_le_degree_plus_coeff_bound {p : R[X]} {a c : ℕ} (hp : p.natDegree ≤ a) (hc : ∀ k, ν.size (p.coeff k) ≤ c) :
    ν.product_ball.size p ≤ a + c := by
  exact ν.sparse_complexity_le_iff.2 (sparse_repr_from_degree_and_coeff_bound ν hp hc)

theorem height_monomial_le (k : ℕ) (c : R) : ν.product_ball.size (monomial k c) ≤ ν.size c + k := by
  exact ν.sparse_complexity_le_iff.2 ⟨[(k, c)], by simp [Nat.one_le_two_pow], by simp, by simp⟩

theorem height_C_le (c : R) : ν.product_ball.size (C c) ≤ ν.size c := by
  have := ν.height_monomial_le 0 c
  rwa [monomial_zero_left, add_zero] at this

theorem height_X_le_one_monomial_size_bound_group : ν.product_ball.size (X : R[X]) ≤ 1 := by
  have := ν.height_monomial_le 1 1
  rwa [monomial_one_one_eq_X, ν.size_one, zero_add] at this

theorem height_map_le (μ : subadditive_monotone_functional S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X]) :
    μ.product_ball.size (p.map f) ≤ ν.product_ball.size p := by
  show μ.sparse_complexity _ ≤ ν.sparse_complexity p
  obtain ⟨l, hl, hs, e⟩ := ν.sparse_complexity_le_iff.1 (le_refl (ν.sparse_complexity p))
  refine μ.sparse_complexity_le_iff.2 ⟨l.map fun t => (t.1, f t.2), by simpa using hl, fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have := hf u.2
    have := hs u hu
    dsimp only
    omega
  · rw [e, monomial_sum_map_ring_hom]

theorem height_map_bivariate_le (μ : subadditive_monotone_functional S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) (p : R[X][Y]) :
    μ.half_module.size (p.map (mapRingHom f)) ≤ ν.half_module.size p := by
  exact ν.product_ball.height_map_le μ.product_ball (mapRingHom f) (fun r => ν.height_map_le μ f hf r) p

section Level
variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b n : ℕ} {x : R} {p q : R[X]} {u : R[X][Y]}
include hG

theorem natDegree_bounded_by_family (hp : ν.product_ball.size p ≤ G^[i] b) : p.natDegree ≤ G^[i] b := by
  exact hG.up ((ν.natDegree_le_height p).trans hp) le_rfl

theorem coeff_bound_via_house (hp : ν.product_ball.size p ≤ G^[i] b) (k : ℕ) : ν.size (p.coeff k) ≤ G^[i + 1] b := by
  refine (ν.coeff_size_bound p k).trans ?_
  have h₁ : 2 ^ ν.product_ball.size p ≤ (G^[i] b + 2) ^ G^[i] b :=
    (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left (by omega) _)
  have h₂ : ν.product_ball.size p + 1 ≤ (G^[i] b + 2) ^ 2 :=
    (by omega : ν.product_ball.size p + 1 ≤ G^[i] b + 2).trans (Nat.le_self_pow (by norm_num) _)
  calc 2 ^ ν.product_ball.size p * (ν.product_ball.size p + 1) ≤ (G^[i] b + 2) ^ G^[i] b * (G^[i] b + 2) ^ 2 :=
        Nat.mul_le_mul h₁ h₂
    _ = (G^[i] b + 2) ^ (G^[i] b + 2) := by rw [pow_add]
    _ ≤ G^[i + 1] b := hG.iterate_grow_power_bound le_rfl le_rfl

theorem poly_size_bound_from_degree_and_coeffs (hp : p.natDegree ≤ G^[i] b) (hc : ∀ k, ν.size (p.coeff k) ≤ G^[i] b) :
    ν.product_ball.size p ≤ G^[i + 1] b := by
  exact (ν.height_le_degree_plus_coeff_bound hp hc).trans (hG.c_plus_8_le_C le_rfl le_rfl)

theorem iterated_poly_size_bound (hu : u.natDegree ≤ G^[i] b) (hu' : ∀ l, (u.coeff l).natDegree ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.half_module.size u ≤ G^[i + 2] b := by
  have hc' : ∀ l, ν.product_ball.size (u.coeff l) ≤ G^[i + 1] b := fun l =>
    ν.poly_size_bound_from_degree_and_coeffs hG (hu' l) fun k => hc k l
  exact (ν.product_ball.height_le_degree_plus_coeff_bound (hG.up hu (Nat.le_succ i)) hc').trans (hG.c_plus_8_le_C le_rfl le_rfl)

theorem monomial_size_bound_monomial_size_bound_group_3 (hn : n ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.product_ball.size (monomial n x) ≤ G^[i + 1] b := by
  exact (ν.height_monomial_le n x).trans (hG.c_plus_8_le_C hx hn)

theorem constant_poly_size_bound (hx : ν.size x ≤ G^[i] b) : ν.product_ball.size (C x) ≤ G^[i] b := by
  exact hG.up ((ν.height_C_le x).trans hx) le_rfl

theorem indeterminate_size_bound : ν.product_ball.size (X : R[X]) ≤ G^[i + 1] b := by
  have := hG.iterate_growth_bound_growing_function_iteration_bounds (i + 1) b
  exact ν.height_X_le_one_monomial_size_bound_group.trans (by omega)

theorem derivative_size_bound (hp : ν.product_ball.size p ≤ G^[i] b) : ν.product_ball.size (derivative p) ≤ G^[i + 4] b := by
  have hd := ν.natDegree_bounded_by_family hG hp
  have hc : ∀ k, ν.size ((derivative p).coeff k) ≤ G^[i + 2] b := by
    intro k
    rw [coeff_derivative]
    by_cases hk : k + 1 ≤ p.natDegree
    · have h₁ := ν.coeff_bound_via_house hG hp (k + 1)
      have h₂ : ν.size ((k : R) + 1) ≤ G^[i + 1] b := by
        have := ν.size_nat_bound (k + 1)
        push_cast at this
        exact this.trans (hG.up (i := i) (by omega) (Nat.le_succ i))
      exact (ν.size_mul _ _).trans (hG.c_plus_8_le_C h₁ h₂)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ν.size_zero]
      exact Nat.zero_le _
  have hd' : (derivative p).natDegree ≤ G^[i + 2] b :=
    hG.up (i := i) ((natDegree_derivative_le p).trans (by omega)) (by omega)
  exact hG.up (ν.poly_size_bound_from_degree_and_coeffs hG hd' hc) (by omega)

private theorem eval_size_bound_monomial_size_bound_group_2 (μ : subadditive_monotone_functional S) (f : R →+* S) (hf : ∀ r, μ.size (f r) ≤ ν.size r) {y : S}
    (hp : ν.product_ball.size p ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) : μ.size (p.eval₂ f y) ≤ G^[i + 4] b := by
  obtain ⟨l, hl, hs, e⟩ := ν.sparse_complexity_le_iff.1 hp
  have log_height_bound : ∀ z ∈ l.map (fun t => f t.2 * y ^ t.1), μ.size z ≤ G^[i] b + G^[i] b * G^[i] b := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    have h₁ := μ.size_mul (f t.2) (y ^ t.1)
    have h₂ := μ.size_pow_bound y t.1
    have h₃ := hf t.2
    have h₄ := hs t ht
    have h₅ : t.1 * μ.size y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul (by omega) hy
    omega
  rw [e, monomial_sum_eval2]
  refine (size_list_sum_bound μ _ log_height_bound).trans ?_
  rw [List.length_map]
  have hL : l.length ≤ G^[i + 3] b := hG.up (hl.trans (hG.two_pow_leq_growth le_rfl)) (by omega)
  have hA : G^[i] b + G^[i] b * G^[i] b ≤ G^[i + 2] b :=
    hG.c_plus_8_le_C (hG.up (i := i) le_rfl (Nat.le_succ i)) (hG.entropy_subadditive le_rfl le_rfl)
  have hB := hG.iterate_growth_bound_growing_function_iteration_bounds 1 (G^[i + 2] b)
  rw [← Function.iterate_add_apply] at hB
  have hC : G^[i] b + G^[i] b * G^[i] b + 1 ≤ G^[i + 3] b := by
    have : G^[1 + (i + 2)] b = G^[i + 3] b := by rw [show 1 + (i + 2) = i + 3 by omega]
    omega
  exact hG.entropy_subadditive hL hC

theorem polynomial_eval_norm_bound (hp : ν.product_ball.size p ≤ G^[i] b) (hx : ν.size x ≤ G^[i] b) : ν.size (p.eval x) ≤ G^[i + 4] b := by
  exact ν.eval_size_bound_monomial_size_bound_group_2 hG ν (RingHom.id R) (fun _ => le_rfl) hp hx

theorem comp_size_bound (hp : ν.product_ball.size p ≤ G^[i] b) (hq : ν.product_ball.size q ≤ G^[i] b) :
    ν.product_ball.size (p.comp q) ≤ G^[i + 4] b := by
  exact ν.eval_size_bound_monomial_size_bound_group_2 hG ν.product_ball C ν.height_C_le hp hq

theorem map_C_size_bound (hp : ν.product_ball.size p ≤ G^[i] b) : ν.half_module.size (p.map C) ≤ G^[i] b := by
  exact hG.up ((ν.height_map_le ν.product_ball C ν.height_C_le p).trans hp) le_rfl

end Level

end subadditive_monotone_functional

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
