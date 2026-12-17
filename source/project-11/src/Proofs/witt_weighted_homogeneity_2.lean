import Proofs.weighted_homogeneous_divisibility

noncomputable section

namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality.witt_vector_weighted_homogeneity
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem aeval_preserves_weighted_homogeneity_height_and_lattice_definitions {σ τ R : Type*} [CommRing R] {w : σ → ℕ} {w' : τ → ℕ}
    {φ : MvPolynomial τ ℤ} {D : ℕ} (hφ : IsWeightedHomogeneous w' φ D) {g : τ → MvPolynomial σ R}
    (hg : ∀ t, IsWeightedHomogeneous w (g t) (w' t)) : IsWeightedHomogeneous w (aeval g φ) D := by
  rw [φ.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R),
    ← hφ (mem_support_iff.mp ha)]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.prod _ _ _ fun t _ => (hg t).pow (a t)

section Structure
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem weighted_homog_pow_mul_const {σ : Type*} (W : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ)
    (hi : i ≤ m)
    (hf : IsWeightedHomogeneous W f (e * p ^ i)) :
    IsWeightedHomogeneous W (C (p : ℤ) ^ i * f ^ p ^ (m - i)) (e * p ^ m) := by
  rw [← C_pow]
  have h := (hf.pow (p ^ (m - i))).C_mul ((p : ℤ) ^ i)
  convert h using 1
  rw [smul_eq_mul, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem witt_structure_weighted_homog {idx : Type}
    (w : idx → ℕ) {Φ : MvPolynomial idx ℤ} {D : ℕ}
    (hΦ : IsWeightedHomogeneous w Φ D) (m : ℕ) :
    IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2) (wittStructureInt p Φ m)
        (D * p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have log_height_div := wittStructureInt_prop p Φ m
  conv at log_height_div => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one]
      at log_height_div
  have hR : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ) (D * p ^ m) := by
    refine aeval_preserves_weighted_homogeneity_height_and_lattice_definitions (w' := fun b => w b * p ^ m) ?_ fun b => ?_
    · intro a ha
      have h := hΦ ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] at h ⊢
      rw [← h, Finset.sum_mul]
      simp only [mul_assoc]
    · rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      simp only [map_mul, map_pow, rename_C, rename_X]
      exact weighted_homog_pow_mul_const p _ _ (w b) i m
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (isWeightedHomogeneous_X ℤ (fun x : idx × ℕ => w x.1 * p ^ x.2) (b, i))
  have hS : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i)) (D * p ^ m) :=
    IsWeightedHomogeneous.sum _ _ _ fun i hi =>
      weighted_homog_pow_mul_const p _ _ D i m (Finset.mem_range.mp hi).le
          (ih i (Finset.mem_range.mp hi))
  have hT : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (C (p : ℤ) ^ m * wittStructureInt p Φ m) (D * p ^ m) := by
    have heq : C (p : ℤ) ^ m * wittStructureInt p Φ m =
        bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ -
          ∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i) := by
      rw [← log_height_div]; ring
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hR hS
  intro a ha
  apply hT
  rw [← C_pow, coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

end Structure

section section_start_2_2
variable {p : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R] (W : σ → ℕ)

def witt_vector_weighted_homogeneous (e : ℕ) (x : WittVector p (MvPolynomial σ R)) : Prop :=
  ∀ j, IsWeightedHomogeneous W (x.coeff j) (e * p ^ j)

variable {W}

omit [Fact p.Prime] in
theorem witt_vector_weighted_homogeneous.approx_eq_gamma {e f : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : witt_vector_weighted_homogeneous W e x)
    (h : e = f) :
    witt_vector_weighted_homogeneous W f x := h ▸ hx

theorem witt_weight_zero_witt_vector_weighted_homogeneity_2 (e : ℕ) : witt_vector_weighted_homogeneous W e (0 : WittVector p (MvPolynomial σ R)) :=
    fun j => by
  rw [WittVector.zero_coeff]; exact isWeightedHomogeneous_zero R W _

theorem witt_vector_weighted_homogeneous.add {e : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : witt_vector_weighted_homogeneous W e x)
    (hy : witt_vector_weighted_homogeneous W e y) : witt_vector_weighted_homogeneous W e (x + y) := fun j => by
  rw [WittVector.add_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous (fun _ : Fin 2 => e) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) e :=
    (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
  refine aeval_preserves_weighted_homogeneity_height_and_lattice_definitions (witt_structure_weighted_homog p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem witt_vector_weighted_homogeneous.mul {e f : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : witt_vector_weighted_homogeneous W e x)
    (hy : witt_vector_weighted_homogeneous W f y) : witt_vector_weighted_homogeneous W (e + f) (x * y) := fun j => by
  rw [WittVector.mul_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous ![e, f] (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (e + f) := by
    simpa using (isWeightedHomogeneous_X ℤ ![e, f] 0).mul (isWeightedHomogeneous_X ℤ ![e, f] 1)
  refine aeval_preserves_weighted_homogeneity_height_and_lattice_definitions (witt_structure_weighted_homog p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem witt_weight_const_zero (c : ℤ) : witt_vector_weighted_homogeneous W 0 (c : WittVector p (MvPolynomial σ R)) :=
    fun j => by
  rw [← map_intCast (WittVector.map (Int.castRingHom (MvPolynomial σ R)) :
      WittVector p ℤ →+* WittVector p (MvPolynomial σ R)) c, WittVector.map_coeff, eq_intCast,
    ← map_intCast (C : R →+* MvPolynomial σ R), zero_mul]
  exact isWeightedHomogeneous_C W _

theorem witt_vector_weighted_homogeneous.pow {e : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : witt_vector_weighted_homogeneous W e x)
    (k : ℕ) :
    witt_vector_weighted_homogeneous W (k * e) (x ^ k) := by
  induction k with
  | zero => simpa using witt_weight_const_zero (p := p) (W := W) 1
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hx

theorem witt_weight_prod {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R))
    (e : ι → ℕ)
    (hx : ∀ i ∈ s, witt_vector_weighted_homogeneous W (e i) (x i)) : witt_vector_weighted_homogeneous W (∑ i ∈ s, e i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_weight_const_zero (p := p) (W := W) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).mul
        (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

theorem witt_weight_sum {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R)) (e : ℕ)
    (hx : ∀ i ∈ s, witt_vector_weighted_homogeneous W e (x i)) : witt_vector_weighted_homogeneous W e (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_weight_zero_witt_vector_weighted_homogeneity_2 (p := p) (R := R) (W := W) e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).add
        (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

end section_start_2_2

section Universal
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K] (w : ι → ℕ)

omit [Fact p.Prime] in
theorem witt_weight_of_variable (l : ι) :
    witt_vector_weighted_homogeneous (fun v : tree_node_tree_pullback_submodule dep => w v.1.1 * p ^ v.1.2) (w l) (teichm_ller_lift p dep K l) := fun j => by
  rw [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · exact isWeightedHomogeneous_X K (fun v : tree_node_tree_pullback_submodule dep => w v.1.1 * p ^ v.1.2) (⟨(l, j), h⟩ : tree_node_tree_pullback_submodule dep)
  · exact isWeightedHomogeneous_zero K _ _

theorem witt_weight_homogeneous_eval {d : ℕ} (G : MvPolynomial ι ℤ) (hG : G.IsWeightedHomogeneous w d) :
    witt_vector_weighted_homogeneous (fun v : tree_node_tree_pullback_submodule dep => w v.1.1 * p ^ v.1.2) d (aeval (teichm_ller_lift p dep K) G) := by
  rw [G.as_sum, map_sum]
  refine witt_weight_sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, Finsupp.prod]
  refine ((witt_weight_const_zero _).mul (witt_weight_prod a.support _ (fun l => a l * w l)
    fun l _ => (witt_weight_of_variable K w l).pow (a l))).approx_eq_gamma ?_
  rw [zero_add, ← hG (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum]
  rfl

omit [Fact p.Prime] in
theorem weighted_sum_finsupp_probability (n : ℕ) (a : grid_index_type (fun _ : ι => n)) :
    field_extension_degree p (fun l => (w l : ℝ)) a =
      (p : ℝ) / (p : ℝ) ^ n *
          (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => n) => w v.1.1 * p ^ v.1.2) a : ℝ) := by
  simp only
      [field_extension_degree, monomial_weight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
      nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ]
  ring

end Universal

end multivariate_polynomial_homogeneous.liouville_witt_cardinality.witt_vector_weighted_homogeneity

namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial witt_vector_weighted_homogeneity

theorem weighted_homogeneous_coefficient_bound_diophantine_approximation_bounds_3_2 : weighted_homogeneous_coeff_divisibility := by
  intro p _ ι _ _ w n d j G hG _
  rw [weight_eq_submodule, mem_restrictSupport_iff]
  intro a ha
  have h := witt_weight_homogeneous_eval (p := p) (dep := fun _ : ι => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) w G hG j
    (mem_support_iff.mp (Finset.mem_coe.mp ha))
  show field_extension_degree p (fun l => (w l : ℝ)) a = _
  rw [weighted_sum_finsupp_probability, h]
  push_cast
  ring

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
