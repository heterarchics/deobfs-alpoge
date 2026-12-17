import Proofs.witt_vector_weight_bounds_3

noncomputable section
namespace bounded_height_framework.D

section valuation_linear_combination_transcendence
variable {R σ : Type} [CommRing R]

theorem weighted_homogeneous_nat_cast_equiv (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem weighted_homogeneous_sub_root_height_bounds_3 {M : Type} [AddCommMonoid M] {w : σ → M} {φ ψ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  have hmem : φ - ψ ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.sub_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m φ).2 hφ)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m ψ).2 hψ)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem weighted_homogeneous_neg_root_height_bounds_3 {M : Type} [AddCommMonoid M] {w : σ → M} {φ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) : (-φ).IsWeightedHomogeneous w m := by
  have hmem : -φ ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.neg_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m φ).2 hφ)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem weighted_homogeneous_finset_sum_root_height_bounds_3 {M : Type} [AddCommMonoid M] {w : σ → M} {ι : Type} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) {m : M} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  have hmem : ∑ i ∈ s, φ i ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.sum_mem _ fun i hi => (MvPolynomial.mem_weightedHomogeneousSubmodule R w m (φ i)).2 (h i hi)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem weighted_homogeneous_partial_derivative {w : σ → ℤ} {φ : MvPolynomial σ R} {n : ℤ}
    (h : φ.IsWeightedHomogeneous w n) (i : σ) :
    (MvPolynomial.pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

end valuation_linear_combination_transcendence

variable {K : Type} [Field K]

theorem differential_operator_explicit_formula (p : ℕ) (u : complex_p_adic_instances K) :
    defining_derivation p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) u := by
  simp [defining_derivation]

theorem differential_operator_preserves_weighted_homogeneity {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : complex_p_adic_instances K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) n) :
    (defining_derivation p K u).IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (n - a) := by
  have e0 : ((extended_weight_root_height_bounds_3 a p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = a := by simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3]
  have e1 : ((extended_weight_root_height_bounds_3 a p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * a := by simp [extended_weight_root_height_bounds_3, weight_vector_root_height_bounds_3_3]
  have h0 := weighted_homogeneous_partial_derivative hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := weighted_homogeneous_partial_derivative hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [differential_operator_explicit_formula]
  refine weighted_homogeneous_sub_root_height_bounds_3 h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem iterated_operator_weighted_homogeneity {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g u : complex_p_adic_instances K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) e) (j : ℕ) :
    (recursive_sequence_root_height_bounds_3 (defining_derivation p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (a : ℤ)) := by
  induction j with
  | zero =>
    have h := differential_operator_preserves_weighted_homogeneity (K := K) hp a hu
    show (defining_derivation p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := differential_operator_preserves_weighted_homogeneity hp a hg
    have h1 := hg.mul (differential_operator_preserves_weighted_homogeneity hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * defining_derivation p K (recursive_sequence_root_height_bounds_3 (defining_derivation p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : complex_p_adic_instances K) * (defining_derivation p K g * recursive_sequence_root_height_bounds_3 (defining_derivation p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine weighted_homogeneous_sub_root_height_bounds_3 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem projection_operator_weighted_homogeneity {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g kronecker_delta_index u : complex_p_adic_instances K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) eg)
    (hw : kronecker_delta_index.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) e) :
    (proj p (defining_derivation p K) g kronecker_delta_index u).IsWeightedHomogeneous (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine weighted_homogeneous_finset_sum_root_height_bounds_3 _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((weighted_homogeneous_neg_root_height_bounds_3 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (extended_weight_root_height_bounds_3 a p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (iterated_operator_weighted_homogeneity hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

theorem projection_preserves_weighted_homogeneity : proj_weighted_homogeneity := by
  intro p _ K _ _ a eg e g kronecker_delta_index u hg hw hu
  exact projection_operator_weighted_homogeneity (Fact.out : p.Prime).one_lt.le a hg hw hu

end bounded_height_framework.D
