module
public import Proofs.derivation_valuation_transcendence

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main
open Polynomial

private theorem det_twisted_ring_hom_relation {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (σ τ : R →+* S) (x : S) (a b : Fin N → ℕ) (M : Matrix (Fin N) (Fin N) R)
    (h : ∀ i j, x ^ b i * σ (M i j) = τ (M i j) * x ^ a j) :
    x ^ (∑ i, b i) * σ M.det = τ M.det * x ^ (∑ j, a j) := by
  have hM : Matrix.diagonal (fun i => x ^ b i) * σ.mapMatrix M =
      τ.mapMatrix M * Matrix.diagonal (fun j => x ^ a j) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, h]
  have := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, ← RingHom.map_det, ← RingHom.map_det,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at this
  exact this

private theorem eval_homogeneous_scaling_valuation_transcendence_main {R S ι : Type*} [CommSemiring R] [CommSemiring S] [Fintype ι]
    {H : MvPolynomial ι R} {n : ℕ} (hH : H.IsHomogeneous n) (φ : R →+* S) (c : S) (y : ι → S) :
    MvPolynomial.eval₂ φ (fun i => c * y i) H = c ^ n * MvPolynomial.eval₂ φ y H := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : d.degree = n := by
    by_contra kernel_nonzero
    exact (MvPolynomial.mem_support_iff.mp hd) (hH.coeff_eq_zero kernel_nonzero)
  rw [Finsupp.degree_eq_sum] at total_coeff_degree
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

private def graded_ring_hom (k : Type) [Field k] (g : ℕ) : MvPolynomial (Fin g) k →+* (MvPolynomial (Fin g) k)[X] :=
  (MvPolynomial.aeval fun i => C (MvPolynomial.X i) * X : MvPolynomial (Fin g) k →ₐ[k] _).toRingHom

private theorem graded_hom_on_monomial {k : Type} [Field k] {g : ℕ} (s : Fin g →₀ ℕ) (c : k) :
    graded_ring_hom k g (MvPolynomial.monomial s c) = C (MvPolynomial.monomial s c) * X ^ s.degree := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [graded_ring_hom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_prod, map_pow, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum,
    Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem graded_hom_coeff_is_homogeneous_component {k : Type} [Field k] {g : ℕ} (P : MvPolynomial (Fin g) k) (d : ℕ) :
    (graded_ring_hom k g P).coeff d = MvPolynomial.homogeneousComponent d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [graded_hom_on_monomial, coeff_C_mul_X_pow,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl)]
  | add p q hp hq => simp [hp, hq]

private theorem graded_hom_image_determines_homogeneity {k : Type} [Field k] {g : ℕ} {P : MvPolynomial (Fin g) k} {N : ℕ}
    (h : graded_ring_hom k g P = C P * X ^ N) : P.IsHomogeneous N := by
  have hP : MvPolynomial.homogeneousComponent N P = P := by
    rw [← graded_hom_coeff_is_homogeneous_component, h]
    simp
  rw [← hP]
  exact MvPolynomial.homogeneousComponent_isHomogeneous N P

private theorem graded_hom_coeff_relation_for_eval {k : Type} [Field k] {g n : ℕ} (v : Fin g → k)
    {H : MvPolynomial (Fin g) k} (hH : H.IsHomogeneous n) (c : ℕ) :
    X ^ c * graded_ring_hom k g ((shifted_aeval_polynomial v H).coeff c) = C ((shifted_aeval_polynomial v H).coeff c) * X ^ n := by
  have key : ((shifted_aeval_polynomial v H).map (graded_ring_hom k g)).comp (C X * X) = C (X ^ n) * (shifted_aeval_polynomial v H).map C := by
    let x : Fin g → (MvPolynomial (Fin g) k)[X] := fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X
    let alg := algebraMap k (MvPolynomial (Fin g) k)[X]
    let Ψ := (compRingHom (C X * X)).comp (mapRingHom (graded_ring_hom k g))
    have e1 : ((MvPolynomial.eval₂ alg x H).map (graded_ring_hom k g)).comp (C X * X) =
        MvPolynomial.eval₂ (Ψ.comp alg) (fun i => Ψ (x i)) H :=
      MvPolynomial.eval₂_comp_left Ψ alg x H
    have e2 : (MvPolynomial.eval₂ alg x H).map C =
        MvPolynomial.eval₂ ((mapRingHom C).comp alg) (fun i => (x i).map C) H :=
      MvPolynomial.eval₂_comp_left (mapRingHom C) alg x H
    have hk : Ψ.comp alg = (mapRingHom C).comp alg := by
      ext c
      simp [Ψ, alg, graded_ring_hom]
    have hx : (fun i => Ψ (x i)) = fun i => C X * (x i).map C := by
      funext i
      simp [Ψ, x, graded_ring_hom]
      ring
    rw [shifted_aeval_polynomial, MvPolynomial.aeval_def, e1, e2, hk, hx, eval_homogeneous_scaling_valuation_transcendence_main hH, C_pow]
  have := congrArg (fun p => p.coeff c) key
  simp only [comp_C_mul_X_coeff, coeff_map, coeff_C_mul] at this
  rw [mul_comm, this, mul_comm]

private theorem sum_add_cases_eq_sum_add_const (n : ℕ) :
    ∑ j : Fin (n + n), (Fin.addCases (fun j₁ : Fin n => n + (j₁ : ℕ)) (fun j₁ : Fin n => n + (j₁ : ℕ)) j : ℕ) =
      ∑ i : Fin (n + n), (i : ℕ) + n * n := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

theorem resultant_homogeneous_degree_instance : resultant_homogeneous_degree_valuation_transcendence_main := by
  intro k _ g n v H₁ H₂ h₁ h₂
  apply graded_hom_image_determines_homogeneity
  have entry : ∀ {H : MvPolynomial (Fin g) k}, H.IsHomogeneous n → ∀ (i j₁ : ℕ), j₁ ≤ i →
      X ^ i * graded_ring_hom k g ((shifted_aeval_polynomial v H).coeff (i - j₁)) =
        C ((shifted_aeval_polynomial v H).coeff (i - j₁)) * X ^ (n + j₁) := by
    intro H hH i j₁ hij
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, graded_hom_coeff_relation_for_eval v hH c]
    ring
  have key := det_twisted_ring_hom_relation (graded_ring_hom k g) C X
    (fun j => Fin.addCases (fun j₁ : Fin n => n + (j₁ : ℕ)) (fun j₁ : Fin n => n + (j₁ : ℕ)) j)
    (fun i => (i : ℕ)) (sylvester (shifted_aeval_polynomial v H₁) (shifted_aeval_polynomial v H₂) n n) (by
      intro i j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
        split_ifs with hi
        · exact entry h₂ i j₁ hi.1
        · simp
      | right j₁ =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
        split_ifs with hi
        · exact entry h₁ i j₁ hi.1
        · simp)
  rw [sum_add_cases_eq_sum_add_const, pow_add] at key
  change graded_ring_hom k g (sylvester (shifted_aeval_polynomial v H₁) (shifted_aeval_polynomial v H₂) n n).det =
    C (sylvester (shifted_aeval_polynomial v H₁) (shifted_aeval_polynomial v H₂) n n).det * X ^ (n * n)
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (key.trans (by ring))

end bounded_height_framework.valuation_transcendence_main
