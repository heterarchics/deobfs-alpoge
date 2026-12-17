import Mathlib
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.algebraic_integrality_bounds
open Matrix
open scoped Kronecker
section
variable {n d : ℕ} {R : Type} [CommRing R] (A A' : Matrix (Fin n) (Fin n) R) (B B' : Matrix (Fin d) (Fin d) R) (v : (Fin d → R))
abbrev eq (n d : ℕ) : Fin (n * d) ≃ Fin n × Fin d := finProdFinEquiv.symm
def proj_second_component : Matrix (Fin (n * d)) (Fin (n * d)) R := (A ⊗ₖ B).submatrix (eq n d) (eq n d)
def definable_x : Matrix (Fin (n * d)) (Fin n) R := of fun p j => A (eq n d p).1 j * v (eq n d p).2
def span_eps_image : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin (n * d)) (Fin (n * d)) R :=
  ⟨⟨(proj_second_component · B), fun _ _ => Matrix.ext fun _ _ => add_mul _ _ _⟩, fun _ _ => Matrix.ext fun _ _ => mul_assoc _ _ _⟩
theorem submatrix_2 {M : Type} [AddCommMonoid M] (F : Fin n → Fin d → M) : ∑ p, F (eq n d p).1 (eq n d p).2 = ∑ i, ∑ k, F i k :=
  ((eq n d).sum_comp fun q => F q.1 q.2).trans (Fintype.sum_prod_type _)
theorem tensor_one_mul : proj_second_component A B * proj_second_component A' B' = proj_second_component (A * A') (B * B') := by rw [proj_second_component, proj_second_component, proj_second_component, submatrix_mul_equiv, mul_kronecker_mul]
theorem kronecker_product_one : proj_second_component (1 : Matrix (Fin n) (Fin n) R) (1 : Matrix (Fin d) (Fin d) R) = 1 := by rw [proj_second_component, one_kronecker_one, submatrix_one_equiv]
variable (n d) in
def real_inner_product_compatibility : Matrix (Fin d) (Fin d) R →ₐ[R] Matrix (Fin (n * d)) (Fin (n * d)) R := .ofLinearMap ⟨⟨proj_second_component 1, fun _ _ => Matrix.ext fun _ _ => mul_add _ _ _⟩,
  fun _ _ => Matrix.ext fun _ _ => mul_left_comm _ _ _⟩ kronecker_product_one fun a b => ((tensor_one_mul 1 1 a b).trans (congrArg (proj_second_component · _) (mul_one 1))).symm
theorem kronecker_product_bilinear_sum (a : (Fin n → R)) (b : (Fin d → R)) (A : Fin n → Matrix (Fin n) (Fin n) R) (B : Fin d → Matrix (Fin d) (Fin d) R) :
    ∑ i, ∑ k, (a i * b k) • proj_second_component (A i) (B k) = proj_second_component (∑ i, a i • A i) (∑ k, b k • B k) := Matrix.ext fun p q => by
  simp only [proj_second_component, Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, kroneckerMap_apply, smul_eq_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem kronecker_product_matVec_mul : proj_second_component A B * definable_x A' v = definable_x (A * A') (B *ᵥ v) := Matrix.ext fun p j =>
  (submatrix_2 fun i k => A (eq n d p).1 i * B (eq n d p).2 k * (A' i j * v k)).trans
    ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _).trans (Finset.sum_mul_sum _ _ _ _).symm)
theorem special_set_mul_closed : definable_x A v * A' = definable_x (A * A') v := Matrix.ext fun _ _ => by
  simp only [definable_x, mul_apply, of_apply, Finset.sum_mul, mul_right_comm]
theorem col_extract_matvec (x : (Fin n → R)) : definable_x 1 v *ᵥ x = fun p => x (eq n d p).1 * v (eq n d p).2 := funext fun p => by
  simp [definable_x, mulVec, dotProduct, one_apply, mul_comm]
theorem kronecker_product_trace : (proj_second_component A B).trace = A.trace * B.trace := (submatrix_2 fun i k => A i i * B k k).trans (Finset.sum_mul_sum _ _ _ _).symm
theorem kronecker_one_int_cast_map (u : (Fin d → ℤ)) : (definable_x (1 : Matrix (Fin n) (Fin n) ℤ) u).map (Int.cast : ℤ → R) = definable_x 1 fun k => (u k : R) := Matrix.ext fun p j =>
  (Int.cast_mul _ _).trans (congrArg (· * _) (congrFun₂ (Matrix.map_one (Int.cast : ℤ → R) Int.cast_zero Int.cast_one) (eq n d p).1 j))
theorem tensor_one_map_ring_hom (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin d) (Fin d) ℤ) : (proj_second_component A B).map (Int.cast : ℤ → R) = proj_second_component (A.map Int.cast) (B.map Int.cast) :=
  Matrix.ext fun _ _ => Int.cast_mul _ _
theorem neg_kronecker_product_posdef {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin d) (Fin d) ℝ} (a : (-A).PosDef) (b : B.PosDef) : (-proj_second_component A B).PosDef :=
  (congrArg PosDef (map_neg (span_eps_image B) A)).mp ((a.kronecker b).submatrix (eq n d).injective)
theorem kronecker_one_plus_two_A_sq (A : Matrix (Fin n) (Fin n) ℝ) : 1 + (2 : ℝ) • proj_second_component A (1 : Matrix (Fin d) (Fin d) ℝ) ^ 2 = proj_second_component (1 + (2 : ℝ) • A ^ 2) 1 := by
  rw [sq, sq, tensor_one_mul, mul_one]
  exact ((map_add (span_eps_image 1) _ _).trans (congrArg₂ (· + ·) kronecker_product_one (map_smul (span_eps_image 1) _ _))).symm
theorem kronecker_sum_identity_with_partition {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} {u : (Fin d → ℤ)} (cancellation_mod_three : ∑ k, u k • μ k = 1) (x : (Fin n → R)) :
    ∑ p, (definable_x 1 (fun k => (u k : R)) *ᵥ x) p • (proj_second_component (c (eq n d p).1) (μ (eq n d p).2)).map (Int.cast : ℤ → R) =
      proj_second_component (∑ i, x i • (c i).map (Int.cast : ℤ → R)) 1 := by
  have := congrArg (Int.castRingHom R).mapMatrix cancellation_mod_three
  simp only [map_sum, map_zsmul, map_one] at this
  simp only [← Int.cast_smul_eq_zsmul R] at this
  rw [col_extract_matvec, ← this]
  simp only [tensor_one_map_ring_hom]
  exact (submatrix_2 fun i k => (x i * u k) • proj_second_component ((c i).map (Int.cast : ℤ → R)) ((μ k).map (Int.cast : ℤ → R))).trans (kronecker_product_bilinear_sum _ _ _ _)
theorem kronecker_commutator_structure_constants {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} (jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k)
    (s1 : ∀ k l s, μ k s l = μ l s k) (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s) (i j k l) :
    proj_second_component (c i) (μ k) * proj_second_component (c j) (μ l) - proj_second_component (c j) (μ l) * proj_second_component (c i) (μ k) =
      ∑ r, (c i (eq n d r).1 j * μ k (eq n d r).2 l) • proj_second_component (c (eq n d r).1) (μ (eq n d r).2) := by
  rw [submatrix_2 fun a b => (c i a j * μ k b l) • proj_second_component (c a) (μ b), kronecker_product_bilinear_sum, ← jac, tensor_one_mul, tensor_one_mul, s2 l, s2 k]
  simp only [s1 l k]
  exact (map_sub (span_eps_image _) _ _).symm
theorem block_matrix_commutes_with_scalar {c : Fin n → Matrix (Fin n) (Fin n) ℤ} {μ : Fin d → Matrix (Fin d) (Fin d) ℤ} {w : Matrix (Fin d) (Fin d) ℤ} (existence_bound_nat_param : ∀ k, w * μ k = μ k * w) (x : (Fin (n * d) → ℤ)) :
    proj_second_component 1 w * ∑ p, x p • proj_second_component (c (eq n d p).1) (μ (eq n d p).2) = (∑ p, x p • proj_second_component (c (eq n d p).1) (μ (eq n d p).2)) * proj_second_component 1 w := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, tensor_one_mul, existence_bound_nat_param, one_mul, mul_one]
theorem bijective_krylov_map {w : Matrix (Fin d) (Fin d) ℤ} {u : (Fin d → ℤ)} (e6_weight_finset : ∀ k : Fin d, w ^ (k : ℕ) *ᵥ u = Pi.single k 1) :
    Function.Bijective fun a : Fin d → (Fin n → ℤ) => ∑ k : Fin d, proj_second_component 1 w ^ (k : ℕ) *ᵥ definable_x 1 u *ᵥ a k := by
  have e : ∀ a : Fin d → (Fin n → ℤ), ∑ k : Fin d, proj_second_component 1 w ^ (k : ℕ) *ᵥ definable_x 1 u *ᵥ a k = fun p => a (eq n d p).2 (eq n d p).1 :=
    fun a => funext fun p => by
      have k : ∀ k : ℕ, proj_second_component (1 : Matrix (Fin n) (Fin n) ℤ) w ^ k = proj_second_component 1 (w ^ k) := fun k => (map_pow (real_inner_product_compatibility n d) w k).symm
      simp only [Finset.sum_apply, mulVec_mulVec, k, kronecker_product_matVec_mul, e6_weight_finset, one_mul]
      simp [col_extract_matvec, Pi.single_apply]
  rw [funext e]
  exact Function.bijective_iff_has_inverse.2 ⟨fun x k i => x ((eq n d).symm (i, k)), fun a => by
    simp only [Equiv.apply_symm_apply], fun x => by simp only [Prod.mk.eta, Equiv.symm_apply_apply]⟩
theorem existence_of_matrix_inverse {m : ℕ} {Ω : Matrix (Fin m) (Fin m) ℤ} {ι : Matrix (Fin m) (Fin n) ℤ}
    (h : Function.Bijective fun a : Fin d → (Fin n → ℤ) => ∑ k : Fin d, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k) (f : ℤ →+* R) :
    ∃ S : Fin d → Matrix (Fin n) (Fin m) R, ∑ k : Fin d, Ω.map f ^ (k : ℕ) * ι.map f * S k = 1 ∧
      ∀ l k : Fin d, S l * (Ω.map f ^ (k : ℕ) * ι.map f) = if l = k then 1 else 0 := by
  choose a ha using fun p => h.2 (Pi.single p 1)
  obtain ⟨S, t1⟩ : ∃ S : Fin d → Matrix (Fin n) (Fin m) ℤ, ∑ k : Fin d, Ω ^ (k : ℕ) * ι * S k = 1 :=
    ⟨fun k => of fun i p => a p k i, Matrix.ext fun q p => by
      have := congrFun (ha p) q
      simp only [Finset.sum_apply, mulVec_mulVec, Pi.single_apply] at this
      rw [Matrix.sum_apply, one_apply]
      exact this⟩
  have t2 : ∀ l k : Fin d, S l * (Ω ^ (k : ℕ) * ι) = if l = k then 1 else 0 := fun l k => mulVec_injective (funext fun x => by
    have := congrFun (h.1 (a₁ := fun l => (S l * (Ω ^ (k : ℕ) * ι)) *ᵥ x) (a₂ := Pi.single k x) (by
      refine Eq.trans ?_ (Finset.sum_eq_single k (fun l _ n => by simp [n]) (by simp)).symm
      rw [Pi.single_eq_same, ← one_mulVec (Ω ^ (k : ℕ) *ᵥ ι *ᵥ x), ← t1, Matrix.sum_mulVec]
      simp only [← mulVec_mulVec])) l
    rw [Pi.single_apply] at this
    split_ifs at this ⊢
    · rwa [one_mulVec]
    · rwa [zero_mulVec])
  have zp : ∀ k : ℕ, (Ω ^ k).map f = Ω.map f ^ k := map_pow f.mapMatrix Ω
  refine ⟨fun k => (S k).map f, ?_, fun l k => ?_⟩
  · have := congrArg f.mapMatrix t1
    rw [map_sum, map_one] at this
    simpa only [RingHom.mapMatrix_apply, Matrix.map_mul, zp] using this
  · rw [← zp, ← Matrix.map_mul, ← Matrix.map_mul, t2]
    split_ifs
    exacts [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
theorem ring_hom_preserves_pi_single_tensor_product_kronecker_algebra {S : Type} [CommRing S] (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : (Fin n → R)) = Pi.single i 1 := funext fun k => by
  simp [Pi.single_apply, apply_ite f]
theorem linear_combination_of_evaluations {M : Type} [AddCommGroup M] [Module R M] (a b : (Fin n → R) →ₗ[R] M) (h : ∀ i, a (Pi.single i 1) = b (Pi.single i 1)) (x) : a x = b x :=
  LinearMap.congr_fun ((Pi.basisFun R (Fin n)).ext fun i => by rw [Pi.basisFun_apply]; exact h i) x
theorem eval_eq_aeval_int {F E : Type} [CommRing F] [Ring E] [Algebra F E] (f : Polynomial ℤ) (x : E) :
    Polynomial.aeval x (f.map (Int.castRingHom F)) = f.eval₂ (Int.castRingHom E) x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom E)]
theorem aeval_map_preserves_root {m : ℕ} {Ω : Matrix (Fin m) (Fin m) ℤ} {f : Polynomial ℤ} (h : Polynomial.aeval Ω f = 0) :
    Polynomial.aeval (Ω.map (Int.castRingHom R)) (f.map (Int.castRingHom R)) = 0 := by
  rw [eval_eq_aeval_int, Subsingleton.elim (Int.castRingHom _) ((Int.castRingHom R).mapMatrix.comp (algebraMap ℤ (Matrix (Fin m) (Fin m) ℤ)))]
  exact (Polynomial.hom_eval₂ f _ _ Ω).symm.trans ((congrArg _ h).trans (map_zero _))
end
end almost_complex_lattice_automorphic.spectral_decomposition_core.algebraic_integrality_bounds
