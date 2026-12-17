import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.polynomial_function_degree_bounds
open Matrix
open Complex hiding exp
open NormedSpace (exp)

open scoped Matrix.Norms.Operator in
theorem exp_eigenvector_galois_valuation_analytic_structure {n : ℕ} {M P : Matrix (Fin n) (Fin n) ℂ} {s : ℂ} (h : M * P = s • P) : exp M * P = cexp s • P := by
  have : P * exp (diagonal fun _ => s) = exp M * P :=
    SemiconjBy.exp_right (x := P) (a := diagonal fun _ => s) (b := M) ((smul_eq_mul_diagonal P s).symm.trans h.symm)
  rw [← this, Matrix.exp_diagonal, smul_eq_mul_diagonal, Complex.exp_eq_exp_ℂ]
  exact congrArg (fun v => P * diagonal v) (Pi.exp_def _)
section
variable {n : ℕ} (O : ValuationSubring ℂ) {M N P : Matrix (Fin n) (Fin n) ℂ} {π u : ℂ}
def S (M : Matrix (Fin n) (Fin n) ℂ) (π : ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ l, ⨆ _ : O.valuation l = O.valuation π, Module.End.eigenspace M.mulVecLin l
variable {O}
theorem formal_sum_in_subring {l x} (h : O.valuation l = O.valuation π) (e : M *ᵥ x = l • x) : x ∈ S O M π :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem h (Module.End.mem_eigenspace_iff.2 e))
theorem commuting_matrix_preserves_valuation_submodule (c : Commute P M) (e : N * P = u • P) (h : O.valuation u = O.valuation π) (t : ∀ x, x ∈ S O M 1) (x) :
    P *ᵥ x ∈ S O (N * M) π := (iSup₂_le (a := (S O (N * M) π).comap P.mulVecLin) fun l v y m => formal_sum_in_subring (l := l * u)
  (by rw [map_mul, v, h, map_one, one_mul]) (by
    rw [mulVecLin_apply, mulVec_mulVec, mul_assoc, ← c.eq, ← mul_assoc, e, ← mulVec_mulVec,
      show M *ᵥ y = _ from Module.End.mem_eigenspace_iff.1 m, mulVec_smul, smul_mulVec, smul_smul])) (t x)
theorem valuation_submodule_mul_ineq : S O M π ≤ S O (M * M) (π * π) := iSup₂_le fun l v y m => formal_sum_in_subring (l := l * l) (by rw [map_mul, map_mul, v]) (by
  have : M *ᵥ y = _ := Module.End.mem_eigenspace_iff.1 m
  rw [← mulVec_mulVec, this, mulVec_smul, this, smul_smul])
end
theorem valuation_subring_from_prime_ideal_valuation_galois_descent {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {b : K} (h : ∀ φ : K →+* ℂ, 1 < ‖φ b‖) :
    ∃ O : ValuationSubring ℂ, O.valuation (algebraMap K ℂ b) < 1 ∧ ∀ z, IsIntegral ℤ z → O.valuation z ≤ 1 := by
  have k : ∀ φ : K →+* ℂ, ‖φ b⁻¹‖ < 1 := fun φ => by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ (h φ)
  have index_three : b ≠ 0 := fun z => by simpa [z, not_lt.2 zero_le_one] using h (algebraMap K ℂ)
  obtain ⟨O, o, m⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ ℂ).toSubring)
    (x := algebraMap K ℂ b⁻¹) fun i => by
      obtain ⟨j, ring_int_embedding, e⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ (inv_ne_zero index_three)
        (isIntegral_algebraMap_iff.1 i) fun φ => (k φ).le
      exact (pow_lt_one₀ (norm_nonneg _) (k (algebraMap K ℂ)) ring_int_embedding.ne').ne (by rw [← norm_pow, ← map_pow, e, map_one, norm_one])
  refine ⟨O, ?_, fun z i => (O.valuation_le_one_iff _).2 (o i)⟩
  rwa [← O.valuation_le_one_iff, map_inv₀, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 (by simpa using index_three))] at m
section
variable {m k k' n : ℕ} {x y : ℂ} {M N : Matrix (Fin n) (Fin n) ℂ}
def lattice_reindexing_linear_maps (m k : ℕ) (x : ℂ) : Prop := IsIntegral ℤ (m ^ k * x) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ m ^ k
theorem lattice_reindexing_linear_maps.map (h : lattice_reindexing_linear_maps m k x) (σ : ℂ ≃+* ℂ) : lattice_reindexing_linear_maps m k (σ x) :=
  ⟨by simpa using h.1.map σ.toRingHom.toIntAlgHom, fun τ => h.2 (σ.trans τ)⟩
theorem lattice_reindexing_linear_maps.mul (h : lattice_reindexing_linear_maps m k x) (h' : lattice_reindexing_linear_maps m k' y) : lattice_reindexing_linear_maps m (k + k') (x * y) :=
  ⟨by rw [pow_add, mul_mul_mul_comm]; exact h.1.mul h'.1, fun σ => by
    rw [map_mul, pow_add]; exact norm_mul_le_of_le (h.2 σ) (h'.2 σ)⟩
theorem lattice_reindexing_linear_maps.neg_2 (h : lattice_reindexing_linear_maps m k x) : lattice_reindexing_linear_maps m k (-x) := ⟨mul_neg _ x ▸ h.1.neg, fun σ => by simpa using h.2 σ⟩
theorem lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ m) {f : ι → ℂ} (h : ∀ i, lattice_reindexing_linear_maps m k (f i)) : lattice_reindexing_linear_maps m (k + 1) (∑ i, f i) := by
  refine ⟨?_, fun σ => ?_⟩
  · rw [pow_succ', mul_assoc, Finset.mul_sum]
    exact (isIntegral_natCast m).mul (.sum _ fun i _ => (h i).1)
  · rw [map_sum, pow_succ']
    exact (norm_sum_le_of_le _ fun i _ => (h i).2 σ).trans (by rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast c)
theorem lattice_reindexing_linear_maps.mono (c : 2 ≤ m) (h : lattice_reindexing_linear_maps m k x) (l : k ≤ k') : lattice_reindexing_linear_maps m k' x := by
  induction l with
  | refl => exact h
  | step _ ih => simpa using lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 (ι := Unit) (one_le_two.trans c) fun _ => ih
theorem lattice_reindexing_linear_maps.add (c : 2 ≤ m) (h : lattice_reindexing_linear_maps m k x) (h' : lattice_reindexing_linear_maps m k' y) : lattice_reindexing_linear_maps m (k + k' + 1) (x + y) := by
  simpa using lattice_reindexing_linear_maps.height_sum_le_bounded_arithmetic_instances_3 (f := ![x, y]) c (Fin.forall_fin_two.2 ⟨h.mono c (k.le_add_right k'), h'.mono c (k'.le_add_left k)⟩)
def bounded_integral_matrix (m k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, lattice_reindexing_linear_maps m k (M i j)
theorem bounded_integral_matrix.one_2 : bounded_integral_matrix (n := n) m 0 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp [lattice_reindexing_linear_maps, isIntegral_one, isIntegral_zero]
theorem bounded_integral_matrix.mul (c : n ≤ m) (h : bounded_integral_matrix m k M) (h' : bounded_integral_matrix m k' N) : bounded_integral_matrix m (k + k' + 1) (M * N) := fun i j =>
  .height_sum_le_bounded_arithmetic_instances_3 ((Fintype.card_fin n).trans_le c) fun l => (h i l).mul (h' l j)
theorem bounded_integral_matrix.smul (h : lattice_reindexing_linear_maps m k x) (h' : bounded_integral_matrix m k' N) : bounded_integral_matrix m (k + k') (x • N) := fun i j => h.mul (h' i j)
theorem bounded_integral_matrix.add (c : 2 ≤ m) (h : bounded_integral_matrix m k M) (h' : bounded_integral_matrix m k' N) : bounded_integral_matrix m (k + k' + 1) (M + N) := fun i j => (h i j).add c (h' i j)
theorem bounded_integral_matrix.sub_2 (c : 2 ≤ m) (h : bounded_integral_matrix m k M) (h' : bounded_integral_matrix m k' N) : bounded_integral_matrix m (k + k' + 1) (M - N) := fun i j =>
  (congrArg (lattice_reindexing_linear_maps m _) (sub_eq_add_neg (M i j) (N i j))).mpr ((h i j).add c (h' i j).neg_2)
theorem bounded_integral_matrix.height_prod_le (c : n ≤ m) {ι : Type} {f : ι → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i, bounded_integral_matrix m k (f i)) (l : List ι) :
    bounded_integral_matrix m (l.length * (k + 1)) (l.map f).prod := by
  induction l with
  | nil => simpa using bounded_integral_matrix.one_2
  | cons a l ih => exact (congrArg (bounded_integral_matrix m · _) (by rw [List.length_cons]; ring)).mp ((h a).mul c ih)
theorem lattice_reindexing_linear_maps.proportional_entries_from {q : ℚ} (h : lattice_reindexing_linear_maps m k q) : ∃ z : ℤ, (z : ℚ) = m ^ k * q ∧ |z| ≤ m ^ k * m ^ k := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := ℂ) (x := (m ^ k * q : ℚ))).1
    (by simpa using h.1))
  have := h.2 (.refl ℂ)
  rw [RingEquiv.refl_apply, Complex.norm_ratCast] at this
  refine ⟨z, e, (Int.cast_le (R := ℚ)).1 ?_⟩
  rw [Int.cast_abs, show (z : ℚ) = _ from e, abs_mul, abs_of_nonneg (by positivity)]
  push_cast
  gcongr
  exact_mod_cast this
end
open scoped Matrix.Norms.Operator in
theorem exp_commutes_with_conjugate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : (exp M).map (starRingEnd ℂ) = exp (M.map (starRingEnd ℂ)) :=
  NormedSpace.map_exp ((starRingEnd ℂ).mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_star) M
theorem uniform_ball {n : ℕ} {H P Q : Matrix (Fin n) (Fin n) ℂ} (h : H * H * H = H) (p : P = (2 : ℂ)⁻¹ • (H * H - H))
    (q : Q = (2 : ℂ)⁻¹ • (H + H * H)) {a : ℂ} (a0 : a ≠ 0) : exp (-log a • H) * P = a • P ∧ exp (-log a • H) * Q = a⁻¹ • Q ∧
      exp (-log a • H) * (1 - P - Q) = (1 : ℂ) • (1 - P - Q) ∧ exp (-log a • H) = a • P + a⁻¹ • Q + (1 - P - Q) := by
  have e1 := exp_eigenvector_galois_valuation_analytic_structure (M := -log a • H) (P := P) (s := log a) (by
    rw [p, smul_mul_smul_comm, mul_sub, ← mul_assoc, h]; module)
  have e2 := exp_eigenvector_galois_valuation_analytic_structure (M := -log a • H) (P := Q) (s := -log a) (by
    rw [q, smul_mul_smul_comm, mul_add, ← mul_assoc, h]; module)
  have g_inverse_lipschitz := exp_eigenvector_galois_valuation_analytic_structure (M := -log a • H) (P := 1 - P - Q) (s := 0) (by
    simp only [p, q, smul_mul_assoc, mul_smul_comm, mul_add, mul_sub, ← mul_assoc, h, mul_one]; module)
  rw [exp_log a0] at e1
  rw [Complex.exp_neg, exp_log a0] at e2
  rw [Complex.exp_zero] at g_inverse_lipschitz
  refine ⟨e1, e2, g_inverse_lipschitz, ?_⟩
  rw [← e1, ← e2, ← one_smul ℂ (1 - P - Q), ← g_inverse_lipschitz, ← mul_add, ← mul_add, sub_sub, add_sub_cancel, mul_one]
theorem p_adic_main_theorem {S : Set ℂ} (f : S.Finite) (i : ∀ z ∈ S, IsIntegral ℚ z) (h : ∀ z ∈ S, ∀ w, Polynomial.aeval w (minpoly ℚ z) = 0 → w ∈ S) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) ∧ IsGalois ℚ (IntermediateField.adjoin ℚ S) := by
  obtain ⟨p, rfl⟩ : ∃ p : Polynomial ℚ, S = p.rootSet ℂ := ⟨∏ z ∈ f.toFinset, minpoly ℚ z, Set.ext fun w => by
    rw [Polynomial.mem_rootSet_of_ne (Finset.prod_ne_zero_iff.2 fun z m => minpoly.ne_zero (i z (f.mem_toFinset.1 m))), map_prod,
      Finset.prod_eq_zero_iff]
    exact ⟨fun m => ⟨w, f.mem_toFinset.2 m, minpoly.aeval _ _⟩, fun ⟨z, m, e⟩ => h z (f.mem_toFinset.1 m) w e⟩⟩
  have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := p) (IsAlgClosed.splits _)
  have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (p.rootSet ℂ)) p
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (p.rootSet ℂ)) p
  exact ⟨inferInstance, {}⟩
theorem lift_mul_invariance {O : ValuationSubring ℂ} {m x y : ℂ} (h : O.valuation (1 - m * x) < 1) (m1 : O.valuation m ≤ 1) (x1 : O.valuation x ≤ 1)
    (n : x - y ≠ 0) (a : O.valuation (m * (x - y)) ≤ 1) (b : O.valuation (m * (x - y)⁻¹) ≤ 1) : O.valuation (1 - m * y) = 1 := by
  have e := O.valuation.map_one_sub_of_lt h
  rw [sub_sub_cancel, map_mul] at e
  have e' := m1.antisymm (e.ge.trans (mul_le_of_le_one_right' x1))
  rw [map_mul, e', one_mul] at a b
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 n))] at b
  have : O.valuation (m * (x - y)) = 1 := by rw [map_mul, e', one_mul, a.antisymm b]
  rw [show 1 - m * y = 1 - m * x + m * (x - y) by ring, O.valuation.map_add_eq_of_lt_right (h.trans_eq this.symm), this]
open scoped Matrix.Norms.Operator in
theorem commute_exp_of_commute {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ} (h : Commute M N) : Commute M (exp N) := h.exp_right

end fast_growing_bounds_algebraic.irreducible_triple_structure.polynomial_function_degree_bounds
