module
public import Proofs.derivation_height_basis
public import Proofs.derivation_det_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.height_and_valuation_bounds
open Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K]

theorem scalar_tower_rat_k_K [CharZero k] : IsScalarTower ℚ k K :=
  IsScalarTower.of_algebraMap_eq fun q => by simp

theorem exists_map_global {n g : ℕ} (e : Fin n → Fin g → k) (he : LinearIndependent k e) :
    ∃ lam : Fin n → Fin g → k, ∀ j m, ∑ a, lam j a * e m a = if j = m then 1 else 0 := by
  classical
  let f : (Fin n → k) →ₗ[k] (Fin g → k) := Fintype.linearCombination k e
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (Fintype.linearIndependent_iff.1 he c (by simpa [f, Fintype.linearCombination_apply] using hc))
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun j a => G (Pi.single a 1) j, fun j m => ?_⟩
  have hem : e m = ∑ a, e m a • (Pi.single a 1 : Fin g → k) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : G (e m) = Pi.single m 1 := by
    have : f (Pi.single m 1) = e m := by simp [f, Fintype.linearCombination_apply_single]
    rw [← this, ← LinearMap.comp_apply, hG, LinearMap.id_apply]
  have h2 := congrFun h1 j
  rw [hem, map_sum] at h2
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

def perturbed_ratio (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) : K :=
  bif β l then 1 + ξ l / ξ b else ξ l / ξ b

def coeff_bi_deg {n : ℕ} (ω : gluing_data_structure_derivation_height_main ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) (j : Fin n) (l : Fin (r + 1)) : K :=
  ∑ a, algebraMap k K (lam j a) * aeval (fun i => ξ i / ξ b) (ω.c a b l) *
    if l ∈ ω.Λ b then 1 else perturbed_ratio ξ b β l

def ratio_map (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K) : Fin (r + 2) → K :=
  Fin.cons u₀ (perturbed_ratio ξ b β)

def matrix_entry_family {n : ℕ} (ω : gluing_data_structure_derivation_height_main ρ) (lam : Fin n → Fin ω.g → k) (ξ : Fin (r + 1) → K) (b : Fin (r + 1))
    (β : Fin (r + 1) → Bool) : Fin (n + 1) → Fin (r + 2) → K :=
  Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (coeff_bi_deg ω lam ξ b β j)

variable {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem derivation_expansion_height_and_valuation_bounds {n : ℕ} (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false)
    (D : Derivation k K K) (j : Fin n) :
    ∑ a, algebraMap k K (lam j a) * ω.gen_element_of_index_schanuel_main_existence a o ξ D =
      ∑ l, coeff_bi_deg ω lam ξ b β j l * (D (perturbed_ratio ξ b β l) / perturbed_ratio ξ b β l) := by
  have key : ∀ l, (if l ∈ ω.Λ b then D (ξ l / ξ b) / (ξ l / ξ b) else D (ξ l / ξ b)) =
      (if l ∈ ω.Λ b then 1 else perturbed_ratio ξ b β l) * (D (perturbed_ratio ξ b β l) / perturbed_ratio ξ b β l) := by
    intro l
    by_cases hl : l ∈ ω.Λ b
    · simp [hl, perturbed_ratio, hβ l hl]
    · rw [if_neg hl, if_neg hl]
      have hD : D (perturbed_ratio ξ b β l) = D (ξ l / ξ b) := by
        unfold perturbed_ratio
        cases β l <;> simp
      by_cases h0 : perturbed_ratio ξ b β l = 0
      · rw [← hD, h0]
        simp
      · rw [mul_comm, div_mul_cancel₀ _ h0, hD]
  simp_rw [gluing_data_structure_derivation_height_main.derivation_explicit_sum_formula hρ Φ.rename_to_expanded_vars_extension_existence_and_growth_bounds hb, key, Finset.mul_sum, coeff_bi_deg, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem zero_row_log_derivative_identity {n : ℕ} (lam : Fin n → Fin ω.g → k) (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (u₀ : K)
    (D : K → K) :
    ∑ l, matrix_entry_family ω lam ξ b β 0 l * (D (ratio_map ξ b β u₀ l) / ratio_map ξ b β u₀ l) = D u₀ / u₀ := by
  simp [Fin.sum_univ_succ, matrix_entry_family, ratio_map]

theorem successor_row_expansion {n : ℕ} (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin n → Fin ω.g → k)
    {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K)
    (D : Derivation k K K) (j : Fin n) :
    ∑ l, matrix_entry_family ω lam ξ b β j.succ l * (D (ratio_map ξ b β u₀ l) / ratio_map ξ b β u₀ l) =
      ∑ a, algebraMap k K (lam j a) * ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
  rw [derivation_expansion_height_and_valuation_bounds hρ Φ lam hb β hβ D j, Fin.sum_univ_succ]
  simp [matrix_entry_family, ratio_map]

theorem orthogonality_matrix_derivation (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (is_homogeneous_2 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) (j t : Fin Φ.n) :
    ∑ l, matrix_entry_family ω lam ξ b β j.succ l * (Φ.D t (ratio_map ξ b β u₀ l) / ratio_map ξ b β u₀ l) =
      if j = t then 1 else 0 := by
  rw [successor_row_expansion hρ Φ lam hb β hβ u₀ (Φ.D t) j]
  simp_rw [Φ.coloring_product_expansion t, ← map_mul, ← map_sum, is_homogeneous_2 j t]
  split_ifs <;> simp

theorem determinant_expansion_one [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (is_homogeneous_2 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u₀ : K) :
    (1 : K) = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, matrix_entry_family ω lam ξ b β m.succ (τ m)) *
      (Matrix.of fun m t => Φ.D t (ratio_map ξ b β u₀ (τ m)) / ratio_map ξ b β u₀ (τ m)).det := by
  classical
  haveI := scalar_tower_rat_k_K (k := k) (K := K)
  let shift_deriv : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have homogeneous_poly_deriv_at_zero : ∀ t x, shift_deriv t x = Φ.D t x := fun _ _ => rfl
  have h := number_theoretic_property_implies_schwarz_lemma.derivation_determinant_factorization shift_deriv
    (fun s D => ∑ l, matrix_entry_family ω lam ξ b β s l * (D (ratio_map ξ b β u₀ l) / ratio_map ξ b β u₀ l)) 1
    (matrix_entry_family ω lam ξ b β) (ratio_map ξ b β u₀) (fun _ _ => by rw [one_mul]) Fin.succ
  simp only [one_pow, one_mul, homogeneous_poly_deriv_at_zero] at h
  rw [← h]
  have h_matrix_def_2 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, matrix_entry_family ω lam ξ b β m.succ l *
      (Φ.D t (ratio_map ξ b β u₀ l) / ratio_map ξ b β u₀ l)) = 1 := by
    ext m t
    rw [Matrix.of_apply, orthogonality_matrix_derivation hρ Φ lam is_homogeneous_2 hb β hβ u₀ m t, Matrix.one_apply]
  rw [h_matrix_def_2, Matrix.det_one]

theorem derivation_determinant_formula_height_and_valuation_bounds [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (is_homogeneous_2 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (hβ : ∀ l ∈ ω.Λ b, β l = false) (u : K) (i : Fin Φ.n) :
    Φ.D i u / u = ∑ τ : Fin Φ.n → Fin (r + 2),
      (∏ m, matrix_entry_family ω lam ξ b β (if m = i then 0 else m.succ) (τ m)) *
      (Matrix.of fun m t => Φ.D t (ratio_map ξ b β u (τ m)) / ratio_map ξ b β u (τ m)).det := by
  classical
  haveI := scalar_tower_rat_k_K (k := k) (K := K)
  let shift_deriv : Fin Φ.n → Derivation ℚ K K := fun t => (Φ.D t).restrictScalars ℚ
  have homogeneous_poly_deriv_at_zero : ∀ t x, shift_deriv t x = Φ.D t x := fun _ _ => rfl
  have h := number_theoretic_property_implies_schwarz_lemma.derivation_determinant_factorization shift_deriv
    (fun s D => ∑ l, matrix_entry_family ω lam ξ b β s l * (D (ratio_map ξ b β u l) / ratio_map ξ b β u l)) 1
    (matrix_entry_family ω lam ξ b β) (ratio_map ξ b β u) (fun _ _ => by rw [one_mul])
    (fun m => if m = i then 0 else m.succ)
  simp only [one_pow, one_mul, homogeneous_poly_deriv_at_zero] at h
  rw [← h]
  have h_matrix_def_2 : (Matrix.of fun (m t : Fin Φ.n) => ∑ l, matrix_entry_family ω lam ξ b β (if m = i then 0 else m.succ) l *
      (Φ.D t (ratio_map ξ b β u l) / ratio_map ξ b β u l)) =
      (1 : Matrix (Fin Φ.n) (Fin Φ.n) K).updateRow i (fun t => Φ.D t u / u) := by
    ext m t
    by_cases hm : m = i
    · subst hm
      rw [Matrix.of_apply, if_pos rfl, zero_row_log_derivative_identity, Matrix.updateRow_self]
    · rw [Matrix.of_apply, if_neg hm, orthogonality_matrix_derivation hρ Φ lam is_homogeneous_2 hb β hβ u m t,
        Matrix.updateRow_ne hm, Matrix.one_apply]
  rw [h_matrix_def_2, ← Matrix.transpose_one, Matrix.updateRow_transpose, Matrix.det_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_one]
  rfl

end valuation_height_bounds_4.derivation_height_main.height_and_valuation_bounds
