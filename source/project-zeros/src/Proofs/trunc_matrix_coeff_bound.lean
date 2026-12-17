module
public import Proofs.adjugate_matrix_submodule
public import Proofs.step_infimum_distance_metric
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant matrix_step_filtration_foundations matrix_submodule_construction

variable {O : Type} [CommRing O] {k : ℕ}

def block_matrix_construction_field_valuation_galois (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) O) (R : Fin k → ℕ) (e : ℕ) : Matrix (sigma_type_of_fin_pairs R) (Fin e) O :=
  fun i j => (trunc O (2 * R i.1) e * matrix_from_poly_coeffs (parameterized_level_map i.1).adjugate e) i.2 j

theorem trunc_matrix_mul_entry {A : Type} [CommRing A] {q e n : ℕ} (N : Matrix (Fin e) (Fin n) A) (a : Fin q)
    (j : Fin n) : (trunc A q e * N) a j = if h : (a : ℕ) < e then N ⟨a, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp [trunc]
    · intro b _ hb
      have hab : (a : ℕ) ≠ b := fun hab => hb (Fin.ext hab.symm)
      simp [trunc, hab]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hab : (a : ℕ) ≠ b := fun hab => h (hab ▸ b.2)
    simp [trunc, hab]

theorem trunc_map_ring_hom_field_valuation_galois {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q e : ℕ) :
    (trunc A q e).map φ = trunc B q e := by
  ext a j
  simp only [Matrix.map_apply, trunc]
  split_ifs <;> simp

theorem trunc_mul_commutes_with_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {q e n : ℕ}
    (N : Matrix (Fin e) (Fin n) A) (a : Fin q) (j : Fin n) :
    φ ((trunc A q e * N) a j) = (trunc B q e * N.map φ) a j := by
  rw [← trunc_map_ring_hom_field_valuation_galois φ, ← Matrix.map_mul]
  rfl

theorem poly_linear_factor_coeff_bound {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n : ℕ) : ‖(p * (C a * X + C b)).coeff n‖ ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hp 0)
  have hH : 0 ≤ H := (norm_nonneg _).trans ha
  have hm : ∀ m (c : ℂ), ‖c‖ ≤ H → ‖p.coeff m * c‖ ≤ B * H := fun m c hc => by
    rw [norm_mul]
    exact mul_le_mul (hp m) hc (norm_nonneg _) hB
  have e1 : p * (C a * X + C b) = p * C a * X + p * C b := by ring
  rw [e1, coeff_add, coeff_mul_C]
  rcases n with _ | n
  · rw [coeff_mul_X_zero, zero_add]
    nlinarith [hm 0 b hb]
  · rw [coeff_mul_X, coeff_mul_C]
    calc ‖p.coeff n * a + p.coeff (n + 1) * b‖ ≤ ‖p.coeff n * a‖ + ‖p.coeff (n + 1) * b‖ := norm_add_le _ _
      _ ≤ B * H + B * H := add_le_add (hm n a ha) (hm (n + 1) b hb)
      _ = B * (2 * H) := by ring

theorem poly_power_linear_factor_coeff_bound {p : ℂ[X]} {B H : ℝ} {a b : ℂ} (hp : ∀ n, ‖p.coeff n‖ ≤ B) (ha : ‖a‖ ≤ H)
    (hb : ‖b‖ ≤ H) (n m : ℕ) : ‖(p * (C a * X + C b) ^ n).coeff m‖ ≤ B * (2 * H) ^ n := by
  induction n generalizing m with
  | zero => simpa using hp m
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ, ← mul_assoc]
    exact poly_linear_factor_coeff_bound ih ha hb m

theorem matrix_entry_norm_bound {g : Matrix (Fin 2) (Fin 2) ℂ} {H : ℝ} (hg : ∀ i j, ‖g i j‖ ≤ H) (e : ℕ)
    (i j : Fin e) : ‖matrix_from_poly_coeffs g e i j‖ ≤ (2 * H) ^ (e - 1) := by
  have h1 : ∀ n, ‖(1 : ℂ[X]).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  have h := poly_power_linear_factor_coeff_bound (poly_power_linear_factor_coeff_bound h1 (hg 0 0) (hg 0 1) j)
    (hg 1 0) (hg 1 1) (e - 1 - j) i
  have hj : (j : ℕ) + (e - 1 - j) = e - 1 := by
    have := j.2
    omega
  rw [one_mul, one_mul, ← pow_add, hj] at h
  exact h

theorem map_commutes_with_matrix_construction {K : Type} [Field K] (φ : O →+* K) (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) O)
    (one : ∀ v, (parameterized_level_map v).det = 1) (R : Fin k → ℕ) (e : ℕ) :
    (block_matrix_construction_field_valuation_galois parameterized_level_map R e).map φ = Matrix.of fun i j => trunc_times_inverse ((parameterized_level_map i.1).map φ) (2 * R i.1) e i.2 j := by
  ext i j
  have hK : ((parameterized_level_map i.1).map φ).det = 1 := by
    rw [show ((parameterized_level_map i.1).map φ).det = φ (parameterized_level_map i.1).det from (φ.map_det _).symm, one, map_one]
  have hadj : (parameterized_level_map i.1).adjugate.map φ = ((parameterized_level_map i.1).map φ).adjugate := φ.map_adjugate _
  have hinv : matrix_from_poly_coeffs ((parameterized_level_map i.1).map φ).adjugate e = (matrix_from_poly_coeffs ((parameterized_level_map i.1).map φ) e)⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← mul_anti, Matrix.mul_adjugate, hK, one_smul, matrix_fn_identity]
  simp only [Matrix.map_apply, Matrix.of_apply, block_matrix_construction_field_valuation_galois, trunc_times_inverse]
  rw [trunc_mul_commutes_with_map, matrix_fn_commutes_with_map, hadj, hinv]

theorem evaluation_via_mapped_construction {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (φ : O →+* K) (D : matrix_step_function_data_structure M k)
    (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) O) (hg : ∀ v, D.g v = (parameterized_level_map v).map φ) (one : ∀ v, (parameterized_level_map v).det = 1)
    (e : ℕ) : D.step_infimum_submodule e = (lam D.z D.R).preimage_2 ((block_matrix_construction_field_valuation_galois parameterized_level_map D.R e).map φ) := by
  have height_bound_bilinear : (block_matrix_construction_field_valuation_galois parameterized_level_map D.R e).map φ = Matrix.of fun i j => trunc_times_inverse (D.g i.1) (2 * D.R i.1) e i.2 j := by
    rw [map_commutes_with_matrix_construction φ parameterized_level_map one]
    ext i j
    simp only [Matrix.of_apply, hg]
  rw [height_bound_bilinear, D.distance_function_infimum_formula]
  simp only [reverse_window_sequence, lam, singletons_iInf, finite_strict_complete_distance.comap_inf_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
  rw [iInf_sigma]
  refine iInf_congr fun v => iInf_congr fun j => ?_
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose _ _ _).trans ((congrArg (fun t => matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t _) ?_).trans
    (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose _ _ _).symm)
  refine Matrix.ext fun x c => ?_
  erw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Fintype.sum_eq_single j (fun b hb => by simp [hb]),
    Fintype.sum_eq_single (⟨v, j⟩ : sigma_type_of_fin_pairs D.R) (fun b hb => by simp [hb])]
  simp

theorem complex_embedding_entry_bound (σ : O →+* ℂ) (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) O) {H : ℝ}
    (hg : ∀ v i j, ‖σ (parameterized_level_map v i j)‖ ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : sigma_type_of_fin_pairs R) (j : Fin e) :
    ‖σ (block_matrix_construction_field_valuation_galois parameterized_level_map R e i j)‖ ≤ (2 * H) ^ (e - 1) := by
  have hH : 0 ≤ H := (norm_nonneg _).trans (hg i.1 0 0)
  simp only [block_matrix_construction_field_valuation_galois]
  rw [trunc_mul_commutes_with_map, matrix_fn_commutes_with_map, trunc_matrix_mul_entry]
  split_ifs with hi
  · refine matrix_entry_norm_bound (fun a b => ?_) e _ j
    rw [Matrix.map_apply, Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [hg]
  · rw [norm_zero]
    exact pow_nonneg (by linarith) _

theorem house_bound_iterated_matrix {L : Type} [Field L] [NumberField L] (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) {H : ℝ}
    (hg : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ H) (R : Fin k → ℕ) (e : ℕ) (i : sigma_type_of_fin_pairs R)
    (j : Fin e) : NumberField.house ((block_matrix_construction_field_valuation_galois parameterized_level_map R e i j : 𝓞 L) : L) ≤ (2 * H) ^ (e - 1) := by
  rw [NumberField.house, NumberField.canonicalEmbedding.norm_le_iff]
  intro τ
  exact complex_embedding_entry_bound (τ.comp (algebraMap (𝓞 L) L)) parameterized_level_map
    (fun v a b => (NumberField.norm_embedding_le_house _ τ).trans (hg v a b)) R e i j

end additive_combinatorics_sieve.Field
