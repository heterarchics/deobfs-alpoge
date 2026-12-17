module
public import Proofs.det_over_linear_form

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

private def reversed_product {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : M :=
  (List.ofFn fun i : Fin n => f (n - 1 - i)).prod

private lemma reversed_product_zero {M : Type*} [Monoid M] (f : ℕ → M) : reversed_product f 0 = 1 := by
  simp [reversed_product]

private lemma reversed_product_succ {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    reversed_product f (n + 1) = f n * reversed_product f n := by
  unfold reversed_product
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg _ (funext fun i => congrArg f ?_)))
  simp only [Fin.val_succ]
  omega

private lemma reversed_product_shift (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) :
    reversed_product T (i + 1) = reversed_product (fun j => T (j + 1)) i * T 0 := by
  induction i with
  | zero => simp [reversed_product_succ, reversed_product_zero]
  | succ i ih => rw [reversed_product_succ, ih, reversed_product_succ, Matrix.mul_assoc]

private lemma scalar_relation_reversed_product (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i < m → ∃ K : ZMod p, K • (Y i * reversed_product T i) = reversed_product (fun j => T (j + 1)) i * Y 0 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [reversed_product_zero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨K, hK⟩ := ih (by omega)
    refine ⟨K * k i, ?_⟩
    rw [reversed_product_succ (fun j => T (j + 1)), Matrix.mul_assoc, ← hK, Matrix.mul_smul,
      ← Matrix.mul_assoc, hrel i hi, reversed_product_succ, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma closed_form_reversed_product_relation (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i ≤ m → ∃ c : ZMod p, c • reversed_product Y i = reversed_product T i * ((T 0).adjugate * Y 0) ^ i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [reversed_product_zero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨K, hK⟩ := scalar_relation_reversed_product m T Y k hrel i (by omega)
    refine ⟨(T 0).det * K * c, ?_⟩
    have valuation_subring_integral_2 : T 0 * ((T 0).adjugate * Y 0) = (T 0).det • Y 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    calc ((T 0).det * K * c) • reversed_product Y (i + 1)
        = (T 0).det • (K • (Y i * reversed_product T i)) * ((T 0).adjugate * Y 0) ^ i := by
          rw [reversed_product_succ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc, Matrix.mul_smul,
            smul_smul, smul_smul]
      _ = reversed_product T (i + 1) * ((T 0).adjugate * Y 0) ^ (i + 1) := by
          rw [hK, reversed_product_shift, pow_succ', Matrix.mul_assoc (reversed_product _ i) (T 0),
            ← Matrix.mul_assoc (T 0), valuation_subring_integral_2]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma right_inverse_from_left_scalar {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X * Z = s • 1) : Z * X = s • 1 := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have morphism_evaluation_at_points : Z = X⁻¹ * (s • 1) := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [morphism_evaluation_at_points, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]

private lemma scalar_identity_nonzero_det {X : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X = s • 1) : s ≠ 0 := by
  rintro rfl
  simp [h] at hX

private lemma commute_preserves_property_power {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (N : ℕ)
    (h_deriv_continuous_2 : X.det ≠ 0) (hXZ : X * Z = s • 1) (hc : Commute X Z) (hX : is_scalar_matrix (X ^ N)) :
    is_scalar_matrix (Z ^ N) := by
  obtain ⟨b, hb⟩ := hX
  have corollary_Q : b ≠ 0 := scalar_identity_nonzero_det (by rw [Matrix.det_pow]; exact pow_ne_zero _ h_deriv_continuous_2) hb
  have H_product_rule : b • Z ^ N = s ^ N • 1 :=
    calc b • Z ^ N = X ^ N * Z ^ N := by rw [hb, Matrix.smul_mul, Matrix.one_mul]
      _ = (X * Z) ^ N := (hc.mul_pow N).symm
      _ = s ^ N • 1 := by rw [hXZ, smul_pow, one_pow]
  exact ⟨b⁻¹ * s ^ N, by rw [← smul_smul, ← H_product_rule, smul_smul, inv_mul_cancel₀ corollary_Q, one_smul]⟩

private lemma product_det_nonzero (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (hT : ∀ i, (T i).det ≠ 0)
    (n : ℕ) : (reversed_product T n).det ≠ 0 := by
  induction n with
  | zero => simp [reversed_product_zero]
  | succ n ih => rw [reversed_product_succ, Matrix.det_mul]; exact mul_ne_zero (hT n) ih

theorem adjugate_power_property (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hT : ∀ i, (T i).det ≠ 0) (hY : ∀ i, (Y i).det ≠ 0)
    (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i))
    (H_product_rule : is_scalar_matrix (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod)
    (hP : is_scalar_matrix ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6)) :
    is_scalar_matrix (((Y 0).adjugate * T 0) ^ (6 * m)) := by
  change is_scalar_matrix (reversed_product Y m) at H_product_rule
  change is_scalar_matrix (reversed_product T m ^ 6) at hP
  set B := (T 0).adjugate * Y 0 with b_def
  obtain ⟨a, ha⟩ := H_product_rule
  obtain ⟨c, hc⟩ := closed_form_reversed_product_relation m T Y k hrel m le_rfl
  have theta_in_nonunits : reversed_product T m * B ^ m = (c * a) • 1 := by rw [← hc, ha, smul_smul]
  have h_divides := product_det_nonzero T hT m
  have b_le_approximation : is_scalar_matrix ((B ^ m) ^ 6) :=
    commute_preserves_property_power 6 h_divides theta_in_nonunits
      (theta_in_nonunits.trans (right_inverse_from_left_scalar h_divides theta_in_nonunits).symm) hP
  have h_l1_norm_height : B.det ≠ 0 := by
    rw [b_def, Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ (hT 0)) (hY 0)
  have hBC : B * ((Y 0).adjugate * T 0) = ((Y 0).det * (T 0).det) • 1 := by
    rw [b_def, Matrix.mul_assoc, ← Matrix.mul_assoc (Y 0), Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
  exact commute_preserves_property_power (6 * m) h_l1_norm_height hBC
    (hBC.trans (right_inverse_from_left_scalar h_l1_norm_height hBC).symm) (by rw [pow_mul']; exact b_le_approximation)

end valuation_height_bounds_4.entropy_structure
