import Mathlib
import Proofs.adic_embedding_rigidity

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Matrix

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem trace_map_commutes_lie_adjoint_and_bilinear_forms (R : Type) [CommRing R] (i j : Fin n) :
    trace ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) =
      (((L.c i * L.c j).trace : ℤ) : R) := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem matrix_vector_trace_formula (R : Type) [CommRing R] (x : vec_2 n R) (k : Fin n) :
    (transpose_relation L R *ᵥ x) k = trace ((L.c k).map (Int.cast : ℤ → R) * ad L R x) := by
  have : ad L R x = ∑ j, x j • (L.c j).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.mul_sum, Matrix.trace_sum]
  simp only [mulVec, dotProduct, transpose_relation, Matrix.of_apply, Matrix.mul_smul, Matrix.trace_smul, trace_map_commutes_lie_adjoint_and_bilinear_forms, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem bilinear_form_trace_lie_adjoint_and_bilinear_forms (R : Type) [CommRing R] (x y : vec_2 n R) :
    x ⬝ᵥ transpose_relation L R *ᵥ y = trace (ad L R x * ad L R y) := by
  have : ad L R x = ∑ k, x k • (L.c k).map (Int.cast : ℤ → R) := rfl
  rw [this, Finset.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, matrix_vector_trace_formula, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem matrix_map_int_cast_lie_adjoint_and_bilinear_forms (R : Type) [CommRing R] : transpose_relation L R = (transpose_relation L ℤ).map (Int.castRingHom R) := by
  ext i j; simp [transpose_relation]

theorem integer_matrix_nonsingular (J : vec_2 n ℝ) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) : (transpose_relation L ℤ).det ≠ 0 := by
  intro h0
  have h1 : (transpose_relation L ℝ).det = 0 := by
    rw [matrix_map_int_cast_lie_adjoint_and_bilinear_forms, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have h2 := left_kernel_of_one_minus_eps.2.det_pos
  rw [det_neg, det_mul, h1] at h2
  simp at h2

theorem complex_det_from_integer (hdk : (transpose_relation L ℤ).det ≠ 0) : (transpose_relation L ℂ).det = ((transpose_relation L ℤ).det : ℂ) := by
  rw [matrix_map_int_cast_lie_adjoint_and_bilinear_forms, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp

theorem adjugate_injective (hdk : (transpose_relation L ℤ).det ≠ 0) (x : vec_2 n ℂ) (hx : ad L ℂ x = 0) : x = 0 := by
  have hk : (transpose_relation L ℂ).det ≠ 0 := by rw [complex_det_from_integer L hdk]; exact_mod_cast hdk
  apply Matrix.eq_zero_of_mulVec_eq_zero hk
  funext k; simp [matrix_vector_trace_formula, hx]

def ad_linear_map_lie_adjoint_and_bilinear_forms (R : Type) [CommRing R] : vec_2 n R →ₗ[R] sq_matrix n R where
  toFun := ad L R
  map_add' x y := by simp [ad, add_smul, Finset.sum_add_distrib]
  map_smul' s x := by simp [ad, Finset.smul_sum, smul_smul]

theorem det_adjugate_cramer_identity (x : vec_2 n ℂ) :
    ((transpose_relation L ℤ).det : ℂ) • x = ((transpose_relation L ℤ).adjugate.map (Int.castRingHom ℂ)) *ᵥ (transpose_relation L ℂ *ᵥ x) := by
  have h1 : ((transpose_relation L ℤ).adjugate.map (Int.castRingHom ℂ)) * transpose_relation L ℂ = ((transpose_relation L ℤ).det : ℂ) • (1 : sq_matrix n ℂ) := by
    rw [matrix_map_int_cast_lie_adjoint_and_bilinear_forms L ℂ, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
      Matrix.adjugate_mul, ← RingHom.map_det]; simp
  rw [Matrix.mulVec_mulVec, h1, Matrix.smul_mulVec, Matrix.one_mulVec]

end

theorem aeval_sum_idempotent_decomposition {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → sq_matrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (t : ι → ℂ) (χ : ι) (q : Polynomial ℤ) :
    e χ * Polynomial.aeval (∑ ψ, t ψ • e ψ) q = Polynomial.aeval (t χ) q • e χ := by
  have hA : e χ * (∑ ψ, t ψ • e ψ) = t χ • e χ := by
    simp [Finset.mul_sum, mul_smul_comm, he.toOrthogonalIdempotents.mul_eq]
  induction q using Polynomial.induction_on with
  | C a =>
    have h1 : Polynomial.aeval (∑ ψ, t ψ • e ψ) (Polynomial.C a) = (a : sq_matrix n ℂ) := by simp
    have h2 : Polynomial.aeval (t χ) (Polynomial.C a) = (a : ℂ) := by simp
    rw [h1, h2, ← zsmul_eq_mul', Int.cast_smul_eq_zsmul]
  | add p q hp hq => rw [map_add, map_add, mul_add, hp, hq, add_smul]
  | monomial m a ih =>
    have e1 : Polynomial.C a * Polynomial.X ^ (m + 1) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e1, map_mul (Polynomial.aeval (∑ ψ, t ψ • e ψ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X,
      map_mul (Polynomial.aeval (t χ)) (Polynomial.C a * Polynomial.X ^ m) Polynomial.X, ← mul_assoc, ih, Polynomial.aeval_X, Polynomial.aeval_X, smul_mul_assoc, hA, smul_smul]

theorem bounded_integer_coefficient_decomposition_lie_adjoint_and_bilinear_forms {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → sq_matrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (c : ℕ) (A : sq_matrix n ℂ) (hA : A ∈ Submodule.span ℂ (Set.range e))
    (one_point_weighted_sum_probabilistic_independence_bounds : bounded_representation_data c A) : ∃ a : ι → ℤ, A = ∑ χ, (a χ : ℂ) • e χ ∧ ∀ χ, |a χ| ≤ c := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hA
  unfold bounded_representation_data at one_point_weighted_sum_probabilistic_independence_bounds
  have key : ∀ χ, ∃ a : ℤ, |a| ≤ c ∧ t χ • e χ = (a : ℂ) • e χ := by
    intro χ
    by_cases h0 : e χ = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    have h1 := aeval_sum_idempotent_decomposition he t χ (∏ i ∈ Finset.Icc (-c : ℤ) c, (Polynomial.X - Polynomial.C i))
    rw [one_point_weighted_sum_probabilistic_independence_bounds, mul_zero, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, map_intCast] at h1
      obtain ⟨i, hi, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := Finset.prod_eq_zero_iff.1 h1
      exact ⟨i, abs_le.2 (Finset.mem_Icc.1 hi), by rw [sub_eq_zero.1 kernel_preservation_bounded_height_polynomials_and_eigenform_existence]⟩
    · exact absurd h1 h0
  choose a ha using key
  exact ⟨a, Finset.sum_congr rfl fun χ _ => (ha χ).2, fun χ => (ha χ).1⟩

theorem idempotent_trace_nonneg_integer {n : ℕ} {e : sq_matrix n ℂ} (h : IsIdempotentElem e) :
    ∃ r : ℕ, trace e = r ∧ (r = 0 → e = 0) := by
  have hi : IsIdempotentElem (Matrix.toLin' e) := by
    unfold IsIdempotentElem; rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' e)), ?_, fun h0 => ?_⟩
  · rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]
  · rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact Matrix.toLin'.map_eq_zero_iff.1 h0

theorem rational_with_bounded_p_adic_norm_is_integer (q : ℚ) (h : ∀ (l : ℕ) [Fact l.Prime], padicNorm l q ≤ 1) : ∃ z : ℤ, q = z := by
  by_contra hq
  have hd : q.den ≠ 1 := fun h1 => hq ⟨q.num, (Rat.coe_int_num_of_den_eq_one h1).symm⟩
  obtain ⟨l, hl, h_log_nonneg_24⟩ := Nat.exists_prime_and_dvd hd
  haveI := Fact.mk hl
  have h2 : padicNorm l (q.num : ℚ) < 1 := by
    rw [← Rat.mul_den_eq_num, padicNorm.mul]
    calc padicNorm l q * padicNorm l (q.den : ℚ) ≤ 1 * padicNorm l (q.den : ℚ) :=
          mul_le_mul_of_nonneg_right (h l) (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact (padicNorm.nat_lt_one_iff _).2 h_log_nonneg_24
  have h3 := (padicNorm.int_lt_one_iff _).1 h2
  have h4 : l ∣ q.num.natAbs := Int.natCast_dvd.1 h3
  exact hl.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 q.reduced) h_log_nonneg_24)

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem gram_matrix_via_idempotent_decomposition {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {e : ι → sq_matrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (w : κ → vec_2 n ℂ) (a : κ → ι → ℤ) (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) (i j : κ) :
    w i ⬝ᵥ transpose_relation L ℂ *ᵥ w j = ((∑ χ, a i χ * a j χ * (r χ : ℤ) : ℤ) : ℂ) := by
  have hmul : ∀ χ ψ, trace (e χ * e ψ) = if χ = ψ then (r χ : ℂ) else 0 := by
    intro χ ψ; rw [he.toOrthogonalIdempotents.mul_eq]; split_ifs <;> simp [hr]
  rw [bilinear_form_trace_lie_adjoint_and_bilinear_forms, ha, ha, Finset.sum_mul, Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hmul, smul_eq_mul]
  simp [mul_comm, mul_left_comm, mul_assoc]

theorem sum_idempotent_ranks_equals_dimension {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → sq_matrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ) : ∑ χ, r χ = n := by
  have : ((∑ χ, r χ : ℕ) : ℂ) = n := by
    push_cast; simp_rw [← hr]; rw [← Matrix.trace_sum, he.complete, Matrix.trace_one]; simp
  exact_mod_cast this

theorem gram_entry_integer_bound {ι κ : Type} [Fintype ι] [DecidableEq ι] {e : ι → sq_matrix n ℂ}
    (he : CompleteOrthogonalIdempotents e) (r : ι → ℕ) (hr : ∀ χ, trace (e χ) = r χ)
    (c : ℕ) (a : κ → ι → ℤ) (hac : ∀ i χ, |a i χ| ≤ c) (i j : κ) :
    |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ((c ^ 2 * n : ℕ) : ℤ) := by
  calc |∑ χ, a i χ * a j χ * (r χ : ℤ)| ≤ ∑ χ, |a i χ * a j χ * (r χ : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ χ, (c : ℤ) ^ 2 * (r χ : ℤ) := Finset.sum_le_sum fun χ _ => by
        rw [abs_mul, abs_mul, Nat.abs_cast, pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hac i χ) (hac j χ) (abs_nonneg _) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
    _ = ((c ^ 2 * n : ℕ) : ℤ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_idempotent_ranks_equals_dimension he r hr]; push_cast; ring

theorem gram_determinant_nonzero_lie_adjoint_and_bilinear_forms (hdk : (transpose_relation L ℤ).det ≠ 0) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {e : ι → sq_matrix n ℂ} (r : ι → ℕ) (hr0 : ∀ χ, r χ = 0 → e χ = 0)
    (w : κ → vec_2 n ℂ) (hw : LinearIndependent ℂ w) (a : κ → ι → ℤ)
    (ha : ∀ i, ad L ℂ (w i) = ∑ χ, (a i χ : ℂ) • e χ) :
    (Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ)).det ≠ 0 := by
  intro h0
  set G := Matrix.of fun i j : κ => ∑ χ, a i χ * a j χ * (r χ : ℤ) with hG
  have hq : (G.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, cons_le_sum_pairs, boolean_component_weight⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hq
  have hsq : ∑ χ, (r χ : ℚ) * (∑ i, v i * a i χ) ^ 2 = 0 := by
    have h1 : v ⬝ᵥ (G.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by rw [boolean_component_weight, dotProduct_zero]
    rw [← h1]
    simp only [dotProduct, mulVec, Matrix.map_apply, hG, Matrix.of_apply, pow_two, Finset.mul_sum, Finset.sum_mul,
      eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun χ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).1 hsq
  have block_sign_matrix : ad L ℂ (∑ i, (v i : ℂ) • w i) = 0 := by
    have h2 : ad L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • ad L ℂ (w i) := by
      change ad_linear_map_lie_adjoint_and_bilinear_forms L ℂ (∑ i, (v i : ℂ) • w i) = ∑ i, (v i : ℂ) • ad_linear_map_lie_adjoint_and_bilinear_forms L ℂ (w i)
      rw [map_sum]; simp only [map_smul]
    rw [h2]
    simp only [ha, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← Finset.sum_smul]
    rcases mul_eq_zero.1 (hz χ (Finset.mem_univ _)) with h3 | h3
    · rw [hr0 χ (by exact_mod_cast h3), smul_zero]
    · have h4 : (∑ i, (v i : ℂ) * (a i χ : ℂ)) = ((∑ i, v i * a i χ : ℚ) : ℂ) := by push_cast; rfl
      rw [h4, pow_eq_zero_iff (by norm_num) |>.1 h3, Rat.cast_zero, zero_smul]
  have h5 := Fintype.linearIndependent_iff.1 hw (fun i => (v i : ℂ)) (adjugate_injective L hdk _ block_sign_matrix)
  exact cons_le_sum_pairs (funext fun i => by exact_mod_cast h5 i)

theorem orthogonal_projection_existence_lie_adjoint_and_bilinear_forms (V : nat_le_mul_class n) (hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ transpose_relation L ℚ *ᵥ x = 0) → v = 0) (a : vec_2 n ℚ) :
    ∃ p ∈ V, ∀ x ∈ V, (a - p) ⬝ᵥ transpose_relation L ℚ *ᵥ x = 0 := by
  let B : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun v x : V => (v : vec_2 n ℚ) ⬝ᵥ transpose_relation L ℚ *ᵥ (x : vec_2 n ℚ))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [mulVec_add, dotProduct_add]) (fun _ _ _ => by simp [mulVec_smul, dotProduct_smul])
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v boolean_component_weight
    exact (Submodule.coe_eq_zero).1 (hnd v v.2 fun x hx => by simpa [B] using LinearMap.congr_fun boolean_component_weight ⟨x, hx⟩)
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  let φ : Module.Dual ℚ V :=
    { toFun := fun x => a ⬝ᵥ transpose_relation L ℚ *ᵥ (x : vec_2 n ℚ)
      map_add' := fun _ _ => by simp [mulVec_add, dotProduct_add]
      map_smul' := fun _ _ => by simp [mulVec_smul, dotProduct_smul] }
  obtain ⟨p, hp⟩ := hsurj φ
  refine ⟨p, p.2, fun x hx => ?_⟩
  have h1 := LinearMap.congr_fun hp ⟨x, hx⟩
  simp only [B, φ, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [sub_dotProduct, h1, sub_self]

theorem bilinear_form_rational_to_complex_embedding (u x : vec_2 n ℚ) :
    unit_conjugate (int_to_rat_coe u) ⬝ᵥ transpose_relation L ℂ *ᵥ unit_conjugate (int_to_rat_coe x) = ((u ⬝ᵥ transpose_relation L ℚ *ᵥ x : ℚ) : ℂ) := by
  simp [dotProduct, mulVec, transpose_relation, unit_conjugate, int_to_rat_coe]

theorem orthogonal_complement_preserved_under_embedding (V : nat_le_mul_class n) (u : vec_2 n ℚ) (hu : ∀ x ∈ V, u ⬝ᵥ transpose_relation L ℚ *ᵥ x = 0) :
    ∀ z ∈ cons_bit V, unit_conjugate (int_to_rat_coe u) ⬝ᵥ transpose_relation L ℂ *ᵥ z = 0 := by
  intro z hz
  unfold cons_bit at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [bilinear_form_rational_to_complex_embedding, hu x hx, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add, dotProduct_add, hx, hy, add_zero]
  | smul s x _ hx => rw [mulVec_smul, dotProduct_smul, hx, smul_zero]

theorem cramer_rule_for_span_element {κ : Type} [Fintype κ] [DecidableEq κ] (w : κ → vec_2 n ℂ) (u : vec_2 n ℂ)
    (hu : u ∈ Submodule.span ℂ (Set.range w)) :
    (Matrix.of fun i j => w i ⬝ᵥ transpose_relation L ℂ *ᵥ w j).det • u =
      ∑ j, (((Matrix.of fun i j => w i ⬝ᵥ transpose_relation L ℂ *ᵥ w j)ᵀ).adjugate *ᵥ
        fun i => u ⬝ᵥ transpose_relation L ℂ *ᵥ w i) j • w j := by
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
  set G := Matrix.of fun i j => w i ⬝ᵥ transpose_relation L ℂ *ᵥ w j with hG
  have hg : (fun i => (∑ j, s j • w j) ⬝ᵥ transpose_relation L ℂ *ᵥ w i) = Gᵀ *ᵥ s := by
    funext i
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    simp only [mulVec, dotProduct, Matrix.transpose_apply, hG, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hg, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Finset.smul_sum]
  simp [smul_smul]

end

def denominator_bound_lie_adjoint_and_bilinear_forms {n : ℕ} (L : structure_alt_jac n) (c : ℕ) : ℕ := n.factorial * (c ^ 2 * n + 1) ^ n * (transpose_relation L ℤ).det.natAbs

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem scaled_projection_in_valuation_subring (hdk : (transpose_relation L ℤ).det ≠ 0) {κ : Type} [Fintype κ] [DecidableEq κ]
    (w : κ → vec_2 n ℂ) (good_rank_condition : Matrix κ κ ℤ)
    (hG : (Matrix.of fun i j => w i ⬝ᵥ transpose_relation L ℂ *ᵥ w j) = good_rank_condition.map (Int.castRingHom ℂ))
    (V : nat_le_mul_class n) (chosen_element : Submodule.span ℂ (Set.range w) = cons_bit V) (hwV : ∀ i, w i ∈ cons_bit V)
    (c : ℕ) (aeval_eq_3 : ∀ i, bounded_representation_data c (ad L ℂ (w i))) (b : ℕ) (O : ValuationSubring ℂ) (e : Fin n → sq_matrix n ℂ)
    (he : CompleteOrthogonalIdempotents e) (h_derivation_2 : ∀ χ, entries_in_ring O ((b : ℂ) • e χ))
    (exists_integer_valued_element_sharing_kernel : ∀ s ∈ cons_bit V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e))
    (a0 : vec_2 n ℤ) (p : vec_2 n ℚ) (hpV : p ∈ V) (hp : ∀ x ∈ V, (cast_vec_int_to_rat a0 - p) ⬝ᵥ transpose_relation L ℚ *ᵥ x = 0) (k : Fin n) :
    ((((good_rank_condition.det * (transpose_relation L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) ∈ O := by
  choose a ha _ using fun i => bounded_integer_coefficient_decomposition_lie_adjoint_and_bilinear_forms he c _ (exists_integer_valued_element_sharing_kernel _ (hwV i)) (aeval_eq_3 i)
  have ad_in_o : ∀ i r s, (b : ℂ) * ad L ℂ (w i) r s ∈ O := by
    intro i r s
    rw [ha i]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_mem fun χ _ => ?_
    have h1 := h_derivation_2 χ r s
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) h1
  have h_valuation_le_one : ∀ i m, (b : ℂ) * (transpose_relation L ℂ *ᵥ w i) m ∈ O := by
    intro i m
    rw [matrix_vector_trace_formula]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine sum_mem fun r _ => sum_mem fun s _ => ?_
    rw [mul_left_comm]
    exact mul_mem (by simp only [Matrix.map_apply]; exact intCast_mem _ _) (ad_in_o i s r)
  have h_w_bound_2 : ∀ i m, ((b : ℂ) * (transpose_relation L ℤ).det) * w i m ∈ O := by
    intro i m
    have h1 := congr_fun (det_adjugate_cramer_identity L (w i)) m
    set kw := transpose_relation L ℂ *ᵥ w i with h_nk_plus_k_bound
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h1
    rw [mul_assoc, h1, Finset.mul_sum]
    refine sum_mem fun t _ => ?_
    rw [mul_left_comm]
    exact mul_mem (intCast_mem _ _) (h_valuation_le_one i t)
  have hu : unit_conjugate (int_to_rat_coe p) ∈ Submodule.span ℂ (Set.range w) := by
    rw [chosen_element]; exact Submodule.subset_span ⟨p, hpV, rfl⟩
  have h1 := cramer_rule_for_span_element L w (unit_conjugate (int_to_rat_coe p)) hu
  have differentiability_of_matrix_determinant : (good_rank_condition.map (Int.castRingHom ℂ)).det = (good_rank_condition.det : ℂ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hadj : ((good_rank_condition.map (Int.castRingHom ℂ))ᵀ).adjugate = (good_rank_conditionᵀ.adjugate).map (Int.castRingHom ℂ) := by
    rw [← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, RingHom.map_adjugate]
  rw [hG, differentiability_of_matrix_determinant, hadj] at h1
  set g := fun i => unit_conjugate (int_to_rat_coe p) ⬝ᵥ transpose_relation L ℂ *ᵥ w i with g_def
  have integral_g_j : ∀ i, (b : ℂ) * g i ∈ O := by
    intro i
    have h1 := orthogonal_complement_preserved_under_embedding L V (cast_vec_int_to_rat a0 - p) hp (w i) (hwV i)
    have h2 : unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a0 - p)) = unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a0)) - unit_conjugate (int_to_rat_coe p) := by funext m; simp [unit_conjugate, int_to_rat_coe]
    rw [h2, sub_dotProduct, sub_eq_zero] at h1
    simp only [g_def]
    rw [← h1]
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun m _ => ?_
    have h3 : unit_conjugate (int_to_rat_coe (cast_vec_int_to_rat a0)) m = (a0 m : ℂ) := by simp [unit_conjugate, int_to_rat_coe, cast_vec_int_to_rat]
    rw [h3, mul_left_comm]
    exact mul_mem (intCast_mem _ _) (h_valuation_le_one i m)
  have h2 := congr_fun h1 k
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mulVec, dotProduct, Matrix.map_apply, eq_intCast] at h2
  have hp' : unit_conjugate (int_to_rat_coe p) k = (p k : ℂ) := by simp [unit_conjugate, int_to_rat_coe]
  rw [hp'] at h2
  have h3 : ((((good_rank_condition.det * (transpose_relation L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) * p k : ℚ) : ℂ) =
      ∑ j, ∑ i, ((good_rank_conditionᵀ.adjugate j i : ℤ) : ℂ) * ((b : ℂ) * g i) * (((b : ℂ) * (transpose_relation L ℤ).det) * w j k) := by
    calc _ = ((transpose_relation L ℤ).det : ℂ) * (b : ℂ) ^ 2 * ((good_rank_condition.det : ℂ) * (p k : ℂ)) := by
          clear * -
          generalize good_rank_condition.det = x
          generalize (transpose_relation L ℤ).det = y
          push_cast
          ring
      _ = _ := by
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [h3]
  exact sum_mem fun j _ => sum_mem fun i _ => mul_mem (mul_mem (intCast_mem _ _) (integral_g_j i)) (h_w_bound_2 j k)

theorem natAbs_mul_sq_cast_eq_mul_cast (x : ℤ) (b b' : ℕ) :
    (((x * x).natAbs * b ^ 2 * b' ^ 2 : ℕ) : ℚ) = ((x * (b : ℤ) ^ 2 : ℤ) : ℚ) * ((x * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
  have h := Int.natAbs_of_nonneg (mul_self_nonneg x)
  have h2 : (((x * x).natAbs : ℕ) : ℚ) = (x : ℚ) * x := by
    rw [← Int.cast_natCast, h]; push_cast; ring
  push_cast; rw [h2]; ring

theorem bounded_lattice_congruence_existence (hdk : (transpose_relation L ℤ).det ≠ 0) (V : nat_le_mul_class n) (c : ℕ)
    (hV : cons_bit V ≤ Submodule.span ℂ {z | z ∈ cons_bit V ∧ bounded_representation_data c (ad L ℂ z)}) (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hl : ∀ (l : ℕ) [Fact l.Prime], ∃ b, (b = b₁ ∨ b = b₂) ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin n → sq_matrix n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, entries_in_ring O ((b : ℂ) • e χ)) ∧ ∀ s ∈ cons_bit V, ad L ℂ s ∈ Submodule.span ℂ (Set.range e)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ denominator_bound_lie_adjoint_and_bilinear_forms L c ^ 2 * b₁ ^ 2 * b₂ ^ 2 ∧ ∀ a, ∃ b, cast_vec_int_to_rat b ∈ V ∧
      ∀ x ∈ V, ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat b) ⬝ᵥ transpose_relation L ℚ *ᵥ x = 0 := by
  classical
  obtain ⟨B, hBt, hb_linear_indep, lin_indep_b⟩ := exists_linearIndependent ℂ {z | z ∈ cons_bit V ∧ bounded_representation_data c (ad L ℂ z)}
  have h_prod_eq_one : Submodule.span ℂ B = cons_bit V := by
    rw [hb_linear_indep]; exact le_antisymm (Submodule.span_le.2 fun z hz => hz.1) hV
  haveI : Fintype B := lin_indep_b.setFinite.fintype
  let w : B → vec_2 n ℂ := Subtype.val
  have chosen_element : Submodule.span ℂ (Set.range w) = cons_bit V := by rw [Subtype.range_coe]; exact h_prod_eq_one
  have hwV : ∀ i, w i ∈ cons_bit V := fun i => (hBt i.2).1
  have aeval_eq_3 : ∀ i, bounded_representation_data c (ad L ℂ (w i)) := fun i => (hBt i.2).2
  have hcard : Fintype.card B ≤ n := by simpa using lin_indep_b.fintype_card_le_finrank
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, -, e0, he0, -, h_coeff_ne_zero_2⟩ := hl 2
  choose a0 ha0 h_is_alg_closed using fun i => bounded_integer_coefficient_decomposition_lie_adjoint_and_bilinear_forms he0 c _ (h_coeff_ne_zero_2 _ (hwV i)) (aeval_eq_3 i)
  choose r hr hr0 using fun χ => idempotent_trace_nonneg_integer (he0.idem χ)
  set good_rank_condition : Matrix B B ℤ := Matrix.of fun i j => ∑ χ, a0 i χ * a0 j χ * (r χ : ℤ) with h_last_component_5
  have hG : (Matrix.of fun i j => w i ⬝ᵥ transpose_relation L ℂ *ᵥ w j) = good_rank_condition.map (Int.castRingHom ℂ) := by
    ext i j; simp only [Matrix.of_apply, Matrix.map_apply, h_last_component_5, eq_intCast]; exact gram_matrix_via_idempotent_decomposition L he0 r hr w a0 ha0 i j
  have h_extension_3 : good_rank_condition.det ≠ 0 := gram_determinant_nonzero_lie_adjoint_and_bilinear_forms L hdk r hr0 w lin_indep_b a0 ha0
  have h_dim_bound_6 : good_rank_condition.det.natAbs ≤ n.factorial * (c ^ 2 * n + 1) ^ n := by
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (A := good_rank_condition) (x := ((c ^ 2 * n : ℕ) : ℤ))
      fun i j => gram_entry_integer_bound he0 r hr c a0 h_is_alg_closed i j
    have h2 : (Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B ≤ n.factorial * (c ^ 2 * n + 1) ^ n :=
      Nat.mul_le_mul (Nat.factorial_le hcard)
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    have h3 : (good_rank_condition.det.natAbs : ℤ) ≤ ((Fintype.card B).factorial * (c ^ 2 * n) ^ Fintype.card B : ℕ) := by
      rw [Int.natCast_natAbs]; simpa [nsmul_eq_mul] using h1
    exact Int.ofNat_le.1 (h3.trans (Int.ofNat_le.2 h2))
  have h_det_map : (Matrix.of fun i j => w i ⬝ᵥ transpose_relation L ℂ *ᵥ w j).det = (good_rank_condition.det : ℂ) := by
    rw [hG, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hnd : ∀ v ∈ V, (∀ x ∈ V, v ⬝ᵥ transpose_relation L ℚ *ᵥ x = 0) → v = 0 := by
    intro v boolean_component_weight hvx
    have hu : unit_conjugate (int_to_rat_coe v) ∈ Submodule.span ℂ (Set.range w) := by
      rw [chosen_element]; exact Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩
    have h1 := cramer_rule_for_span_element L w (unit_conjugate (int_to_rat_coe v)) hu
    have hz : (fun i => unit_conjugate (int_to_rat_coe v) ⬝ᵥ transpose_relation L ℂ *ᵥ w i) = 0 := funext fun i => orthogonal_complement_preserved_under_embedding L V v hvx _ (hwV i)
    rw [hz, mulVec_zero, h_det_map] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_eq_zero, Int.cast_eq_zero, h_extension_3, false_or] at h1
    funext m
    have := congr_fun h1 m
    simpa [unit_conjugate, int_to_rat_coe] using this
  have hx0 : good_rank_condition.det * (transpose_relation L ℤ).det ≠ 0 := mul_ne_zero h_extension_3 hdk
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (good_rank_condition.det * (transpose_relation L ℤ).det * (good_rank_condition.det * (transpose_relation L ℤ).det)).natAbs * b₁ ^ 2 * b₂ ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨N, ?_, ?_, fun a => ?_⟩
  · have : 0 < (good_rank_condition.det * (transpose_relation L ℤ).det * (good_rank_condition.det * (transpose_relation L ℤ).det)).natAbs := Int.natAbs_pos.2 (mul_ne_zero hx0 hx0)
    rw [hN]; positivity
  · rw [hN]; unfold denominator_bound_lie_adjoint_and_bilinear_forms
    rw [Int.natAbs_mul, Int.natAbs_mul]
    calc _ = (good_rank_condition.det.natAbs * (transpose_relation L ℤ).det.natAbs) ^ 2 * b₁ ^ 2 * b₂ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · obtain ⟨p, hpV, hp⟩ := orthogonal_projection_existence_lie_adjoint_and_bilinear_forms L V hnd (cast_vec_int_to_rat a)
    have h_log_le_transfer : ∀ k, ∃ z : ℤ, (N : ℚ) * p k = z := by
      intro k
      apply rational_with_bounded_p_adic_norm_is_integer
      intro l _
      obtain ⟨b, hb, O, hO, e, he, h_derivation_2, exists_integer_valued_element_sharing_kernel⟩ := hl l
      have h1 := hO _ (scaled_projection_in_valuation_subring L hdk w good_rank_condition hG V chosen_element hwV c aeval_eq_3 b O e he h_derivation_2 exists_integer_valued_element_sharing_kernel a p hpV hp k)
      have h2 : ∃ b' : ℕ, (N : ℚ) = ((good_rank_condition.det * (transpose_relation L ℤ).det * (b : ℤ) ^ 2 : ℤ) : ℚ) *
          ((good_rank_condition.det * (transpose_relation L ℤ).det * (b' : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [hN]
        rcases hb with rfl | rfl
        · exact ⟨b₂, natAbs_mul_sq_cast_eq_mul_cast _ _ _⟩
        · exact ⟨b₁, by rw [natAbs_mul_sq_cast_eq_mul_cast, mul_comm]⟩
      obtain ⟨b', hb'⟩ := h2
      rw [hb', mul_right_comm, padicNorm.mul]
      calc _ ≤ (1 : ℚ) * 1 := mul_le_mul h1 (padicNorm.of_int _) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    choose z hz using h_log_le_transfer
    have hcz : cast_vec_int_to_rat z = (N : ℚ) • p := funext fun k => by simp [cast_vec_int_to_rat, ← hz k]
    refine ⟨z, ?_, fun x hx => ?_⟩
    · rw [hcz]; exact V.smul_mem _ hpV
    · rw [hcz, ← smul_sub, smul_dotProduct, hp x hx, smul_zero]

end

theorem S_implies_property_lie_adjoint_and_bilinear_forms (S : zeta_measure_structure) : ext_implies_property_a S := by
  intro term_uuwffn h_param_2 h_assumption_4 D U₀ generic_point_eq
  obtain ⟨c0, hc0⟩ := h_param_2 D
  obtain ⟨matrix_entry_bound_conjTranspose, hct⟩ := h_assumption_4 D U₀ generic_point_eq
  have hdk := integer_matrix_nonsingular D.L D.y₀ D.mem
  refine ⟨2 * denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 + 4 * matrix_entry_bound_conjTranspose, fun y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 => ?_⟩
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 1
  obtain ⟨p', b', s', hp', hpp', hb', h_factorization_15, -, hP'⟩ := hct y hy k η opaque_X_property_from_group_data h_sum_nonneg_4 p
  have hV := (hc0 y opaque_X_property_from_group_data.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ sign_form, (sign_form = b ∨ sign_form = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → sq_matrix D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, entries_in_ring O ((sign_form : ℂ) • e χ)) ∧ ∀ s ∈ cons_bit (twist_unit y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (term_uuwffn l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases ring_equiv_mul_div_identity : l = p
    · obtain ⟨e, ⟨he, h_derivation_2, 𝔱, -, -, exists_integer_valued_element_sharing_kernel⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans ring_equiv_mul_div_identity))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, h_derivation_2, fun s hs => exists_integer_valued_element_sharing_kernel s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, h_derivation_2, 𝔱, -, -, exists_integer_valued_element_sharing_kernel⟩, -⟩ := hP l P ring_equiv_mul_div_identity
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, h_derivation_2, fun s hs => exists_integer_valued_element_sharing_kernel s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, valuation_bound_submodule_2, h_factorial_bound, lattice_congruence⟩ := bounded_lattice_congruence_existence D.L hdk (twist_unit y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨valuation_bound_submodule_2, lattice_congruence⟩, ?_⟩
  have hη : 0 ≤ η := h_sum_nonneg_4.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have b_bound_2 : ∀ (q sign_form : ℕ), q.Prime → (q : ℝ) * sign_form ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose →
      (sign_form : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose := by
    intro q sign_form hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) sign_form]
  have hK : (denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 := by
    calc (denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 : ℝ) ≤ 2 ^ denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast h_factorial_bound
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ denominator_bound_lie_adjoint_and_bilinear_forms D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ matrix_entry_bound_conjTranspose) ^ 2 := by
        gcongr
        · exact b_bound_2 p b hp (by exact_mod_cast hpb)
        · exact b_bound_2 p' b' hp' (by exact_mod_cast h_factorization_15)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * denominator_bound_lie_adjoint_and_bilinear_forms D.L c0 + 4 * matrix_entry_bound_conjTranspose) := by ring

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
