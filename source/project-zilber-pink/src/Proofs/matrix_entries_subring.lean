import Proofs.padic_exponential_convergence
import Proofs.orbit_lie_algebra

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E.p_adic_complete_regular
open Matrix Filter Topology IsUltrametricDist almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.R (poly_bounded_at admissibility_via_column_maps)
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)
open scoped Kronecker
variable {n : ℕ} {L : structure_alt_jac n} {l : ℕ}

section
variable {R R' : Type} [CommRing R] [CommRing R'] {S : Subring R} {ι κ μ : Type}
variable (S) in
def monotone_predicate_le (A : Matrix ι κ R) : Prop := ∀ i j, A i j ∈ S
theorem monotone_predicate_le.mul [Fintype κ] {A : Matrix ι κ R} {B : Matrix κ μ R} (h : monotone_predicate_le S A) (h' : monotone_predicate_le S B) : monotone_predicate_le S (A * B) := fun i j =>
  S.sum_mem fun k _ => S.mul_mem (h i k) (h' k j)
theorem monotone_predicate_le.transpose_2 {A : Matrix ι κ R} (h : monotone_predicate_le S A) : monotone_predicate_le S Aᵀ := fun i j => h j i
theorem monotone_predicate_le.smul {A : Matrix ι κ R} (h : monotone_predicate_le S A) {c : R} (m : c ∈ S) : monotone_predicate_le S (c • A) := fun i j => S.mul_mem m (h i j)
theorem monotone_predicate_le.int (A : Matrix ι κ ℤ) : monotone_predicate_le S (A.map (Int.cast : ℤ → R)) := fun _ _ => intCast_mem S _
variable (R) in
abbrev integer_cast_bound_at_level : sq_matrix n ℤ →+* sq_matrix n R := (Int.castRingHom R).mapMatrix
theorem int_matrix_to_R_smul (d : ℤ) (A : sq_matrix n ℤ) : integer_cast_bound_at_level R (d • A) = (d : R) • integer_cast_bound_at_level R A :=
  (map_zsmul _ d A).trans (Int.cast_smul_eq_zsmul R d _).symm
variable (L) in
def exists_decomposition (T : vec_2 n ℤ) (e e' : sq_matrix n R) : (Fin n × Fin n × Fin n) ⊕ Fin n → R :=
  Sum.elim (fun p => (e' * poly_bounded_at L R * (e ⊗ₖ e)) p.1 p.2) (e' *ᵥ fun i => (T i : R))
variable {T : vec_2 n ℤ} {e e' g g' : sq_matrix n R}
theorem bilinear_form_eval_in_subring (h : monotone_predicate_le S e) (h' : monotone_predicate_le S e') (p) : exists_decomposition L T e e' p ∈ S := by
  rcases p with p | p
  · exact ((h'.mul (B := poly_bounded_at L R) fun _ _ => intCast_mem S _).mul (B := e ⊗ₖ e) fun _ _ => S.mul_mem (h _ _) (h _ _)) _ _
  · show ∑ k, e' p k * (T k : R) ∈ S
    exact S.sum_mem fun k _ => S.mul_mem (h' p k) (intCast_mem S _)
theorem bilinear_form_eval_ring_hom_commutes (f : R →+* R') (p) : f (exists_decomposition L T e e' p) = exists_decomposition L T (f.mapMatrix e) (f.mapMatrix e') p := by
  rcases p with p | p <;> simp [exists_decomposition, mul_apply, poly_bounded_at, mulVec, dotProduct]
theorem bilinear_form_eval_invariance (a : parabolic_automorphism_structure L g) (i : g' * g = 1) (t : (g *ᵥ fun i => (T i : R)) = fun i => (T i : R)) :
    exists_decomposition L T (g * e) (e' * g') = exists_decomposition L T e e' := by
  have t' : (g' *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
    conv_lhs => rw [← t, mulVec_mulVec, i, one_mulVec]
  rw [exists_decomposition, exists_decomposition, mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (e' * g'), ← admissibility_via_column_maps.1 a, ← Matrix.mul_assoc,
    Matrix.mul_assoc e' g', i, Matrix.mul_one, ← mulVec_mulVec, t']
theorem bilinear_form_eval_inverse_property (i : e * e' = 1) (i' : g * g' = 1) (h : exists_decomposition L T e e' = exists_decomposition L T g g') :
    parabolic_automorphism_structure L (g * e') ∧ ((g * e') *ᵥ fun i => (T i : R)) = fun i => (T i : R) := by
  have h1 : e' * poly_bounded_at L R * (e ⊗ₖ e) = g' * poly_bounded_at L R * (g ⊗ₖ g) := Matrix.ext fun p q => congrFun h (.inl (p, q))
  have h2 : (e' *ᵥ fun i => (T i : R)) = g' *ᵥ fun i => (T i : R) := funext fun p => congrFun h (.inr p)
  refine ⟨admissibility_via_column_maps.2 ?_, by rw [← mulVec_mulVec, h2, mulVec_mulVec, i', one_mulVec]⟩
  have h3 := congrArg (fun X => g * (X * (e' ⊗ₖ e'))) h1
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, i, one_kronecker_one, Matrix.mul_one] at h3
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, i', Matrix.one_mul]
theorem matrix_set_preserved_under_ring_hom (f : R →+* R') (h : parabolic_automorphism_structure L g) : parabolic_automorphism_structure L (f.mapMatrix g) := admissibility_via_column_maps.2 (by
  ext k p; simpa [mul_apply, poly_bounded_at] using congrArg f (congrFun (congrFun (admissibility_via_column_maps.1 h) k) p))
theorem is_eigenvector_pow (h : parabolic_automorphism_structure L g) (k : ℕ) : parabolic_automorphism_structure L (g ^ k) := by
  induction k with
  | zero => intro x; simp
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem fixed_vector_pow_mulVec {x : vec_2 n R} (h : g *ᵥ x = x) (k : ℕ) : g ^ k *ᵥ x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
theorem inv_pow' {Q : sq_matrix n R} (h : gᵀ * Q * g = Q) (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, transpose_mul, ← mul_assoc, mul_assoc gᵀ, mul_assoc gᵀ, ih, h]
end

theorem bounded_integer_matrix_span (X : sq_matrix n ℤ) {d : ℤ} (h : d ≠ 0) : ∃ E P P' R S : sq_matrix n ℤ, E = X * P + d • P' ∧ X = E * R ∧ d • 1 = E * S := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ (vec_2 n ℤ), ∀ x, x ∈ N ↔ ∃ a b, x = X *ᵥ a + d • b :=
    ⟨LinearMap.range (X.mulVecLin.coprod (d • LinearMap.id)), fun x =>
      ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e.symm.trans (by simp)⟩, fun ⟨a, b, e⟩ => ⟨(a, b), by simp [e]⟩⟩⟩
  have r : Module.finrank ℤ N = n := by
    refine le_antisymm (N.finrank_le.trans_eq (by simp)) (le_of_eq_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective
      (f := (d • (LinearMap.id : vec_2 n ℤ →ₗ[ℤ] vec_2 n ℤ)).codRestrict N fun x => (hN _).2 ⟨0, x, by simp⟩) fun x y e => ?_))
    exact smul_right_injective _ h (congrArg Subtype.val e)
  let b := Module.finBasisOfFinrankEq ℤ N r
  have k : ∀ Y : sq_matrix n ℤ, (∀ j, (fun i => Y i j) ∈ N) → ∃ R, Y = (of fun i j => (b j).1 i) * R := fun Y m =>
    ⟨of fun i j => b.repr ⟨_, m j⟩ i, Matrix.ext fun i j => by
      have := congrArg (LinearMap.proj i ∘ₗ N.subtype) (b.sum_repr ⟨_, m j⟩)
      rw [map_sum] at this
      exact this.symm.trans (Finset.sum_congr rfl fun k _ => mul_comm (b.repr ⟨_, m j⟩ k) ((b k).1 i))⟩
  obtain ⟨R, hR⟩ := k X fun j => (hN _).2 ⟨Pi.single j 1, 0, by ext i; simp⟩
  obtain ⟨S, hS⟩ := k (d • 1) fun j => (hN _).2 ⟨0, Pi.single j 1, by ext i; simp [one_apply, Pi.single_apply]⟩
  choose p p' hp using fun j => (hN _).1 (b j).2
  exact ⟨_, of fun i j => p j i, of fun i j => p' j i, R, S, Matrix.ext fun i j => congrFun (hp j) i, hR, hS⟩

variable (l) in
def representable_by_polynomial : Subring ℚ where
  carrier := {x | ∃ (j : ℕ) (z : ℤ), (l : ℚ) ^ j * x = z}
  mul_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', z * z', by push_cast; rw [← e, ← e']; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨j, z, e⟩ ⟨j', z', e'⟩
    exact ⟨j + j', l ^ j' * z + l ^ j * z', by push_cast; rw [← e, ← e']; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, z, e⟩
    exact ⟨j, -z, by push_cast; rw [← e]; ring⟩

def cartan_matrix_condition : Subring (ℕ → ℚ) where
  carrier := {f | ∃ C : ℝ, ∀ k, |(f k : ℝ)| ≤ C}
  mul_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C * C', fun k => by
      rw [Pi.mul_apply, Rat.cast_mul, abs_mul]; exact mul_le_mul (e k) (e' k) (abs_nonneg _) ((abs_nonneg _).trans (e k))⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨C, e⟩ ⟨C', e'⟩
    exact ⟨C + C', fun k => by rw [Pi.add_apply, Rat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (e k) (e' k))⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨C, e⟩
    exact ⟨C, by simpa using e⟩

abbrev le_pow_base_bound (K : Type) [Field K] [CharZero K] : sq_matrix n ℚ →+* sq_matrix n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem rat_cast_int_matrix_compat (A : sq_matrix n ℤ) : le_pow_base_bound K (integer_cast_bound_at_level ℚ A) = integer_cast_bound_at_level K A := by ext i j; simp
theorem map_q_matrix_smul (c : ℚ) (A : sq_matrix n ℚ) : le_pow_base_bound K (c • A) = (c : K) • le_pow_base_bound K A := by ext i j; simp
theorem rat_cast_matrix_transpose (A : sq_matrix n ℚ) : le_pow_base_bound K Aᵀ = (le_pow_base_bound K A)ᵀ := rfl
end

theorem property_C_monotone {G H : sq_matrix n ℝ} {c d : ℝ} {χ : Fin n → ℝ} (hc : 0 < c) (w : p_adic_condition c G χ) (d0 : d ≠ 0) (e : G * H = d • 1)
    (h1 : ∀ i, G i i ≠ 0 → 1 ≤ |G i i|) (h2 : ∀ i, H i i ≠ 0 → 1 ≤ |H i i|) (i : Fin n) :
    c ≤ χ i ∧ c * (c * G i i) ≤ |d| := by
  obtain ⟨-, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := w
  have k : ∀ (m : Fin n → ℝ) j, c * (χ j * m j ^ 2) ≤ m ⬝ᵥ G *ᵥ m := fun m j => le_trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => χ j * m j ^ 2) (fun j _ => mul_nonneg (w_of_EE_identity j).le (sq_nonneg _)) (Finset.mem_univ j))
    hc.le) (W_cubed_zero m)
  have a1 : c * χ i ≤ G i i := by simpa using k (Pi.single i 1) i
  have a2 := h1 i ((mul_pos hc (w_of_EE_identity i)).trans_le a1).ne'
  have a3 := w_of_WEx_identity i i
  have bound_iterated : (G *ᵥ fun j => H j i) = fun j => (d • (1 : sq_matrix n ℝ)) j i := funext fun j => congrFun (congrFun e j) i
  have k_leq_R_bound : ∀ j, c * (χ j * H j i ^ 2) ≤ H i i * d := fun j => by
    have := k (fun j => H j i) j
    rw [bound_iterated] at this
    simpa [dotProduct, one_apply] using this
  have card_le_two_pow_T : H i i ≠ 0 := fun z => d0 (by
    have : (fun j => H j i) = 0 := funext fun j => by
      have := k_leq_R_bound j
      rw [z, zero_mul, ← mul_assoc] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (nonpos_of_mul_nonpos_right this (mul_pos hc (w_of_EE_identity j))) (sq_nonneg _))
    rw [this, mulVec_zero] at bound_iterated
    simpa using (congrFun bound_iterated i).symm)
  have block_matrix_assembly := h2 i card_le_two_pow_T
  have le_two_pow_T : c * χ i * |H i i| ^ 2 ≤ |d| * |H i i| ^ 2 := by
    have := (k_leq_R_bound i).trans (le_abs_self _)
    rw [abs_mul, ← sq_abs] at this
    nlinarith [mul_le_mul_of_nonneg_left block_matrix_assembly (mul_nonneg (abs_nonneg d) (abs_nonneg (H i i)))]
  have poly_struct_invariance := le_of_mul_le_mul_right le_two_pow_T (by positivity)
  refine ⟨by nlinarith, le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ a3) hc.le) poly_struct_invariance⟩
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hc.le

variable [Fact l.Prime]

theorem l_integral_norm_one_is_integer {x : ℚ} (h : x ∈ representable_by_polynomial l) (d : ‖(x : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, x = z := by
  obtain ⟨j, z, e⟩ := h
  have e1 : (z : ℚ_[l]) = (l : ℚ_[l]) ^ j * x := by exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[l]) e.symm
  obtain ⟨w, rfl⟩ := dvd_map (l := l) (z := z) (j := j) (by
    rw [e1, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) d)
  refine ⟨w, mul_left_cancel₀ (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) ?_⟩
  rw [e]; push_cast; rfl

theorem matrix_norm_one_iff_subring {A : sq_matrix n ℚ_[l]} : ‖A‖ ≤ 1 ↔ monotone_predicate_le (PadicInt.subring l) A := nat_le_pow_T zero_le_one
theorem nz (A : sq_matrix n ℤ) : ‖integer_cast_bound_at_level ℚ_[l] A‖ ≤ 1 := matrix_norm_one_iff_subring.2 (monotone_predicate_le.int A)
theorem lam_ge_1 {A : sq_matrix n ℚ} (h : monotone_predicate_le (representable_by_polynomial l) A) (d : ‖le_pow_base_bound ℚ_[l] A‖ ≤ 1) (i : Fin n) (z : le_pow_base_bound ℝ A i i ≠ 0) : 1 ≤ |le_pow_base_bound ℝ A i i| := by
  obtain ⟨w, e⟩ := l_integral_norm_one_is_integer (h i i) (matrix_norm_one_iff_subring.1 d i i)
  have : le_pow_base_bound ℝ A i i = w := by simp [e]
  rw [this] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

structure period_domain_seminorm_axiom_bundle (g g' : sq_matrix n ℚ_[l]) (e e' : sq_matrix n ℚ) : Prop where
  inv : e * e' = 1
  s : monotone_predicate_le (representable_by_polynomial l) e
  s' : monotone_predicate_le (representable_by_polynomial l) e'
  b : ‖g' * le_pow_base_bound ℚ_[l] e‖ ≤ 1
  b' : ‖le_pow_base_bound ℚ_[l] e' * g‖ ≤ 1

theorem energy_vector {g g' : sq_matrix n ℚ_[l]} (i : g' * g = 1) : ∃ e e', period_domain_seminorm_axiom_bundle g g' e e' := by
  obtain ⟨m, h1, h2⟩ := ((reversed_projection (l := l) ‖g‖ one_pos).and (reversed_projection (l := l) ‖g'‖ one_pos)).exists
  rw [← norm_pow, ← norm_smul] at h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℚ_[l], t = (l : ℚ_[l]) ^ m := ⟨_, rfl⟩
  have t0 : t ≠ 0 := ht ▸ pow_ne_zero m p_adic_prime_nonzero
  have q0 : (l : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have top_level_sigma_equals_base : 0 < ‖t * t‖ := norm_pos_iff.2 (mul_ne_zero t0 t0)
  rw [← ht] at h1 h2
  have ap : ∀ i j, ∃ z : ℤ, ‖(z : ℚ_[l]) - (t • g) i j‖ ≤ ‖t * t‖ := fun i j => by
    obtain ⟨z, hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, matrix_norm_one_iff_subring.1 h1.le i j⟩ : ℤ_[l]) top_level_sigma_equals_base
    refine ⟨z, ?_⟩
    have hz' : dist ((t • g) i j) ((z : ℤ_[l]) : ℚ_[l]) < ‖t * t‖ := hz
    rw [dist_comm, dist_eq_norm, PadicInt.coe_intCast] at hz'
    exact hz'.le
  choose X hX using ap
  obtain ⟨E, P, P', R, S, e1, e2, g_inverse_lipschitz⟩ := bounded_integer_matrix_span (of X) (d := l ^ m * l ^ m) (by exact_mod_cast mul_ne_zero q0 q0)
  obtain ⟨Y, one_le_y_x, y2⟩ : ∃ Y : sq_matrix n ℚ_[l], ‖Y‖ ≤ 1 ∧ integer_cast_bound_at_level ℚ_[l] (of X) = t • g + (t * t) • Y :=
    ⟨(t * t)⁻¹ • (integer_cast_bound_at_level ℚ_[l] (of X) - t • g), by
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ top_level_sigma_equals_base, mul_one]
      exact (nat_le_pow_T top_level_sigma_equals_base.le).2 hX, by rw [smul_inv_smul₀ (mul_ne_zero t0 t0), add_sub_cancel]⟩
  have inv_apply_2 : (((l : ℚ) ^ m)⁻¹ • integer_cast_bound_at_level ℚ E) * (((l : ℚ) ^ m)⁻¹ • integer_cast_bound_at_level ℚ S) = 1 := by
    rw [smul_mul_smul_comm, ← map_mul, ← g_inverse_lipschitz, int_matrix_to_R_smul, map_one, smul_smul]
    push_cast
    rw [← mul_inv, inv_mul_cancel₀ (mul_ne_zero q0 q0), one_smul]
  have c : ∀ A : sq_matrix n ℤ, le_pow_base_bound ℚ_[l] (((l : ℚ) ^ m)⁻¹ • integer_cast_bound_at_level ℚ A) = t⁻¹ • integer_cast_bound_at_level ℚ_[l] A := fun A => by
    rw [map_q_matrix_smul, rat_cast_int_matrix_compat, ht]; push_cast; rfl
  have mm : ((l : ℚ) ^ m)⁻¹ ∈ representable_by_polynomial l := ⟨m, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩
  have i_component_plus := congrArg (le_pow_base_bound ℚ_[l]) (mul_eq_one_comm.1 inv_apply_2)
  rw [map_mul, c, c, map_one] at i_component_plus
  have f1 := congrArg (integer_cast_bound_at_level ℚ_[l]) e1
  have f2 := congrArg (integer_cast_bound_at_level ℚ_[l]) e2
  rw [map_add, map_mul, int_matrix_to_R_smul, y2] at f1
  rw [map_mul, y2] at f2
  push_cast at f1
  rw [← ht] at f1
  refine ⟨_, _, inv_apply_2, (monotone_predicate_le.int E).smul mm, (monotone_predicate_le.int S).smul mm, ?_, ?_⟩
  · have : g' * (t⁻¹ • integer_cast_bound_at_level ℚ_[l] E) = integer_cast_bound_at_level ℚ_[l] P + (t • g') * (Y * integer_cast_bound_at_level ℚ_[l] P + integer_cast_bound_at_level ℚ_[l] P') := by
      rw [f1]
      simp only [mul_add, add_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, i, one_mul,
        inv_mul_cancel₀ t0, one_smul, add_assoc]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((coordinate_cell h2.le _).trans ((norm_add_le_max _ _).trans
      (max_le ((coordinate_cell one_le_y_x _).trans (nz _)) (nz _)))))
  · have : (t⁻¹ • integer_cast_bound_at_level ℚ_[l] S) * g = integer_cast_bound_at_level ℚ_[l] R + -(integer_cast_bound_at_level ℚ_[l] S * Y) := by
      have l_fixes_vector_c := congrArg (fun A => (t⁻¹ • integer_cast_bound_at_level ℚ_[l] S) * (t⁻¹ • A)) f2
      simp only [← smul_mul_assoc t⁻¹ (integer_cast_bound_at_level ℚ_[l] E), ← mul_assoc, i_component_plus, one_mul] at l_fixes_vector_c
      rw [← l_fixes_vector_c]
      simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, one_mul, inv_mul_cancel₀ t0,
        mul_inv_cancel₀ t0, one_smul, add_neg_cancel_right]
    rw [c, this]
    exact (norm_add_le_max _ _).trans (max_le (nz _) ((norm_neg _).trans_le ((coordinate_cell (nz _) _).trans one_le_y_x)))

def integral_extension_automorphism (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), p_adic_condition c ((int_matrix_to_real_matrix_quadratic_form_bounds P.1)ᵀ * Q * int_matrix_to_real_matrix_quadratic_form_bounds P.1) χ

theorem truncated_composition_in_kernel (mk : integral_extension_automorphism n) {Q : sq_matrix n ℤ} (hQ : (integer_cast_bound_at_level ℝ Q).PosDef) : ∃ C : ℝ, ∀ g g' : sq_matrix n ℚ_[l], g' * g = 1 →
    gᵀ * integer_cast_bound_at_level ℚ_[l] Q * g = integer_cast_bound_at_level ℚ_[l] Q → ∃ e e', period_domain_seminorm_axiom_bundle g g' e e' ∧ ∀ i j, |(e i j : ℝ)| ≤ C ∧ |(e' i j : ℝ)| ≤ C := by
  obtain ⟨c, hc, H⟩ := mk
  obtain ⟨c₀, h0, H0⟩ := matrix_quadratic_form_bounds.torus_fourier_theta_series.posdef_matrix_lower_bound_torus_fourier_theta_series hQ
  have d0 : Q.det ≠ 0 := fun z => hQ.det_pos.ne' (by rw [← RingHom.map_det, z, map_zero])
  have transition_matrix_e7_padic_matrix_and_dense_action : ∀ (K : Type) [Field K], integer_cast_bound_at_level K Q * integer_cast_bound_at_level K Q.adjugate = (Q.det : K) • 1 := fun K _ => by
    rw [← map_mul, mul_adjugate, int_matrix_to_R_smul, map_one]
  refine ⟨|(Q.det : ℝ)| / (c * c * c₀) + (∑ j, |integer_cast_bound_at_level ℝ Q j j|) / (c * c) + 1, fun g g' i q => ?_⟩
  obtain ⟨e, e', F, χ, w⟩ : ∃ e e', period_domain_seminorm_axiom_bundle g g' e e' ∧ ∃ χ, p_adic_condition c ((le_pow_base_bound ℝ e)ᵀ * integer_cast_bound_at_level ℝ Q * le_pow_base_bound ℝ e) χ := by
    obtain ⟨e, e', F⟩ := energy_vector i
    have inv_apply_2 : le_pow_base_bound ℝ e' * le_pow_base_bound ℝ e = 1 := by rw [← map_mul, mul_eq_one_comm.1 F.inv, map_one]
    obtain ⟨P, χ, w⟩ := H ((le_pow_base_bound ℝ e)ᵀ * integer_cast_bound_at_level ℝ Q * le_pow_base_bound ℝ e) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.conjTranspose_mul_mul_same (B := le_pow_base_bound ℝ e)
        fun x y h => by simpa only [mulVec_mulVec, inv_apply_2, one_mulVec] using congrArg (le_pow_base_bound ℝ e' *ᵥ ·) h)
    refine ⟨e * integer_cast_bound_at_level ℚ P.1, integer_cast_bound_at_level ℚ P⁻¹.1 * e', ⟨?_, F.s.mul (monotone_predicate_le.int _), (monotone_predicate_le.int _).mul F.s', ?_, ?_⟩, χ, ?_⟩
    · rw [mul_assoc, ← mul_assoc (integer_cast_bound_at_level ℚ P.1), ← map_mul, P.mul_inv, map_one, one_mul, F.inv]
    · rw [map_mul, ← mul_assoc, rat_cast_int_matrix_compat]; exact (fiber_norm_scaling (nz _) _).trans F.b
    · rw [map_mul, mul_assoc, rat_cast_int_matrix_compat]; exact (coordinate_cell (nz _) _).trans F.b'
    · rw [map_mul, rat_cast_int_matrix_compat, transpose_mul]
      simp only [mul_assoc] at w ⊢
      exact w
  refine ⟨e, e', F, fun a b => ?_⟩
  have i' := mul_eq_one_comm.1 i
  have inv_apply_2 : ∀ (K : Type) [Field K] [CharZero K], le_pow_base_bound K e * le_pow_base_bound K e' = 1 := fun K _ _ => by rw [← map_mul, F.inv, map_one]
  have transformed_cubic : ∀ (K : Type) [Field K] (u u' : sq_matrix n K), u * u' = 1 →
      uᵀ * integer_cast_bound_at_level K Q * u * (u' * integer_cast_bound_at_level K Q.adjugate * u'ᵀ) = (Q.det : K) • 1 := fun K _ u u' z => by
    rw [mul_assoc, mul_assoc u', ← mul_assoc u, z, one_mul, mul_assoc, ← mul_assoc (integer_cast_bound_at_level K Q), transition_matrix_e7_padic_matrix_and_dense_action, smul_mul_assoc, one_mul,
      mul_smul_comm, ← transpose_mul, mul_eq_one_comm.1 z, transpose_one]
  have u1 : (le_pow_base_bound ℚ_[l] e)ᵀ * integer_cast_bound_at_level ℚ_[l] Q * le_pow_base_bound ℚ_[l] e = (g' * le_pow_base_bound ℚ_[l] e)ᵀ * integer_cast_bound_at_level ℚ_[l] Q * (g' * le_pow_base_bound ℚ_[l] e) := by
    conv_rhs => rw [← q]
    rw [← mul_assoc (g' * _)ᵀ, ← mul_assoc (g' * _)ᵀ, ← transpose_mul, ← mul_assoc g, i', one_mul, mul_assoc _ g, ← mul_assoc g,
      i', one_mul]
  have double_submodule_via_product : le_pow_base_bound ℚ_[l] e' * integer_cast_bound_at_level ℚ_[l] Q.adjugate * (le_pow_base_bound ℚ_[l] e')ᵀ =
      (le_pow_base_bound ℚ_[l] e' * g) * integer_cast_bound_at_level ℚ_[l] Q.adjugate * (le_pow_base_bound ℚ_[l] e' * g)ᵀ := by
    have integer_matrix_one := transformed_cubic _ _ _ (inv_apply_2 ℚ_[l])
    have total_scale := transformed_cubic _ (g' * le_pow_base_bound ℚ_[l] e) (le_pow_base_bound ℚ_[l] e' * g) (by rw [mul_assoc, ← mul_assoc (le_pow_base_bound _ e), inv_apply_2, one_mul, i])
    rw [← u1, ← integer_matrix_one] at total_scale
    have power_p_minus_one_in_closure := congrArg (((Q.det : ℚ_[l]))⁻¹ • ·) integer_matrix_one
    simp only [← mul_smul_comm, inv_smul_smul₀ (show (Q.det : ℚ_[l]) ≠ 0 from Int.cast_ne_zero.2 d0)] at power_p_minus_one_in_closure
    exact ((IsUnit.of_mul_eq_one _ power_p_minus_one_in_closure).mul_left_cancel total_scale).symm
  have B := property_C_monotone hc w (Int.cast_ne_zero.2 d0) (transformed_cubic ℝ _ _ (inv_apply_2 ℝ))
    (by simpa only [map_mul, rat_cast_matrix_transpose, rat_cast_int_matrix_compat] using lam_ge_1 ((F.s.transpose_2.mul (B := integer_cast_bound_at_level ℚ Q) (monotone_predicate_le.int Q)).mul F.s) (by
      rw [map_mul, map_mul, rat_cast_matrix_transpose, rat_cast_int_matrix_compat, u1]; exact matrix_norm_one_iff_subring.2 (((matrix_norm_one_iff_subring.1 F.b).transpose_2.mul (matrix_norm_one_iff_subring.1 (nz Q))).mul (matrix_norm_one_iff_subring.1 F.b))))
    (by simpa only [map_mul, rat_cast_matrix_transpose, rat_cast_int_matrix_compat] using lam_ge_1 ((F.s'.mul (B := integer_cast_bound_at_level ℚ Q.adjugate) (monotone_predicate_le.int _)).mul F.s'.transpose_2) (by
      rw [map_mul, map_mul, rat_cast_matrix_transpose, rat_cast_int_matrix_compat, double_submodule_via_product]; exact matrix_norm_one_iff_subring.2 (((matrix_norm_one_iff_subring.1 F.b').mul (matrix_norm_one_iff_subring.1 (nz _))).mul (matrix_norm_one_iff_subring.1 F.b').transpose_2)))
  have dg : ∀ (u G : sq_matrix n ℝ) j, ((fun i => u i j) ⬝ᵥ G *ᵥ fun i => u i j) = (uᵀ * G * u) j j := fun u G j => by
    rw [mul_assoc]; rfl
  have sq : ∀ x : ℝ, |x| ≤ x ^ 2 + 1 := fun x => by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
  have p1 : 0 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by positivity
  have p2 : 0 ≤ (∑ j, |integer_cast_bound_at_level ℝ Q j j|) / (c * c) := by positivity
  constructor
  · have v1 := H0 fun i => le_pow_base_bound ℝ e i b
    rw [dg] at v1
    have v2 : c₀ * (e a b : ℝ) ^ 2 ≤ c₀ * ∑ i, le_pow_base_bound ℝ e i b ^ 2 := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => le_pow_base_bound ℝ e i b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h0.le
    have v3 : (e a b : ℝ) ^ 2 ≤ |(Q.det : ℝ)| / (c * c * c₀) := by
      rw [le_div_iff₀ (by positivity)]
      have := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (v2.trans v1) hc.le) hc.le).trans (B b).2
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e a b)]
  · have v1 := w.2.2.2 fun i => le_pow_base_bound ℝ e' i b
    rw [dg, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, inv_apply_2, transpose_one, mul_one, one_mul] at v1
    have v2 : c * (e' a b : ℝ) ^ 2 ≤ ∑ i, χ i * le_pow_base_bound ℝ e' i b ^ 2 := (mul_le_mul_of_nonneg_right (B a).1 (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i => χ i * le_pow_base_bound ℝ e' i b ^ 2) (fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))
        (Finset.mem_univ a))
    have v3 : (e' a b : ℝ) ^ 2 ≤ (∑ j, |integer_cast_bound_at_level ℝ Q j j|) / (c * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := (((mul_le_mul_of_nonneg_left v2 hc.le).trans v1).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |integer_cast_bound_at_level ℝ Q j j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
      exact le_of_eq_of_le (by ring) this
    linarith [sq (e' a b)]

theorem index_type_constructor (mk : integral_extension_automorphism n) {Q : sq_matrix n ℤ} (hQ : (integer_cast_bound_at_level ℝ Q).PosDef) (T : vec_2 n ℤ) {s s' : sq_matrix n ℚ_[l]} (i : s' * s = 1) (a : parabolic_automorphism_structure L s)
    (t : (s *ᵥ fun i => (T i : ℚ_[l])) = fun i => (T i : ℚ_[l])) (q : sᵀ * integer_cast_bound_at_level ℚ_[l] Q * s = integer_cast_bound_at_level ℚ_[l] Q) {ε : ℝ} (h : 0 < ε) :
    ∃ (τ τ' : sq_matrix n ℚ) (k j : ℕ) (w : sq_matrix n ℚ_[l]), 0 < j ∧ τ * τ' = 1 ∧ monotone_predicate_le (representable_by_polynomial l) τ ∧ monotone_predicate_le (representable_by_polynomial l) τ' ∧ parabolic_automorphism_structure L τ ∧
      ((τ *ᵥ fun i => (T i : ℚ)) = fun i => (T i : ℚ)) ∧ ‖w - 1‖ < ε ∧ w = s' ^ (k + j) * le_pow_base_bound ℚ_[l] τ * s ^ k := by
  obtain ⟨C, H⟩ := truncated_composition_in_kernel (l := l) mk hQ
  have integrable_fderiv_smul : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' F b using fun k : ℕ => H _ _ (integrable_fderiv_smul k) (inv_pow' q k)
  obtain ⟨X, -, φ, monomial_to_poly, tt⟩ := (isCompact_closedBall (0 : sq_matrix n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * le_pow_base_bound ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (F k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using bilinear_form_eval_in_subring (L := L) (T := T) (S := cartan_matrix_condition) (e := of fun i j k => e k i j) (e' := of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, exists_decomposition L T (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := l_integral_norm_one_is_integer (bilinear_form_eval_in_subring (L := L) (T := T) (F k).s (F k).s' p) (by
      have m := bilinear_form_eval_in_subring (L := L) (T := T) (matrix_norm_one_iff_subring.1 (F k).b) (matrix_norm_one_iff_subring.1 (F k).b') p
      rw [← bilinear_form_eval_invariance (is_eigenvector_pow a k) (integrable_fderiv_smul k) (fixed_vector_pow_mulVec t k), ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (integrable_fderiv_smul k), one_mul,
        mul_one, ← bilinear_form_eval_ring_hom_commutes] at m
      exact m)
    have v := hB p k
    rw [show exists_decomposition L T (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = exists_decomposition L T (e k) (e' k) p from
      bilinear_form_eval_ring_hom_commutes (Pi.evalRingHom (fun _ : ℕ => ℚ) k) p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => exists_decomposition L T (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (monomial_to_poly (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  obtain ⟨a1, a2⟩ := bilinear_form_eval_inverse_property (F k).inv (F k').inv eq
  refine ⟨e k' * e' k, e k * e' k', k, j + 1, _, j.succ_pos, ?_, (F k').s.mul (F k).s', (F k).s.mul (F k').s', a1, a2, ?_, rfl⟩
  · rw [mul_assoc, ← mul_assoc (e' k), mul_eq_one_comm.1 (F k).inv, one_mul, (F k').inv]
  · refine lt_of_eq_of_lt ?_ ((fiber_norm_scaling (F k).b' _).trans_lt d)
    rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (le_pow_base_bound _ (e k)), ← map_mul, (F k).inv, map_one, one_mul, integrable_fderiv_smul, ← add_assoc, ← hj,
      map_mul]
    simp only [mul_assoc]

end almost_complex_lattice_automorphic.E.p_adic_complete_regular
