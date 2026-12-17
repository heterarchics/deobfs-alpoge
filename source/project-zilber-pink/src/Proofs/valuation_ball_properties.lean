import Mathlib
import Proofs.nonarchimedean_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
section section_start_40
variable {K : Type} [Field K] (v : Val K)

theorem nat_valuation_le_one_weight_decomposition_proximity_2 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.le_add_dup _ _).trans (max_le ih (by simp))

theorem int_valuation_le_one_weight_decomposition_proximity_2 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using nat_valuation_le_one_weight_decomposition_proximity_2 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast nat_valuation_le_one_weight_decomposition_proximity_2 v (k + 1)

variable {n : ℕ} (L : structure_alt_jac n)

theorem det_valuation_le_one_weight_decomposition_proximity_2 : v.ν (transpose_relation L K).det ≤ 1 := by
  have e : (transpose_relation L K).det = (((transpose_relation L ℤ).det : ℤ) : K) := (Int.cast_det (transpose_relation L ℤ)).symm
  rw [e]; exact int_valuation_le_one_weight_decomposition_proximity_2 v _

theorem factorial_valuation_bound {c : ℕ} {b : ℝ} (ok : base_change_data L v c b) : 1 ≤ b ∧ ∀ k : ℕ, k ≤ 2 * c → 1 ≤ b * v.ν (k.factorial : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := det_valuation_le_one_weight_decomposition_proximity_2 v L
  have f := nat_valuation_le_one_weight_decomposition_proximity_2 v (2 * c).factorial
  have a0 := v.ν.nonneg (transpose_relation L K).det
  have f_i_nonzero := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg f_i_nonzero a0]
  refine ⟨?_, fun k hk => ?_⟩
  · nlinarith [mul_le_mul f a a0 zero_le_one]
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have e : ((2 * c).factorial : K) = (k.factorial : K) * (q : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hq
    have hle : v.ν ((2 * c).factorial : K) ≤ v.ν (k.factorial : K) := by
      rw [e, map_mul]
      exact (mul_le_mul_of_nonneg_left (nat_valuation_le_one_weight_decomposition_proximity_2 v q) (v.ν.nonneg _)).trans (mul_one _).le
    nlinarith [mul_le_mul_of_nonneg_right hle a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (k.factorial : K))]

theorem ad_mem_ball_of_mem_ball {r : ℝ} {x : vec_2 n K} (height_zero_real : 0 ≤ r) (hx : OpSubgroupStructure v r x) : lifting_condition_integrality_embedding_bounded v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact sum_bounded_by _ height_zero_real fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (int_valuation_le_one_weight_decomposition_proximity_2 v _) (v.ν.nonneg _) height_zero_real).trans (mul_one r).le

variable {v} in
theorem ball_mono_weight_decomposition_proximity {r s : ℝ} {A : sq_matrix n K} (a : lifting_condition_integrality_embedding_bounded v r A) (h : r ≤ s) : lifting_condition_integrality_embedding_bounded v s A := fun p q => (a p q).trans h

variable {v} in
theorem ball_pow {r : ℝ} (height_zero_real : 0 ≤ r) {A : sq_matrix n K} (a : lifting_condition_integrality_embedding_bounded v r A) (k : ℕ) : lifting_condition_integrality_embedding_bounded v (r ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using (identity_matrix_degree_zero : lifting_condition_integrality_embedding_bounded v 1 (1 : sq_matrix n K))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul a (pow_nonneg height_zero_real _) height_zero_real

variable [CharZero K]

variable {v} in
theorem ball_smul_rational {s t : ℝ} {q : ℚ} (hq : v.ν (q : K) ≤ s) (s0 : 0 ≤ s) {A : sq_matrix n K} (a : lifting_condition_integrality_embedding_bounded v t A) :
    lifting_condition_integrality_embedding_bounded v (s * t) (q • A) := fun p p' => by
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  exact mul_le_mul hq (a p p') (v.ν.nonneg _) s0

theorem nilpotent_pow_dim_eq_zero {A : sq_matrix n K} (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at this

theorem commute_nilpotent_exp {A w : sq_matrix n K} (hA : IsNilpotent A) (hc : Commute w A) : Commute w (IsNilpotent.exp A) := by
  rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hA)]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

end section_start_40

section section_start_2
variable {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K]

def lie_algebra_carrier_weight_decomposition_proximity {n : ℕ} (_ : structure_alt_jac n) (K : Type) : Type := vec_2 n K

instance lie_algebra_add_comm_group : AddCommGroup (lie_algebra_carrier_weight_decomposition_proximity L K) := inferInstanceAs (AddCommGroup (vec_2 n K))

instance lie_algebra_lie_ring : LieRing (lie_algebra_carrier_weight_decomposition_proximity L K) :=
  { (inferInstance : AddCommGroup (lie_algebra_carrier_weight_decomposition_proximity L K)) with
    bracket := fun x y => (ad L K x *ᵥ y : vec_2 n K)
    add_lie := fun x y z => (congrArg (· *ᵥ (id z : vec_2 n K)) (almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants (L := L) (id x : vec_2 n K) (id y))).trans
      (add_mulVec _ _ _)
    lie_add := fun x y z => mulVec_add (ad L K x) (id y : vec_2 n K) (id z)
    lie_self := fun x => almost_complex_lattice_automorphic.L.ad_self_zero (L := L) x
    leibniz_lie := fun x y z => almost_complex_lattice_automorphic.L.twisted_discriminant (L := L) x y z }

instance lie_algebra_module_K : Module K (lie_algebra_carrier_weight_decomposition_proximity L K) := inferInstanceAs (Module K (vec_2 n K))
instance lie_algebra_lie_algebra : LieAlgebra K (lie_algebra_carrier_weight_decomposition_proximity L K) where
  lie_smul := fun t x y => Matrix.mulVec_smul (ad L K x) t (id y : vec_2 n K)
instance lie_algebra_module_Q : Module ℚ (lie_algebra_carrier_weight_decomposition_proximity L K) := inferInstanceAs (Module ℚ (vec_2 n K))

variable {L K}

theorem exp_ad_mem_group {y : vec_2 n K} (hy : IsNilpotent (ad L K y)) : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (IsNilpotent.exp (ad L K y)) := by
  let D := LieDerivation.ad K (lie_algebra_carrier_weight_decomposition_proximity L K) (y : lie_algebra_carrier_weight_decomposition_proximity L K)
  have e : ∀ z : vec_2 n K, (D : Module.End K (lie_algebra_carrier_weight_decomposition_proximity L K)) z = ad L K y *ᵥ z := fun z => by
    first
    | exact (LieDerivation.ad_apply_apply K (lie_algebra_carrier_weight_decomposition_proximity L K) y z).trans rfl
    | (rw [LieDerivation.coeFn_coe]; exact (LieDerivation.ad_apply_apply K (lie_algebra_carrier_weight_decomposition_proximity L K) y z).trans rfl)
    | (simp only [D, LieDerivation.coeFn_coe, LieDerivation.ad_apply_apply]; rfl)
  have hp : ∀ (k : ℕ) (z : vec_2 n K), ((D : Module.End K (lie_algebra_carrier_weight_decomposition_proximity L K)) ^ k) z = (ad L K y ^ k) *ᵥ z := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ k ih => intro z; rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; exact e _
  have hD : IsNilpotent (D : Module.End K (lie_algebra_carrier_weight_decomposition_proximity L K)) := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, LinearMap.ext fun (z : vec_2 n K) => (hp k z).trans (by rw [hk, zero_mulVec]; rfl)⟩
  have hk := nilpotent_pow_dim_eq_zero hy
  have exp_nilpotent_intertiner : ∀ z : vec_2 n K, (IsNilpotent.exp (D : Module.End K (lie_algebra_carrier_weight_decomposition_proximity L K))) z = IsNilpotent.exp (ad L K y) *ᵥ z := by
    intro z
    have mul_ineq : (D : Module.End K (lie_algebra_carrier_weight_decomposition_proximity L K)) ^ n = 0 := LinearMap.ext fun (w : vec_2 n K) => (hp n w).trans (by rw [hk, zero_mulVec]; rfl)
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum mul_ineq, Matrix.sum_mulVec]
    refine (show ∀ (s : Finset ℕ) (F : ℕ → Module.End K (lie_algebra_carrier_weight_decomposition_proximity L K)), (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z from
      fun s F => by
        first
        | exact LinearMap.sum_apply s F z
        | simp only [LinearMap.coeFn_sum, Finset.sum_apply]) _ _ |>.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, ← hp i z]
    rfl
  intro x
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hx : ∀ w : vec_2 n K, (D.exp hD) w = IsNilpotent.exp (ad L K y) *ᵥ w := fun w =>
    (LieDerivation.exp_map_apply D hD w).trans (exp_nilpotent_intertiner w)
  have hl := (D.exp hD).map_lie (@id (lie_algebra_carrier_weight_decomposition_proximity L K) x) (@id (lie_algebra_carrier_weight_decomposition_proximity L K) (Pi.single j 1))
  exact (hx (⁅@id (lie_algebra_carrier_weight_decomposition_proximity L K) x, @id (lie_algebra_carrier_weight_decomposition_proximity L K) (Pi.single j 1)⁆ : lie_algebra_carrier_weight_decomposition_proximity L K)).symm.trans
    (hl.trans (congrArg₂ (fun p q : vec_2 n K => ad L K p *ᵥ q) (hx x) (hx (Pi.single j 1))))

end section_start_2


section section_name_5
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K]

def exp_ad_to_GL {y : vec_2 n K} (hy : IsNilpotent (ad L K y)) : GL (Fin n) K :=
  ⟨IsNilpotent.exp (ad L K y), IsNilpotent.exp (-ad L K y), IsNilpotent.exp_mul_exp_neg_self hy,
    IsNilpotent.exp_neg_mul_exp_self hy⟩

theorem exp_ad_mem_G {y : vec_2 n K} (hy : IsNilpotent (ad L K y)) {g : GL (Fin n) K}
    (hg : g.1 = IsNilpotent.exp (ad L K y)) : g ∈ G L K := by
  have hy' : IsNilpotent (ad L K (-y)) := by rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]; exact hy.neg
  have hinv : (g⁻¹ : GL (Fin n) K).1 = IsNilpotent.exp (ad L K (-y)) := by
    rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact IsNilpotent.exp_mul_exp_neg_self hy)
  refine Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩⟩
  · show almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g.1
    rw [hg]; exact exp_ad_mem_group hy
  · show almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (g⁻¹ : GL (Fin n) K).1
    rw [hinv]; exact exp_ad_mem_group hy'
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hg]; exact commute_nilpotent_exp hy (hw y)
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hinv]; exact commute_nilpotent_exp hy' (hw (-y))

def conjugation_ring_hom_weight_decomposition_proximity (k : GL (Fin n) K) : sq_matrix n K →+* sq_matrix n K where
  toFun M := k.1 * M * (k⁻¹ : GL (Fin n) K).1
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' M N := by
    show k.1 * (M * N) * (k⁻¹ : GL (Fin n) K).1 =
      (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1)
    rw [show (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1) =
      k.1 * M * ((k⁻¹ : GL (Fin n) K).1 * k.1) * N * (k⁻¹ : GL (Fin n) K).1 by simp only [mul_assoc],
      Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

end section_name_5

theorem unipotent_surjection_statement_holds : unipotent_surjection_statement := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨bound_iterated, hf⟩ := factorial_valuation_bound v L ok
  have index_three : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact exp_ad_mem_G hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have block_sign_matrix : ad L K (k.1 *ᵥ y) = conjugation_ring_hom_weight_decomposition_proximity k (ad L K y) := hk.ad_linear_expansion k.mul_inv y
    refine ⟨by rw [block_sign_matrix]; exact hn.map (conjugation_ring_hom_weight_decomposition_proximity k), ?_⟩
    rw [block_sign_matrix, ← IsNilpotent.map_exp hn (conjugation_ring_hom_weight_decomposition_proximity k), ← hg]
    rfl
  · intro y hy
    refine ⟨exp_ad_to_GL hy, ⟨hy, rfl⟩, ⟨by rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [almost_complex_lattice_automorphic.L.ad_negation_simultaneous_diagonalization_lie]
    intro r height_zero_real bool_flag_fin4 hr
    have hA := ad_mem_ball_of_mem_ball v L height_zero_real hr
    show lifting_condition_integrality_embedding_bounded v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (lifting_condition_integrality_embedding_bounded v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg index_three c) height_zero_real) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine ball_mono_weight_decomposition_proximity (ball_smul_rational hq index_three (ball_pow height_zero_real hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ height_zero_real bool_flag_fin4 i) index_three) height_zero_real
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ bound_iterated hi') height_zero_real

end almost_complex_lattice_automorphic.weight_decomposition_proximity
