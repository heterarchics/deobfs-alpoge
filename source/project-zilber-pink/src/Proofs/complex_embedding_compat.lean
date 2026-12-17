import Proofs.galois_ring_automorphism
import Proofs.orthogonality_matrix_construction
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Complex
variable {n m k : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m}

def integer_cast_bound_at_level (x : vec_2 n ℤ) : vec_2 n ℂ := fun i => x i
def le_pow_base_bound (x : vec_2 n ℚ) : vec_2 n ℂ := fun i => x i
def complex_exponential_at_rational (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℂ := M.map Int.cast
section
variable (σ : fixed_weight_structure) (M : Matrix (Fin m) (Fin n) ℤ)
theorem int_ad_mul_compat_complex (x y : vec_2 n ℤ) : integer_cast_bound_at_level (ad L ℤ x *ᵥ y) = B L (integer_cast_bound_at_level x) (integer_cast_bound_at_level y) := funext fun i => by
  simp only [integer_cast_bound_at_level, b_eq_ad_mul_vec, ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]
theorem rational_ad_mul_compat_complex (x y : vec_2 n ℚ) : le_pow_base_bound (ad L ℚ x *ᵥ y) = B L (le_pow_base_bound x) (le_pow_base_bound y) := funext fun i => by
  simp [le_pow_base_bound, b_eq_ad_mul_vec, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem int_matrix_mul_compat_complex (x : vec_2 n ℤ) : integer_cast_bound_at_level (M *ᵥ x) = complex_exponential_at_rational M *ᵥ integer_cast_bound_at_level x := funext fun i => by simp [integer_cast_bound_at_level, complex_exponential_at_rational, mulVec, dotProduct]
theorem mul_integral_extension_automorphism_4 (x : vec_2 n ℚ) : le_pow_base_bound (M.map Int.cast *ᵥ x) = complex_exponential_at_rational M *ᵥ le_pow_base_bound x := funext fun i => by simp [le_pow_base_bound, complex_exponential_at_rational, mulVec, dotProduct]
theorem int_matrix_mul_real_compat_complex (x : vec_2 n ℝ) : unit_conjugate (delta_to_real_matrix M *ᵥ x) = complex_exponential_at_rational M *ᵥ unit_conjugate x := funext fun i => by simp [unit_conjugate, delta_to_real_matrix, complex_exponential_at_rational, mulVec, dotProduct]
theorem sigma_fixes_embedded_integer_vector (x : vec_2 n ℤ) : S σ (integer_cast_bound_at_level x) = integer_cast_bound_at_level x := funext fun _ => map_intCast σ _
theorem conjugate_rational_is_id (x : vec_2 n ℚ) : S σ (le_pow_base_bound x) = le_pow_base_bound x := funext fun _ => map_ratCast σ _
theorem integer_matrix_commutes_with_conjugation (x : vec_2 n ℂ) : S σ (complex_exponential_at_rational M *ᵥ x) = complex_exponential_at_rational M *ᵥ S σ x :=
  (s_matrix_compat σ x _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_intCast σ _))
theorem fixes_standard_basis_polarization_weight_structure_2 (i : Fin n) : integer_cast_bound_at_level (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [integer_cast_bound_at_level, Pi.single_apply]
theorem one_integral_extension_automorphism (i : Fin n) : le_pow_base_bound (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  by_cases h : j = i <;> simp [le_pow_base_bound, Pi.single_apply, h]
theorem map_q_matrix_injective : Function.Injective (le_pow_base_bound (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem monotone_predicate_le.complex_exponential_at_rational {E : IntermediateField ℚ ℂ} {x : vec_2 n ℂ} (h : monotone_predicate_le E x) : monotone_predicate_le E (complex_exponential_at_rational M *ᵥ x) := fun i =>
  show ∑ j, (M i j : ℂ) * x j ∈ E from sum_mem fun j _ => mul_mem (intCast_mem E _) (h j)
theorem matrix_image_in_submodule {Θ : Matrix (Fin m) (Fin n) ℂ} {W : Submodule ℂ (vec_2 m ℂ)} (h : ∀ j, Θ *ᵥ Pi.single j 1 ∈ W) (x : vec_2 n ℂ) :
    Θ *ᵥ x ∈ W := by
  rw [pi_eq_sum_univ' x, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact W.smul_mem _ (h j)
end

theorem energy_vector {Λ : Submodule ℤ (vec_2 m ℂ)} (fg : Λ.FG) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (n : ℕ) (L : structure_alt_jac n) (Θ : Matrix (Fin m) (Fin n) ℂ), (Function.Injective fun x => Θ *ᵥ integer_cast_bound_at_level x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ integer_cast_bound_at_level x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 fg
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ Λ) := ⟨_, ⟨Module.finBasis ℤ Λ⟩⟩
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ integer_cast_bound_at_level x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, integer_cast_bound_at_level, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ integer_cast_bound_at_level x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ integer_cast_bound_at_level x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → sq_matrix n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * complex_exponential_at_rational (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have submatrix_2 : ∀ x : vec_2 n ℂ, Θ * ∑ i, x i • complex_exponential_at_rational (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : sq_matrix n ℤ, Θ * complex_exponential_at_rational M = Θ * complex_exponential_at_rational N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨n, ⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ integer_cast_bound_at_level (w i j) = Θ *ᵥ integer_cast_bound_at_level (-w j i) by
      rw [show integer_cast_bound_at_level (-w j i) = -integer_cast_bound_at_level (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, b_antisymmetric])) k
  · rw [show complex_exponential_at_rational (∑ k, c i k j • c k) = ∑ k, integer_cast_bound_at_level (w i j) k • complex_exponential_at_rational (c k) from Matrix.ext fun p q => by
      simp only [complex_exponential_at_rational, integer_cast_bound_at_level, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show complex_exponential_at_rational (c i * c j - c j * c i) = complex_exponential_at_rational (c i) * complex_exponential_at_rational (c j) - complex_exponential_at_rational (c j) * complex_exponential_at_rational (c i) from
      Matrix.ext fun p q => by simp [complex_exponential_at_rational, mul_apply], submatrix_2, hw, b_eq_ad_mul_vec, ad_antisymmetry_lie_algebra_adjoint_properties, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [b_eq_ad_mul_vec, b_eq_ad_mul_vec, mulVec_mulVec y, mulVec_mulVec y, ← submatrix_2]; rfl
theorem of_entries {Θ : Matrix (Fin m) (Fin n) ℂ} (ψ : vec_2 k ℂ →ₗ[ℂ] vec_2 m ℂ) (h : ∀ j, ∃ x, Θ *ᵥ integer_cast_bound_at_level x = ψ (Pi.single j 1)) :
    ∃ M : Matrix (Fin n) (Fin k) ℤ, ∀ x, Θ *ᵥ complex_exponential_at_rational M *ᵥ x = ψ x := by
  choose w hw using h
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := Θ.mulVecLin ∘ₗ (complex_exponential_at_rational _).mulVecLin) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, ← hw]
  exact congrArg (Θ *ᵥ ·) (mulVec_single_one _ j)

theorem galois_fixed_by_valuation_approximation (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {c : ℂ} (h : ∀ σ : fixed_weight_structure, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, choice_q_H_pi_bound⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (choice_q_H_pi_bound 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem den (q : vec_2 n ℚ) : ∃ (d : ℤ) (x : vec_2 n ℤ), d ≠ 0 ∧ cast_vec_int_to_rat x = (d : ℚ) • q ∧ integer_cast_bound_at_level x = (d : ℂ) • le_pow_base_bound q := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose x hx using h
  have : ∀ i, (x i : ℚ) = d * q i := fun i => (hx i).trans (zsmul_eq_mul _ _)
  exact ⟨d, x, nonZeroDivisors.ne_zero hd, funext this, funext fun i => show (x i : ℂ) = d * q i by exact_mod_cast this i⟩
theorem hensel_lemma_style (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {Θ : Matrix (Fin m) (Fin n) ℂ} (inj : Function.Injective fun x => Θ *ᵥ integer_cast_bound_at_level x) (v : vec_2 n ℂ)
    (h : ∀ σ, Θ *ᵥ S σ v = 0) : v = 0 := by
  classical
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  refine funext fun k => by_contra fun (d : v k ≠ 0) => ?_
  have a : ∀ ρ, S ρ ((v k)⁻¹ • v) - (v k)⁻¹ • v = 0 := fun ρ => by
    refine ih _ ?_ _ (fun σ => ?_) rfl
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i a => ?_).2 ⟨k, by simpa using d, fun z => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun z => (Finset.mem_filter.1 a).2
        (show ρ ((v k)⁻¹ * v i) - (v k)⁻¹ * v i = 0 by simp [z])⟩
    · exact (Finset.mem_filter.1 z).2 (show ρ ((v k)⁻¹ * v k) - (v k)⁻¹ * v k = 0 by simp [d])
    · simp only [map_sub, s_smul_compat, mulVec_sub, mulVec_smul, s_composition, h, smul_zero, sub_zero]
  choose q hq using fun i => galois_fixed_by_valuation_approximation a2 (c := ((v k)⁻¹ • v) i) fun ρ => congrFun (sub_eq_zero.1 (a ρ)) i
  obtain ⟨e, x, e0, -, hx⟩ := den q
  rw [show le_pow_base_bound q = (v k)⁻¹ • v from funext hq] at hx
  obtain rfl : x = 0 := inj (show Θ *ᵥ integer_cast_bound_at_level x = Θ *ᵥ integer_cast_bound_at_level 0 by
    rw [hx, mulVec_smul, mulVec_smul, show Θ *ᵥ v = 0 from h (.refl ℂ), show integer_cast_bound_at_level 0 = (0 : vec_2 n ℂ) from funext fun _ => Int.cast_zero]
    simp)
  simpa [integer_cast_bound_at_level, d, e0] using (congrFun hx k).symm

theorem trace_nonneg_from_posdef {Q A B : sq_matrix n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := q_selfadjoint_factorization h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * e * P - t * P' * B * P - Pᵀ * Aᵀ * P'ᵀ * i'
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    linear_combination (norm := noncomm_ring) P * e * P' - i * A * P * P' - A * i)
  rw [show A * B = A * P * (P' * B * P) * P' by linear_combination (norm := noncomm_ring) -(A * i * B * P * P') - A * B * i,
    trace_mul_comm, ← mul_assoc P', ← mul_assoc P', b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

variable {J : vec_2 n ℝ} {J' : vec_2 m ℝ} {ι : Type} (T : Finset ι)
theorem pull {R : ι → Matrix (Fin m) (Fin n) ℝ} (h : J' ∈ special_mu_set L') (hm : ∀ s x, R s * ad L ℝ x = ad L' ℝ (R s *ᵥ x) * R s)
    (hj : ∀ s, R s * ad L ℝ J = ad L' ℝ J' * R s) (inj : ∀ x, (∀ s ∈ T, R s *ᵥ x = 0) → x = 0)
    (exists_commute : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ special_mu_set L := by
  have e' : ∀ s (M : sq_matrix n ℝ), R s * (ad L ℝ J * M) = ad L' ℝ J' * (R s * M) := fun s M => by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  have etale_and_subring : ∀ s, R s * left_mult_conjugation L J = left_mult_conjugation L' J' * R s := fun s => by
    rw [left_mult_conjugation, left_mult_conjugation, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', hj, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have s0 := fun s => (posDef_simultaneous_diagonalization_lie h).posSemidef.conjTranspose_mul_mul_same (R s)
  have q : (∑ s ∈ T, (R s)ᴴ * almost_complex_lattice_automorphic.L.neg_j_times_tau L' J' * R s).PosDef := by
    refine .of_dotProduct_mulVec_pos (posSemidef_sum _ fun s _ => s0 s).1 fun v v0 => ?_
    obtain ⟨j, hj⟩ := not_forall.1 (mt (inj v) v0)
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨j, (Classical.not_imp.1 hj).1, ?_⟩
    have := (posDef_simultaneous_diagonalization_lie h).dotProduct_mulVec_pos (Classical.not_imp.1 hj).2
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (inj _ fun s _ => ?_), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pow_three, e', e', Matrix.mul_neg, hj, ← Matrix.neg_mul, ← h.1, pow_three,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_self]
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, ad_trace_form_symmetric, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, ad_transpose_anti_commute, mul_neg, ← mul_assoc, ad_transpose_anti_commute, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ad_trace_bilinear_form, neg_pos]
    refine trace_nonneg_from_posdef q ?_ (mt (exists_commute x) x0)
    change _ = -(_ * ad L ℝ (left_mult_conjugation L J *ᵥ x))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := left_mult_matrix_is_invertible h.1 (left_mult_conjugation L' J' *ᵥ R s *ᵥ x)
    rw [trace_norm_weight h] at t
    have u : (ad L' ℝ (R s *ᵥ x))ᵀ * almost_complex_lattice_automorphic.L.neg_j_times_tau L' J' = -(almost_complex_lattice_automorphic.L.neg_j_times_tau L' J' * ad L' ℝ (left_mult_conjugation L' J' *ᵥ R s *ᵥ x)) := by
      rw [almost_complex_lattice_automorphic.L.neg_j_times_tau, mul_neg, neg_mul, ← mul_assoc, ad_transpose_anti_commute, neg_mul, mul_assoc, mul_assoc, t]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ (R s), hm, mulVec_mulVec, etale_and_subring, ← mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hm, transpose_mul, Matrix.mul_assoc (R s)ᵀ, u, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem jordan_decomposition_complex_pullback {Θ : ι → Matrix (Fin m) (Fin n) ℂ} (h : J' ∈ special_mu_set L') (re : ∀ s i j, star (Θ s i j) = Θ s i j)
    (hm : ∀ s x y, Θ s *ᵥ B L x y = B L' (Θ s *ᵥ x) (Θ s *ᵥ y)) (hj : ∀ s y, Θ s *ᵥ B L (unit_conjugate J) y = B L' (unit_conjugate J') (Θ s *ᵥ y))
    (inj : ∀ x, (∀ s ∈ T, Θ s *ᵥ x = 0) → x = 0) (exists_commute : ∀ x, (∀ y, B L x y = 0) → x = 0) : J ∈ special_mu_set L := by
  have e : ∀ s x, unit_conjugate ((Θ s).map Complex.re *ᵥ x) = Θ s *ᵥ unit_conjugate x := fun s x =>
    (mat_vec_mul_commutes_real_embedding _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => conj_eq_iff_re.1 (re s i j)))
  exact pull T (R := fun s => (Θ s).map Complex.re) h
    (fun s x => ext_iff_mulVec.2 fun v => real_embed_injective (by simp only [← mulVec_mulVec, e, real_embed_preserves_ad, hm]))
    (fun s => ext_iff_mulVec.2 fun v => real_embed_injective (by simp only [← mulVec_mulVec, e, real_embed_preserves_ad, hj]))
    (fun x a => real_embed_injective (inj _ fun s b => (e s x).symm.trans (congrArg unit_conjugate (a s b)))) fun x a => real_embed_injective (exists_commute _ fun y => by
      rw [b_eq_ad_mul_vec, ad_complex_lifts_real, a, Matrix.map_zero _ ofReal_zero, zero_mulVec])

variable {W : Submodule ℂ (vec_2 n ℂ)} (h : J ∈ special_mu_set L) (a : ∀ w ∈ W, S matrix_conjugate w ∈ W) (b : ∀ w ∈ W, B L (unit_conjugate J) w ∈ W)
include h a b
open scoped ComplexOrder in
theorem Q_to_B : ∀ w ∈ W, (∀ x ∈ W, w ⬝ᵥ transpose_relation L ℂ *ᵥ x = 0) → w = 0 := fun w m z => by_contra fun d => by
  have p := ((one_over_E_positive h.2).dotProduct_mulVec_pos (s_nonzero_preservation (σ := matrix_conjugate) d)).ne'
  have e : (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(transpose_relation L ℂ * (1 + (2 : ℂ) • ad L ℂ (unit_conjugate J) ^ 2)) := by
    rw [complex_set_is_real_embedding, ad_complex_lifts_real, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = _
    simp only [map_neg, map_mul, map_add, map_pow, map_one]; rfl
  rw [show star (S matrix_conjugate w) = w from s_conj_involution w, e, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, ← b_eq_ad_mul_vec, ← b_eq_ad_mul_vec, z _ (add_mem (a w m) (W.smul_mem _ (b _ (b _ (a w m))))), neg_zero] at p
  exact p rfl
theorem c_vertex_element (s : Lie.Sub L W) {z : vec_2 n ℂ} (c : ∀ w ∈ W, B L z w ∈ W) : ∃ u ∈ W, ∀ w ∈ W, B L (z - u) w = 0 := by
  obtain ⟨u, u1, double_submodule_via_product⟩ := orthogonal_complement_projection W (Q_to_B h a b) z
  refine ⟨u, u1, fun w d => Q_to_B h a b _ (by rw [map_sub, LinearMap.sub_apply]; exact sub_mem (c w d) (s u u1 w d)) fun x e => ?_⟩
  rw [b_antisymmetric, neg_dotProduct, b_eq_ad_mul_vec, ad_skew_orthogonality, neg_neg]
  exact double_submodule_via_product _ (s w d x e)

end almost_complex_lattice_automorphic.LT.A
