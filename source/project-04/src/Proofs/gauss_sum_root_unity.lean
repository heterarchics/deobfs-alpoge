module
public import Proofs.weierstrass_galois_data
import Proofs.modular_construction_holds
import Proofs.qexp_galois_equivariance
import Proofs.additive_char_cyclotomic

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem zeta_is_primitive_root_mod_p : IsPrimitiveRoot (std_add_char_zmod p) p := by
  have house_pow_le_pow_house : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  show IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

private theorem ring_aut_sends_root_to_power (σ : ℂ ≃+* ℂ) :
    ∃ c : ZMod p, c ≠ 0 ∧ σ (std_add_char_zmod p) = std_add_char_zmod p ^ c.val := by
  have hζ : IsPrimitiveRoot (std_add_char_zmod p) p := zeta_is_primitive_root_mod_p
  have hξ : IsPrimitiveRoot (σ (std_add_char_zmod p)) p := hζ.map_of_injective σ.injective
  obtain ⟨i, hi, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  refine ⟨i, fun h0 => ?_, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h0
    obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h0 hi
    rw [pow_zero] at hk
    have h1 : std_add_char_zmod p = 1 := σ.injective (by rw [map_one]; exact hk.symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hk]

private theorem sl2z_det_mod_p (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem sl2Z_map_mul (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem sl2_zmodp_mulVec_preserves_nonzero (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (fatou_component : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply fatou_component
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, sl2z_det_mod_p, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private theorem diag_matrix_mulvec (c : ZMod p) (v : Fin 2 → ZMod p) :
    (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![c * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem scaled_first_coord_nonzero {c : ZMod p} (hc : c ≠ 0) {v : Fin 2 → ZMod p} (fatou_component : v ≠ 0) :
    ![c * v 0, v 1] ≠ 0 := by
  intro h
  apply fatou_component
  ext i
  fin_cases i
  · simpa [hc] using congrFun h 0
  · simpa using congrFun h 1

@[ext]
private structure projective_point_data (p : ℕ) where
  v : Fin 2 → ZMod p
  ne : v ≠ 0
  k : Fin 3

private instance projective_point_data.projective_point_data_finite : Finite (projective_point_data p) :=
  Finite.of_injective (fun a : projective_point_data p => (a.v, a.k)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact projective_point_data.ext h.1 h.2

private noncomputable instance projective_point_data.sl2zmodp_pair_mul_action : MulAction SL(2, ℤ) (projective_point_data p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v, sl2_zmodp_mulVec_preserves_nonzero g a.ne, a.k⟩
  one_smul a := by
    refine projective_point_data.ext ?_ rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.v = a.v
    simp
  mul_smul g h a := by
    refine projective_point_data.ext ?_ rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.v =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.v)
    rw [Matrix.mulVec_mulVec, sl2Z_map_mul]

private noncomputable def theta_function_value_definition (a : projective_point_data p) (τ : ℍ) : ℂ :=
  (power_of_twelve_p a.k p : ℂ) * scaled_weierstrass_triple a.k p a.v τ

private noncomputable def scaling_equiv_on_projective_data {c : ZMod p} (hc : c ≠ 0) : projective_point_data p ≃ projective_point_data p where
  toFun a := ⟨![c * a.v 0, a.v 1], scaled_first_coord_nonzero hc a.ne, a.k⟩
  invFun a := ⟨![c⁻¹ * a.v 0, a.v 1], scaled_first_coord_nonzero (inv_ne_zero hc) a.ne, a.k⟩
  left_inv a := projective_point_data.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl
  right_inv a := projective_point_data.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl

theorem galois_implies_matrix_relation_existence (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (h : σ (modular_j_invariant_ratio τ₁) = modular_j_invariant_ratio τ₂) :
    ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), conj_condition σ τ₁ τ₂ S := by
  classical
  obtain ⟨-, -, -, -, scaled_lambda_bound_2, -⟩ := j_invariant_six_properties_conjunction
  obtain ⟨-, h_intro_78, computable_expression, l_prime_exists, -⟩ := seven_theta_modular_properties_conjunction
  obtain ⟨c, hc0, hc⟩ := ring_aut_sends_root_to_power (p := p) σ
  let s : (⊤ : Subfield ℂ) →+* ℂ := σ.toRingHom.comp (⊤ : Subfield ℂ).subtype
  obtain ⟨h_sigma_ne_zero, h_derivation_in⟩ := cyclotomic_embedding_extends (p := p) ⊤ (fun _ _ => trivial) s
  choose β hβ h_final_2 using fun a : projective_point_data p => computable_expression a.k p a.v a.ne
  let β' : projective_point_data p → ℕ → cyclotomic_subring p := fun a n => ⟨β a n, hβ a n⟩
  have hf : ∀ a, qexp_weakly_holomorphic p p (theta_function_value_definition a) fun n => (β' a n : ℂ) := h_final_2
  have hinv : ∀ (g : SL(2, ℤ)) (a : projective_point_data p) τ, theta_function_value_definition (g • a) (g • τ) = theta_function_value_definition a τ := by
    intro g a τ
    change (power_of_twelve_p a.k p : ℂ) *
        scaled_weierstrass_triple a.k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v) (g • τ) = _
    rw [h_intro_78]
    rfl
  have hl : ∀ a n, h_sigma_ne_zero (β' a n) = β' (scaling_equiv_on_projective_data hc0 a) n := by
    intro a n
    apply Subtype.ext
    rw [← h_derivation_in _ (hβ a n)]
    exact l_prime_exists a.k p a.v c σ (β a) (β (scaling_equiv_on_projective_data hc0 a)) a.ne hc0 hc (h_final_2 a)
      (h_final_2 (scaling_equiv_on_projective_data hc0 a)) n
  obtain ⟨g, hg⟩ := sl2z_action_realizes_galois_permutation symmetric_function_factorization_holds scaled_lambda_bound_2 theta_function_value_definition β' p hf hinv h_sigma_ne_zero
    (scaling_equiv_on_projective_data hc0) hl ⊤ (fun _ _ => trivial) s h_derivation_in τ₁ τ₂ (fun _ => trivial) trivial h.symm
  let gi := (g⁻¹).1.map ((↑) : ℤ → ZMod p)
  refine ⟨!![c, 0; 0, 1] * gi, ?_, fun k w => ?_⟩
  · rw [det_mul, sl2z_det_mod_p, mul_one, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact hc
  by_cases hw : w = 0
  · subst hw
    rw [Matrix.mulVec_zero, eisenstein_series_zero_index_vanishes, eisenstein_series_zero_index_vanishes, map_zero]
  have fatou_component : gi.mulVec w ≠ 0 := sl2_zmodp_mulVec_preserves_nonzero g⁻¹ hw
  have coeff_eval_eq : (g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← sl2Z_map_mul, mul_inv_cancel]
    simp
  have h1 : σ ((power_of_twelve_p k p : ℂ) *
      scaled_weierstrass_triple k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w)) τ₁) =
      (power_of_twelve_p k p : ℂ) * scaled_weierstrass_triple k p ![c * gi.mulVec w 0, gi.mulVec w 1] τ₂ :=
    hg ⟨gi.mulVec w, fatou_component, k⟩
  rw [map_mul, map_natCast, coeff_eval_eq] at h1
  have hM : (power_of_twelve_p k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  rw [← Matrix.mulVec_mulVec, diag_matrix_mulvec]
  exact mul_left_cancel₀ hM h1

end valuation_height_bounds_4.entropy_structure
