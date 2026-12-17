import Proofs.poly_eval_derivations

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation

open MvPolynomial V.extended_scheme_height_properties

variable (N : ℕ) (η : ℕ → ℂ) (T : List ℕ)

def embed_generator (i : ℕ) : adjoin_initial_segment N η :=
  if h : i < N then ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem embed_generator_coe {i : ℕ} (h : i < N) : (embed_generator N η i : ℂ) = η i := by simp [embed_generator, h]

theorem embed_generator_zero_beyond {i : ℕ} (h : N ≤ i) : embed_generator N η i = 0 := by simp [embed_generator, not_lt.mpr h]

theorem embed_generator_eq_eval_list : (fun i => (embed_generator N η i : ℂ)) = indicator_fin2 (List.range N) η := by
  funext i
  rcases lt_or_ge i N with h | h
  · rw [embed_generator_coe N η h, range_eq_ite N η h]
  · rw [embed_generator_zero_beyond N η h, list_lookup_out_of_range _ _ (by simpa using h)]
    simp

theorem adjoin_range_is_top_adjoin_polynomial_representation : IntermediateField.adjoin ℚ (Set.range fun i : Fin N => embed_generator N η i) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' Set.range (fun i : Fin N => embed_generator N η i) = η '' Set.Iio N := by
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, (embed_generator_coe N η i.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, embed_generator_coe N η hi⟩
  rw [this]
  rfl

def eta_T_in_field (l : Fin T.length) : adjoin_initial_segment N η := embed_generator N η (T.get l)

def eta_T_extended : ℕ → adjoin_initial_segment N η := indicator_fin2 T (embed_generator N η)

theorem embed_list_eval_fin_coe {l : ℕ} (h : l < T.length) : eta_T_extended N η T l = eta_T_in_field N η T ⟨l, h⟩ := by
  simp [eta_T_extended, eta_T_in_field, list_lookup_in_range _ _ h]

theorem embed_list_eval_eq_fin : (fun l : Fin T.length => eta_T_extended N η T l) = eta_T_in_field N η T := funext fun l => embed_list_eval_fin_coe N η T l.2

theorem embed_list_eval_coe (hT : ∀ i ∈ T, i < N) (l : ℕ) : (eta_T_extended N η T l : ℂ) = indicator_fin2 T η l := by
  rcases lt_or_ge l T.length with h | h
  · rw [eta_T_extended, list_lookup_in_range _ _ h, list_lookup_in_range _ _ h, embed_generator_coe N η (hT _ (List.getElem_mem h))]
  · simp [eta_T_extended, list_lookup_out_of_range _ _ h]

def polynomial_data_structure : Subalgebra ℚ (adjoin_initial_segment N η) := Algebra.adjoin ℚ (Set.range (eta_T_in_field N η T))

theorem embed_list_eval_mem_adjoin (l : ℕ) : eta_T_extended N η T l ∈ polynomial_data_structure N η T := by
  rcases lt_or_ge l T.length with h | h
  · rw [embed_list_eval_fin_coe N η T h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [eta_T_extended, list_lookup_out_of_range _ _ h]
    exact zero_mem _

def sig (k : ℕ) : MvPolynomial ℕ ℤ := if h : k < T.length then X (T[k] + 1) else 0

theorem aeval_sig_composition (a : adjoin_initial_segment N η) (k : ℕ) : aeval (cons_nat a (embed_generator N η)) (sig T k) = eta_T_extended N η T k := by
  rcases lt_or_ge k T.length with h | h
  · simp [sig, h, eta_T_extended, list_lookup_in_range _ _ h]
  · simp [sig, not_lt.mpr h, eta_T_extended, list_lookup_out_of_range _ _ h]

def representable_by_poly (D : MvPolynomial ℕ ℤ) (y : adjoin_initial_segment N η) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, aeval (cons_nat (aeval (eta_T_extended N η T) D)⁻¹ (embed_generator N η)) P = y

def homogeneous_eval_membership_relation (y : adjoin_initial_segment N η) : Prop := ∃ D : MvPolynomial ℕ ℤ, aeval (eta_T_extended N η T) D ≠ 0 ∧ representable_by_poly N η T D y

variable {N η T}

theorem representable_by_poly.add {D : MvPolynomial ℕ ℤ} {y z : adjoin_initial_segment N η} :
    representable_by_poly N η T D y → representable_by_poly N η T D z → representable_by_poly N η T D (y + z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, by rw [map_add, hP, hQ]⟩

theorem representable_by_poly.mul {D : MvPolynomial ℕ ℤ} {y z : adjoin_initial_segment N η} :
    representable_by_poly N η T D y → representable_by_poly N η T D z → representable_by_poly N η T D (y * z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, by rw [map_mul, hP, hQ]⟩

theorem representable_by_poly.tag_negate {D : MvPolynomial ℕ ℤ} {y : adjoin_initial_segment N η} : representable_by_poly N η T D y → representable_by_poly N η T D (-y)
  | ⟨P, hP⟩ => ⟨-P, by rw [map_neg, hP]⟩

theorem representable_integers (D : MvPolynomial ℕ ℤ) (z : ℤ) : representable_by_poly N η T D z := ⟨C z, by simp⟩

theorem representable_embedded_vars (D : MvPolynomial ℕ ℤ) (i : ℕ) : representable_by_poly N η T D (embed_generator N η i) := ⟨X (i + 1), by simp⟩

theorem representable_inverse_of_eval (D : MvPolynomial ℕ ℤ) : representable_by_poly N η T D (aeval (eta_T_extended N η T) D)⁻¹ := ⟨X 0, by simp⟩

theorem representable_eval_of_poly (D E : MvPolynomial ℕ ℤ) : representable_by_poly N η T D (aeval (eta_T_extended N η T) E) :=
  ⟨bind₁ (sig T) E, by rw [aeval_bind₁]; simp only [aeval_sig_composition]⟩

theorem representable_by_poly.le_mul_right_mono {D E : MvPolynomial ℕ ℤ} {y : adjoin_initial_segment N η} (h : representable_by_poly N η T D y)
    (hE : aeval (eta_T_extended N η T) E ≠ 0) : representable_by_poly N η T (D * E) y := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨bind₁ (cons_nat (X 0 * bind₁ (sig T) E) fun i => X (i + 1)) P, ?_⟩
  have : (fun i => aeval (cons_nat (aeval (eta_T_extended N η T) (D * E))⁻¹ (embed_generator N η))
      (cons_nat (X 0 * bind₁ (sig T) E) (fun i => X (i + 1)) i)) = cons_nat (aeval (eta_T_extended N η T) D)⁻¹ (embed_generator N η) := by
    funext i
    cases i with
    | zero =>
      simp only [cons_zero_returns_head, map_mul, aeval_X, aeval_bind₁, aeval_sig_composition, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hE, mul_one]
    | succ i => simp
  rw [aeval_bind₁, this]

theorem homogeneous_eval_membership_relation.add {y z : adjoin_initial_segment N η} : homogeneous_eval_membership_relation N η T y → homogeneous_eval_membership_relation N η T z → homogeneous_eval_membership_relation N η T (y + z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.le_mul_right_mono hE).add (mul_comm E D ▸ hz.le_mul_right_mono hD)⟩

theorem homogeneous_eval_membership_relation.mul {y z : adjoin_initial_segment N η} : homogeneous_eval_membership_relation N η T y → homogeneous_eval_membership_relation N η T z → homogeneous_eval_membership_relation N η T (y * z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.le_mul_right_mono hE).mul (mul_comm E D ▸ hz.le_mul_right_mono hD)⟩

theorem homogeneous_eval_membership_relation.tag_negate {y : adjoin_initial_segment N η} : homogeneous_eval_membership_relation N η T y → homogeneous_eval_membership_relation N η T (-y)
  | ⟨D, hD, hy⟩ => ⟨D, hD, hy.tag_negate⟩

theorem representable_nonzero_integers (z : ℤ) : homogeneous_eval_membership_relation N η T z := ⟨1, by simp, representable_integers 1 z⟩

theorem homogeneous_eval_membership_relation.pow {y : adjoin_initial_segment N η} (hy : homogeneous_eval_membership_relation N η T y) (n : ℕ) : homogeneous_eval_membership_relation N η T (y ^ n) := by
  induction n with
  | zero => simpa using representable_nonzero_integers (N := N) (η := η) (T := T) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hy

theorem integral_element_is_integral {a : adjoin_initial_segment N η} (ha : a ∈ polynomial_data_structure N η T) : homogeneous_eval_membership_relation N η T a := by
  obtain ⟨R, d, hd, h⟩ := adjoin_element_has_denominator (eta_T_in_field N η T) ha
  have hR : aeval (eta_T_in_field N η T) R = aeval (eta_T_extended N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← embed_list_eval_eq_fin]
    rfl
  have hd' : (d : adjoin_initial_segment N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : aeval (eta_T_extended N η T) (C (d : ℤ)) = (d : adjoin_initial_segment N η) := by simp
  refine ⟨C (d : ℤ), by rw [hC]; exact hd', ?_⟩
  have : a = (aeval (eta_T_extended N η T) (C (d : ℤ)))⁻¹ * aeval (eta_T_extended N η T) (rename Fin.val R) := by
    rw [hC, ← hR, ← h]
    field_simp
  rw [this]
  exact (representable_inverse_of_eval _).mul (representable_eval_of_poly _ _)

theorem inverse_of_integral_element_is_integral {a : adjoin_initial_segment N η} (ha : a ∈ polynomial_data_structure N η T) (h0 : a ≠ 0) : homogeneous_eval_membership_relation N η T a⁻¹ := by
  obtain ⟨R, d, hd, h⟩ := adjoin_element_has_denominator (eta_T_in_field N η T) ha
  have hR : aeval (eta_T_in_field N η T) R = aeval (eta_T_extended N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← embed_list_eval_eq_fin]
    rfl
  have hd' : (d : adjoin_initial_segment N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hE : aeval (eta_T_extended N η T) (rename Fin.val R) ≠ 0 := by rw [← hR, ← h]; exact mul_ne_zero hd' h0
  refine ⟨rename Fin.val R, hE, ?_⟩
  have : a⁻¹ = ((d : ℤ) : adjoin_initial_segment N η) * (aeval (eta_T_extended N η T) (rename Fin.val R))⁻¹ := by
    rw [← hR, ← h]
    push_cast
    field_simp
  rw [this]
  exact (representable_integers _ _).mul (representable_inverse_of_eval _)

theorem polynomial_eval_preserves_integrality {y : adjoin_initial_segment N η} (hy : homogeneous_eval_membership_relation N η T y) (r : Polynomial (polynomial_data_structure N η T)) :
    homogeneous_eval_membership_relation N η T (r.eval₂ (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η)) y) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (integral_element_is_integral a.2).mul (hy.pow n)

theorem homogeneous_eval_membership_relation.mem_inv_x {y : adjoin_initial_segment N η} (hy : homogeneous_eval_membership_relation N η T y) (halg : IsAlgebraic (polynomial_data_structure N η T) y) : homogeneous_eval_membership_relation N η T y⁻¹ := by
  by_cases residual_vector : y = 0
  · simpa [residual_vector] using representable_nonzero_integers (N := N) (η := η) (T := T) 0
  obtain ⟨p, hp, hpy⟩ := halg
  replace hpy : p.eval₂ (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η)) y = 0 := hpy
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have zero_character_bounded_denominator : ((q.coeff 0 : polynomial_data_structure N η T) : adjoin_initial_segment N η) ≠ 0 := by
    intro h
    exact hq (Polynomial.X_dvd_iff.mpr (Subtype.ext h))
  have hq_mem : q.eval₂ (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η)) y = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ residual_vector)
  have key : y⁻¹ = -q.divX.eval₂ (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η)) y *
      ((q.coeff 0 : polynomial_data_structure N η T) : adjoin_initial_segment N η)⁻¹ := by
    rw [← Polynomial.divX_mul_X_add q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at hq_mem
    change q.divX.eval₂ (algebraMap (polynomial_data_structure N η T) (adjoin_initial_segment N η)) y * y + ((q.coeff 0 : polynomial_data_structure N η T) : adjoin_initial_segment N η) = 0
      at hq_mem
    rw [eq_mul_inv_iff_mul_eq₀ zero_character_bounded_denominator, eq_neg_of_add_eq_zero_right hq_mem, mul_neg, mul_comm _ y, ← mul_assoc,
      inv_mul_cancel₀ residual_vector, one_mul]
  rw [key]
  exact (polynomial_eval_preserves_integrality hy _).tag_negate.mul (inverse_of_integral_element_is_integral (q.coeff 0).2 zero_character_bounded_denominator)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.adjoin_polynomial_representation
