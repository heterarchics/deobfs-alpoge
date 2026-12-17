module
public import Proofs.dual_basis_determinant_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Module Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem adjoin_simple_eq_adjoin_inverse (t : K) : k⟮t⟯ = k⟮t⁻¹⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self k t)

private def basis_transport_along_field_eq {A B : IntermediateField k K} (h : A = B) {ι : Type} (b : Basis ι A K) :
    Basis ι B K :=
  Basis.mk (v := b) (by subst h; exact b.linearIndependent) (by subst h; exact b.span_eq.ge)

private theorem basis_transport_preserves_elements {A B : IntermediateField k K} (h : A = B) {ι : Type}
    (b : Basis ι A K) (i : ι) : basis_transport_along_field_eq h b i = b i :=
  Basis.mk_apply _ _ _

private theorem trace_invariant_under_field_eq_heights_valuations_kahler {A B : IntermediateField k K} (h : A = B) (x : K) :
    ((Algebra.trace B K x : B) : K) = ((Algebra.trace A K x : A) : K) := by
  subst h
  rfl

private theorem trace_mul_pull_out_scalar {A : IntermediateField k K} (c : A) (x : K) :
    ((Algebra.trace A K ((c : K) * x) : A) : K) = (c : K) * ((Algebra.trace A K x : A) : K) := by
  have h := (Algebra.trace A K).map_smul c x
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, smul_eq_mul] at h
  rw [h, IntermediateField.coe_mul]

private theorem transcendental_implies_nonzero_heights_valuations_kahler {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

private def inverse_power_as_unit {t : K} (ht : t ≠ 0) (n : ℕ) : (k⟮t⁻¹⟯)ˣ :=
  Units.mk0 ⟨t⁻¹ ^ n, pow_mem (mem_adjoin_simple_self k t⁻¹) n⟩ (by
    intro h
    have h' := congrArg (fun x : k⟮t⁻¹⟯ => (x : K)) h
    simp [ht] at h')

private def basis_from_powers_of_inverse (𝓑 : witt_polynomial_data k K) : Basis (Fin (𝓑.m + 1)) k⟮𝓑.t⁻¹⟯ K :=
  (basis_transport_along_field_eq (adjoin_simple_eq_adjoin_inverse 𝓑.t) 𝓑.ω).unitsSMul fun l =>
    inverse_power_as_unit (transcendental_implies_nonzero_heights_valuations_kahler 𝓑.transcendental) (𝓑.d l)

private theorem basis_from_inverse_explicit_formula (𝓑 : witt_polynomial_data k K) (l : Fin (𝓑.m + 1)) :
    basis_from_powers_of_inverse 𝓑 l = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by
  simp only [basis_from_powers_of_inverse, Basis.unitsSMul_apply, basis_transport_preserves_elements, Units.smul_def,
    inverse_power_as_unit, Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
  rw [inv_pow, div_eq_mul_inv, mul_comm]

private def structure_coefficient_polynomial (𝓑 : witt_polynomial_data k K) (l l' a : Fin (𝓑.m + 1)) : k[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

private theorem table_eval_symmetry (𝓑 : witt_polynomial_data k K) (l l' a : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') =
      aeval 𝓑.t⁻¹ (structure_coefficient_polynomial 𝓑 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have ht := transcendental_implies_nonzero_heights_valuations_kahler 𝓑.transcendental
  by_cases h0 : 𝓑.table l l' a = 0
  · simp [structure_coefficient_polynomial, h0]
  have hle := 𝓑.hermite_degree_bound l l' a h0
  let := invertibleOfNonzero ht
  have key := eval₂_reflect_mul_pow (algebraMap k K) 𝓑.t (𝓑.d l + 𝓑.d l' - 𝓑.d a)
    (𝓑.table l l' a) (by omega)
  rw [invOf_eq_inv, ← aeval_def, ← aeval_def] at key
  have house_pow_le_pow_house : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
    rw [← pow_add]
    congr 1
    omega
  rw [structure_coefficient_polynomial, ← key, house_pow_le_pow_house]
  field_simp

private def dual_structure_construction (𝓑 : witt_polynomial_data k K) : witt_polynomial_data k K where
  t := 𝓑.t⁻¹
  transcendental := fun h => 𝓑.transcendental (IsAlgebraic.inv_iff.1 h)
  m := 𝓑.m
  ω := basis_from_powers_of_inverse 𝓑
  d := 𝓑.d
  omega_zero_eq_one := by rw [basis_from_inverse_explicit_formula, 𝓑.omega_zero_eq_one, 𝓑.d_zero, pow_zero, div_one]
  d_zero := 𝓑.d_zero
  d_pos := 𝓑.d_pos
  trace_eq_aeval_minpoly := by
    intro l hl
    have ht := transcendental_implies_nonzero_heights_valuations_kahler 𝓑.transcendental
    apply Subtype.ext
    rw [basis_from_inverse_explicit_formula, trace_invariant_under_field_eq_heights_valuations_kahler (adjoin_simple_eq_adjoin_inverse 𝓑.t), div_eq_mul_inv,
      mul_comm]
    have hc : (𝓑.t ^ 𝓑.d l)⁻¹ ∈ k⟮𝓑.t⟯ :=
      inv_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _)
    have h := trace_mul_pull_out_scalar (⟨_, hc⟩ : k⟮𝓑.t⟯) (𝓑.ω l)
    simp only at h
    rw [h, 𝓑.trace_eq_aeval_minpoly l hl]
    simp
  table := structure_coefficient_polynomial 𝓑
  mul_eq := by
    intro l l'
    simp only [basis_from_inverse_explicit_formula]
    rw [div_mul_div_comm, ← pow_add, 𝓑.mul_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => table_eval_symmetry 𝓑 l l' a
  hermite_degree_bound := by
    intro l l' a h
    have h0 : 𝓑.table l l' a ≠ 0 := by
      rintro h0
      exact h (by simp [structure_coefficient_polynomial, h0])
    have hle := 𝓑.hermite_degree_bound l l' a h0
    have hr : (structure_coefficient_polynomial 𝓑 l l' a).natDegree ≤
        max (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a).natDegree := natDegree_reflect_le
    omega
  dual := fun l => 𝓑.t ^ 𝓑.d l * 𝓑.dual l
  dual_basis_trace_identity := by
    intro l l'
    have ht := transcendental_implies_nonzero_heights_valuations_kahler 𝓑.transcendental
    apply Subtype.ext
    rw [basis_from_inverse_explicit_formula, trace_invariant_under_field_eq_heights_valuations_kahler (adjoin_simple_eq_adjoin_inverse 𝓑.t)]
    have hc : 𝓑.t ^ 𝓑.d l' * (𝓑.t ^ 𝓑.d l)⁻¹ ∈ k⟮𝓑.t⟯ :=
      mul_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _)
        (inv_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _))
    have h := trace_mul_pull_out_scalar (⟨_, hc⟩ : k⟮𝓑.t⟯) (𝓑.ω l * 𝓑.dual l')
    simp only at h
    have hx : 𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.t ^ 𝓑.d l' * 𝓑.dual l') =
        𝓑.t ^ 𝓑.d l' * (𝓑.t ^ 𝓑.d l)⁻¹ * (𝓑.ω l * 𝓑.dual l') := by
      field_simp
    rw [hx, h, 𝓑.dual_basis_trace_identity l l']
    split_ifs with hll
    · subst hll
      simp [ht]
    · simp
  D := -(𝓑.t ^ 2 • 𝓑.D)
  det_t_eq_one := by
    have ht := transcendental_implies_nonzero_heights_valuations_kahler 𝓑.transcendental
    simp only [Derivation.neg_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz_inv,
      𝓑.det_t_eq_one]
    field_simp

theorem basis_inversion_property_holds : basis_inversion_property := by
  intro k K _ _ _ _ 𝓑
  refine ⟨dual_structure_construction 𝓑, Equiv.refl _, rfl, fun l => basis_from_inverse_explicit_formula 𝓑 l,
    fun l => rfl, fun f => ?_, fun l => rfl, fun l l' a j => ⟨revAt (𝓑.d l + 𝓑.d l' - 𝓑.d a) j,
      coeff_reflect _ _ _⟩⟩
  simp [dual_structure_construction, smul_eq_mul]

end valuation_height_bounds_4.heights_valuations_kahler
