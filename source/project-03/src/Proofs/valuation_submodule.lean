module
public import Proofs.galois_action_pushout
public import Proofs.minimal_poly_frobenius_degree

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open IntermediateField Module valuation_derivation_degree.V char_p_frobenius_coefficients

variable (F : Type) {K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]

def degree_submodule (x : K) (n : ℕ) : Submodule F K :=
  ((def_zsmul_submodule k (algebraMap K L x) n).restrictScalars F).comap (IsScalarTower.toAlgHom F K L).toLinearMap

variable {F k L}

theorem mem_restricted_valuation_iff {x h : K} {n : ℕ} :
    h ∈ degree_submodule F k L x n ↔ algebraMap K L h ∈ def_zsmul_submodule k (algebraMap K L x) n := Iff.rfl

variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem valuation_submodule_mul {x h h' : K} {m n : ℕ} (hh : h ∈ degree_submodule F k L x m) (hh' : h' ∈ degree_submodule F k L x n) :
    h * h' ∈ degree_submodule F k L x (m + n) := by
  rw [mem_restricted_valuation_iff, map_mul]
  unfold def_zsmul_submodule at *
  rw [Nat.cast_add, add_smul]
  exact valuation_set_mul_closed_valuation_derivation_degree hh hh'

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
theorem valuation_submodule_finprod {x : K} {m n : ℕ} {h : Fin m → K} (hh : ∀ i, h i ∈ degree_submodule F k L x n) :
    ∏ i, h i ∈ degree_submodule F k L x (n * m) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_zero, mem_restricted_valuation_iff, map_one]
    exact fun P => by simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, show n * (m + 1) = n + n * m by ring]
    exact valuation_submodule_mul (hh 0) (ih fun i => hh i.succ)

variable [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

omit [IsGalois F k] [CharZero F] in
variable (F K k L) in
include k L in
theorem exists_transcendental_element : ∃ x : K, Transcendental F x := by
  by_contra hK
  push Not at hK
  obtain ⟨t, ht, -⟩ := homogeneous_vector_delta_existence (k := k) (F := L)
  have hle : ⊤ ≤ algebraicClosure k L := by
    rw [← adjoin_image_top_of_adjoin_top k L (adjoin_univ F K), adjoin_le_iff]
    rintro _ ⟨y, -, rfl⟩
    rw [SetLike.mem_coe, mem_algebraicClosure_iff]
    by_contra h
    exact hK y ((transcendental_algebraMap_iff_2 k L).1 h)
  exact ht (mem_algebraicClosure_iff.1 (hle (mem_top (x := t))))

omit [IsAlgClosed k] [IsGalois F k] in
variable (k L) in
theorem transcendental_implies_valuation_condition {x : K} (hx : Transcendental F x) : dual_separation_condition k (algebraMap K L x) := by
  have ht := (transcendental_algebraMap_iff_2 k L).2 hx
  have := transcendental_finite_dimensional_valuation_derivation_degree ht
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : CharZero k⟮algebraMap K L x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact ⟨ht, inferInstance⟩

omit [IsAlgClosed k] [IsGalois F k] [CharZero F] in
variable (k L) in
include k L in
theorem transcendental_finite_dimensional_adjoin {x : K} (hx : Transcendental F x) : FiniteDimensional F⟮x⟯ K := by
  have := transcendental_finite_dimensional_valuation_derivation_degree ((transcendental_algebraMap_iff_2 k L).2 hx)
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_adjoin_transcendental_eq k L hx]
  exact Module.finrank_pos

omit [IsGalois F k] in
private theorem derivation_vanishes_on_transcendental_adjoin {x : K} [FiniteDimensional F⟮x⟯ K] (d : Derivation F K K)
    (hd : d x = 0) : d = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  let E : IntermediateField F K :=
    { carrier := {y | d y = 0}
      mul_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [Derivation.leibniz, ha, hb]
      add_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [ha, hb]
      algebraMap_mem' := fun c => d.map_algebraMap c
      inv_mem' := fun a (ha : d a = 0) => by simp [Derivation.leibniz_inv, ha] }
  have hE : ∀ c : F⟮x⟯, d c = 0 := fun c => (adjoin_simple_le_iff.2 (show x ∈ E from hd)) c.2
  let d' : Derivation F⟮x⟯ K K := Derivation.mk'
    { toFun := d, map_add' := d.map_add,
      map_smul' := fun c y => by simp [Algebra.smul_def, Derivation.leibniz, hE] }
    (fun a b => d.leibniz a b)
  ext y
  have hy := d'.map_aeval (minpoly F⟮x⟯ y) y
  rw [minpoly.aeval, map_zero] at hy
  exact (smul_eq_zero.1 hy.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable F⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _))

variable (k L) in
theorem commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds {x : K} (hx : Transcendental F x) (f : K) :
    algebraMap K L (dual_derivation F x f) = dual_derivation k (algebraMap K L x) (algebraMap K L f) := by
  have hsep := transcendental_implies_valuation_condition k L hx
  have := transcendental_finite_dimensional_adjoin k L hx
  set lie_algebra_map_abbrev := dual_derivation k (algebraMap K L x)
  obtain ⟨act, hact⟩ := galois_action_on_extension F K k L
  have hfix (f : K) : ∃ g : K, algebraMap K L g = lie_algebra_map_abbrev (algebraMap K L f) := by
    refine (galois_fixed_iff_in_base_field hact).1 fun s => ?_
    set φ := act s
    have hφ (c : k) : φ.symm (algebraMap k L c) = algebraMap k L (s.symm c) :=
      φ.injective (by rw [AlgEquiv.apply_symm_apply, hact, AlgEquiv.apply_symm_apply])
    have hφ' (c : k) : φ (algebraMap k L c) = algebraMap k L (s c) := hact s c
    let d' : Derivation k L L := Derivation.mk'
      { toFun := fun u => φ (lie_algebra_map_abbrev (φ.symm u))
        map_add' := fun u v => by simp
        map_smul' := fun c u => by
          simp [Algebra.smul_def, hφ, hφ', Derivation.leibniz] }
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
    have h1 : d' = lie_algebra_map_abbrev := by
      have h0 : d' (algebraMap K L x) = 1 := by
        simp [d', AlgEquiv.commutes, lie_algebra_map_abbrev, differential_at_tangent_vector_of_unit hsep]
      rw [derivation_is_scalar_multiple_of_tangent hsep d', h0, one_smul]
    have h2 : d' (algebraMap K L f) = lie_algebra_map_abbrev (algebraMap K L f) := by rw [h1]
    simpa [d', AlgEquiv.commutes] using h2
  choose g hg using hfix
  have hc (c : F) : lie_algebra_map_abbrev (algebraMap K L (algebraMap F K c)) = 0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F k L, Derivation.map_algebraMap]
  let D : Derivation F K K := Derivation.mk'
    { toFun := g
      map_add' := fun a b => (algebraMap K L).injective (by simp [hg])
      map_smul' := fun c a => (algebraMap K L).injective (by
        simp [hg, Algebra.smul_def, Derivation.leibniz, hc]) }
    (fun a b => (algebraMap K L).injective (by simp [hg, Derivation.leibniz, smul_eq_mul]))
  have hD : D x = 1 := (algebraMap K L).injective (by simp [D, hg, lie_algebra_map_abbrev, differential_at_tangent_vector_of_unit hsep])
  have hex : ∃ d : Derivation F K K, d x = 1 := ⟨D, hD⟩
  have hdx : dual_derivation F x = D := by
    rw [dual_derivation, dite_eq_left_of_eq_true (eq_true hex)]
    exact sub_eq_zero.1 (derivation_vanishes_on_transcendental_adjoin (hex.choose - D)
      (by rw [Derivation.coe_sub, Pi.sub_apply, hex.choose_spec, hD, sub_self]))
  rw [hdx]
  exact hg f

theorem valuation_submodule_change_transcendental {x z : K} (hx : Transcendental F x) (hz : Transcendental F z) {h : K} {n : ℕ} :
    h ∈ degree_submodule F k L x n ↔ h * dual_derivation F z x ^ n ∈ degree_submodule F k L z n := by
  have hxs := transcendental_implies_valuation_condition k L hx
  have hzs := transcendental_implies_valuation_condition k L hz
  set b := dual_derivation k (algebraMap K L z) (algebraMap K L x)
  have hab : b * dual_derivation k (algebraMap K L x) (algebraMap K L z) = 1 := by
    have := tangent_vector_chain_rule hzs hxs (algebraMap K L z)
    rw [differential_at_tangent_vector_of_unit hzs] at this
    exact this.symm
  have hb : b ≠ 0 := left_ne_zero_of_mul_eq_one hab
  rw [mem_restricted_valuation_iff, mem_restricted_valuation_iff, map_mul, map_pow, commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds k L hz]
  rcases eq_or_ne (algebraMap K L h) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact iff_of_true (zero_mem _) (zero_mem _)
  have number_field_height_bound_main : b ^ n ≠ 0 := pow_ne_zero _ hb
  have e1 : monomial_weight k (b ^ n) = (n : ℤ) • monomial_weight k b := by rw [← zpow_natCast, valuation_pow_valuation_derivation_degree]
  have e2 : monomial_weight k b⁻¹ = -monomial_weight k b := by rw [← zpow_neg_one, valuation_pow_valuation_derivation_degree, neg_one_smul]
  unfold def_zsmul_submodule
  rw [mem_divisor_module_iff h0, mem_divisor_module_iff (mul_ne_zero h0 number_field_height_bound_main), p_adic_val_times_p_pow_m h0 number_field_height_bound_main, additive_char_p_frobenius_coefficients_2 hxs hzs,
    eq_inv_of_mul_eq_one_right hab, e1, e2, smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
