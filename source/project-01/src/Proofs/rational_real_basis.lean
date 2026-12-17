import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.idempotent_dimension_reduction
import Proofs.eval_pairing_quadratic_forms

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix shimura_data_matrix_quadratic_forms

namespace basis_extension_real_linear

noncomputable def real_basis_fin_sum_fin (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (V (Fin n)) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

noncomputable def rational_basis_fin_sum_fin (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℚ (pair_of_rational_vectors (Fin n)) :=
  (Pi.basisFun ℚ (Fin n)).prod (Pi.basisFun ℚ (Fin n))

theorem rational_to_real_basis_compatibility {n : ℕ} (i : Fin n ⊕ Fin n) : replace_form (rational_basis_fin_sum_fin n i) = real_basis_fin_sum_fin n i := by
  rcases i with i | i <;> ext j <;> simp [rational_basis_fin_sum_fin, real_basis_fin_sum_fin, replace_form, Pi.single_apply] <;> split_ifs <;> simp

theorem real_linear_map_extensionality {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] {F G : V (Fin n) →ₗ[ℝ] M}
    (h : ∀ a, F (replace_form a) = G (replace_form a)) : F = G :=
  (real_basis_fin_sum_fin n).ext fun i => by rw [← rational_to_real_basis_compatibility, h]

noncomputable def extend_rational_linear_map_basis_extension_real_linear {n m : ℕ} (f : pair_of_rational_vectors (Fin n) →ₗ[ℚ] pair_of_rational_vectors (Fin m)) : V (Fin n) →ₗ[ℝ] V (Fin m) :=
  (real_basis_fin_sum_fin n).constr ℝ fun i => replace_form (f (rational_basis_fin_sum_fin n i))

theorem extend_rational_linear_map_commutes {n m : ℕ} (f : pair_of_rational_vectors (Fin n) →ₗ[ℚ] pair_of_rational_vectors (Fin m)) (a : pair_of_rational_vectors (Fin n)) : extend_rational_linear_map_basis_extension_real_linear f (replace_form a) = replace_form (f a) := by
  have : (extend_rational_linear_map_basis_extension_real_linear f).restrictScalars ℚ ∘ₗ rational_to_vector_embedding_matrix_quadratic_forms = rational_to_vector_embedding_matrix_quadratic_forms ∘ₗ f :=
    (rational_basis_fin_sum_fin n).ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      change extend_rational_linear_map_basis_extension_real_linear f (replace_form _) = replace_form _
      rw [rational_to_real_basis_compatibility, extend_rational_linear_map_basis_extension_real_linear, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this a

noncomputable def matrix_as_real_linear_map {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ) : V (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := affine_transform Ω
  map_add' a b := by
    ext i
    simp [affine_transform, cast_to_complex, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [affine_transform, cast_to_complex, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.add_apply, RingHom.id_apply, Complex.real_smul]
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def antisym_to_sym_linear (n : ℕ) : V (Fin n) →ₗ[ℝ] V (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym
    (fun a b c => by simp [sym, add_dotProduct]; ring)
    (fun t a b => by simp [sym, smul_dotProduct]; ring)
    (fun a b c => by simp [sym, dotProduct_add]; ring)
    (fun t a b => by simp [sym, dotProduct_smul]; ring)

def complex_matrix_mul_vec_linear_map {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun := (M *ᵥ ·)
  map_add' := mulVec_add M
  map_smul' t x := by simpa using mulVec_smul M (t : ℂ) x

end basis_extension_real_linear

open basis_extension_real_linear in
theorem dimension_reduction_via_polynomial_height_approximation_main_3 : basis_extension_real_linear := by
  intro g k Γ X c p q c₀ hp hq
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : (c * k) • p l ∈ growth_condition_transcendence_degree_bounds_6 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    idempotent_decomposition_matrix_quadratic_forms X.symm_implies hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : pair_of_rational_vectors (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := lift_group_action_through_injection X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.E_element_sum_zero σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.comap_alg_hom hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  have exponent : ∀ l ∈ growth_condition_transcendence_degree_bounds_6 (Fin h), (k * k * c) • l ∈ L := fun l hl => by
    change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (lattice_membership_via_pairing fun m hm => (pairing_is_integer_on_lattice_matrix_quadratic_forms (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, pairing_smul_left_nat, hp.adjoint, keep, pairing_smul_right_nat]
  let Y : shimura_data_matrix_quadratic_forms h (k * k * c) Γ := ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀,
    fun a ha => int a (X.le ha), exponent, fun σ => (law σ).1, fun σ => (law σ).2⟩
  have dual_conjugate_commutes : matrix_as_real_linear_map X.Ω ∘ₗ extend_rational_linear_map_basis_extension_real_linear φ = complex_matrix_mul_vec_linear_map M ∘ₗ matrix_as_real_linear_map W := real_linear_map_extensionality fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, extend_rational_linear_map_commutes]
    exact linear b
  let χ : Hom Y X :=
    { bounded_degree_polynomial_representation_height_integrality_etal := φ
      real := extend_rational_linear_map_basis_extension_real_linear φ
      real_replace_form_eq := extend_rational_linear_map_commutes φ
      linear := ⟨M, fun a => LinearMap.congr_fun dual_conjugate_commutes a⟩
      lattice := fun _ ha => ha
      action := fun σ a a' e => by
        rw [← hι, ← hι, ← hu]
        exact congrArg ι e }
  have iso : (antisym_to_sym_linear g).compl₁₂ (extend_rational_linear_map_basis_extension_real_linear φ) (extend_rational_linear_map_basis_extension_real_linear φ) = antisym_to_sym_linear h := real_linear_map_extensionality fun a => real_linear_map_extensionality fun b => by
    rw [LinearMap.compl₁₂_apply, extend_rational_linear_map_commutes, extend_rational_linear_map_commutes]
    simp only [antisym_to_sym_linear, LinearMap.mk₂_apply]
    rw [sym_via_eval, sym_via_eval, isometry]
  have cover : extend_rational_linear_map_basis_extension_real_linear φ ∘ₗ extend_rational_linear_map_basis_extension_real_linear ψ = q := real_linear_map_extensionality fun a => by
    simp only [LinearMap.comp_apply, extend_rational_linear_map_commutes]
    rw [range, hq]
  exact ⟨h, lt, Y, χ, ⟨fun a b => DFunLike.congr_fun (DFunLike.congr_fun iso a) b, fun _ ha => ha⟩,
    fun x => ⟨extend_rational_linear_map_basis_extension_real_linear ψ x, LinearMap.congr_fun cover x⟩⟩

end matrix_quadratic_forms_2.height_approximation_main
