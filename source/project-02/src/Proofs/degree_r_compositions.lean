module
public import Proofs.homogeneous_derivation_gluing
public import Proofs.poly_substitution_law
public import Proofs.height_scaling_degree
public import Proofs.galois_descent_height
public import Proofs.polynomial_degree_composition
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.power_derivative_property
open NumberField Height Module MvPolynomial

def degree_r_compositions (r d : ℕ) : Type := {e : Fin (r + 1) → Fin (d + 1) // ∑ l, (e l : ℕ) = d}

instance (r d : ℕ) : Fintype (degree_r_compositions r d) := by unfold degree_r_compositions; infer_instance

def degree_r_compositions.to_finsupp_exponent {r d : ℕ} (e : degree_r_compositions r d) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (e.1 l : ℕ)

theorem card_degree_r_compositions_bound (r d : ℕ) : Fintype.card (degree_r_compositions r d) ≤ (d + 1) ^ (r + 1) := by
  unfold degree_r_compositions
  exact (Fintype.card_subtype_le _).trans (by simp)

def homogeneous_poly_from_coeffs_galois_descent_height_bounds {F : Type} [Field F] {r d : ℕ} (w : degree_r_compositions r d → F) : MvPolynomial (Fin (r + 1)) F :=
  ∑ e, monomial e.to_finsupp_exponent (w e)

section section_main_5
variable {F : Type} [Field F] {r d : ℕ}

theorem aeval_homogeneous_poly {E : Type} [Field E] [Algebra F E] (w : degree_r_compositions r d → F) (x : Fin (r + 1) → E) :
    aeval x (homogeneous_poly_from_coeffs_galois_descent_height_bounds w) = ∑ e, algebraMap F E (w e) * ∏ l, x l ^ (e.1 l : ℕ) := by
  simp only [homogeneous_poly_from_coeffs_galois_descent_height_bounds, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

theorem degree_r_compositions.exponent_degree_equals_d (e : degree_r_compositions r d) : e.to_finsupp_exponent.degree = d := by
  show ∑ i ∈ e.to_finsupp_exponent.support, e.to_finsupp_exponent i = d
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)]
  exact e.2

theorem degree_r_compositions.to_finsupp_exponent_injective : Function.Injective (degree_r_compositions.to_finsupp_exponent (r := r) (d := d)) := by
  intro e e' h
  apply Subtype.ext
  funext l
  apply Fin.ext
  have := congrArg (fun f => f l) h
  simpa [degree_r_compositions.to_finsupp_exponent] using this

theorem homogeneous_poly_is_homogeneous_galois_descent_height_bounds (w : degree_r_compositions r d → F) : (homogeneous_poly_from_coeffs_galois_descent_height_bounds w).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_monomial _ e.exponent_degree_equals_d

theorem log_height_coefficient_bound_galois_descent_height_bounds [NumberField F] (w : degree_r_compositions r d → F) :
    ∑ α ∈ (homogeneous_poly_from_coeffs_galois_descent_height_bounds w).support, logHeight₁ ((homogeneous_poly_from_coeffs_galois_descent_height_bounds w).coeff α) ≤ ∑ e, logHeight₁ (w e) := by
  classical
  have hnn : ∀ x : F, 0 ≤ logHeight₁ x := fun x => by
    rw [logHeight₁_eq_logHeight]
    exact logHeight_nonneg _
  have hinj := degree_r_compositions.to_finsupp_exponent_injective (r := r) (d := d)
  have hcoeff : ∀ e, (homogeneous_poly_from_coeffs_galois_descent_height_bounds w).coeff e.to_finsupp_exponent = w e := by
    intro e
    simp only [homogeneous_poly_from_coeffs_galois_descent_height_bounds, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single e (fun e' _ coroot_commutes_with_other_e => if_neg (fun h => coroot_commutes_with_other_e (hinj h))) (by simp)]
    simp
  have hsupp : (homogeneous_poly_from_coeffs_galois_descent_height_bounds w).support ⊆ Finset.univ.image (degree_r_compositions.to_finsupp_exponent (r := r) (d := d)) := by
    intro α hα
    by_contra hn
    apply (mem_support_iff.1 hα)
    simp only [homogeneous_poly_from_coeffs_galois_descent_height_bounds, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun e _ => if_neg fun h => hn (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h⟩)
  calc ∑ α ∈ (homogeneous_poly_from_coeffs_galois_descent_height_bounds w).support, logHeight₁ ((homogeneous_poly_from_coeffs_galois_descent_height_bounds w).coeff α)
      ≤ ∑ α ∈ Finset.univ.image (degree_r_compositions.to_finsupp_exponent (r := r) (d := d)),
          logHeight₁ ((homogeneous_poly_from_coeffs_galois_descent_height_bounds w).coeff α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => hnn _
    _ = ∑ e, logHeight₁ (w e) := by
        rw [Finset.sum_image fun e _ e' _ h => hinj h]
        simp_rw [hcoeff]

end section_main_5


theorem homogeneous_component_as_sum {K : Type} [Field K] {r : ℕ} (d : ℕ) (p : MvPolynomial (Fin (r + 1)) K) :
    homogeneousComponent d p = homogeneous_poly_from_coeffs_galois_descent_height_bounds fun e : degree_r_compositions r d => p.coeff e.to_finsupp_exponent := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  simp only [homogeneous_poly_from_coeffs_galois_descent_height_bounds, coeff_sum, coeff_monomial]
  split_ifs with hm
  · have hle : ∀ l, m l ≤ d := fun l => by
      rw [← hm]
      exact Finsupp.le_degree l m
    let e : degree_r_compositions r d := ⟨fun l => ⟨m l, Nat.lt_succ_of_le (hle l)⟩, by
      show ∑ l, m l = d
      rw [← Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
      exact hm⟩
    have he : e.to_finsupp_exponent = m := by
      ext l
      rfl
    rw [Finset.sum_eq_single e (fun e' _ coroot_commutes_with_other_e => if_neg fun h =>
      coroot_commutes_with_other_e (degree_r_compositions.to_finsupp_exponent_injective (h.trans he.symm))) (by simp), if_pos he, he]
  · refine (Finset.sum_eq_zero fun e _ => if_neg fun h => hm ?_).symm
    rw [← h]
    exact e.exponent_degree_equals_d

theorem homogeneous_component_commutes_with_map_galois_descent_height_bounds {K E : Type} [Field K] [Field E] {r : ℕ} (f : K →+* E) (d : ℕ)
    (p : MvPolynomial (Fin (r + 1)) K) : homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem linear_map_kernel_span_equiv {K M N α γ : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] (φ : M →ₗ[K] N) {u : γ → M} {v : α → M}
    (h : Submodule.span K (Set.range u) = Submodule.span K (Set.range v)) :
    (∀ c, φ (u c) = 0) ↔ ∀ a, φ (v a) = 0 := by
  have key : ∀ {β : Type} (x : β → M),
      (∀ c, φ (x c) = 0) ↔ Submodule.span K (Set.range x) ≤ LinearMap.ker φ :=
    fun x => by
      rw [Submodule.span_le, Set.range_subset_iff]
      rfl
  rw [key, key, h]

def monomial_expansion_map_galois_descent_height_bounds (K : Type) [Field K] (r d : ℕ) :
    (degree_r_compositions r d → K) →ₗ[K] MvPolynomial (Fin (r + 1)) K :=
  ∑ e, (monomial e.to_finsupp_exponent).comp (LinearMap.proj e)

theorem monomial_expansion_equals_homogeneous_poly_from_coeffs {K : Type} [Field K] {r d : ℕ} (u : degree_r_compositions r d → K) :
    monomial_expansion_map_galois_descent_height_bounds K r d u = homogeneous_poly_from_coeffs_galois_descent_height_bounds u := by
  simp [monomial_expansion_map_galois_descent_height_bounds, homogeneous_poly_from_coeffs_galois_descent_height_bounds]

theorem log_height_algebra_map_scaling_galois_descent_height_bounds {F F' K ι : Type} [Field F] [Field F'] [NumberField F'] [Field K] [NumberField K]
    [Algebra F F'] [Algebra F K] [Finite ι] (τ : F' →ₐ[F] K) (x : ι → F') :
    logHeight (fun i => τ (x i)) * finrank F F' = finrank F K * logHeight x := by
  letI : Algebra F' K := τ.toRingHom.toAlgebra
  haveI : IsScalarTower F F' K := IsScalarTower.of_algebraMap_eq fun a => (τ.commutes a).symm
  have h1 : logHeight (fun i => algebraMap F' K (x i)) = finrank F' K * logHeight x := log_height_scales_by_degree_galois_descent_height_bounds x
  have h2 := Module.finrank_mul_finrank F F' K
  change logHeight (fun i => algebraMap F' K (x i)) * _ = _
  rw [h1, ← h2]
  push_cast
  ring

variable {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {ι' : Type} [Fintype ι'] {n : ℕ}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}

theorem norm_vector_existence {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (mu_factor : bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : ∀ i, field_extension_data g θ (σ i))
    (analyticity_hyp : ∀ j l, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law j l)
    (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
    [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
    (y : Fin (r + 1) → F') (b : Fin (r + 1)) (hb : y b = 1) (d : ℕ) :
    ∃ (s : ℕ) (w : Fin s → degree_r_compositions r d → F), s ≤ Fintype.card (degree_r_compositions r d) ∧
      (∀ x : Fin (r + 1) → E, (∀ i, ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) = 0) ↔
        ∀ (f : F' →ₐ[F] E) i j,
          aeval x (homogeneousComponent d (substitute_law_into_polynomial (σ i) (law j) fun l => f (y l))) = 0) ∧
      ∀ i e, logHeight₁ (w i e) ≤
        s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F := by
  classical
  letI : Algebra k F' := ((algebraMap F F').comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let K : IntermediateField F E := IntermediateField.normalClosure F F' E
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  haveI : FiniteDimensional ℚ K := Module.Finite.trans F K
  haveI : NumberField K := ⟨⟩
  haveI : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F E, IsScalarTower.algebraMap_apply k F K]
    rfl
  have hτ : ∀ f : F' →ₐ[F] E, ∃ τ : F' →ₐ[F] K, ∀ a, algebraMap K E (τ a) = f a := fun f =>
    ⟨f.codRestrict K.toSubalgebra (fun a => AlgHom.fieldRange_le_normalClosure f ⟨a, rfl⟩), fun a => rfl⟩
  let v : (F' →ₐ[F] K) × ι' × Fin n → degree_r_compositions r d → K :=
    fun a e => (substitute_law_into_polynomial (σ a.2.1) (law a.2.2) fun l => a.1 (y l)).coeff e.to_finsupp_exponent
  have frame_derivative_formula : ∀ (τ : F' →ₐ[F] K) i j e,
      v (τ, i, j) e = τ ((substitute_law_into_polynomial (σ i) (law j) y).coeff e.to_finsupp_exponent) := by
    intro τ i j e
    have := congrArg (fun q => q.coeff e.to_finsupp_exponent) (substitution_commutes_with_ring_map (τ.restrictScalars k) (σ i) (law j) y)
    rw [coeff_map] at this
    exact this.symm
  have h_patch : ∀ (s : K ≃ₐ[F] K) a, ∃ a', ∀ e, s (v a e) = v a' e := by
    rintro s ⟨τ, i, j⟩
    refine ⟨((s : K →ₐ[F] K).comp τ, i, j), fun e => ?_⟩
    rw [frame_derivative_formula, frame_derivative_formula]
    rfl
  set H' : ℝ := (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ F' with h_apply_27
  have hD' : (0 : ℝ) < finrank F F' := by exact_mod_cast Module.finrank_pos
  have prod_ne_zero_3 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hh : ∀ a, logHeight (v a) ≤ finrank F K * H' / finrank F F' := by
    rintro ⟨τ, i, j⟩
    have height_bound_bilinear := log_height_coeff_bound_galois_descent_height_bounds hμ mu_factor hθ (hσ i) (analyticity_hyp j) y b hb
      (fun e : degree_r_compositions r d => e.to_finsupp_exponent)
    have heq := log_height_algebra_map_scaling_galois_descent_height_bounds τ
      (fun e : degree_r_compositions r d => (substitute_law_into_polynomial (σ i) (law j) y).coeff e.to_finsupp_exponent)
    have h_sum_elim_eq_2 : v (τ, i, j) = fun e => τ ((substitute_law_into_polynomial (σ i) (law j) y).coeff e.to_finsupp_exponent) := funext (frame_derivative_formula τ i j)
    rw [h_sum_elim_eq_2, le_div_iff₀ hD', heq]
    exact mul_le_mul_of_nonneg_left height_bound_bilinear (Nat.cast_nonneg _)
  obtain ⟨s, w, hs, h_deformation, hw⟩ := galois_descent_height_bound (F := F) (L := K) v h_patch _ hh
  refine ⟨s, w, hs, fun x => ?_, fun i e => ?_⟩
  · let φ : (degree_r_compositions r d → K) →ₗ[K] E := (aeval x).toLinearMap.comp (monomial_expansion_map_galois_descent_height_bounds K r d)
    have hφ : ∀ u, φ u = aeval x (homogeneous_poly_from_coeffs_galois_descent_height_bounds u) := fun u => by
      simp [φ, monomial_expansion_equals_homogeneous_poly_from_coeffs]
    have complex_sign_to_zmod2 : ∀ (τ : F' →ₐ[F] K) i j, φ (v (τ, i, j)) =
        aeval x (homogeneousComponent d (substitute_law_into_polynomial (σ i) (law j) fun l => algebraMap K E (τ (y l)))) := by
      intro τ i j
      have hm := substitution_commutes_with_ring_map (IsScalarTower.toAlgHom k K E) (σ i) (law j) (fun l => τ (y l))
      simp only [IsScalarTower.coe_toAlgHom, IsScalarTower.coe_toAlgHom'] at hm
      rw [hφ, ← hm, homogeneous_component_commutes_with_map_galois_descent_height_bounds, aeval_map_algebraMap, homogeneous_component_as_sum]
    have hleft : ∀ i, φ (fun e => algebraMap F K (w i e)) =
        ∑ e, algebraMap F E (w i e) * ∏ l, x l ^ (e.1 l : ℕ) := fun i => by
      rw [hφ, aeval_homogeneous_poly]
      simp only [← IsScalarTower.algebraMap_apply]
    simp_rw [← hleft]
    rw [linear_map_kernel_span_equiv φ h_deformation]
    constructor
    · intro h f i j
      obtain ⟨τ, h_third_component_6⟩ := hτ f
      have := h (τ, i, j)
      rw [complex_sign_to_zmod2] at this
      simpa only [h_third_component_6] using this
    · rintro h ⟨τ, i, j⟩
      rw [complex_sign_to_zmod2]
      exact h ((IsScalarTower.toAlgHom F K E).comp τ) i j
  · have h_rat_in_o : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
    have h_finrank_mul_2 : (finrank ℚ F' : ℝ) = finrank ℚ F * finrank F F' := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ F F').symm
    have e1 : (s : ℝ) * (finrank F K * H' / finrank F F') + (s : ℝ) ^ 2 * finrank ℚ K =
        finrank F K * (s * ((g ^ 2 + g) * logHeight y / finrank F F' + (g ^ 2 + g) * (g + 1) * finrank ℚ F) +
          s ^ 2 * finrank ℚ F) := by
      rw [h_rat_in_o, h_apply_27, h_finrank_mul_2]
      field_simp
    exact le_of_mul_le_mul_left ((hw i e).trans_eq e1) prod_ne_zero_3

end valuation_height_bounds_3.derivation_height_main.power_derivative_property
