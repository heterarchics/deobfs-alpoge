module
public import Proofs.perturbed_ratio_frames
public import Proofs.finite_place_valuation_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
open NumberField MvPolynomial Module diophantine_approximation_height_bounds bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace valuation_aeval_commutes

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem aeval_congr {R L σ : Type} [CommSemiring R] [CommSemiring L] [Algebra R L] {f f' : σ → L}
    (h : ∀ i, f i = f' i) (q : MvPolynomial σ R) : aeval f q = aeval f' q := by
  rw [funext h]

theorem valuation_zero_at_zero_valuation_residue_field_approximation {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem _)]
  exact map_zero z.φ

theorem ring_hom_preserves_one_discriminant_height_main {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem _)]
  exact map_one z.φ

theorem valuation_val_mul {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_mul]
  rfl

theorem val_add_height_bound_valuation_framework {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (add_mem hx hy), val_agrees_with_phi_height_bound_roth_theorem_2 z hx, val_agrees_with_phi_height_bound_roth_theorem_2 z hy, ← map_add]
  rfl

theorem val_sum_on_A {K F ι : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, valuation_zero_at_zero_valuation_residue_field_approximation z]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ z.A := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, val_add_height_bound_valuation_framework z (hx i (Finset.mem_insert_self i s)) (sum_mem hs),
      ih hs]

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {K F σ : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (μ : MvPolynomial σ ℤ) : aeval x μ ∈ z.A ∧ z.val (aeval x μ) = aeval (fun i => z.val (x i)) μ := by
  let xa : σ → z.A := fun i => ⟨x i, hx i⟩
  have h : aeval x μ = (aeval xa μ : z.A) :=
    (MvPolynomial.comp_aeval_apply (f := xa) (z.A.subtype : z.A →+* K).toIntAlgHom μ).symm
  have hm : aeval x μ ∈ z.A := h ▸ (aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hm]
  have h2 : (⟨aeval x μ, hm⟩ : z.A) = aeval xa μ := Subtype.ext h
  rw [h2]
  refine (MvPolynomial.comp_aeval_apply (f := xa) z.φ.toIntAlgHom μ).trans ?_
  exact aeval_congr (fun i => (val_agrees_with_phi_height_bound_roth_theorem_2 z (hx i)).symm) μ

theorem valuation_commutes_aeval_poly_int {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {x : K} (hx : x ∈ z.A)
    (μ : Polynomial ℤ) : Polynomial.aeval x μ ∈ z.A ∧ z.val (Polynomial.aeval x μ) = Polynomial.aeval (z.val x) μ := by
  let xa : z.A := ⟨x, hx⟩
  have h : Polynomial.aeval x μ = (Polynomial.aeval xa μ : z.A) :=
    Polynomial.aeval_algHom_apply (z.A.subtype : z.A →+* K).toIntAlgHom xa μ
  have hm : Polynomial.aeval x μ ∈ z.A := h ▸ (Polynomial.aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z hm, val_agrees_with_phi_height_bound_roth_theorem_2 z hx]
  have h2 : (⟨Polynomial.aeval x μ, hm⟩ : z.A) = Polynomial.aeval xa μ := Subtype.ext h
  rw [h2]
  exact (Polynomial.aeval_algHom_apply z.φ.toIntAlgHom xa μ).symm

theorem aeval_coe_eq {C σ : Type} [Field C] [CharZero C] (K : IntermediateField ℚ C) (v : σ → K) (μ : MvPolynomial σ ℤ) :
    ((aeval v μ : K) : C) = aeval (fun i => (v i : C)) μ :=
  MvPolynomial.comp_aeval_apply (f := v) (K.val : K →+* C).toIntAlgHom μ

theorem aeval_option_map {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (x : Fin (r + 1) → L) :
    aeval x (derivations_and_power_series_independence.eval_poly_ring_hom θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  refine (MvPolynomial.comp_aeval_apply
    (f := fun o : Option (Fin (r + 1)) => o.elim (C θ) (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k))
    (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L).toRingHom.toIntAlgHom q).trans ?_
  refine aeval_congr (fun o => ?_) q
  cases o with
  | none => exact aeval_C x θ
  | some l => exact aeval_X x l

theorem max_one_pow_product_two_index_bound {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) {q₀ q₁ : κ}
    (hq : q₀ ≠ q₁) : max 1 (f (t q₀)) ^ g * max 1 (f (t q₁)) ^ g ≤ product_of_max_norms f g t := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun q => max 1 (f (t q)) ^ g)
    (Finset.subset_univ {q₀, q₁}) (fun i _ => by positivity) (fun i _ _ => one_le_pow₀ (le_max_left _ _))
  rwa [Finset.prod_pair hq] at h

theorem product_of_max_norms_nonneg {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : 0 ≤ product_of_max_norms f g t :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem monomial_size_bound_monomial_size_bound_group_3 {F σ : Type} [Field F] (f : AbsoluteValue F ℝ) {g : ℕ} (m : σ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ g) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, f (x i) ≤ T) :
    f (∏ i ∈ m.support, x i ^ m i) ≤ T ^ g := by
  rw [map_prod]
  calc ∏ i ∈ m.support, f (x i ^ m i) ≤ ∏ i ∈ m.support, T ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => apply_nonneg f _) fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg f _) (hx i) _
    _ = T ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ g := pow_le_pow_right₀ hT hm

theorem infinite_place_aeval_bound {F σ : Type} [Field F] [NumberField F] (v : InfinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : bounded_height_number_field_structure g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, v (x i) ≤ T) :
    v (aeval x q) ≤ 2 ^ g * T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc v (∑ m ∈ q.support, algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i)
        ≤ ∑ m ∈ q.support, v (algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i) :=
          AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ) * T ^ g := Finset.sum_le_sum fun m hm => by
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (monomial_size_bound_monomial_size_bound_group_3 v.1 m ((le_totalDegree hm).trans hq.1) x hT hx)
          (apply_nonneg v _) (by positivity)
        rw [eq_intCast, InfinitePlace.map_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ = (∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ)) * T ^ g := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 ^ g * T ^ g := mul_le_mul_of_nonneg_right (by exact_mod_cast hq.2) (by positivity)

theorem finite_place_poly_eval_bound {F σ : Type} [Field F] [NumberField F] (w : FinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : bounded_height_number_field_structure g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, w (x i) ≤ T) :
    w (aeval x q) ≤ T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ (by positivity) fun m hm => ?_
  rw [map_mul]
  calc w (algebraMap ℤ F (q.coeff m)) * w (∏ i ∈ m.support, x i ^ m i) ≤ 1 * T ^ g :=
        mul_le_mul (number_theoretic_property_implies_schwarz_lemma.finite_place_integral_bounded w isIntegral_algebraMap)
          (monomial_size_bound_monomial_size_bound_group_3 w.1 m ((le_totalDegree hm).trans hq.1) x hT hx) (apply_nonneg w _) zero_le_one
    _ = T ^ g := one_mul _

end valuation_aeval_commutes

open valuation_aeval_commutes

variable (S : number_field_setup) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem generator_membership_in_admissible_set {F : Type} [Field F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F)
    (hx : ∀ b, pad_with_one (combined_field_map θ lam y) b ∈ z.A) (j : Fin N) (l : Fin (S.r + 1)) : evaluation_2 S θ lam y j l ∈ z.A := by
  by_cases h0 : y (j, l) = 0
  · have h : evaluation_2 S θ lam y j l = 0 := Subtype.ext h0
    rw [h]
    exact zero_mem _
  · have h := hx (Fintype.equivFin _ (some (.inr (j, l)))).succ
    convert h using 1
    apply Subtype.ext
    simp [pad_with_one, cons_one_nonzero_or_one, nonzero_or_one_schanuel_main_existence, combined_field_map, evaluation_2, h0]

theorem existence_nonzero_annihilating_polynomial (g : ℕ) (hS : S.setup_satisfies_conditions g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (is_homogeneous_2 : ∀ i, bounded_algebraic_dependence g fun _ : Unit => lam i) {F : Type} [Field F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F)
    (theta_le_ssup : theta_as_generated_ring_element S θ lam y hθ ∈ z.A) (h_lam_bound_2 : ∀ ia, lambda_element_in_generated_ring S θ lam y ia ∈ z.A)
    (q : Option (Fin p × Fin S.ω.g)) :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_number_field_structure g μ ∧ aeval (fun _ => evaluation_map_option S θ lam y hθ z q) μ = 0 := by
  obtain ⟨_, hD, -⟩ := hS
  rcases q with _ | ia
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := hD.2.1
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => theta_as_generated_ring_element S θ lam y hθ) μ = 0 := by
      apply Subtype.val_injective
      rw [aeval_coe_eq (gen (combined_field_map θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (theta_as_generated_ring_element S θ lam y hθ)) μ = 0
    rw [← (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z _ (fun _ => theta_le_ssup) μ).2, hc, valuation_zero_at_zero_valuation_residue_field_approximation]
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := is_homogeneous_2 ia
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => lambda_element_in_generated_ring S θ lam y ia) μ = 0 := by
      apply Subtype.val_injective
      rw [aeval_coe_eq (gen (combined_field_map θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => lam ia) (algebraMap S.E C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (lambda_element_in_generated_ring S θ lam y ia)) μ = 0
    rw [← (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z _ (fun _ => h_lam_bound_2 ia) μ).2, hc, valuation_zero_at_zero_valuation_residue_field_approximation]

theorem nonvanishing_propagation_schanuel_main_existence (g : ℕ) (hS : S.setup_satisfies_conditions g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (o : Fin N → Fin (S.r + 1)) (hy : ∀ j, S.ω.base_point_condition (o j) (fun l => y (j, l))) {F : Type} [Field F]
    [NumberField F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F) (theta_le_ssup : theta_as_generated_ring_element S θ lam y hθ ∈ z.A)
    (hx : ∀ b, pad_with_one (combined_field_map θ lam y) b ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (evaluation_2 S θ lam y j b) ≠ 0) (l : Fin (S.r + 1)) (hl : l ∈ S.ω.Λ b) :
    z.val (evaluation_2 S θ lam y j l) ≠ 0 := by
  obtain ⟨_, hD, -⟩ := hS
  have hρ := hD.2.2.2.2.2.2.1
  have hxA : ∀ l, evaluation_2 S θ lam y j l ∈ z.A := generator_membership_in_admissible_set S θ lam y z hx j
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb : PowerBasis ℚ S.k := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have bounded_integral_power_and_root : Polynomial.aeval (z.val (theta_as_generated_ring_element S θ lam y hθ)) (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval (z.val (theta_as_generated_ring_element S θ lam y hθ)) (minpoly ℚ θ) = 0
    obtain ⟨d, hd, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ θ)
    have aeval_minpoly_zero : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ θ)
    have one_minus_eps_commutes_with_ad : Polynomial.aeval (theta_as_generated_ring_element S θ lam y hθ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 := by
      apply Subtype.val_injective
      have h1 := Polynomial.aeval_algHom_apply ((gen (combined_field_map θ lam y)).val : gen (combined_field_map θ lam y) →+* C).toIntAlgHom
        (theta_as_generated_ring_element S θ lam y hθ) (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      have h2 := Polynomial.aeval_algHom_apply (algebraMap S.k C).toIntAlgHom θ
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      rw [aeval_minpoly_zero, map_zero] at h2
      exact h1.symm.trans h2
    have hQz := (valuation_commutes_aeval_poly_int z theta_le_ssup
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))).2
    rw [one_minus_eps_commutes_with_ad, valuation_zero_at_zero_valuation_residue_field_approximation] at hQz
    have h3 := hQz.symm
    rw [← Polynomial.aeval_map_algebraMap ℚ, hQ, ← algebraMap_smul ℚ d (minpoly ℚ θ), map_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by simpa using nonZeroDivisors.ne_zero hd)
  letI : Algebra S.k F := (pb.lift _ bounded_integral_power_and_root).toRingHom.toAlgebra
  have hσ : algebraMap S.k F θ = z.val (theta_as_generated_ring_element S θ lam y hθ) := pb.lift_gen _ bounded_integral_power_and_root
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval (fun l => z.val (evaluation_2 S θ lam y j l)) (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, -, hq⟩ := hρ i
    have frame_derivative_formula := valuation_commutes_with_aeval_algebraic_independence_derivations_2 z (fun o : Option (Fin (S.r + 1)) => o.elim (theta_as_generated_ring_element S θ lam y hθ) (evaluation_2 S θ lam y j))
      (by rintro (_ | l); exacts [theta_le_ssup, hxA l]) q
    have h0 : aeval (fun o : Option (Fin (S.r + 1)) => o.elim (theta_as_generated_ring_element S θ lam y hθ) (evaluation_2 S θ lam y j)) q = 0 := by
      apply Subtype.val_injective
      rw [aeval_coe_eq (gen (combined_field_map θ lam y))]
      have h := (hy j).2.2 i
      rw [← hq, aeval_option_map] at h
      refine (aeval_congr (fun o => ?_) q).trans h
      cases o <;> rfl
    rw [← hq, aeval_option_map, hσ]
    refine (aeval_congr (fun o => ?_) q).trans (frame_derivative_formula.2.symm.trans (by rw [h0, valuation_zero_at_zero_valuation_residue_field_approximation]))
    cases o <;> rfl
  have opaque_X_property_from_group_data : has_empty_index S.ω.Λ (fun l => z.val (evaluation_2 S θ lam y j l)) := by
    refine ⟨o j, (hy j).1, ?_⟩
    have h1 : evaluation_2 S θ lam y j (o j) = 1 := Subtype.ext (hy j).2.1
    simp only [h1, ring_hom_preserves_one_discriminant_height_main]
    exact one_ne_zero
  exact S.ω.unit F _ house_zero_eq_zero_house_function_and_theta_polynomials opaque_X_property_from_group_data b hb l hl

private theorem generator_ratio_polynomial_decomposition (g : ℕ) (hS : S.setup_satisfies_conditions g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    {F : Type} [Field F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F)
    (hA : ∀ t ∈ specialization_set S θ lam y hθ n shift_deriv, t ∈ z.A) (hx : ∀ b, pad_with_one (combined_field_map θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (evaluation_2 S θ lam y j b) ≠ 0) (i : Fin p) (l : Fin (S.r + 1)) :
    ∃ qs : Fin S.ω.g → MvPolynomial (Option (Fin (S.r + 1))) ℤ, (∀ a, bounded_height_number_field_structure g (qs a)) ∧
      z.val (generated_ring_element_from_sum S θ lam y hθ j b i l) = ∑ a, evaluation_map_option S θ lam y hθ z (some (i, a)) *
        aeval (fun o : Option (Fin (S.r + 1)) => o.elim (evaluation_map_option S θ lam y hθ z none)
          fun m => z.val (evaluation_2 S θ lam y j m) / z.val (evaluation_2 S θ lam y j b)) (qs a) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hc : ∀ a, ∃ q, bounded_height_number_field_structure g q ∧ derivations_and_power_series_independence.eval_poly_ring_hom θ q = S.ω.c a b l :=
    fun a => hD.2.2.2.2.2.2.2 a b l
  choose qs hqs using hc
  refine ⟨qs, fun a => (hqs a).1, ?_⟩
  have hxA : ∀ m, evaluation_2 S θ lam y j m ∈ z.A := generator_membership_in_admissible_set S θ lam y z hx j
  have h_witness_85 : ∀ m, var_inr S θ lam y j b m 0 ∈ z.A := fun m => hA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, b, m, 0))))))))
  have hermitian_matrix_eq : theta_as_generated_ring_element S θ lam y hθ ∈ z.A := hA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have inverse_in_a_prime : ∀ ia, lambda_element_in_generated_ring S θ lam y ia ∈ z.A := fun ia => hA _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia))))
  have hpb : evaluation_2 S θ lam y j b ≠ 0 := fun h => hb (by rw [h, valuation_zero_at_zero_valuation_residue_field_approximation])
  have tuple_product_eq : ∀ m, var_inr S θ lam y j b m 0 = evaluation_2 S θ lam y j m / evaluation_2 S θ lam y j b := fun m => by
    simp [var_inr]
  have h_fderiv_dot : ∀ m, z.val (var_inr S θ lam y j b m 0) =
      z.val (evaluation_2 S θ lam y j m) / z.val (evaluation_2 S θ lam y j b) := by
    intro m
    refine eq_div_of_mul_eq hb ?_
    rw [← valuation_val_mul z (h_witness_85 m) (hxA b), tuple_product_eq, div_mul_cancel₀ _ hpb]
  let ex : Option (Fin (S.r + 1)) → gen (combined_field_map θ lam y) :=
    fun o => o.elim (theta_as_generated_ring_element S θ lam y hθ) fun m => var_inr S θ lam y j b m 0
  have h_ex_in_a : ∀ o, ex o ∈ z.A := by
    rintro (_ | m)
    exacts [hermitian_matrix_eq, h_witness_85 m]
  have fiber_product_construction : generated_ring_element_from_sum S θ lam y hθ j b i l = ∑ a, lambda_element_in_generated_ring S θ lam y (i, a) * aeval ex (qs a) := by
    apply Subtype.val_injective
    show ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) = _
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, aeval_coe_eq (gen (combined_field_map θ lam y))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (hqs a).2, aeval_option_map]
    refine congrArg₂ (· * ·) rfl (aeval_congr (fun o => ?_) _)
    cases o with
    | none => rfl
    | some m => simp [ex, var_inr, evaluation_2]
  rw [fiber_product_construction, val_sum_on_A z _ _ fun a _ => mul_mem (inverse_in_a_prime _) (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z ex h_ex_in_a _).1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [valuation_val_mul z (inverse_in_a_prime _) (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z ex h_ex_in_a _).1, (valuation_commutes_with_aeval_algebraic_independence_derivations_2 z ex h_ex_in_a _).2]
  refine congrArg₂ (· * ·) rfl (aeval_congr (fun o => ?_) _)
  cases o with
  | none => rfl
  | some m => exact h_fderiv_dot m

theorem infinite_place_generator_value_bound (g : ℕ) (hS : S.setup_satisfies_conditions g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F)
    (hA : ∀ t ∈ specialization_set S θ lam y hθ n shift_deriv, t ∈ z.A) (hx : ∀ b, pad_with_one (combined_field_map θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (evaluation_2 S θ lam y j b) ≠ 0) (v : InfinitePlace F)
    (log_height_rational_bound : ∀ l, v (z.val (evaluation_2 S θ lam y j l) / z.val (evaluation_2 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    v (z.val (generated_ring_element_from_sum S θ lam y hθ j b i l)) ≤
      S.ω.g * 2 ^ g * product_of_max_norms (fun x => v x) g (evaluation_map_option S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := generator_ratio_polynomial_decomposition S θ lam y g hS hθ n shift_deriv z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (v (evaluation_map_option S θ lam y hθ z none)) := le_max_left _ _
  refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 2 ^ g * product_of_max_norms (fun x => v x) g (evaluation_map_option S θ lam y hθ z)) fun a _ => ?_).trans (le_of_eq ?_))
  · rw [map_mul]
    refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
      (infinite_place_aeval_bound v (qs a) (hqs a) _ hT ?_) (apply_nonneg v _) (by positivity)).trans ?_
    · rintro (_ | m)
      · exact le_max_right _ _
      · exact (log_height_rational_bound m).trans hT
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (max_one_pow_product_two_index_bound (fun x => v x) g _ (Option.some_ne_none _))
        (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem finite_place_generator_value_bound (g : ℕ) (hS : S.setup_satisfies_conditions g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (shift_deriv : Basis (Fin d) (gen (combined_field_map θ lam y)) (Derivation ℚ (gen (combined_field_map θ lam y)) (gen (combined_field_map θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : pointed_stalk_hom (gen (combined_field_map θ lam y)) F)
    (hA : ∀ t ∈ specialization_set S θ lam y hθ n shift_deriv, t ∈ z.A) (hx : ∀ b, pad_with_one (combined_field_map θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (evaluation_2 S θ lam y j b) ≠ 0) (w : FinitePlace F)
    (log_height_rational_bound : ∀ l, w (z.val (evaluation_2 S θ lam y j l) / z.val (evaluation_2 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    w (z.val (generated_ring_element_from_sum S θ lam y hθ j b i l)) ≤ product_of_max_norms (fun x => w x) g (evaluation_map_option S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := generator_ratio_polynomial_decomposition S θ lam y g hS hθ n shift_deriv z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (w (evaluation_map_option S θ lam y hθ z none)) := le_max_left _ _
  refine number_theoretic_property_implies_schwarz_lemma.finite_place_sum_le_bound w _ _ (product_of_max_norms_nonneg _ g _) fun a _ => ?_
  rw [map_mul]
  refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
    (finite_place_poly_eval_bound w (qs a) (hqs a) _ hT ?_) (apply_nonneg w _) (by positivity)).trans
    (max_one_pow_product_two_index_bound (fun x => w x) g _ (Option.some_ne_none _))
  rintro (_ | m)
  · exact le_max_right _ _
  · exact (log_height_rational_bound m).trans hT

end valuation_height_bounds_3.derivation_height_main.schanuel_main_existence_2
