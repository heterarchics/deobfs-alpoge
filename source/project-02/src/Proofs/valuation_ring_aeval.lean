import Proofs.hensel_dvr_implications

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.valuation_ring_aeval
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

theorem aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {σ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : MvPolynomial σ R}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (f : σ → S) :
    aeval (fun i => r * f i) G = r ^ n * aeval f G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have total_coeff_degree : ∑ i ∈ s.support, s i = n := by
    have := hG.degree_eq_sum_deg_support hs
    simpa [Finsupp.degree] using this.symm
  rw [Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [total_coeff_degree]
  ring

theorem e_aeval_commutes {σ τ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : map φ (aeval f p) = aeval (fun i => map φ (f i)) (map φ p) := by
  rw [MvPolynomial.map_aeval, aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  ext r : 1
  simp [algebraMap_eq]

theorem inverse_series_map_injective {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : quotient_etale_pderiv_vanishing R) : gen_element_of_index_schanuel_main_existence Δ (map φ G) = φ (gen_element_of_index_schanuel_main_existence Δ G) := by
  simp only [gen_element_of_index_schanuel_main_existence, coeff_map]
  exact (MvPolynomial.comp_aeval_apply (f := fun m => G.coeff m) φ.toIntAlgHom Δ).symm


def finite_place_valuation_ring {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

section valuation_subring_data_reduced_basis_valuation
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

theorem element_in_set_via_relation {a : F} : a ∈ finite_place_valuation_ring w ↔ w a ≤ 1 := Iff.rfl

theorem is_unit_valuation_ring_iff {a : finite_place_valuation_ring w} : IsUnit a ↔ w (a : F) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : finite_place_valuation_ring w) : F) ≤ 1 := (u : finite_place_valuation_ring w).2
    have h2 : w (((u⁻¹ : (finite_place_valuation_ring w)ˣ) : finite_place_valuation_ring w) : F) ≤ 1 := ((u⁻¹ : (finite_place_valuation_ring w)ˣ) : finite_place_valuation_ring w).2
    have h3 : w ((u : finite_place_valuation_ring w) : F) * w (((u⁻¹ : (finite_place_valuation_ring w)ˣ) : finite_place_valuation_ring w) : F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]
      simp
    nlinarith [apply_nonneg w ((u : finite_place_valuation_ring w) : F), apply_nonneg w (((u⁻¹ : (finite_place_valuation_ring w)ˣ) : finite_place_valuation_ring w) : F)]
  · intro h
    have ha : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    let b : finite_place_valuation_ring w := ⟨(a : F)⁻¹, by
      show w (a : F)⁻¹ ≤ 1
      rw [map_inv₀, h]
      simp⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, ha])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

theorem valuation_ring_is_local : IsLocalRing (finite_place_valuation_ring w) := IsLocalRing.of_nonunits_add fun a b ha hb => by
  simp only [mem_nonunits_iff, is_unit_valuation_ring_iff] at ha hb ⊢
  have ha' : w (a : F) < 1 := lt_of_le_of_ne a.2 ha
  have hb' : w (b : F) < 1 := lt_of_le_of_ne b.2 hb
  have := (w.add_le a b).trans_lt (max_lt ha' hb')
  push_cast
  exact this.ne

theorem nat_cast_valuation_ring_bound (n : ℕ) : w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

end valuation_subring_data_reduced_basis_valuation

theorem factorial_divides_small {δ : ℕ} (hδ : 3 ≤ δ) : (δ + 2).factorial ∣ small (genus_2 δ) := by
  unfold small
  apply Nat.factorial_dvd_factorial
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
  have h1 : k + 1 ≤ genus_2 (k + 3) := by
    simp only [genus_2, show k + 3 - 1 = k + 2 by omega, Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith
  calc k + 3 + 2 ≤ 4 * genus_2 (k + 3) + 2 := by omega
    _ ≤ (4 * genus_2 (k + 3) + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

theorem unit_discriminant_implies_condition {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) {O : Type}
    [CommRing O] {G : quotient_etale_pderiv_vanishing O} (hG : G.IsHomogeneous δ) (hu : IsUnit (gen_element_of_index_schanuel_main_existence Δ G)) : nonzero_solution_implies_nonvanishing_jacobian G := by
  intro L _ ρ y _ log_height_eq_2
  by_contra hy
  let ρ' : O →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp ρ
  have hz : ∃ z ≠ (0 : Fin 3 → AlgebraicClosure L), braid_vector (map ρ' G) z = 0 := by
    refine ⟨fun i => algebraMap L (AlgebraicClosure L) (y i), ?_, ?_⟩
    · intro h
      apply hy
      funext i
      have := congrFun h i
      simpa using this
    · funext i
      simp only [braid_vector, pderiv_map, aeval_def, eval₂_map, Pi.zero_apply]
      rw [show (algebraMap (AlgebraicClosure L) (AlgebraicClosure L)).comp ρ' =
        (algebraMap L (AlgebraicClosure L)).comp ρ from rfl]
      have := MvPolynomial.eval₂_comp_left (algebraMap L (AlgebraicClosure L)) ρ y (pderiv i G)
      rw [log_height_eq_2 i, map_zero] at this
      exact this.symm
  have := (hΔ.2.2 (AlgebraicClosure L) (map ρ' G) (hG.map ρ')).2 hz
  rw [inverse_series_map_injective] at this
  exact (hu.map ρ').ne_zero this

theorem eval_neg_coeff_zero {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) {R : Type}
    [CommRing R] : gen_element_of_index_schanuel_main_existence Δ (0 : quotient_etale_pderiv_vanishing R) = 0 := by
  have h0 : Δ.coeff 0 = 0 := hΔ.1.coeff_eq_zero (by
    have : 0 < (δ - 1) ^ 2 := pow_pos (by omega) 2
    simp [Finsupp.degree]
    omega)
  have hc : (fun m => (0 : quotient_etale_pderiv_vanishing R).coeff m) = (0 : (Fin 3 →₀ ℕ) → R) := by
    funext m
    simp
  rw [gen_element_of_index_schanuel_main_existence, hc, aeval_zero, constantCoeff_eq, h0,
    map_zero]

theorem main_valuation_result (pair_step_hensel : hensel_laurent_derivatives) (position : local_normalization) (number_field_subalgebra_property_holds : main_statement_prop) {δ : ℕ}
    (def_X : ∀ {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : quotient_etale_pderiv_vanishing O} {X₀ : Fin 3 → O⸨X⸩},
      normalized_hensel_setup δ G₀ X₀ → ∃ D : step_function_structure_matrix_step_filtration_foundations O (genus_2 δ), D.good_hypotheses ∧ D.discriminant_divisibility_discriminant_fiber_algebra (fun _ : Unit => 1) ∧
        ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = special_subalgebra fun i => (X₀ i).map φ)
    {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : delta_polynomial_smooth_singularity_equivalence δ Δ) {F : Type} [Field F]
    [NumberField F] {G : quotient_etale_pderiv_vanishing F} {x : Fin 3 → F} (hG : G.IsHomogeneous δ) (aeval_homogeneous_scaling_span_integrality_transcendence : nonzero_solution_implies_nonvanishing_jacobian G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) {X : Fin 3 → F⸨X⸩} {ρ : F⸨X⸩} (hX : hensel_lift_data G x X ρ) (w : FinitePlace F) (a : F)
    (hw : w (small (genus_2 δ)) = 1) (ha : ∀ m, w (a * G.coeff m) ≤ 1) (h_weight_eq_one_2 : w (gen_element_of_index_schanuel_main_existence Δ (C a * G)) = 1) :
    height_bounds_product_formula (genus_2 δ) (special_subalgebra X) w.1 := by
  classical
  have : IsLocalRing (finite_place_valuation_ring w) := valuation_ring_is_local w
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, eval_neg_coeff_zero hδ hΔ, map_zero] at h_weight_eq_one_2
    exact zero_ne_one h_weight_eq_one_2
  obtain ⟨G₁, hG₁⟩ : C a * G ∈ Set.range (MvPolynomial.map (finite_place_valuation_ring w).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hb
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [element_in_set_via_relation]
    change w ((C a * G).coeff m) ≤ 1
    rw [coeff_C_mul]
    exact ha m
  have h_weighted_hom_2 : G₁.IsHomogeneous δ := by
    refine IsHomogeneous.of_map (f := (finite_place_valuation_ring w).subtype) Subtype.val_injective ?_
    rw [show (MvPolynomial.map (finite_place_valuation_ring w).subtype G₁) = C a * G from hG₁]
    simpa using hG.C_mul a
  have hu : IsUnit (gen_element_of_index_schanuel_main_existence Δ G₁) := by
    rw [is_unit_valuation_ring_iff]
    have := inverse_series_map_injective (finite_place_valuation_ring w).subtype Δ G₁
    rw [hG₁] at this
    rw [show ((gen_element_of_index_schanuel_main_existence Δ G₁ : finite_place_valuation_ring w) : F) = (finite_place_valuation_ring w).subtype (gen_element_of_index_schanuel_main_existence Δ G₁) from rfl, ← this, h_weight_eq_one_2]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w (x j)) Finset.univ_nonempty
  have hxi : x i ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    intro h0
    have := hi j (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hj (by simpa using le_antisymm this (apply_nonneg w _))
  have hpos : 0 < w (x i) := FinitePlace.pos_iff.2 hxi
  let x₁ : Fin 3 → finite_place_valuation_ring w := fun j => ⟨(x i)⁻¹ * x j, by
    rw [element_in_set_via_relation, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hi j (Finset.mem_univ _)⟩
  have hx₁ : ∀ j, ((x₁ j : finite_place_valuation_ring w) : F) = (x i)⁻¹ * x j := fun j => rfl
  have heval : eval x₁ G₁ = 0 := by
    apply Subtype.val_injective
    change (finite_place_valuation_ring w).subtype (eval x₁ G₁) = 0
    rw [show eval x₁ G₁ = eval₂ (RingHom.id _) x₁ G₁ from rfl, hom_eval₂, RingHom.comp_id, ← eval_map, hG₁,
      eval_mul, eval_C]
    have := aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hG (x i)⁻¹ x
    have h2 : eval (fun j => (x i)⁻¹ * x j) G = 0 := by
      have h3 : eval x G = aeval x G := rfl
      change aeval (fun j => (x i)⁻¹ * x j) G = 0
      rw [this, ← h3, hx, mul_zero]
    rw [show (fun j => (finite_place_valuation_ring w).subtype (x₁ j)) = fun j => (x i)⁻¹ * x j from rfl, h2, mul_zero]
  have hunit : IsUnit (x₁ i) := by
    rw [is_unit_valuation_ring_iff, hx₁, inv_mul_cancel₀ hxi, map_one]
  have hfac : IsUnit (((δ + 2).factorial : ℕ) : finite_place_valuation_ring w) := by
    rw [is_unit_valuation_ring_iff]
    obtain ⟨k, hk⟩ := factorial_divides_small hδ
    rw [hk, Nat.cast_mul, map_mul] at hw
    have h1 := nat_cast_valuation_ring_bound w (δ + 2).factorial
    have h2 := nat_cast_valuation_ring_bound w k
    push_cast
    nlinarith [apply_nonneg w (((δ + 2).factorial : ℕ) : F), apply_nonneg w (k : F)]
  obtain ⟨M, c, X₁, h_eval_eq_zero, h_position_result⟩ := position δ (finite_place_valuation_ring w) G₁ x₁ h_weighted_hom_2 (unit_discriminant_implies_condition hΔ h_weighted_hom_2 hu)
    heval ⟨i, hunit⟩ hfac
  obtain ⟨D, h_etale_chart_2, h_norm_bound_6, norm_quotient_ge_one⟩ := def_X h_position_result
  obtain ⟨ρ₁, hb₁⟩ := h_position_result.2.2.2.2.2
  have hbF := ((pair_step_hensel δ (finite_place_valuation_ring w) _ h_position_result.1).2 _ X₁ ρ₁ hb₁).2.1 F (finite_place_valuation_ring w).subtype
  let M' : GL (Fin 3) F := Matrix.GeneralLinearGroup.map (finite_place_valuation_ring w).subtype M
  have det_bound_divisibility : ((x i) • M'.1).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hxi) (Matrix.GeneralLinearGroup.det_ne_zero M')
  let N : GL (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero ((x i) • M'.1) det_bound_divisibility
  have hc₂ : (c : F) * a * ((x i) ^ δ)⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ha0) (inv_ne_zero (pow_ne_zero _ hxi))
    intro h0
    exact c.ne_zero (Subtype.val_injective h0)
  have h_sum_elim_eq_2 : (fun k => MvPolynomial.map (finite_place_valuation_ring w).subtype
      (((M : Matrix (Fin 3) (Fin 3) (finite_place_valuation_ring w)).map C *ᵥ MvPolynomial.X) k)) =
      (M'.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) := by
    funext k
    simp [M', mulVec, dotProduct]
  have hNX : (N.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) =
      fun k => C (x i) * (M'.1.map C *ᵥ MvPolynomial.X) k := by
    funext k
    simp [N, Matrix.GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have heq : MvPolynomial.map (finite_place_valuation_ring w).subtype
      (C (c : finite_place_valuation_ring w) * aeval ((M : Matrix (Fin 3) (Fin 3) (finite_place_valuation_ring w)).map C *ᵥ MvPolynomial.X) G₁) =
      C ((Units.mk0 _ hc₂ : Fˣ) : F) * aeval (N.1.map C *ᵥ MvPolynomial.X) G := by
    rw [map_mul, map_C, e_aeval_commutes, h_sum_elim_eq_2, hG₁, hNX, aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hG, map_mul, aeval_C,
      algebraMap_eq, Units.val_mk0]
    simp only [← mul_assoc, ← C_pow, ← C_mul]
    congr 2
    field_simp
    rfl
  obtain ⟨hreg, ρ', hb'⟩ := ((pair_step_hensel δ F _ (h_position_result.1.map (finite_place_valuation_ring w).subtype)).2 _ _ _ hbF).2.2.2.1 N
    (Units.mk0 _ hc₂) G heq
  have h_descent_approx : N.1 *ᵥ ((finite_place_valuation_ring w).subtype ∘ ![0, 1, 0]) = x := by
    funext k
    have h1 := RingHom.map_mulVec (finite_place_valuation_ring w).subtype (M : Matrix (Fin 3) (Fin 3) (finite_place_valuation_ring w)) ![0, 1, 0] k
    rw [h_eval_eq_zero] at h1
    have h2 : N.1 = (x i) • M'.1 := rfl
    rw [h2, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have h3 : M'.1 = (M : Matrix (Fin 3) (Fin 3) (finite_place_valuation_ring w)).map (finite_place_valuation_ring w).subtype := rfl
    rw [h3, ← h1]
    change x i * ((x i)⁻¹ * x k) = x k
    field_simp
  rw [h_descent_approx] at hb'
  have log_height_eq_2 : braid_vector G x ≠ 0 := by
    intro h
    apply hx0
    refine aeval_homogeneous_scaling_span_integrality_transcendence F (RingHom.id F) x hx fun k => ?_
    exact congrFun h k
  obtain ⟨μ, Φ, hΦ, is_unit_preserved_under_ring_map⟩ := ((pair_step_hensel δ F G hG).2 x X ρ hX).2.2.2.2 (Field.toIsField F) hx0 log_height_eq_2 _ ρ' hb'
  have hg : 0 < genus_2 δ := Nat.choose_pos (by omega)
  exact number_field_subalgebra_property_holds F (genus_2 δ) (special_subalgebra X) w (finite_place_valuation_ring w) D μ Φ hg (fun _ => Iff.rfl) hw h_etale_chart_2 h_norm_bound_6 hΦ
    (is_unit_preserved_under_ring_map.trans (hreg.trans (norm_quotient_ge_one F (finite_place_valuation_ring w).subtype).symm))

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.valuation_ring_aeval
