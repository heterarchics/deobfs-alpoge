module
public import Proofs.growth_function_bounds_4
public import Proofs.hilbert_series_quotient_tensor
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift

open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation bounded_height_framework_2.graded_localization_algebra bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.gaussian_theta_transformations Fintype
open scoped Nat

variable {g : ℕ}

section Laws

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem natCast_isDiv {σ : Type} {g : ℕ} (m : ℕ) (hm : m ≤ 2 ^ g) :
    bounded_height_number_field_conditions g (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 m (by simpa using hm)

private theorem one_has_property {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  simpa using natCast_isDiv (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem isDiv_mul {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P)
    (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem isDiv_pow {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) (k : ℕ) :
    bounded_height_number_field_conditions (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem isDiv_sum {σ τ : Type} {g : ℕ} (S : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ j ∈ S, bounded_height_number_field_conditions g (f j)) : bounded_height_number_field_conditions (g + S.card) (∑ j ∈ S, f j) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S f hf).1

private theorem isDiv_det {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ a b, bounded_height_number_field_conditions g (M a b)) :
    bounded_height_number_field_conditions (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

private theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hle : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, poly_degree_monotone_algebraic_independence_bounding hle hb, he⟩

private theorem ring_hom_commutes_with_aeval_gaussian_theta_transformations {R S Λ : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Λ → R)
    (P : MvPolynomial Λ ℤ) : f (aeval w P) = aeval (fun l => f (w l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

end Laws

section step_finite_decomposition

variable {G : ℕ → ℕ} (hG : good_basis_data G) (s : ℕ)
include hG

private theorem iterate_monotone_bound_lead_degree_growth_bounds {i x : ℕ} (h : x ≤ (G^[i] s + 2) ^ (G^[i] s + 2)) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact h.trans (hG.2 _)

private theorem growth_function_iterates_monotone {i j : ℕ} (hij : i ≤ j) : G^[i] s ≤ G^[j] s := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (iterate_monotone_bound_lead_degree_growth_bounds hG s ?_)
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

private theorem le_iterate_G_mono_right {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) : x ≤ G^[j] s :=
  hx.trans (growth_function_iterates_monotone hG s hij)

private theorem iterate_G_product_bound {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x ^ y ≤ G^[i + 1] s :=
  iterate_monotone_bound_lead_degree_growth_bounds hG s ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem iterate_G_square_plus_two_bound {i x : ℕ} (hx : x ≤ (G^[i] s + 2) ^ 2) : x ≤ G^[i + 1] s :=
  iterate_monotone_bound_lead_degree_growth_bounds hG s (hx.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem iterate_G_sum_bound {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x + y ≤ G^[i + 1] s :=
  iterate_G_square_plus_two_bound hG s (by nlinarith)

private theorem iterate_G_mul_bound {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x * y ≤ G^[i + 1] s :=
  iterate_G_square_plus_two_bound hG s (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem iterate_G_factorial_bound {i x : ℕ} (hx : x ≤ G^[i] s) : x ! ≤ G^[i + 1] s :=
  (Nat.factorial_le_pow x).trans (iterate_G_product_bound hG s hx hx)

private theorem iterate_G_at_least_two {i : ℕ} (hi : 1 ≤ i) : 2 ≤ G^[i] s := by
  refine le_iterate_G_mono_right hG s (i := 1) ?_ hi
  rw [Function.iterate_one]
  exact (Nat.le_add_left 2 s).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))

end step_finite_decomposition

section nonvanishing_index_type_height_bound_algebraic_independence

private theorem ideal_span_det_eq_top {B B' J C : Type} [CommRing B] [CommRing B'] [Algebra ℚ B'] [Algebra B B']
    [Finite C] (v : J → C → B) {r N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ (A : Type) [Field A] (x : B →+* A), (N₀ : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b j => x (v (β b) j)) :
    Ideal.span (Set.range fun p : (Fin r → J) × (Fin r → C) =>
      algebraMap B B' (Matrix.of fun a b => v (p.1 b) (p.2 a)).det) = ⊤ := by
  classical
  by_contra kernel_nonzero
  obtain ⟨𝔪, h_ne_top_2, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
  let x : B →+* 𝔪.ResidueField := (algebraMap B' 𝔪.ResidueField).comp (algebraMap B B')
  have hN : (N₀ : 𝔪.ResidueField) ≠ 0 := by
    rw [← map_natCast ((algebraMap B' 𝔪.ResidueField).comp (algebraMap ℚ B')) N₀]
    exact (map_ne_zero _).mpr (by exact_mod_cast hN₀.ne')
  obtain ⟨β, hβ⟩ := h _ x hN
  obtain ⟨γ, hγ⟩ := independent_rows_have_nonsingular_submatrix (fun b j => x (v (β b) j)) hβ
  apply hγ
  have hmem : algebraMap B B' (Matrix.of fun a b => v (β b) (γ a)).det ∈ 𝔪 :=
    hle (Ideal.subset_span ⟨(β, γ), rfl⟩)
  have h0 := (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mpr hmem
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  exact h0

private theorem linear_independent_from_det_nonzero {B A J C : Type} [CommRing B] [Field A] (x : B →+* A)
    (v : J → C → B) {r : ℕ} (β : Fin r → J) (γ : Fin r → C)
    (h : x (Matrix.of fun a b => v (β b) (γ a)).det ≠ 0) :
    LinearIndependent A fun b j => x (v (β b) j) := by
  rw [RingHom.map_det] at h
  have hcols := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine LinearIndependent.of_comp (LinearMap.funLeft A A γ) ?_
  have e : (LinearMap.funLeft A A γ) ∘ (fun b j => x (v (β b) j)) =
      fun b => Matrix.transpose (x.mapMatrix (Matrix.of fun a b => v (β b) (γ a))) b := by
    funext b a
    rfl
  rw [e]
  exact hcols

end nonvanishing_index_type_height_bound_algebraic_independence

section Hull

variable {R K Λ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] (w : Λ → R) (h : R)

private abbrev option_to_field_elem : Option Λ → K := fun o => o.elim (algebraMap R K h)⁻¹ fun l => algebraMap R K (w l)

private theorem algebra_map_mem_range (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (a : R) :
    algebraMap R K a ∈ adjoin_range_bounded_integral_presentation (option_to_field_elem (K := K) w h) := by
  obtain ⟨P, rfl⟩ := hw a
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp =>
    simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (f := option_to_field_elem (K := K) w h) (some l)))

private theorem inverse_d_mem_range {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) :
    (algebraMap R K d)⁻¹ ∈ adjoin_range_bounded_integral_presentation (option_to_field_elem (K := K) w h) := by
  rw [hd, mul_inv, ← map_natCast (algebraMap ℚ K), ← map_inv₀]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self (f := option_to_field_elem (K := K) w h) none))

private theorem integral_elem_mem_range (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) (z : annihilated_subgroup (adjoin_inverse_eval K d) K) :
    (z : K) ∈ adjoin_range_bounded_integral_presentation (option_to_field_elem (K := K) w h) := by
  have hB : ∀ b : adjoin_inverse_eval K d, (b : K) ∈ adjoin_range_bounded_integral_presentation (option_to_field_elem (K := K) w h) := by
    rintro ⟨b, hb⟩
    change b ∈ _
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact inverse_d_mem_range w h hd
    | algebraMap a => exact algebra_map_mem_range w h hw a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨z, hz⟩ := z
  change z ∈ _
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    change ((m : K))⁻¹ ∈ _
    rw [← map_natCast (algebraMap ℚ K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Hull

theorem main_existence_theorem_simultaneous_vanishing_lift_3 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : good_basis_data G) (hA : group_hypotheses_conjunction G) {s : ℕ}
    (log_height_upper_bound_height_bounds_and_monotonicity : bounded_sized_family s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, bounded_height_number_field_conditions s (H i)) (h_alg_indep_apply : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (valuation_bound_submodule : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hN' : N ∣ (G^[25] s)!) (i : κ) {ν : Type} [Fintype ν] (hgs : g ≤ s) (hν : Fintype.card ν ≤ s)
    (P : structure_data_graded_localization_algebra (adjoin_inverse_eval K (D i)) ν g y)
    (P' : structure_data_graded_localization_algebra (annihilated_subgroup (adjoin_inverse_eval K (D i)) K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f)
    (hc : P'.grading_map = P.grading_map) (ratio_le_sum_cross : P'.volume = P.volume) (c₀ : ι) (hf : P'.kaehler_condition c₀)
    [LinearOrder ι] (h_smooth_frac : smooth_at_all_points (annihilated_subgroup (adjoin_inverse_eval K (D i)) K) y)
    (hg' : algebraically_independent_graded_localization_algebra (annihilated_subgroup (adjoin_inverse_eval K (D i)) K) y)
    (cone_witt_cond : ∀ 𝔪 : Ideal (annihilated_subgroup (adjoin_inverse_eval K (D i)) K), 𝔪.IsMaximal →
      ∃ s' : Algebra.adjoin (annihilated_subgroup (adjoin_inverse_eval K (D i)) K) (Set.range y) →ₐ[annihilated_subgroup (adjoin_inverse_eval K (D i)) K]
        annihilated_subgroup (adjoin_inverse_eval K (D i)) K, s' ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (h_homogeneous_in_set : ∀ (B' : Type) [CommRing B'] [Algebra (adjoin_inverse_eval K (D i)) B'] (q m : ℕ), G^[20] s ≤ m →
      hahn_series_homogeneous.coeff_in_support_range (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := adjoin_inverse_eval K (D i)) y)) (Unit →₀ B'))
      (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := adjoin_inverse_eval K (D i)) y)) (Unit →₀ B')) q m)
    (hp : Module.Projective (adjoin_inverse_eval K (D i)) (span_power (adjoin_inverse_eval K (D i)) y (G^[20] s))) {r L : ℕ}
    (hr : Module.finrank (adjoin_inverse_eval K (D i)) (span_power (adjoin_inverse_eval K (D i)) y (G^[20] s)) = r + 1)
    (l : Fin L → span_power (adjoin_inverse_eval K (D i)) y ((G^[20] s) + 2) →ₗ[adjoin_inverse_eval K (D i)] adjoin_inverse_eval K (D i))
    (V : Fin L → (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ) (h_decomposition_2 : L ≤ G^[40] s)
    (hVs : ∀ j γ, bounded_height_number_field_conditions (G^[40] s) (V j γ))
    (h_l_in_v : ∀ j γ, l j ⟨finsupp_single_sum y γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ = algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (V j γ)))
    (hsplit : ∃ t : Fin L → span_power (adjoin_inverse_eval K (D i)) y ((G^[20] s) + 2), ∀ u, u = ∑ j, l j u • t j)
    (subfield_membership_2 : ∀ (E : Fin g → ν) (j : Fin g) (β : Fin (G^[20] s) → ι), ∃ (C : (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ)
      (e m' : ℕ), (∀ γ, bounded_height_number_field_conditions (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m' ∧ m' ∣ (G^[10] s)! ∧
      algebraMap R K ((m' : R) * aeval w (H i)) ^ e *
        (y c₀ ^ ((G^[20] s) + 2) * P.field E j (finsupp_single_sum y β / y c₀ ^ (G^[20] s))) =
        ∑ γ, algebraMap R K (aeval w (C γ)) * finsupp_single_sum y γ) :
    ∃ option_condition : ℕ, 0 < option_condition ∧ option_condition ∣ (G^[60] s)! ∧ ∀ (A : Type) [Field A] (x : adjoin_inverse_eval K (D i) →+* A), (option_condition : A) ≠ 0 →
      ∃ β : Fin r → Fin (G^[20] s) → ι, LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l j.2.2
        ⟨_, P.field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y (β b))⟩) := by
  classical
  obtain ⟨τ, _, yb, hind, hτ, hcard, hsize⟩ := log_height_upper_bound_height_bounds_and_monotonicity
  rw [Fintype.card_sum] at hcard
  have h_local_subring : IsDomain R := hinj.isDomain _
  have hHK : algebraMap R K (aeval w (H i)) ≠ 0 := fun h0 => h_alg_indep_apply i (hinj (by rw [h0, map_zero]))
  have noetherian_factorization : (N : K) ≠ 0 := by exact_mod_cast valuation_bound_submodule.ne'
  have prod_ne_zero_3 : algebraMap R K (D i) = N * algebraMap R K (aeval w (H i)) := by rw [hD, map_mul, map_natCast]
  have hD0 : D i ≠ 0 := fun h0 => mul_ne_zero noetherian_factorization hHK (by rw [← prod_ne_zero_3, h0, map_zero])
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (aeval w).toRingHom hw
  have : IsLocalization.Away (D i) (adjoin_inverse_eval K (D i)) := away_is_localization hinj hD0
  have : IsNoetherianRing (adjoin_inverse_eval K (D i)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (D i)) _ inferInstance
  obtain ⟨N₀, hN₀, h_n0_ne_zero⟩ := linear_independence_from_projective_module hy P P' hd hc ratio_le_sum_cross c₀ hf h_smooth_frac hg' cone_witt_cond (n₀ := G^[20] s)
    (fun B' _ _ q m hm => hilbert_series_base_change_transfer y (fun B'' _ _ => h_homogeneous_in_set B'' q m hm) B') le_rfl hp hr l hsplit
  set val : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → adjoin_inverse_eval K (D i) := fun β j => l j.2.2
    ⟨_, P.field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y β)⟩ with complex_sign_to_zmod2
  have htop := ideal_span_det_eq_top (B' := annihilated_subgroup (adjoin_inverse_eval K (D i)) K) val hN₀ h_n0_ne_zero
  obtain ⟨c, hc1⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top :
    (1 : annihilated_subgroup (adjoin_inverse_eval K (D i)) K) ∈ _)
  choose main_construction_polynomial_degree_height_tower e m' hC he h_m_ne_zero hm' heq using subfield_membership_2
  have hentry : ∀ β (j : (Fin g → ν) × Fin g × Fin L),
      algebraMap R (adjoin_inverse_eval K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β * val β j =
        ∑ γ, algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (main_construction_polynomial_degree_height_tower j.1 j.2.1 β γ)) *
          algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (V j.2.2 γ)) := by
    intro β j
    have hpc : algebraMap R (adjoin_inverse_eval K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β •
        (⟨_, P.field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y β)⟩ :
          span_power (adjoin_inverse_eval K (D i)) y (G^[20] s + 2)) =
        ∑ γ, algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (main_construction_polynomial_degree_height_tower j.1 j.2.1 β γ)) •
          (⟨finsupp_single_sum y γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ : span_power (adjoin_inverse_eval K (D i)) y (G^[20] s + 2)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, map_pow]
      exact heq j.1 j.2.1 β
    have := congrArg (l j.2.2) hpc
    simp only [map_smul, map_sum, h_l_in_v, smul_eq_mul] at this
    exact this
  let matrix_entrywise_differentiable_analytic_growth_bounds_2 : MvPolynomial Λ ℤ := MvPolynomial.C (((G^[10] s)! : ℕ) : ℤ) * H i
  let Q : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → MvPolynomial Λ ℤ := fun β j =>
    matrix_entrywise_differentiable_analytic_growth_bounds_2 ^ (G^[30] s - e j.1 j.2.1 β) * MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) *
      ∑ γ, main_construction_polynomial_degree_height_tower j.1 j.2.1 β γ * V j.2.2 γ
  have hQ : ∀ β j, algebraMap R (adjoin_inverse_eval K (D i)) (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) ^ G^[30] s * val β j =
      algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (Q β j)) := by
    intro β j
    obtain ⟨q, hq⟩ := hm' j.1 j.2.1 β
    obtain ⟨k, hk⟩ : ∃ k, G^[30] s = k + e j.1 j.2.1 β := ⟨_, (Nat.sub_add_cancel (he _ _ _)).symm⟩
    have log_height_division_bound : (G^[10] s)! / m' j.1 j.2.1 β = q := by rw [hq, Nat.mul_div_cancel_left _ (h_m_ne_zero _ _ _)]
    have h1 := hentry β j
    simp only [Q, matrix_entrywise_differentiable_analytic_growth_bounds_2]
    rw [log_height_division_bound, hk, Nat.add_sub_cancel, hq]
    simp only [map_mul, map_pow, map_sum, Nat.cast_mul, map_natCast] at h1 ⊢
    linear_combination ((((m' j.1 j.2.1 β : ℕ) : adjoin_inverse_eval K (D i)) * (q : adjoin_inverse_eval K (D i)) *
      algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (H i))) ^ k * (q : adjoin_inverse_eval K (D i)) ^ e j.1 j.2.1 β) * h1
  let index_pair := (Fin r → Fin (G^[20] s) → ι) × (Fin r → (Fin g → ν) × Fin g × Fin L)
  let minor : index_pair → adjoin_inverse_eval K (D i) := fun p => (Matrix.of fun a b => val (p.1 b) (p.2 a)).det
  let det_matrix_def : index_pair → MvPolynomial Λ ℤ := fun p => (Matrix.of fun a b => Q (p.1 b) (p.2 a)).det
  have h_det_formula : ∀ p, algebraMap R (adjoin_inverse_eval K (D i)) (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) ^ (G^[30] s * r) * minor p =
      algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (det_matrix_def p)) := by
    intro p
    have e1 : ((algebraMap R (adjoin_inverse_eval K (D i))).comp (aeval w).toRingHom).mapMatrix
        (Matrix.of fun a b => Q (p.1 b) (p.2 a)) =
        (algebraMap R (adjoin_inverse_eval K (D i)) (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) ^ G^[30] s) • Matrix.of fun a b => val (p.1 b) (p.2 a) := by
      refine Matrix.ext fun a b => ?_
      exact (hQ (p.1 b) (p.2 a)).symm
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at e2
    exact e2.symm
  have hΛ : Fintype.card Λ ≤ s := by omega
  have hι : Fintype.card ι ≤ s := by omega
  have h_witness_87 : ∀ l', bounded_dependence_with_constant s yb (algebraMap R K (w l')) := fun l' => hsize (Sum.inl l')
  have log_height_rational_bound := hA.1.1.2.1
  have h_component_7 := hA.2.2.2.1
  have r_le_bound : r + 1 ≤ Fintype.card ι ^ G^[20] s := by
    have hpc : span_power (adjoin_inverse_eval K (D i)) y (G^[20] s) =
        Submodule.span (adjoin_inverse_eval K (D i)) (Set.range fun β : Fin (G^[20] s) → ι => finsupp_single_sum y β) :=
      le_antisymm (submodule_le_span y _)
        (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact finsupp_single_sum_in_chart_scheme_span _ y β))
    rw [← hr, hpc]
    exact (finrank_range_le_card (R := adjoin_inverse_eval K (D i)) fun β : Fin (G^[20] s) → ι => finsupp_single_sum y β).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  set seq_E4_toM := G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s +
    (G^[30] s + G^[40] s + Fintype.card (Fin (G^[20] s + 2) → ι)) with h_last_hyp_2
  have h_bounded_height_9 : bounded_height_number_field_conditions ((G^[10] s)! + s) matrix_entrywise_differentiable_analytic_growth_bounds_2 :=
    isDiv_mul (natCast_isDiv _ Nat.lt_two_pow_self.le) (hH i)
  have hQb : ∀ β j, bounded_height_number_field_conditions seq_E4_toM (Q β j) := by
    intro β j
    have h1 := poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ (Nat.sub_le (G^[30] s) (e j.1 j.2.1 β)))
      (isDiv_pow h_bounded_height_9 (G^[30] s - e j.1 j.2.1 β))
    have h2 : bounded_height_number_field_conditions ((G^[10] s)! ^ G^[30] s)
        (MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) : MvPolynomial Λ ℤ) := by
      have hle : ((G^[10] s)! / m' j.1 j.2.1 β) ^ e j.1 j.2.1 β ≤ 2 ^ ((G^[10] s)! ^ G^[30] s) :=
        ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans
          (Nat.pow_le_pow_right (Nat.factorial_pos _) (he _ _ _))).trans Nat.lt_two_pow_self.le
      have := natCast_isDiv (σ := Λ) _ hle
      rwa [Nat.cast_pow] at this
    have h3 := isDiv_sum Finset.univ (fun γ => main_construction_polynomial_degree_height_tower j.1 j.2.1 β γ * V j.2.2 γ)
      (fun γ _ => isDiv_mul (hC j.1 j.2.1 β γ) (hVs j.2.2 γ))
    rw [Finset.card_univ] at h3
    exact isDiv_mul (isDiv_mul h1 h2) h3
  set weighted_support_sup := r * (seq_E4_toM + r) + s with coeff_eval_eq
  have h_bounded_height_2 : ∀ p, bounded_height_number_field_conditions weighted_support_sup (det_matrix_def p) := fun p => by
    have := isDiv_det (Matrix.of fun a b => Q (p.1 b) (p.2 a)) fun a b => hQb _ _
    rw [Fintype.card_fin] at this
    exact poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_right _ _) this
  let E : alg_indep_data_algebraic_independence_bounding := alg_indep_data_algebraic_independence_bounding.mk K τ yb hind
  have h_le_sup : s ≤ weighted_support_sup := Nat.le_add_left _ _
  have h_bounded_dep : ∀ p, bounded_dependence_with_constant (G weighted_support_sup) yb (aeval (fun l' => algebraMap R K (w l')) (det_matrix_def p)) := fun p =>
    (log_height_rational_bound E weighted_support_sup Λ).1 (fun l' => algebraMap R K (w l')) _ (fun l' => approx_bound_monotone_degree (h_witness_87 l') h_le_sup)
      ⟨det_matrix_def p, 1, h_bounded_height_2 p, one_has_property weighted_support_sup, by simp, by simp⟩
  have split_factor : aeval (fun l' => algebraMap R K (w l')) (H i) = algebraMap R K (aeval w (H i)) :=
    (ring_hom_commutes_with_aeval_gaussian_theta_transformations _ _ _).symm
  have h_bounded_dependence_3 : bounded_dependence_with_constant (G s) yb (algebraMap R K (aeval w (H i)))⁻¹ :=
    (log_height_rational_bound E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_witness_87
      ⟨1, H i, one_has_property s, hH i, by rw [split_factor]; exact hHK, by rw [split_factor, mul_inv_cancel₀ hHK, map_one]⟩
  have h_bounded_dep_const : bounded_dependence_with_constant (G s) yb (1 : K) :=
    (log_height_rational_bound E s Λ).1 (fun l' => algebraMap R K (w l')) _ h_witness_87
      ⟨1, 1, one_has_property s, one_has_property s, by simp, by simp⟩
  set g' := G weighted_support_sup + G s + Fintype.card index_pair + s + 1 with hg'
  have h_q_6 : s ≤ G s := (Nat.le_add_right s 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))
  have aeval_eq_fact_mul : algebraMap R K (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) = ((G^[10] s)! : ℕ) * algebraMap R K (aeval w (H i)) := by
    simp [matrix_entrywise_differentiable_analytic_growth_bounds_2]
  have h_aeval_ne_zero_14 : algebraMap R K (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) ≠ 0 := by
    rw [aeval_eq_fact_mul]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') hHK
  have nat_abs_bound : ∀ p, aeval (fun l' => algebraMap R K (w l')) (det_matrix_def p) =
      algebraMap R K (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) ^ (G^[30] s * r) * (minor p : K) := by
    intro p
    rw [← ring_hom_commutes_with_aeval_gaussian_theta_transformations, show algebraMap R K (aeval w (det_matrix_def p)) =
      ((algebraMap R (adjoin_inverse_eval K (D i)) (aeval w (det_matrix_def p)) : adjoin_inverse_eval K (D i)) : K) from rfl, ← h_det_formula p]
    rfl
  have h_alg_map_in_e : ∑ p, (c p : K) * (minor p : K) = 1 := by
    have := congrArg (fun z : annihilated_subgroup (adjoin_inverse_eval K (D i)) K => (z : K)) hc1
    simpa using this
  obtain ⟨option_condition, a, h_lift_9, h_option_le_factorial, -, h_last_26⟩ := h_component_7 E g' (Option Λ) index_pair Unit
    (option_to_field_elem (K := K) w (aeval w (H i))) (fun q => aeval (fun l' => algebraMap R K (w l')) (det_matrix_def q.1))
    (fun _ => (1 : K))
    ⟨hτ.trans (by omega), by simp [Fintype.card_option]; omega, fun o => by
      cases o with
      | none => exact approx_bound_monotone_degree h_bounded_dependence_3 (by omega)
      | some l' => exact approx_bound_monotone_degree (h_witness_87 l') (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun q => approx_bound_monotone_degree (h_bounded_dep q.1) (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun _ => approx_bound_monotone_degree h_bounded_dep_const (by omega)⟩ (by omega)
    ⟨fun p => ⟨(c p : K) * (algebraMap R K (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) ^ (G^[30] s * r))⁻¹,
      mul_mem (integral_elem_mem_range w _ hw prod_ne_zero_3 (c p))
        (by rw [← inv_pow]; exact pow_mem (inverse_d_mem_range w _ aeval_eq_fact_mul) _)⟩, fun _ => by
      simp only [nat_abs_bound]
      rw [← h_alg_map_in_e]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp⟩
  have h_pos_zero_two : g' ≤ G^[51] s := by
    have L' := fun {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) => le_iterate_G_mono_right hG s hx hij
    have hs0 : s ≤ G^[0] s := le_rfl
    have omega1_relation : (G^[10] s)! ≤ G^[11] s := iterate_G_factorial_bound hG s le_rfl
    have h_g_d_bound : (G^[10] s)! + s ≤ G^[12] s := iterate_G_sum_bound hG s omega1_relation (L' hs0 (by norm_num))
    have hA1 : G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s ≤ G^[32] s :=
      iterate_G_sum_bound hG s (iterate_G_mul_bound hG s le_rfl (L' h_g_d_bound (by norm_num)))
        (iterate_G_product_bound hG s (L' omega1_relation (by norm_num)) le_rfl)
    have hn2 : G^[20] s + 2 ≤ G^[21] s := iterate_G_sum_bound hG s le_rfl (iterate_G_at_least_two hG s (by norm_num))
    have hγ : Fintype.card (Fin (G^[20] s + 2) → ι) ≤ G^[22] s := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact iterate_G_product_bound hG s (L' (hι.trans hs0) (by norm_num)) hn2
    have seq_e4_le_g43 : seq_E4_toM ≤ G^[43] s :=
      iterate_G_sum_bound hG s (L' hA1 (by norm_num))
        (iterate_G_sum_bound hG s (iterate_G_sum_bound hG s (L' le_rfl (by norm_num)) le_rfl) (L' hγ (by norm_num)))
    have hβ : Fintype.card ι ^ G^[20] s ≤ G^[21] s := iterate_G_product_bound hG s (L' (hι.trans hs0) (by norm_num)) le_rfl
    have hr' : r ≤ G^[21] s := by omega
    have h_support_le_iter : weighted_support_sup ≤ G^[46] s :=
      iterate_G_sum_bound hG s (iterate_G_mul_bound hG s (L' hr' (by norm_num))
        (iterate_G_sum_bound hG s seq_e4_le_g43 (L' hr' (by norm_num)))) (L' hs0 (by norm_num))
    have support_sup_bound : G weighted_support_sup ≤ G^[47] s := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h_support_le_iter
    have g_iterate_bound : G s ≤ G^[47] s := L' (by rw [Function.iterate_one]) (by norm_num)
    have hMI : Fintype.card index_pair ≤ G^[44] s := by
      simp only [index_pair, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have eq_3_x : Fintype.card ν ^ g ≤ G^[1] s := iterate_G_product_bound hG s (hν.trans hs0) (hgs.trans hs0)
      have g_in_closure : g * L ≤ G^[41] s := iterate_G_mul_bound hG s (L' (hgs.trans hs0) (by norm_num)) h_decomposition_2
      have hcol : Fintype.card ν ^ g * (g * L) ≤ G^[42] s := iterate_G_mul_bound hG s (L' eq_3_x (by norm_num)) g_in_closure
      exact iterate_G_mul_bound hG s (iterate_G_product_bound hG s (L' hβ (by norm_num)) (L' hr' (by norm_num)))
        (iterate_G_product_bound hG s hcol (L' hr' (by norm_num)))
    exact iterate_G_sum_bound hG s (iterate_G_sum_bound hG s (iterate_G_sum_bound hG s (iterate_G_sum_bound hG s support_sup_bound g_iterate_bound)
      (L' hMI (by norm_num))) (L' hs0 (by norm_num)))
      (L' (i := 1) (one_le_two.trans (iterate_G_at_least_two hG s le_rfl)) (by norm_num))
  refine ⟨option_condition, h_lift_9, Nat.dvd_factorial h_lift_9 (h_option_le_factorial.trans ?_), fun A _ x hx => ?_⟩
  · calc G g' ≤ G (G^[51] s) := hG.1 h_pos_zero_two
      _ = G^[52] s := (Function.iterate_succ_apply' G 51 s).symm
      _ ≤ G^[60] s := growth_function_iterates_monotone hG s (by norm_num)
  by_contra cubic_diophantine_bound_for_helper_fn
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p : index_pair, x (minor p) = 0 := fun p => by
    by_contra hp
    exact cubic_diophantine_bound_for_helper_fn ⟨p.1, linear_independent_from_det_nonzero x val p.1 p.2 hp⟩
  let inv_f_in_b : adjoin_inverse_eval K (D i) := (N : adjoin_inverse_eval K (D i)) *
    ⟨(algebraMap R K (D i))⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let h_spec_map_eq_2 : Option Λ → adjoin_inverse_eval K (D i) := fun o => o.elim inv_f_in_b fun l' => algebraMap R (adjoin_inverse_eval K (D i)) (w l')
  have hwB : (fun o => algebraMap (adjoin_inverse_eval K (D i)) K (h_spec_map_eq_2 o)) = option_to_field_elem (K := K) w (aeval w (H i)) := by
    funext o
    cases o with
    | none =>
      change (N : K) * (algebraMap R K (D i))⁻¹ = (algebraMap R K (aeval w (H i)))⁻¹
      rw [prod_ne_zero_3]
      field_simp
    | some l' => rfl
  have eval_sum_eq : (option_condition : adjoin_inverse_eval K (D i)) = ∑ p : index_pair, aeval h_spec_map_eq_2 (a p) *
      (algebraMap R (adjoin_inverse_eval K (D i)) (aeval w matrix_entrywise_differentiable_analytic_growth_bounds_2) ^ (G^[30] s * r) * minor p) := by
    apply FaithfulSMul.algebraMap_injective (adjoin_inverse_eval K (D i)) K
    have := h_last_26 ()
    rw [mul_one] at this
    rw [map_natCast, map_sum, this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, ring_hom_commutes_with_aeval_gaussian_theta_transformations, hwB, nat_abs_bound p]
    rfl
  apply hx
  rw [← map_natCast x, eval_sum_eq, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, house_zero_eq_zero_house_function_and_theta_polynomials p, mul_zero, mul_zero]

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
