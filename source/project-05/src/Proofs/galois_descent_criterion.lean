import Proofs.finite_order_height_bounds
import Proofs.periodic_analytic_lattice
import Proofs.bounded_orbit_quadratic_forms
import Proofs.nonvanishing_homogeneous_eval

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module NumberField Height

theorem span_membership_lift_through_ring_hom (e : alg_closure_Q →+* ℂ) {ι : Type} {v : ι → alg_closure_Q} {S : Set (ι →
    alg_closure_Q)}
    (h : e ∘ v ∈ Submodule.span ℂ ((e ∘ ·) '' S)) : v ∈ Submodule.span alg_closure_Q S := by
  let _ := e.toAlgebra
  obtain ⟨π, hπ⟩ :=
    (Algebra.linearMap alg_closure_Q ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 e.injective)
  have key (c : ℂ) (y : ι → alg_closure_Q) : π ∘ (c • e ∘ y) = π c • y := funext fun i =>
    (congrArg π (mul_comm _ _)).trans ((π.map_smul (y i) c).trans (mul_comm _ _))
  have all : ∀ c : ℂ, π ∘ (c • e ∘ v) ∈ Submodule.span alg_closure_Q S := by
    generalize e ∘ v = u at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      exact fun c => h.elim fun y q =>
        q.2 ▸ key c y ▸ Submodule.smul_mem _ _ (Submodule.subset_span q.1)
    | zero => exact fun c => by convert Submodule.zero_mem _; ext; simp
    | add _ _ _ _ a b => exact fun c => by convert add_mem (a c) (b c); ext; simp [mul_add]
    | smul d u _ a => exact fun c => smul_smul c d u ▸ a _
  have := all (e 1)
  rwa [key, show π (e 1) = 1 from LinearMap.congr_fun hπ 1, one_smul] at this

open Polynomial in
theorem partial_encoding_roundtrip {K : Type} [Field K] [NumberField K] (i : K →+* alg_closure_Q) {B H : ℕ} (x : K)
    (hK : finrank ℚ K ≤ B)
    (low : logHeight₁ x ≤ (B * B : ℕ)) (hH : 3 ^ (B * B) = H) :
      ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ H ∧
      (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ aeval (i x) P = 0 := by
  have hd : finrank ℚ K ≤ H :=
    hH ▸ hK.trans ((Nat.le_mul_self B).trans (Nat.lt_pow_self (by decide)).le)
  have hx : mulHeight₁ x ≤ H := by
    rw [mulHeight₁_eq_mulHeight, ← hH]
    exact mulHeight_exponential_bound (logHeight₁_eq_logHeight x ▸ low)
  obtain ⟨d, d₀, hom_exists, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨(minpoly ℤ (d * x)).comp (C (d : ℤ) * X), fun z => ?_,
    natDegree_comp_le.trans ((Nat.mul_le_mul deg
    ((natDegree_C_mul_le _ _).trans natDegree_X_le)).trans_eq (mul_one _)), fun j => ?_, ?_⟩
  · have := congrArg (coeff · (minpoly ℤ (d * x)).natDegree) z
    simp only [comp_C_mul_X_coeff, (minpoly.monic int).coeff_natDegree] at this
    simp [d₀] at this
  · rw [comp_C_mul_X_coeff]
    rcases lt_or_ge H j with hj | hj
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hj)]
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (hom_exists.trans hx) ((embedding_abs_le_mul_height_number_field_discriminant_height_bounds φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (hom_exists.trans hx) _).trans (pow_le_pow_right₀ H₁ hj)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have := aeval_algHom_apply i.toIntAlgHom (d * x) (minpoly ℤ (d * x))
    rw [minpoly.aeval, map_zero, map_mul, map_natCast, aeval_def] at this
    rw [aeval_comp, map_mul, aeval_C, aeval_X, map_natCast, aeval_def]
    exact (congrArg (eval₂ · _ _) (RingHom.ext_int _ _)).trans this

theorem periodic_function_structure.multivariate_polynomial_vanishing_on_grid {g N M r : ℕ} {Ω} {F : phase_space_pair (Fin g) →
    ℂ} (hF : periodic_function_structure N Ω r F) (h : valid_kahler_potential Ω)
    (hN : Even N) (M₀ : M ≠ 0) (hM : N * r ∣ M) (z : ∀ l : pair_of_fin_functions (Fin g) (N * M),
      F (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) = 0) : F = 0 := by
  by_contra F₀
  obtain ⟨l, hl⟩ := hF.nonzero_at_lattice_point_divisibility h hN M₀ hM F₀
  have := NeZero.mk (mul_ne_zero (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) M₀)
  obtain ⟨a, ha⟩ := shift_decomposition_mod_m (m := N * M) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) (N * M)) = 0 from rfl, zero_add, zero_add] at hq
  have p := congrFun (hF.period q) (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast a))
  rw [z, gauss_kernel_twist, show scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast a) + _ = scaled_lattice_vector_matrix_quadratic_forms_3 M l by
    rw [hq, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, smul_add, smul_smul]
    congr 2
    push_cast
    field_simp] at p
  exact mul_ne_zero (Complex.exp_ne_zero _) hl p

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {A : proper_integral_group_obj K} {e : alg_closure_Q →+* ℂ} {g k : ℕ}
    {F : abelian_var_structure A e g}
  {X : abelian_data g k (points_over_algebra A (e.comp (algebraMap K alg_closure_Q))) (fixing_subgroup_galois_scheme_definitions (e '' K))}

theorem abelian_var_structure.is_abelelian_condition.kernel_membership_matrix_quadratic_forms (c : F.is_abelelian_condition X) : lattice_omega_condition F.exp.ker X.Ω k := by
  obtain ⟨N, hN, map⟩ := c.1
  have algebraic_element_periodic_under_ring_endo (m : frobenius_energy_measure g → ℤ) :
      shifted_momentum X.Ω (cast_integer_to_real_pair (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, shifted_momentum]
    rfl
  refine ⟨X.symmetric_implies, N, hN, fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, AddMonoidHom.mem_ker, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (algebraic_element_periodic_under_ring_endo (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (F.exp.map_nsmul _ _).trans ((congrArg (fun v => k • F.exp (N *ᵥ v)) (algebraic_element_periodic_under_ring_endo m)).symm.trans
      ?_)
    beta_reduce
    rw [← map, ← map_nsmul, X.exponent]

theorem abelian_var_structure.is_abelelian_condition.action_compatible_with_cover_map (c : F.is_abelelian_condition X) {σ : fixing_subgroup_galois_scheme_definitions (e '' K)}
    {γ : intermediate_field_degree_as_set_function K}
    (h : ∀ z, σ.1 (e z) = e (γ.1 z)) (P : admissible_prime_spectrum A) :
    X.action σ (points_over_algebra.points_map_galois_scheme_definitions A e rfl P) = points_over_algebra.points_map_galois_scheme_definitions A e rfl (γ • P) := by
  refine points_over_algebra.ext ((c.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp
    (spec_map_of_ring_hom_galois_scheme_definitions e) P.to_left_component) =
    CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_scheme_definitions e)
      (CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_scheme_definitions (γ.1 : alg_closure_Q →+* alg_closure_Q))
        P.to_left_component)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ.1 : alg_closure_Q →+* alg_closure_Q) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext
    fun z => (h z).symm]

theorem abelian_var_structure.is_abelelian_condition.greedy_fix (c : F.is_abelelian_condition X) {ψ} (h : ∀ σ,
    X.conjugation_compatibility_theta_galois_modular σ ψ ψ) {x} (hx : X.map x = 0) {z : alg_closure_Q}
    (hz : e z = ψ (4 • x)) (s : intermediate_field_degree_as_set_function K) (fix : ∀ P : admissible_prime_spectrum A, 4 ^ 2 • P = 0 →
      s • P = P) : s.1 z = z := by
  obtain ⟨σ, hγ⟩ := extend_ring_aut_to_complex e s.1
  have o : 4 ^ 2 • (16 : ℝ)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  obtain ⟨P, hP, q⟩ := F.ultraproduct_geodesic_existence (N := 4 ^ 2) (by decide) (y := X.map ((16 : ℝ)⁻¹ • x)) (by
    rw [← map_nsmul, o, hx])
  let τ : fixing_subgroup_galois_scheme_definitions (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hγ, s.2 x m]⟩
  have := h τ 4 ((16 : ℝ)⁻¹ • x) ((16 : ℝ)⁻¹ • x) (by decide) (by rw [o, hx]) (by
    rw [← q]
    exact (c.action_compatible_with_cover_map (σ := τ) (γ := s) hγ P).trans (congrArg _ (fix P hP)))
  rw [show 16 * 4 = 4 * 4 ^ 2 by norm_num, mul_smul 4 (4 ^ 2), o, ← hz] at this
  exact e.injective ((hγ z).symm.trans this)

theorem galois_descent_criterion_matrix_quadratic_forms [NumberField K] {n : ℕ} (hn : 2 ≤ n) (hK : ∀ z ∈ K,
    fixed_by_ring_autos_mod_p n z)
    (good : ∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w), n < E.p →
      torsion_fixed_by_automorphism A w) {z : alg_closure_Q}
    (h : ∀ s : intermediate_field_degree_as_set_function K, (∀ P : admissible_prime_spectrum A, 4 ^ 2 • P = 0 → s • P = P) → s.1 z = z) :
      fixed_by_ring_autos_mod_p n z := by
  intro p _ ι γ lt fr
  let E : height_one_prime_structure (theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (ι.comp (algebraMap K alg_closure_Q))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  let s : intermediate_field_degree_as_set_function K := ⟨γ, fun z m => hK z m p ι γ lt fr⟩
  have nd : ¬ mem_ideal_of_int (theory_with_continuous_lub.height_one_spectrum_ideal_padic_norm_valuation_ideals (ι.comp (algebraMap K alg_closure_Q)))
    (4 ^ 2 : ℕ) := fun d => by
    have : p ∣ 4 ^ 2 := Int.natCast_dvd_natCast.1 ((E.divisibility_iff_associated _).1 d)
    exact (hn.trans_lt lt).not_ge (Nat.le_of_dvd two_pos ((Fact.out : p.Prime).dvd_of_dvd_pow
      (n := 4) this))
  exact h s fun P => good _ ⟨p, ι, E.above⟩ lt s ⟨⟨p, ι, E.above⟩, fr⟩ _ P nd

open CategoryTheory in
theorem construction_data_structure_matrix_quadratic_forms.character_origin_condition.membership_sub_abelian_group {m : ℕ} {C : construction_data_structure_matrix_quadratic_forms g k m} {A' : proper_integral_group_obj K}
    (h : C.character_origin_condition A')
    (i : isomorphic_modules_with_compatible_map A A') : C.character_origin_condition A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨c, origin, points⟩ := h
  have mor : ∀ P : admissible_prime_spectrum A, (φ P).to_left_component = P.to_left_component ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨chart_data_matrix_quadratic_forms.reindex_T c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.to_monoid_hom ≫ f.inv), (chart_data_matrix_quadratic_forms.pulled_back_cover_equivalence c f _ y).2 ?_⟩
    have : P.to_left_component = ((P.to_monoid_hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial

variable {g k m N M r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ}

def pair_to_module_homomorphism (g : ℕ) : ((Fin g → ℤ) × (Fin g → ℤ)) →+ phase_space_pair (Fin g) :=
  .mk' cast_integer_to_real_pair lattice_map_additive_gaussian_sum_identities

noncomputable def quotient_module_structure (h : valid_kahler_potential Ω) (k₀ : k ≠ 0) {L : AddSubgroup ((Fin g →
    ℤ) × (Fin g → ℤ))}
    (hL : ∀ l, k • l ∈ L) : abelian_data g k (phase_space_pair (Fin g) ⧸ L.map (pair_to_module_homomorphism g)) ⊥ where
  Ω := Ω
  map := QuotientAddGroup.mk' _
  action := 1
  symmetric_implies := h
  ne_zero := k₀
  surjective := QuotientAddGroup.mk'_surjective _
  integral a ha := ((QuotientAddGroup.eq_zero_iff a).1 ha).imp fun _ e => e.2.symm
  exponent l := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, hL l, map_nsmul (pair_to_module_homomorphism g) k l⟩
  conjugate σ := by
    obtain rfl : σ = 1 := Subsingleton.elim ..
    refine ⟨gauss_sum_shifted Ω, h.theta_analytic_one, fun l hl => ?_, fun n _ =>
      ⟨.id, 1, fun a _ => ⟨rfl, (one_mul _).symm, fun _ _ => rfl⟩⟩⟩
    obtain ⟨l, -, rfl⟩ := (QuotientAddGroup.eq_zero_iff l).1 hl
    rw [← map_nsmul]
    refine (h.theta_shift_sign _).trans ?_
    rw [Even.neg_one_zpow, one_smul]
    rw [Prod.smul_fst, smul_dotProduct, nsmul_eq_mul]
    exact Even.mul_right (by decide) _

theorem algebraicity_of_scaled_lattice_element (h : valid_kahler_potential Ω) (infinite_place_coefficient_data : κ ≠ 0) (alg : ∀ b,
    IsAlgebraic ℚ (eval_quadratic_form_on_lattice 8 Ω b / κ)) (M₀ : M ≠ 0)
    (two : 2 ∣ M) (hM : N ∣ M) (l) (b : pair_of_fin_functions (Fin g) N) :
      IsAlgebraic ℚ (lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l) b / κ) := by
  have root {ζ : ℂ} (k : IsOfFinOrder ζ) : IsAlgebraic ℚ ζ := by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 k
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  obtain ⟨n, s, q⟩ := theta_level_divisibility h M₀ hM l b
  rw [q, mul_div_assoc, ← exp_int_mul_2]
  refine IsAlgebraic.mul (by simpa using algebraic_over_rationals (n * (1 / M ^ (2 : ℕ))))
    (algebraic_from_quartic_relation_matrix_quadratic_forms_3 (α := pair_of_fin_functions (Fin g) 2) (y := fun s => eval_quadratic_form_on_lattice M Ω s / κ) (fun s =>
      ?_) s)
  obtain ⟨u, s', t, hu, q⟩ := quartic_expansion_decomposition h M₀ two s
  have two : ((2 ^ g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  refine ⟨fun d => ((2 ^ g : ℕ) : ℂ)⁻¹ * (u d * (theta_series_with_characteristic Ω (t d) / κ) ^ 3), s', fun d =>
    (isAlgebraic_natCast _).inv.mul ((root (hu d)).mul (.pow ?_ 3)), ?_⟩
  · rw [← (inv_mul_eq_iff_eq_mul₀ (complex_exp_never_zero _)).2 (special_value_factorization h (t d)), mul_div_assoc]
    exact (algebraic_over_rationals _).inv.mul (alg _)
  · rw [div_pow, ← inv_mul_cancel_left₀ two (eval_quadratic_form_on_lattice M Ω s ^ 4), q, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ => by field_simp

namespace abelian_data

variable {C : Type} [AddCommGroup C] {X : abelian_data g k C ⊥}

theorem is_theta_function.symmetry_of_relation_under_sigma {F : phase_space_pair (Fin g) → ℂ} (h : X.is_theta_function F) (σ) :
    X.conjugation_compatibility_theta_galois_modular σ F F := by
  obtain rfl : σ = 1 := Subsingleton.elim ..
  intro n a a' _ ha e
  rw [map_one, Module.End.one_apply, eq_comm, ← sub_eq_zero, ← map_sub] at e
  obtain ⟨z, hz⟩ := abelian_data.pairing_is_integer_on_ker e ha
  rw [show (16 * n) • a' = (16 * n) • a + 16 • n • (a' - a) by module]
  refine (h.periodic_shift_by_16_l (by rw [map_nsmul, e, smul_zero]) (z := 128 * z) ?_).symm
  rw [pairing_smul_right_matrix_quadratic_forms_2] at hz
  rw [pairing_smul_left_matrix_quadratic_forms, pairing_smul_right_matrix_quadratic_forms_2]
  push_cast at hz ⊢
  linear_combination 128 * hz

theorem existence_of_algebraic_interpolating_functions (infinite_place_coefficient_data : κ ≠ 0) (M₀ : M ≠ 0) (hM : 16 * k ∣ M)
    (alg : ∀ b, IsAlgebraic ℚ (eval_quadratic_form_on_lattice 8 X.Ω b / κ)) {w : pair_of_fin_functions (Fin g) (16 * k * M) →
      pair_of_fin_functions (Fin g) (16 * k) → algebraic_closure_Q_galois_scheme_definitions}
    (hw : ∀ l b, lift_to_away_den (16 * k) X.Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) b = κ * e (w l b)) {v : Fin m → _ →
      algebraic_closure_Q_galois_scheme_definitions}
    (span : Submodule.span algebraic_closure_Q_galois_scheme_definitions (Set.range v) =
      Submodule.span algebraic_closure_Q_galois_scheme_definitions ((fun b l =>
        w l b) '' {b | lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point b)})) :
    ∃ ψ : Fin m → phase_space_pair (Fin g) → ℂ, X.theta_system ψ ∧
      (∀ i l, ψ i (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) = e (v i l)) ∧
      ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x) := by
  have add {F G} (h : X.is_theta_function F) (h' : X.is_theta_function G) : X.is_theta_function (F + G) :=
    ⟨h.1.add h'.1, fun l hl =>
    (_root_.funext fun a => mul_add ..).trans (congrArg₂ (· + ·) (h.2 l hl) (h'.2 l hl))⟩
  have zero : X.is_theta_function 0 := by simpa using (abelian_data.omega_is_modular (X := X)).smul 0
  have value {b} (hb : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point b)) (x) :
    X.torsion_theta_value b x = lift_to_away_den (16 * k) X.Ω x b := by
    rw [torsion_theta_value, ite_eq_left hb, equals_matrix_quadratic_forms X.symmetric_implies]
  have lift : ∀ u ∈ Submodule.span algebraic_closure_Q_galois_scheme_definitions (Set.range v), ∃ F, X.is_theta_function F ∧
    (∀ l, F (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) = e (u l)) ∧
      ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x) := fun u hu => by
    rw [span] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨b, hb, rfl⟩ := h
      refine ⟨_, (eisenstein_is_modular b).smul κ⁻¹, fun l => ?_, fun n x n₀ hx => ?_⟩
      · rw [Pi.smul_apply, value hb, hw, smul_eq_mul, inv_mul_cancel_left₀ infinite_place_coefficient_data]
      · obtain ⟨l, hl⟩ := X.integral _ (kernel_divisibility_theta_galois_modular hx (dvd_mul_left n M))
        obtain rfl : x = scaled_lattice_vector_matrix_quadratic_forms_3 (M * n) l := by
          rw [scaled_lattice_vector_matrix_quadratic_forms_3, ← hl, ← Nat.cast_smul_eq_nsmul ℝ,
            inv_smul_smul₀ (Nat.cast_ne_zero.2 (mul_ne_zero M₀ n₀))]
        rw [Pi.smul_apply, value hb, smul_eq_mul, inv_mul_eq_div]
        exact algebraicity_of_scaled_lattice_element X.symmetric_implies infinite_place_coefficient_data alg (mul_ne_zero M₀ n₀)
          ((Dvd.dvd.trans ⟨8 * k, by ring⟩ hM).mul_right n) (hM.mul_right n) l b
    | zero => exact ⟨0, zero, fun _ => (map_zero e).symm, fun _ _ _ _ => isAlgebraic_zero⟩
    | add _ _ _ _ h h' =>
      obtain ⟨F, a, b, c⟩ := h
      obtain ⟨G, a', b', c'⟩ := h'
      exact ⟨_, add a a', fun l => by
        simp [b, b'], fun n x n₀ hx => (c n x n₀ hx).add (c' n x n₀ hx)⟩
    | smul t _ _ h =>
      obtain ⟨F, a, b, c⟩ := h
      exact ⟨_, a.smul (e t), fun l => by simp [b], fun n x n₀ hx =>
        (((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic t).algHom e.toRatAlgHom).mul (c n x n₀ hx)⟩
  choose ψ theta val alg using fun i => lift _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨ψ, ⟨theta, fun σ i => (theta i).symmetry_of_relation_under_sigma σ, fun b => ?_⟩, val, alg⟩
  by_cases hb : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point b)
  swap
  · rw [torsion_theta_value, ite_eq_right hb]
    exact zero_mem _
  obtain ⟨t, ht⟩ :=
    (Submodule.mem_span_range_iff_exists_fun algebraic_closure_Q_galois_scheme_definitions).1 (span.ge (Submodule.subset_span ⟨b, hb, rfl⟩))
  have := (add (eisenstein_is_modular b) (Finset.sum_induction (s := Finset.univ) _ _ (fun _ _ =>
    add) zero
    fun i _ => (theta i).smul (-(κ * e (t i))))).lattice_function_even_multiple.multivariate_polynomial_vanishing_on_grid X.symmetric_implies
      (Even.mul_right (by decide) k) M₀
      (by rwa [mul_one]) fun l => by
        simp [value hb, hw, val, show w l b = _ from (congrFun ht l).symm, Finset.mul_sum,
          mul_assoc]
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

theorem entropy_axioms_full.characterization_of_proportional_solutions {ψ : Fin m → phase_space_pair (Fin g) → ℂ} {f Λ} (h : X.entropy_axioms_full ψ f Λ)
    (s : X.theta_system ψ) (M₀ : M ≠ 0)
    (hM : 16 * k * tower_exponent_bound_matrix_quadratic_forms g (16 * k) ∣ M) {v : Fin m → pair_of_fin_functions (Fin g) (16 * k * M) →
      algebraic_closure_Q_galois_scheme_definitions}
    (val : ∀ i l, ψ i (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) = e (v i l))
      {S : Set ((Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → algebraic_closure_Q_galois_scheme_definitions)}
    (kernel : ∀ u, (∀ l, ∑ μ, u μ * ∏ j, v (μ j) l = 0) ↔ u ∈ Submodule.span algebraic_closure_Q_galois_scheme_definitions S) {y : Fin m →
      ℂ} (y₀ : y ≠ 0) :
    (∃ z, ∃ a : ℂ, y = a • f z) ↔ ∀ Q ∈ S, ∑ μ, e (Q μ) * ∏ j, y (μ j) = 0 := by
  refine ⟨fun ⟨z, a, q⟩ Q hQ => ?_, fun all => by_contra fun off => ?_⟩
  · obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    obtain ⟨x, rfl⟩ := hP ▸ P.surjective z
    obtain ⟨c, -, hc⟩ := h.value x
    have hom : (∑ μ, MvPolynomial.C (e (Q μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial (Fin m) ℂ).IsHomogeneous
        (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) := IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
        isHomogeneous_X ℂ (μ j)) _
    have sec := periodic_function_structure.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).lattice_function_even_multiple) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    have zero := congrFun (sec.multivariate_polynomial_vanishing_on_grid X.symmetric_implies (Even.mul_right (by
      decide) k) M₀ hM fun l => by
      simpa [val] using congrArg e ((kernel Q).2 (Submodule.subset_span hQ) l)) (16 • x)
    simp only [q, hc, smul_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      mul_left_comm (e _),
      ← Finset.mul_sum]
    rw [show ∑ μ, e (Q μ) * ∏ j, ψ (μ j) (16 • x) = 0 from zero]
    simp
  · obtain ⟨Q, hQ, zero, ne⟩ := h.zmodq_module_extension s y₀ fun z c q => off ⟨z, c, q⟩
    obtain ⟨w, rfl⟩ := homogeneous_vanishing_height.homogeneous_polynomial_coefficient_expansion _ Q hQ
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at zero ne
    clear hQ hM
    generalize tower_exponent_bound_matrix_quadratic_forms g (16 * k) = d at *
    refine ne ((multivariate_ideal_membership.ring_hom_linear_dependence_equivalence e (· ∈ Set.univ) (fun (μ : Fin d → Fin m) l => ∏ j,
      v (μ j) l)
      fun μ => ∏ j, y (μ j)).2 (fun u hu => ?_) w fun l _ => by
        simpa only [map_prod, ← val] using zero _)
    replace hu := (kernel u).1 fun l => hu l trivial
    induction hu using Submodule.span_induction with
    | mem Q hQ => exact all Q hQ
    | zero => simp
    | add _ _ _ _ a b =>
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
    | smul t _ _ a =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a, mul_zero]

end abelian_data

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g k m n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions}

theorem orbit_membership_via_lattice {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ lattice_from_matrix_cols Ω ↔ ∃ l, shifted_momentum Ω (cast_integer_to_real_pair l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      shifted_momentum Ω (cast_integer_to_real_pair (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [shifted_momentum, cast_integer_to_real_pair, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, boolean_component_weight⟩ => ⟨_, (e v).symm.trans boolean_component_weight⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem lift_lattice_element_by_scaling {r s t : ℕ} (s₀ : s ≠ 0) (h : s * r = t)
    (b : pair_of_fin_functions (Fin g) r) :
    ∃ b' : pair_of_fin_functions (Fin g) t, pair_nat_to_int_cast b' = s • pair_nat_to_int_cast b := by
  let f (x : Fin r) : Fin t := ⟨s * x, h ▸ Nat.mul_lt_mul_of_pos_left x.2 s₀.bot_lt⟩
  exact ⟨(f ∘ b.1, f ∘ b.2), by ext <;> simp [pair_nat_to_int_cast, f]⟩

namespace construction_data_structure_matrix_quadratic_forms

variable (c : construction_data_structure_matrix_quadratic_forms g k m)

def closure_subgroup_def : AddSubgroup ((Fin g → ℤ) × (Fin g → ℤ)) :=
  .closure {x | ∃ a ∈ c.classes, ∃ t, x = pair_nat_to_int_cast a + k • t}

theorem kernel_membership_equivalence (k₀ : k ≠ 0) (b : pair_of_fin_functions (Fin g) (16 * k)) :
    c.class_divisibility_condition b ↔ lattice_pairing_integer_def (c.closure_subgroup_def.map (pair_to_module_homomorphism g)) ((16 : ℝ) • scale_lattice_point b) := by
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have e (l) : (∃ z : ℤ, symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point b) (pair_to_module_homomorphism g l) = z) ↔
    (k : ℤ) ∣ (pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1 := by
    rw [canonical_rep_formula, smul_smul, bilinear_smul_left,
      show pair_to_module_homomorphism g l = cast_integer_to_real_pair l from rfl, bilinear_on_lattice_components,
      show (16 : ℝ) * ((16 * k : ℕ) : ℝ)⁻¹ = (k : ℝ)⁻¹ by push_cast; field_simp]
    exact exists_congr fun z => by rw [inv_mul_eq_iff_eq_mul₀ k₁]; norm_cast
  refine ⟨?_, fun h a ha => (e _).1 (h _ ⟨_, AddSubgroup.subset_closure ⟨a, ha, 0, by simp⟩, rfl⟩)⟩
  rintro h _ ⟨l, hl, rfl⟩
  rw [e]
  induction hl using AddSubgroup.closure_induction with
  | mem _ q =>
    obtain ⟨a, ha, t, rfl⟩ := q
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
      dotProduct_smul]
    rw [add_sub_add_comm, ← smul_sub, nsmul_eq_mul]
    exact (h a ha).add (dvd_mul_right _ _)
  | zero => simp
  | add _ _ _ _ p q =>
    simpa only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_sub_add_comm] using p.add q
  | neg _ _ p =>
    simpa only [Prod.fst_neg, Prod.snd_neg, dotProduct_neg, neg_sub_neg, dvd_sub_comm] using p

end construction_data_structure_matrix_quadratic_forms

end matrix_quadratic_forms

end
