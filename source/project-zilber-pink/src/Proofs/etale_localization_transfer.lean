import Proofs.etale_subring_valuation
import Proofs.algebraic_transfer_localization
import Proofs.growth_function_iteration

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation.N
open Set Function almost_complex_lattice_automorphic.evaluation_subspace.P almost_complex_lattice_automorphic.existence_large_set
open MvPolynomial (aeval X eval₂Hom)
open arithmetic_galois_representation_data (algebraic_closure_Q_in_C structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open Algebra (adjoin)
open integral_extension_automorphism (good_homomorphism_data)

section
variable {F A B B' ι τ : Type} [CommRing A] [CommRing B] [CommRing B'] {N N' n : ℕ}
theorem den (κ : A →+* B) {s : Set B} (h : ∀ c ∈ s, ∃ b, κ b = N * c) {c : B} (p : c ∈ Subring.closure s) :
    ∃ a, ∀ a' ≥ a, ∃ b, κ b = N ^ a' * c := by
  suffices ∃ a b, κ b = N ^ a * c by
    obtain ⟨a, b, e⟩ := this
    refine ⟨a, fun a' l => ⟨N ^ (a' - a) * b, ?_⟩⟩
    rw [map_mul, map_pow, map_natCast, e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel l]
  induction p using Subring.closure_induction with
  | mem x hx => exact ⟨1, by simpa using h x hx⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ p q =>
    obtain ⟨a, b, e⟩ := p
    obtain ⟨a', b', e'⟩ := q
    exact ⟨a + a', N ^ a' * b + N ^ a * b', by simp only [map_add, map_mul, map_pow, map_natCast, e, e']; ring⟩
  | neg x _ p => obtain ⟨a, b, e⟩ := p; exact ⟨a, -b, by rw [map_neg, e, mul_neg]⟩
  | mul x y _ _ p q =>
    obtain ⟨a, b, e⟩ := p
    obtain ⟨a', b', e'⟩ := q
    exact ⟨a + a', b * b', by rw [map_mul, e, e']; ring⟩
theorem den_finite_set_divisibility (κ : A →+* B) {s E : Set B} (h : ∀ c ∈ s, ∃ b, κ b = N * c) (f : E.Finite) (p : E ⊆ Subring.closure s) :
    ∃ a, ∀ c ∈ E, ∃ b, κ b = (N ^ (a + 1) : ℕ) * c := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ((Filter.eventually_all_finite f).2 fun c q =>
    Filter.eventually_atTop.2 (den κ h (p q)))
  exact ⟨a, fun c q => by rw [Nat.cast_pow]; exact ha _ (Nat.le_succ a) c q⟩
theorem localization_away_transfer [Algebra A B] [Algebra A B'] [IsLocalization.Away (N : A) B] [IsLocalization.Away (N' : A) B'] (d : N ∣ N')
    {t : Fin n → A} (h : good_homomorphism_data (algebraMap A B ∘ t)) : good_homomorphism_data (algebraMap A B' ∘ t) := by
  have u : IsUnit (algebraMap A B' N) :=
    isUnit_of_dvd_unit (map_dvd _ (Nat.cast_dvd_cast d)) (IsLocalization.Away.algebraMap_isUnit (N' : A))
  let := (IsLocalization.Away.lift (S := B) (N : A) u).toAlgebra
  have e : ∀ a, algebraMap B B' (algebraMap A B a) = algebraMap A B' a := IsLocalization.Away.lift_eq (N : A) u
  have := IsScalarTower.of_algebraMap_eq fun a => (e a).symm
  have : Algebra.Etale A B := .of_isLocalizationAway (N : A)
  have : Algebra.Etale A B' := .of_isLocalizationAway (N' : A)
  have := RingHom.Etale.stableUnderComposition _ _ h (RingHom.etale_algebraMap.2 (Algebra.Etale.of_restrictScalars A B B'))
  rwa [show (algebraMap B B').comp (eval₂Hom (Int.castRingHom B) (algebraMap A B ∘ t)) =
    eval₂Hom (Int.castRingHom B') (algebraMap A B' ∘ t) from MvPolynomial.ringHom_ext (by simp) (by simp [e])] at this
theorem etale_implies_injective_integral_adjoin_transfer [IsDomain A] [Nontrivial B] {φ : A →+* B} (h : φ.Etale) : Injective φ := by
  let := φ.toAlgebra
  have : Algebra.Etale A B := h
  refine (injective_iff_map_eq_zero φ).2 fun a e => by_contra fun z => one_ne_zero
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) (mem_nonZeroDivisors_of_ne_zero z) (a₁ := 1) (a₂ := 0) ?_)
  change φ a * 1 = φ a * 0
  rw [e, zero_mul, zero_mul]
theorem bounded_integrality_implies_subring [IsDomain A] [IsIntegrallyClosed A] : ∀ n, IsIntegrallyClosed (MvPolynomial (Fin n) A)
  | 0 => .of_equiv (MvPolynomial.isEmptyRingEquiv A (Fin 0)).symm
  | n + 1 => have := bounded_integrality_implies_subring n; .of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv
theorem eval2_hom_etale [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [IsDomain B] (κ : A →+* B) {t : Fin n → B} (h : good_homomorphism_data t)
    (i : Injective (eval₂Hom κ t)) : (eval₂Hom κ t).Etale := by
  let := (eval₂Hom κ t).toAlgebra
  let := (eval₂Hom (Int.castRingHom B) t).toAlgebra
  let := (MvPolynomial.map (σ := Fin n) (Int.castRingHom A)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B := .of_algebraMap_eq'
    (show eval₂Hom (Int.castRingHom B) t = (eval₂Hom κ t).comp (MvPolynomial.map (Int.castRingHom A)) from
      MvPolynomial.ringHom_ext (by simp) (by simp))
  have : Algebra.Etale (MvPolynomial (Fin n) ℤ) B := h
  have : FaithfulSMul (MvPolynomial (Fin n) A) B := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  have := Algebra.FormallyUnramified.of_restrictScalars (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B
  have := Algebra.FinitePresentation.of_finiteType.1
    (Algebra.FiniteType.of_restrictScalars_finiteType (MvPolynomial (Fin n) ℤ) (MvPolynomial (Fin n) A) B)
  have := bounded_integrality_implies_subring (A := A) n
  exact (formally_unramified_implies_etale : Algebra.Etale (MvPolynomial (Fin n) A) B)
variable [Field F] [CharZero F]
theorem adjoin_inverse_eval {S : Subring F} {w : ι → F} (triangular_action_conditions : 0 < N) (le : S ≤ pure_shimura_bounds_composite_structure w N) (hw : ∀ i, w i ∈ S) :
    @IsLocalization.Away _ _ (N : S) (pure_shimura_bounds_composite_structure w N) _ (Subring.inclusion le).toAlgebra := by
  let := (Subring.inclusion le).toAlgebra
  refine .mk _ (by rw [map_natCast]; exact N_is_unit_in_subring w triangular_action_conditions) (fun s => ?_) fun a b e =>
    ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
  obtain ⟨a, h⟩ := den (N := N) S.subtype (s := insert (N : F)⁻¹ (range w)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨1, (mul_inv_cancel₀ (Nat.cast_ne_zero.2 triangular_action_conditions.ne')).symm⟩, ⟨N * ⟨_, hw i⟩, rfl⟩]) s.2
  obtain ⟨b, e⟩ := h a le_rfl
  exact ⟨a, b, Subtype.ext ((mul_comm _ _).trans e.symm)⟩
theorem homogeneity_natural (triangular_action_conditions : 0 < N) (s : Set F) (x : F) (a : ℕ) : Subring.closure (s ∪ {(N : F)⁻¹, (N * x)⁻¹}) =
    Subring.closure (s ∪ {(N : F)⁻¹, ((N ^ (a + 1) : ℕ) * x)⁻¹}) := by
  have n0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 triangular_action_conditions.ne'
  have k : ∀ {y z : F}, (∀ S : Subring F, (N : F)⁻¹ ∈ S → z ∈ S → y ∈ S) →
      Subring.closure (s ∪ {(N : F)⁻¹, y}) ≤ Subring.closure (s ∪ {(N : F)⁻¹, z}) := fun h => Subring.closure_le.2 (by
    rintro _ (p | rfl | rfl)
    exacts [Subring.subset_closure (.inl p), Subring.subset_closure (.inr (.inl rfl)),
      h _ (Subring.subset_closure (.inr (.inl rfl))) (Subring.subset_closure (.inr (.inr rfl)))])
  refine le_antisymm (k fun S _ q => ?_) (k fun S p q => ?_)
  · refine (congrArg (· ∈ S) ?_).mp (mul_mem (pow_mem (natCast_mem S N) a) q)
    rw [Nat.cast_pow, pow_succ, mul_assoc, mul_inv (_ ^ a), mul_inv_cancel_left₀ (pow_ne_zero a n0)]
  · refine (congrArg (· ∈ S) ?_).mp (mul_mem (pow_mem p a) q)
    rw [Nat.cast_pow, pow_succ, mul_assoc, mul_inv (_ ^ a), inv_pow]
end

section
open fast_growing_bounds_algebraic fast_growing_bounds_algebraic.C
variable {σ σ' B : Type} [CommRing B] {ρ : σ → B} {R R' N : ℕ} {s : matrix_degree_bounded.CoefficientData} {P : subspace_data_structure B s.N s.m} {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)}
theorem property_preserved_under_composition_integral_adjoin_transfer (e : σ' → σ) (h : tale_local_solution_existence N R ρ P 𝒬) : tale_local_solution_existence N R (ρ ∘ e) P 𝒬 := fun 𝔪 a b =>
  let ⟨U, i_two_ge_one, inv_gamma_mul_eq_one, ι, g, n, υ, q, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h 𝔪 a b
  ⟨U, i_two_ge_one, inv_gamma_mul_eq_one, ι, g, n, υ, q, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, fun i => h7 (e i), z_sub_x_ne_zero⟩
variable (l : R ≤ R')
include l
theorem multivariate_property_transfer {Q : MvPolynomial σ ℤ} (h : spectral_gap_data R Q) : spectral_gap_data R' Q := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem element_property_transfer {a : B} (h : bounded_by_iterated R ρ a) : bounded_by_iterated R' ρ a := h.imp fun _ h => ⟨multivariate_property_transfer l h.1, h.2⟩
theorem fintype_property_transfer [Fintype σ] (h : valuation_subring_compatibility_p_adic_valuation_galois_3 R ρ) : valuation_subring_compatibility_p_adic_valuation_galois_3 R' ρ := ⟨h.1.trans l, h.2.1, fun w a w' a' e => h.2.2 w a w' a' fun P Q p q =>
  e P Q (tower_exp_and_integral_bounds.mv_poly_height_bound_mono p l) (tower_exp_and_integral_bounds.mv_poly_height_bound_mono q l)⟩
theorem fintype_property_transfer_with_ideals [Fintype σ] (h : polynomial_system_rationality R ρ P 𝒬) : polynomial_system_rationality R' ρ P 𝒬 := ⟨fintype_property_transfer l h.1, fun b => ⟨element_property_transfer l (h.2.1 b).1, fun i => element_property_transfer l ((h.2.1 b).2.1 i),
    fun i => ⟨element_property_transfer l ((h.2.1 b).2.2 i).1, fun j => element_property_transfer l (((h.2.1 b).2.2 i).2 j)⟩⟩,
  fun i => ⟨element_property_transfer l (h.2.2.1 i).1, fun j k => element_property_transfer l ((h.2.2.1 i).2 j k)⟩,
  fun Q q => ⟨(h.2.2.2 Q q).1.trans l, fun e => element_property_transfer l ((h.2.2.2 Q q).2 e)⟩⟩
theorem property_transfer_with_denominator (h : tale_local_solution_existence N R ρ P 𝒬) : tale_local_solution_existence N R' ρ P 𝒬 := fun 𝔪 a b =>
  let ⟨U, i_two_ge_one, inv_gamma_mul_eq_one, ι, g, n, υ, q, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h 𝔪 a b
  ⟨U, i_two_ge_one, inv_gamma_mul_eq_one, ι, g, n, υ, q, h1, h2, h3, h4, h5, fintype_property_transfer l reduction_coordinate_height_dichotomy, fun i => element_property_transfer l (h7 i), fun b d a p q =>
    ⟨fun i => element_property_transfer l ((z_sub_x_ne_zero b d a p q).1 i), fun i => element_property_transfer l ((z_sub_x_ne_zero b d a p q).2 i)⟩⟩
theorem hyperplane_property_transfer {k : ℕ} {H : frobenius_lift_framework.graded_structure s.N k} {μ} (h : good_data_structure_localization_algebraic_transfer R s H μ 𝒬) : good_data_structure_localization_algebraic_transfer R' s H μ 𝒬 :=
  have l' := Int.ofNat_le.2 l
  ⟨h.toapprox_condition_A, ⟨⟨h.sz.1.1.trans l, fun i j k => (h.sz.1.2 i j k).trans l'⟩, h.sz.2.1.trans l, fun i a => (h.sz.2.2.1 i a).trans l',
    fun a => (h.sz.2.2.2.1 a).trans l', fun Q q => multivariate_property_transfer l (h.sz.2.2.2.2 Q q)⟩,
    h.out.imp fun _ p => ⟨fun δ q i j => tower_exp_and_integral_bounds.denominator_monotone (p.1 δ q i j) l, p.2⟩, fun p e k _ _ _ a b => h.lang p e k a (l.trans_lt b)⟩
end

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {O : Subring algebraic_closure_Q_in_C} {n : ℕ} {f g : T.R} {ι κ : Type}
variable (m O) in
def p_adic_valuation_bound_spectral_decomposition_core (f g : T.R) : Prop := ∃ k, ∃ q ∈ adjoin O (range m.z), g ^ k = f * q
theorem matrix_int_cast (i : m.κ) : m.z i ∈ adjoin O (range m.z) := Algebra.subset_adjoin ⟨i, rfl⟩
theorem p_adic_valuation_bound_spectral_decomposition_core.height_prod_le {s : Finset ι} {f : ι → T.R} (h : ∀ i ∈ s, p_adic_valuation_bound_spectral_decomposition_core m O (f i) g) : p_adic_valuation_bound_spectral_decomposition_core m O (∏ i ∈ s, f i) g :=
  Finset.prod_induction f (p_adic_valuation_bound_spectral_decomposition_core m O · g) (fun _ _ ⟨k, q, a, b⟩ ⟨k', q', a', b'⟩ =>
    ⟨k + k', _, mul_mem a a', by rw [pow_add, b, b', mul_mul_mul_comm]⟩) ⟨0, 1, one_mem _, by simp⟩ h
theorem p_adic_valuation_bound_spectral_decomposition_core.trans {u : T.R} : p_adic_valuation_bound_spectral_decomposition_core m O f g → p_adic_valuation_bound_spectral_decomposition_core m O g u → p_adic_valuation_bound_spectral_decomposition_core m O f u := fun ⟨k, _, a, b⟩ ⟨k', _, a', b'⟩ =>
  ⟨k' * k, _, mul_mem a (pow_mem a' k), by rw [pow_mul, b', mul_pow, b, mul_assoc]⟩
theorem factor_divides_prod {s : Finset ι} {f : ι → T.R} (h : ∀ i, f i ∈ adjoin O (range m.z)) {i : ι} (p : i ∈ s) :
    p_adic_valuation_bound_spectral_decomposition_core m O (f i) (∏ i ∈ s, f i) := by
  classical
  exact ⟨1, _, prod_mem fun i _ => h i, by rw [pow_one, Finset.mul_prod_erase _ _ p]⟩

variable (O) in
theorem Z_F_family {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m) (li : valuation_lifting.linear_constraints C o m ε) :
    (∀ c ∈ m.χ, ∃ A ∈ C.𝒯 3, ∀ l ∈ A, p_adic_valuation_bound_spectral_decomposition_core m O (m.z (ε.symm l)) (m.monomial_two_var c)) ∧
      ∀ A ∈ C.𝒯 3, ∀ i, ∃ c ∈ m.χ, p_adic_valuation_bound_spectral_decomposition_core m O (m.monomial_two_var c) (∏ l ∈ insert i A, m.z (ε.symm l)) := by
  classical
  obtain ⟨a, e, v1, v2, v3⟩ := is.deriv_coefficient_vanishing
  obtain ⟨-, b, hb⟩ := li
  have rel : ∀ i, m.z i ^ (a + 2) = m.z (e.symm fun _ => ε i) * ∏ j, m.z (ε.symm (e i j)) := fun i => structure_equiv_lift.ev_eq_implies_f_eq_f fun x => by
    obtain ⟨s, p⟩ := v1 x
    obtain ⟨t, q⟩ := (o.im.2 _ _).1 (o.sc _ (proj_mem_domain o x)).1
    have r : ∀ i, T.ev x (m.z i) = t * b * C.θ 3 (o.pr x) (ε i) := fun i => (congrArg (T.ev · _) q).trans (by
      rw [homogeneous_degree_char.1 (m.integer_matrix_one i), hb _ (proj_mem_domain o x), pow_one, mul_assoc])
    rw [show matrix_degree_bounded.transpose_2 1 (o.pr x) = o.pr x from (congrArg (Matrix.mulVec · _) L.coe_matrix_one).trans (Matrix.one_mulVec _)] at p
    rw [pow_succ, map_mul, map_pow, map_mul, map_prod, p (e.symm _), congrArg₂ (· ^ (a + 1) * ·) (r i) (p i)]
    simp only [r, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  refine ⟨fun c h => ((v3 c).1 h).2.imp fun A h => ⟨h.1, fun l p => ?_⟩, fun A h i => ⟨.single (e.symm fun _ => i) (m.e - A.card) +
    ∑ l ∈ A, .single (e.symm fun _ => l) 1, (v3 _).2 ⟨by
      simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.sub_add_cancel (v2 A h)],
      A, h, fun l p => ⟨e.symm fun _ => l,
      Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.add_pos_right _ ?_)), 0, by simp⟩⟩, p_adic_valuation_bound_spectral_decomposition_core.height_prod_le fun k p => ?_⟩⟩
  · obtain ⟨i, q, j, rfl⟩ := h.2 l p
    exact ((factor_divides_prod (f := fun j => m.z (ε.symm (e i j))) (fun _ => matrix_int_cast _) (Finset.mem_univ j)).trans
      ⟨_, _, matrix_int_cast _, (rel i).trans (mul_comm _ _)⟩).trans (p_adic_valuation_bound_spectral_decomposition_core.trans ⟨1, _, pow_mem (matrix_int_cast i) (c i - 1), by
        rw [pow_one, mul_pow_sub_one (Finsupp.mem_support_iff.1 q)]⟩ (factor_divides_prod (fun i => pow_mem (matrix_int_cast i) (c i)) q))
  · rw [Finsupp.finset_sum_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨l, p, by simp⟩
  · obtain ⟨l, q, rfl⟩ : ∃ l ∈ insert i A, k = e.symm fun _ => l := by
      by_contra! z
      rw [Finset.forall_mem_insert] at z
      exact Finsupp.mem_support_iff.1 p (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne z.1, Finsupp.finset_sum_apply,
          Finset.sum_eq_zero fun l q => Finsupp.single_eq_of_ne (z.2 l q), add_zero])
    exact p_adic_valuation_bound_spectral_decomposition_core.trans ⟨_, 1, one_mem _, (mul_one _).symm⟩ (p_adic_valuation_bound_spectral_decomposition_core.trans ⟨_, _, prod_mem fun _ _ => matrix_int_cast _,
      ε.apply_symm_apply l ▸ rel (ε.symm l)⟩ (factor_divides_prod (f := fun l => m.z (ε.symm l)) (fun _ => matrix_int_cast _) q))
theorem adjoin_element_is_aeval (ε : m.κ ≃ κ) (h : f ∈ adjoin O (range m.z)) : 
    ∃ Q : MvPolynomial κ algebraic_closure_Q_in_C, (∀ e, Q.coeff e ∈ O) ∧ aeval (m.z ∘ ε.symm) Q = f := by
  obtain ⟨Q, e⟩ := (eta_in_adjoin_extension (O := O) (z := m.z ∘ ε.symm)).1 (by rwa [ε.symm.surjective.range_comp])
  exact ⟨MvPolynomial.map (algebraMap O algebraic_closure_Q_in_C) Q, fun e => by rw [MvPolynomial.coeff_map]; exact Subtype.prop _,
    (MvPolynomial.aeval_map_algebraMap algebraic_closure_Q_in_C _ Q).trans e⟩
theorem divides_power_poly (ε : m.κ ≃ κ) {j e : ℕ} (a : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (b : T.cyclic_vector_property_cartan_subalgebra_spectral e g) (p : g ∈ adjoin O (range m.z)) (h : p_adic_valuation_bound_spectral_decomposition_core m O f g) :
    ∃ (k d : ℕ) (Q : MvPolynomial κ algebraic_closure_Q_in_C), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧ f * aeval (m.z ∘ ε.symm) Q = g ^ (k + 1) := by
  obtain ⟨k, q, q_bracket_bound, pm_identity⟩ := h
  obtain ⟨Q, box_theta_transform, hQ⟩ := adjoin_element_is_aeval ε (mul_mem q_bracket_bound p)
  have r := fun i => structure_equiv_lift.graded_map_of_graded_component ((congrArg (T.cyclic_vector_property_cartan_subalgebra_spectral i) (MvPolynomial.aeval_rename ε.symm m.z (MvPolynomial.homogeneousComponent i Q))).mp
    (aeval_homogeneous_degree m (MvPolynomial.homogeneousComponent_isHomogeneous i Q).rename_isHomogeneous))
  have := structure_equiv_lift.graded_map_of_graded_component (structure_equiv_lift.trace_power_mul_index b (k + 1))
  conv_lhs at this => rw [pow_succ, pm_identity, mul_assoc, ← hQ, map_mul, structure_equiv_lift.graded_map_of_graded_component a, ← Q.sum_homogeneousComponent]
  replace this := congrArg (·.coeff (e * (k + 1))) this
  simp only [map_sum, r, ← Polynomial.C_mul_X_pow_eq_monomial (a := f), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at this
  split_ifs at this
  exacts [⟨k, _, _, fun e => by rw [MvPolynomial.coeff_homogeneousComponent]; split_ifs; exacts [box_theta_transform e, zero_mem O],
      MvPolynomial.homogeneousComponent_isHomogeneous _ Q, this⟩,
    ⟨k, 0, 0, fun _ => zero_mem O, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩,
    ⟨k, 0, 0, fun _ => zero_mem O, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩]
theorem power_expansion_in_adjoin (ε : m.κ ≃ κ) [Fintype ι] {u b : ι → T.R} (hu : ∀ j, u j ∈ adjoin O (range m.z)) 
    (hb : ∀ j, b j ∈ adjoin O (range m.z)) {k : ℕ}
    (e : f ^ k = ∑ j, b j * u j) (p : g ∈ adjoin O (range m.z)) (h : p_adic_valuation_bound_spectral_decomposition_core m O f g) (r : ι → ℕ) :
    ∃ (M : ℕ) (c : ι → MvPolynomial κ algebraic_closure_Q_in_C), (∀ j e, (c j).coeff e ∈ O) ∧ g ^ M = ∑ j, aeval (m.z ∘ ε.symm) (c j) * u j ^ r j := by
  obtain ⟨l, q, q_bracket_bound, pm_identity⟩ := h
  let I : Ideal (adjoin O (range m.z)) := .span (range fun j => ⟨u j, hu j⟩ ^ r j)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_of_pow_mem (I := I) (x := ⟨g, p⟩) (m := l * k) ((congrArg (· ∈ I.radical) (Subtype.ext (by
    simp [pow_mul, pm_identity, mul_pow, e]))).mp (I.radical.mul_mem_right (⟨q, q_bracket_bound⟩ ^ k) (I.radical.sum_mem (t := .univ) fun j _ =>
      I.radical.mul_mem_left ⟨_, hb j⟩ (b := ⟨u j, hu j⟩) ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hM
  choose Q box_theta_transform hQ using fun j => adjoin_element_is_aeval ε (c j).2
  exact ⟨M, Q, box_theta_transform, by simpa [hQ] using congrArg Subtype.val hc.symm⟩

theorem u_is_closed (a : extended_chart_data m n) (cs : ∀ q ∈ a.cs, q ∈ O) : a.u ∈ adjoin O (range m.z) ∧
    ∃ c ∈ m.χ, p_adic_valuation_bound_spectral_decomposition_core m O (m.z (a.I 0)) a.u ∧ p_adic_valuation_bound_spectral_decomposition_core m O (m.monomial_two_var c) a.u ∧ (a.u ≠ 0 → m.z (a.I 0) ≠ 0) := by
  obtain ⟨c, p, u, e, s⟩ := a.hu.2
  have z := fun i => Subring.subset_closure (s := algebraMap algebraic_closure_Q_in_C T.R '' a.cs ∪ range m.z) (.inr ⟨i, rfl⟩)
  have l := (Subring.closure_le (t := (adjoin O (range m.z)).toSubring) (s := algebraMap algebraic_closure_Q_in_C T.R '' a.cs ∪ range m.z)).2 (by
    rintro _ (⟨q, v, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ (⟨q, cs q v⟩ : O), matrix_int_cast i])
  have k : m.monomial_two_var c ∈ _ := prod_mem fun i _ => pow_mem (z i) _
  exact ⟨l (etale_subring_valuation.u_is_closed a).1, c, p,
    ⟨1, _, l (mul_mem (mul_mem (s (.inr rfl)) k) (s (.inl rfl))), by rw [e]; ring⟩,
    ⟨1, _, l (mul_mem (mul_mem (z (a.I 0)) (s (.inr rfl))) (s (.inl rfl))), by rw [e]; ring⟩, fun h z => h (by simp [e, z])⟩

end almost_complex_lattice_automorphic.evaluation_subspace.etale_subring_valuation.N
