import Proofs.abelian_variety_polarization
import Proofs.theta_function_identities
import Proofs.lattice_bilinear_integrality
import Proofs.companion_matrix_encoding
import Proofs.periodic_quadratic_forms

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

def digit_extraction_high (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def digit_extraction_low (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def weighted_sum_combination (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i =>
    f i * s ^ i).sum

def root_of_unity_identity (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * digit_extraction_high N g B i
  let u' := fun i => M / N * digit_extraction_low N g B i
  let l := digit_extraction_high (N * M) g L
  let l' := digit_extraction_low (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i =>
    u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (weighted_sum_combination (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

private theorem list_range_sum_eq_fin_sum_matrix_quadratic_forms_3 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i :=
  Finset.sum_range f

theorem pair_component_recovery (b : pair_of_fin_functions (Fin g) s) (i : Fin g) :
    digit_extraction_high s g (pair_to_nat_via_fin_equiv b) i = b.1 i ∧
      digit_extraction_low s g (pair_to_nat_via_fin_equiv b) i = b.2 i :=
  ⟨congrArg (fun c : pair_of_fin_functions (Fin g) s =>
    (c.1 i : ℕ)) ((multivariate_ideal_membership.fin_fun_equiv_fin_pow g s).symm_apply_apply b),
    congrArg (fun c : pair_of_fin_functions (Fin g) s =>
      (c.2 i : ℕ)) ((multivariate_ideal_membership.fin_fun_equiv_fin_pow g s).symm_apply_apply b)⟩

theorem pair_encoding_uniqueness {f f' : ℕ → ℕ} (b : pair_of_fin_functions (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧
    f' i = b.2 i) :
    weighted_sum_combination s g f f' = pair_to_nat_via_fin_equiv b := by
  simp [weighted_sum_combination, list_range_sum_eq_fin_sum_matrix_quadratic_forms_3, pair_to_nat_via_fin_equiv, h]

theorem matrix_sum_equivalence [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω)
    {W : ℕ → ℕ → ℂ}
    (extract_first_column : ∀ r : pair_of_fin_functions (Fin g) M,
      eval_quadratic_form_on_lattice M Ω r = W (weighted_sum_combination (N * M) g (digit_extraction_high M g (pair_to_nat_via_fin_equiv r))
      (digit_extraction_low M g (pair_to_nat_via_fin_equiv r))) 0) (l : pair_of_fin_functions (Fin g) (N * M))
        (b : pair_of_fin_functions (Fin g) N) :
    root_of_unity_identity g N M (complex_exponential_factor (1 / M ^ 2)) W (pair_to_nat_via_fin_equiv l) (pair_to_nat_via_fin_equiv b) ↔
      lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l)) b = W (pair_to_nat_via_fin_equiv l)
        (pair_to_nat_via_fin_equiv b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : pair_of_fin_functions (Fin g) M :=
    (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have normalize_to_unit_interval (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) :
    (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M +
    (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by
      exact_mod_cast Nat.mod_add_div _ M
    rw [normalize_to_unit_interval, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : scaled_lattice_vector_matrix_quadratic_forms_3 M (pair_nat_to_int_cast l) + scale_lattice_point b = scale_lattice_point r + cast_integer_to_real_pair
    q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : complex_exponential_factor t ^ n = complex_exponential_factor (n * t) := by
    rw [complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul, mul_left_comm]
  have col := extract_first_column r
  simp only [weighted_sum_combination, list_range_sum_eq_fin_sum_matrix_quadratic_forms_3, pair_component_recovery] at col
  simp only [root_of_unity_identity, weighted_sum_combination, list_range_sum_eq_fin_sum_matrix_quadratic_forms_3, pair_component_recovery, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (complex_exp_never_zero _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (complex_exp_never_zero _)), equals_matrix_quadratic_forms h, gauss_kernel_twist, e,
    theta_shift_transformation_gaussian_sum_identities h, ← integer_power_neg_one, ← is_additive_to_multiplicative, ← mul_assoc,
    ← is_additive_to_multiplicative, mul_right_comm, power, power, ← is_additive_to_multiplicative, eval_quadratic_form_on_lattice]
  congr 2
  simp only [symplectic_form_gaussian_sum_identities, dotProduct, scale_lattice_point, normalize_to_unit_interval, scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair,
    pair_nat_to_int_cast, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul,
      Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem primitive_root_2M2_characterization [NeZero M] {ζ : algebraic_closure_Q_galois_scheme_definitions} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ, e ζ = complex_exponential_factor (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (complex_exponential_factor (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [complex_exponential_factor]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_scheme_definitions := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ :=
    (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Polynomial

theorem nonempty_prime_structure {L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField L] {e E g} (X : shimura_data_gaussian_sum_identities L e E (Fin g))
    {p : ℕ} [Fact p.Prime] {ε : alg_closure_Q →+* PadicAlgCl p} (t : p ≠ 2)
    {r : ℕ} (r₀ : r ≠ 0) (h_eight_divides_r : 8 ∣ r) (u : multivariate_ideal_membership.p_adic_maximal_valuation ε fun b : pair_of_fin_functions (Fin g) r =>
      X.θ (scale_lattice_point_rat b)) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (E' : ℚ → F) (θ' : rational_pair_type (Fin g) → F),
      multivariate_ideal_membership.theta_function_product_identity E' θ' ∧
      theta_nonvanishing_gaussian_sum_identities 2 θ' ∧ all_m_th_roots_are_primitive E' ∧ ∀ τ q, q ≠ 0 → near_identity_mod_p ε q τ.1 →
        fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ 32 → ∀ a a' : rational_pair_type (Fin g), X.Φ τ a = a' →
        ∃ c, ∀ b, weil_summand 4 E' θ' a b ^ q = c * weil_summand 4 E' θ' a' b := by
  have h := multivariate_ideal_membership.roots_of_unity_implies_special_property X.half_dim_intersection
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := padic_surjective_alg_closed_factorization ε
  obtain ⟨m, ϑ, m0, hθ, conditional_select⟩ := multivariate_ideal_membership.factor_theta_with_nonvanishing_rho hR hρ t h h_eight_divides_r r₀ u
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (multivariate_ideal_membership.norm_eps_eval_eq_one h s).le⟩
  have k := multivariate_ideal_membership.ring_hom_preserves_theta_function_identities ρ h (e := w) m0 (fun _ => rfl) hθ
  have t' := multivariate_ideal_membership.two_ne_zero_in_F_theta_function_identities (F := F) t
  have s := k.nonvanishing_property_from_r_divisibility t' h_eight_divides_r r₀ conditional_select
  have un {x : R} : ρ x ≠ 0 ↔ ‖ε x‖ = 1 := by
    rw [Ne, hρ, not_lt, ((hR _).1 x.2).ge_iff_eq]
  have k' : multivariate_ideal_membership.theta_function_product_identity (fun s => ε (E s)) fun a => ε (ϑ a) :=
    multivariate_ideal_membership.ring_hom_preserves_theta_function_identities (ε.comp R.subtype) h (e := w) m0 (fun _ => rfl) hθ
  have two : ‖(2 : PadicAlgCl p)‖ = 1 := by
    rw [← map_ofNat (ε.comp R.subtype) 2]
    exact (un (x := 2)).1 ((map_ofNat ρ 2).trans_ne t')
  have ne (a) : ∃ b : pair_of_fin_functions (Fin g) 4, ε (ϑ (a + scale_lattice_point_rat b)) ≠ 0 := by
    obtain ⟨b, o⟩ :=
      Function.ne_iff.1 (X.half_dim_intersection.sg.even_degree_nonvanishing (m := 4) (by
        decide) four_ne_zero (cast_rat_to_real_pair ((4 : ℚ)⁻¹ • a)))
    rw [hensel_lift_transcendence.hermitian_form_evaluation X.half_dim_intersection, weil_summand, show 4 • (4 : ℚ)⁻¹ • a = a by
      module, hθ] at o
    exact ⟨b, fun z => o (by simp [(map_eq_zero ε).1 z])⟩
  have s' := multivariate_ideal_membership.field_property_theta_function_identities k t' s fun a => by
    obtain ⟨b, o⟩ :=
      multivariate_ideal_membership.ultrametric_norm_one_existence k' two (multivariate_ideal_membership.norm_eps_eval_eq_one h) (fun a =>
      (hR _).1 (ϑ a).2)
      (fun a d => (s a d).imp fun b o => ⟨o.1, un.1 o.2⟩) ne a
    exact ⟨b, un.2 o⟩
  refine ⟨F, _, inferInstance, _, _, k, s', fun m hm => ?_, fun τ q q₀ f fx a a' u => ?_⟩
  · have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have p1 : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_
        (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.half_dim_intersection.ex, complex_exponential_factor]
      congr 1
      push_cast
      ring
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic m ρ]
    exact (p1.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : rational_pair_type (Fin g) → pair_of_fin_functions (Fin g) 4 → R,
      (∀ a b, weil_summand 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧ ∀ a b,
        weil_summand 4 E X.θ a b = m * x a b :=
    ⟨fun a b => w (rational_symplectic_form (scale_lattice_point_rat b) (4 • a)) * ϑ (4 • a + scale_lattice_point_rat b),
      fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [weil_summand, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := multivariate_ideal_membership.galois_equiv_quadratic_form_ratio X fx u
  simp only [v]
  refine (multivariate_ideal_membership.rho_power_proportional hR hρ q₀ f (κ := y * m / τ.1 m) (fun b => ?_) (by
    simpa only [v] using multivariate_ideal_membership.nonvanishing_coefficient_theta_function_identities k s' a)
    (by simpa only [v] using multivariate_ideal_membership.nonvanishing_coefficient_theta_function_identities k s' a')).imp fun _ => And.right
  have := hy b
  rw [v', v', map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero τ.1).2 m0), mul_comm, this, mul_assoc]

variable {L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField L] {e : alg_closure_Q →+* ℂ} {E : ℚ →
    alg_closure_Q} {g p : ℕ} (X : shimura_data_gaussian_sum_identities L e E (Fin g)) [Fact p.Prime]
  {ε : alg_closure_Q →+* PadicAlgCl p} (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0) (h_eight_divides_r : 8 ∣ r)
include t r₀ h_eight_divides_r

theorem phi_N_condition_from_coprime (u : multivariate_ideal_membership.p_adic_maximal_valuation ε fun b : pair_of_fin_functions (Fin g) r =>
    X.θ (scale_lattice_point_rat b)) {τ} (f : near_identity_mod_p ε 1 τ.1)
    (fx : fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ 32) {N} (n : ¬ p ∣ N) : fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ N := fun y o => by
  obtain ⟨F, _, _, E, θ, h, s, prim, k⟩ := nonempty_prime_structure X t r₀ h_eight_divides_r u
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, w⟩ := k τ 1 one_ne_zero f fx a a' e.symm
  exact e.symm.trans (multivariate_ideal_membership.quotient_eq_of_scalar_torsor_condition h (multivariate_ideal_membership.two_ne_zero_in_F_theta_function_identities t) s
    prim (mt (CharP.cast_eq_zero_iff F p N).1 n) (by
    rw [e, smul_sub, ← map_nsmul, o, map_zero, sub_zero]) (funext fun b =>
      (pow_one _).symm.trans (w b))).symm

theorem p_adic_surjectivity_from_powers (u : ∀ τ : field_fixing_subgroup L, near_identity_mod_p ε 1 τ.1 → ∀ j,
    fixed_by_scalar_annihilator_gaussian_sum_identities X.Φ τ (2 ^ j)) :
    multivariate_ideal_membership.p_adic_maximal_valuation ε fun b : pair_of_fin_functions (Fin g) r => X.θ (scale_lattice_point_rat b) := fun c => by
  obtain ⟨a, -, z, m⟩ :=
    existence_of_maximal_theta_element X.volume_bound_measure X.half_dim_intersection (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d)) ε u
  obtain ⟨b, hb, q⟩ := (m (scale_lattice_point_rat c)).2
  obtain ⟨d, hd⟩ := lattice_decomposition_exists r₀ (c := scale_lattice_point_rat c + b) (by
    rw [smul_add]
    exact add_mem (scalar_mul_mem_sublattice r₀ c) (divisor_preserves_torsion_gaussian_sum_identities
      (.trans (by decide) h_eight_divides_r) hb))
  have := (multivariate_ideal_membership.roots_of_unity_implies_special_property X.half_dim_intersection).left_mult_conjugation.almost_everywhere_main_result (scale_lattice_point_rat d) _ hd
  rw [add_sub_cancel] at this
  rw [this, map_mul, norm_mul,
    multivariate_ideal_membership.norm_eps_eval_eq_one (multivariate_ideal_membership.roots_of_unity_implies_special_property X.half_dim_intersection), one_mul] at q
  refine ⟨d, ?_, fun o => z (by simpa [o] using q.symm), fun d' => q ▸ (m _).1⟩
  convert sub_mem (divisor_preserves_torsion_gaussian_sum_identities (by
    decide : 2 ∣ 4) hb) (nsmul_mem hd 4) using 1
  module

end matrix_quadratic_forms

end
