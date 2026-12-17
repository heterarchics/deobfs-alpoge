import Proofs.lattice_height_quadratic_forms
import Proofs.quadratic_form_height_bound
import Proofs.galois_torsion_triviality
import Proofs.polarized_block_diagonal
import Proofs.gaussian_sum_height
import Proofs.bounded_height_number_field

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities multivariate_polynomial_homogeneous.discriminant_bound_number_field
namespace matrix_quadratic_forms.factorial_growth_bounds_and_computability

section
open Matrix Module Height

theorem bounded_log_height_exists : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : height_data_structure_matrix_quadratic_forms g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → valid_kahler_potential W →
      theta_series_is_kappa_times_periodic n W → matrix_factorization_property_matrix_quadratic_forms z.Ω W k → logHeight z.y ≤ eval_with_offset n := by
  unfold eval_with_offset
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.proportional_periods_existence k₀ hM z.symmetric_implies hW
  obtain ⟨μ, μ₀, hμ⟩ := z.polarization_condition_dual_rational_subgroup
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => matrix_function_nonzero hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [special_value_factorization hW, e, q, Pi.zero_apply, mul_zero])
  have infinite_place_coefficient_data := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := combined_height_bound_matrix_quadratic_forms (δ := pair_of_fin_functions (Fin h) 2) (ε := pair_of_fin_functions (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • eval_quadratic_form_on_lattice (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinite_place_coefficient_data) (matrix_function_nonzero hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := quartic_expansion_decomposition hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (pair_of_fin_functions (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

theorem matrix_adic_condition_transfer : ∀ (g h k n : ℕ) (L : intermediate_field_Q_galois_scheme_definitions) [NumberField L]
    (z : height_data_structure_matrix_quadratic_forms g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n →
      valid_kahler_potential W →
    theta_series_is_kappa_times_periodic n W → matrix_factorization_property_matrix_quadratic_forms z.Ω W k → theta_series_is_kappa_times_periodic (aux_power_of_three n) z.Ω := by
  have bound := bounded_log_height_exists
  unfold aux_power_of_three
  generalize eval_with_offset = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.period_map_image_bounded (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by
    omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add,
      hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def modular_form_existence_property (β n S : ℕ) : Prop :=
  bounded_degree_kernel_property β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  lattice_bijection_property Λ Ω ∧ theta_series_is_kappa_times_periodic S Ω ∧ complex_structure_property (extend_matrix_with_unit_column Ω) j ∧ additive_closure_bound_property j (-J _ ℤ) S

section
open Matrix NumberField Module

theorem modular_form_existence_from_growth {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : height_bound_family M C) (level : ∀ g,
    bounding_constant_definition g ∣ M g) {E : ℕ}
    (p : cumulative_complexity_bound M C β ≤ E) : modular_form_existence_property β n (aux_bne_expression β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [cumulative_complexity_bound, aux_bne_expression] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : discriminant_bound_number_field.power_tower_base (factorial_power_bound_matrix_quadratic_forms_2 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : discriminant_bound_number_field.iterated_disc_bound_coeff D ≤ discriminant_bound_number_field.iterated_disc_bound_coeff E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold discriminant_bound_number_field.iterated_disc_bound_coeff
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : discriminant_bound_number_field.iterated_disc_bound_coeff E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * topological_krull_dim A ≤ 32 * β := by omega
  have g₄ : 8 * topological_krull_dim A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := lattice_existence_with_height_bound β n K A σ U t u hb hA hK good x
  obtain ⟨j, almost_everywhere_main_result, pr⟩ := exists_polarization_decomposition factor.1
  refine ⟨Ω, j, factor, ?_, almost_everywhere_main_result, ?_⟩
  · obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * topological_krull_dim A)
    obtain ⟨L, _, z, rfl, deg, abbrev_polynomial_in_X⟩ := own _ (factorial_power_bound_matrix_quadratic_forms_2 β + m) M₀ z_sub_x_ne_zero
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg abbrev_polynomial_in_X
    have le : n ≤ aux_bn_exponential_bound β n := le_add_right le_add_self
    exact (z.period_map_image_bounded M₀ z_sub_x_ne_zero (le_add_left (deg.trans hE)) (θ.logHeight_upper_bound_pair z (hc _ g₁ _ deg)
      (abbrev_polynomial_in_X.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * topological_krull_dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (lattice_transform_existence (b := factorial_power_bound_matrix_quadratic_forms_2 β + m) M₀ z_sub_x_ne_zero le_self_add
    (le_add_left (hm _ g₄)))
  refine (block_diagonal_matrix_bound _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (almost_everywhere_main_result.curried_module.polarization_height_bound (H := 3 ^ (E * (1 + Y) + E)) M₀ z_sub_x_ne_zero (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, energy_vector⟩ => ?_)).mono le_self_add
  · rw [aux_ghm_exponent, ← aux_h_list_length_sum]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, abbrev_polynomial_in_X⟩ :=
    p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [energy_vector, ← period_lattice_membership, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg abbrev_polynomial_in_X
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    mulHeight_exponential_bound (θ.logHeight_upper_bound_pair z (hc _ g₄ _ deg)
      (abbrev_polynomial_in_X.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem modular_form_existence_property.factorial_power_divisibility_from_existence (s : modular_form_existence_property β n S) (k : ℕ) :
    bounded_degree_kernel_property β n fun Λ => ∀ Ω, lattice_omega_condition Λ Ω k.factorial → theta_series_is_kappa_times_periodic (aux_bsk_exponent β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro additive_subgroup_matrix_factorial_bound_factorial_growth_bounds_and_computability_3 matrix_adic_condition_transfer
  unfold aux_bsk_exponent
  generalize aux_func_power_plus_square = F, aux_power_of_three = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨sym_implies, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, almost_everywhere_main_result, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor almost_everywhere_main_result (span.mono (by omega))
    ⟨sym_implies, N, hN, ker, fun v boolean_component_weight => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v boolean_component_weight) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := existence_bounded_place_set K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    hensel_lift_transcendence.existence_with_torsion_condition (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (g := topological_krull_dim A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    construct_number_field_with_discriminant_bound (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by
      omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.trivial_lift_construction k₀ r)
    (by omega) k₀ le_add_self fun _ => B.trivial_lift_galois_compatibility k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self))
      (eq.symm ▸ inside)

end

section
open Matrix

theorem modular_form_existence_property.algebraic_independence_from_existence (s : modular_form_existence_property β n S) {t : ℕ} (ht : S + 16 * β ≤ t) :
    bounded_implication_scheme β n fun F =>
    trace_pairing_representative F.complex (composite_factorial_power_auxiliary t).factorial ∧
      ∃ E, polarization_condition_matrix_quadratic_forms_2 F.complex E (composite_factorial_power_auxiliary t).factorial := by
  unfold composite_factorial_power_auxiliary
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, almost_everywhere_main_result, span⟩ := s K A _ _ _ _ hb hd hK good F.schematization_data
  obtain ⟨j', algebraic_element_periodic_under_ring_endo, pr⟩ := exists_polarization_decomposition fac.1
  obtain rfl : j = j' := almost_everywhere_main_result.relation_descend (almost_everywhere_main_result.1.trans algebraic_element_periodic_under_ring_endo.1.symm)
  have card : Fintype.card (Fin (8 * topological_krull_dim A) ⊕ Fin (8 * topological_krull_dim A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : additive_closure_bound_property j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by
      omega)))) h.2⟩
  exact ⟨(lattice_bijection_property.diophantine_bound_lattice_transfer fac F.period_complex F.kernel almost_everywhere_main_result
    (valid_polarization_structure.diophantine_bound_lattice_transfer pr card span)).congruence_divisibility_trans
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (lattice_scaling_property.diophantine_bound_from_lattice
      (fac.polarization_gives_lattice_property almost_everywhere_main_result (Nat.factorial_ne_zero _) (matrix_idempotent_bound _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.period_complex F.kernel).imp
      fun E h => h.congruence_divisibility_trans (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem modular_form_existence_property.l_function_interpolation_from_existence (s : modular_form_existence_property β n S) : bounded_implication_scheme β n fun F => ∀ χ, is_Hecke_character χ →
    ∃ P, polarization_condition_matrix_quadratic_forms_2 F.complex P (aux_func_bS_composition β S).factorial ∧ ∀ s,
      modular_polarization_relation (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.algebraic_independence_from_existence le_rfl K A e g F hb hg hK good
  unfold aux_func_bS_composition
  generalize composite_factorial_power_auxiliary _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact equivariant_integer_matrix_existence _ _ F.complex F.law χ E _ (by simp; omega) (hd.congruence_divisibility_trans hdvd) (hE.congruence_divisibility_trans hdvd)
    (polarization_transfer_matrix_quadratic_forms_3 K A e g F χ hχ E _ hE) fun s a ha => (abelian_variety_isomorphism_criterion K A A e g F F a ha).1 s

end

open Matrix Module NumberField Height

theorem modular_form_existence_property.period_relation_from_existence (s : modular_form_existence_property β n S) (t : ℕ) : bounded_implication_scheme β n fun {_ _ _ g} F =>
    ∀ k M (X : abelian_data g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.is_abelelian_condition X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.bounded_orbit_point M (aux_bnst_bound β n S t) ω ∧ ∀ b,
        X.algebraic_and_bounded_theta M (aux_bnst_bound β n S t) (c • X.torsion_theta_value b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
          σ (c * X.torsion_theta_value b x) = c * X.torsion_theta_value b x := by
  obtain ⟨h, q⟩ := And.intro (s.factorial_power_divisibility_from_existence t) bounded_log_height_exists
  simp only [aux_bnst_bound]
  generalize aux_bsk_exponent β S t = H, eval_with_offset = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ omega_construction d c
  obtain ⟨L', _, truncation_totalDegree_bound, h_trunc, fix⟩ := F.existence_bounded_field_with_action_property c (N := (16 * M) ^ 2) (D := D) (by
    positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans omega_construction
  have z_sub_x_ne_zero : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have algebraic_element_periodic_under_ring_endo (m : frobenius_energy_measure (topological_krull_dim A) → ℤ) :
      shifted_momentum X.Ω (cast_integer_to_real_pair (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, shifted_momentum]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : frobenius_energy_measure (topological_krull_dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (algebraic_element_periodic_under_ring_endo (Sum.elim l.1 l.2))⟩
  have exp (m : frobenius_energy_measure (topological_krull_dim A) → ℤ) :
    k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← algebraic_element_periodic_under_ring_endo, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.schematization_data X.Ω ⟨X.symmetric_implies, N, hN, fun z o =>
    (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := existence_bounded_place_set K n
  obtain ⟨e', ε, _, _, Y, ρ, sc_iterate_predicate, eq', -, r⟩ :=
    hensel_lift_transcendence.existence_with_torsion_condition (A := hensel_lift_transcendence.extract_abelian_variety_from_morphism A) (g := topological_krull_dim A)
    (u := F.exp) rfl
    ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩ X.symmetric_implies hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, abbrev_polynomial_in_X⟩ :=
    construct_number_field_with_discriminant_bound (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left omega_construction) z_sub_x_ne_zero (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (sc_iterate_predicate.trivial_lift_construction X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => sc_iterate_predicate.trivial_lift_galois_compatibility X.ne_zero r
  replace abbrev_polynomial_in_X := bound_integer_abs_via_log_inequality hK size abbrev_polynomial_in_X
  replace eq := eq.trans eq'
  have half_dim_intersection := eq' ▸ Y.half_dim_intersection
  generalize 3 ^ (discriminant_bound_number_field.iterated_disc_bound_coeff D * _) = x₁, 3 ^ (discriminant_bound_number_field.iterated_disc_bound_coeff _ * _) = x₂,
    discriminant_bound_number_field.power_tower_base _ = x₃ at b deg abbrev_polynomial_in_X h_trunc
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.symmetric_implies (eq ▸ low.mono (by
    omega)) (matrix_integral_factorization_condition_holds _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := bounded_orbit_fixed_element_exists z.i hL (abbrev_polynomial_in_X.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ :=
    bounded_orbit_fixed_element_exists (B := B) (e.comp (algebraMap L' alg_closure_Q)) (truncation_totalDegree_bound.trans (by omega))
    (h_trunc.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := ring_aut_orbit_finite_linear_combination o₁ o₂
  obtain ⟨b₀, n₀⟩ :=
    Function.ne_iff.1 (matrix_function_nonzero X.symmetric_implies (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀)
  have val := fun a x => X.height_bound_via_automorphic_form M₀ d z eq b₀ a (x := x)
  refine ⟨(eval_quadratic_form_on_lattice M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀,
    ⟨(l₁.add ((predicate_self_bounded s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by
      omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩,
      fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.algebraicity_of_normalized_torsion_value M₀ d half_dim_intersection n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end matrix_quadratic_forms.factorial_growth_bounds_and_computability

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.factorial_growth_bounds_and_computability

open NumberField Module Height in
theorem finite_galois_character_bound : ∀ (n : ℕ) (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (intermediate_field_degree_as_set_function K →* G), S.card ≤ aux_func_n_power_self n ∧ ∀ ρ : intermediate_field_degree_as_set_function K →* G,
      (∃ Z : Finset algebraic_closure_Q_galois_scheme_definitions, ∀ s : intermediate_field_degree_as_set_function K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : height_one_spectrum_of_ring_of_integers K) (E : prime_above_structure w) (s : intermediate_field_degree_as_set_function K), n < E.p →
        padic_power_compatibility E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold aux_func_n_power_self
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := finite_zero_set_of_polynomials (iterate_prefix_expansion ((tower_height_bound_matrix_quadratic_forms n * tower_height_bound_matrix_quadratic_forms n) ^ tower_height_bound_matrix_quadratic_forms n *
    2 ^ tower_height_bound_matrix_quadratic_forms n * tower_height_bound_matrix_quadratic_forms n ^ tower_height_bound_matrix_quadratic_forms n) (tower_height_bound_matrix_quadratic_forms n + 1))
  rw [← aux_h_list_length_sum] at c
  let ι : algebraic_closure_Q_galois_scheme_definitions →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_scheme_definitions →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : intermediate_field_degree_as_set_function K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : intermediate_field_degree_as_set_function K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right
      (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := exists_number_field_and_generator hK hG h u
  have mem (s : intermediate_field_degree_as_set_function K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ :=
      exists_integer_relation_bounded (ι.comp (s.1.toRingHom.comp (algebraMap L algebraic_closure_Q_galois_scheme_definitions))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : intermediate_field_degree_as_set_function K,
    ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : intermediate_field_degree_as_set_function K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_sl2_point⟩ := q' s
  rw [z₂, h_sl2_point, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι
    (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem modular_form_existence_property.rational_approximation_from_existence (s : modular_form_existence_property β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℝ × Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) ℤ),
      (∀ g, (R g).card ≤ aux_bsk_sum β S k) ∧ bounded_implication_scheme β n fun {_ _ _ g} F =>
        ∀ E, polarization_condition_matrix_quadratic_forms_2 F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧
          intertwining_matrix F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.factorial_power_divisibility_from_existence k) bounded_log_height_exists
  obtain ⟨M, e, M₀, z_sub_x_ne_zero, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * bounding_constant_definition g = M g) ∧ (∀ g, M g ≠ 0) ∧
    (∀ g, 8 ∣ M g) ∧
      ∀ g, bounding_constant_definition g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold bounding_constant_definition; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    aux_n_double_function (β + M g + k.factorial) + aux_bsk_exponent β S k + (g + g + 1 + M g) = Y g :=
      ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, aux_ghm_exponent g (M g) (3 ^ (eval_with_offset (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g)
    ≤
      aux_bsk_sum β S k := fun g o => by
    simp only [aux_bsk_sum, e, y]
    exact Finset.single_le_sum (f := fun g => aux_ghm_exponent g (M g) (3 ^ (eval_with_offset (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize aux_bsk_sum β S k = B, aux_bsk_exponent β S k = G, eval_with_offset = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    exists_finite_set_of_period_matrices (M₀ g) (z_sub_x_ne_zero g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => pigeonhole_symmetric_relation (R g ×ˢ Finset.univ)
    fun x y t => is_admissible_data_matrix_quadratic_forms.unique_2 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, almost_everywhere_main_result, f⟩ := decompose_matrix_via_polarization F.period_complex hE.alternating hE.positive
  obtain ⟨E', h_k_exists⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, h_k_exists]
  have cast (m : frobenius_energy_measure _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ extend_matrix_with_unit_column Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← almost_everywhere_main_result, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : lattice_omega_condition F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩,
        ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, left_inverse_implies_right_inverse k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((extend_matrix_with_unit_column Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.schematization_data Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ :=
    cover.exists_finite_dim_extension_for_matrix k₀ (M₀ (topological_krull_dim A)) (z_sub_x_ne_zero _) hb hg good F.schematization_data
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mulHeight_exponential_bound ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero
      (M₀ _) deg z.symmetric_implies
      (small.mono (y _ ▸ le_add_right le_add_self)) (matrix_integral_factorization_condition_holds _)).trans
        (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (admissible_transform_matrix_quadratic_forms d (almost_everywhere_main_result ▸ F.period_complex) f i t u)

theorem modular_form_existence_property.scaled_j (s : modular_form_existence_property β n S) :
    ∀ g ≤ β, exists_conjugate_pair g (min β n) n (aux_func_final_composite β n S) := by
  classical
  unfold aux_func_final_composite
  intro g hg K _ A hd hD hA good
  obtain ⟨h_le_min, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := main_conjecture_statement_matrix_quadratic_forms_7 K
  let e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := algebraic_closure_Q_galois_scheme_definitions) (M := ℂ)).toRingHom
  have F : ∀ i, abelian_var_structure (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.rational_approximation_from_existence (aux_func_bS_composition β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ :=
    finite_galois_character_bound (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (frobenius_energy_measure g) (frobenius_energy_measure g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by
        omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.l_function_interpolation_from_existence K (A i) e g (F i) h_le_min hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha h_linear_map_2 h_weyl_norm using fun i => p K (A i) e g (F i) h_le_min hg ⟨hd,
    hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, sign_type_from_embedding (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z morphism_evaluation_at_points s hs => conjugate_modN_trivial_element (hb i) (morphism_evaluation_at_points s hs))
    fun w E s hp hs => conjugate_modN_trivial_element (hb i) (abelian_var_structure.galois_law_modN_trivial (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3)
        ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, kernel_nonzero, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, sign_type_from_embedding (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul
      (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_norm_sq_nonneg⟩ := Prod.mk.inj heq
  have lin : intertwining_matrix (F i).complex (F i').complex (b i' * a i) :=
    intertwining_matrix.mul (intertwining_matrix.mem_inv_x (h_linear_map_2 i') (hb i')) (hxx ▸ h_linear_map_2 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_weyl_norm i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_weyl_norm i]
  obtain ⟨conj, iso⟩ := abelian_variety_isomorphism_criterion K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_conj_witness_2, cf'⟩ := conj s
    rwa [conjugating_matrix_uniqueness (hE i) (Nat.factorial_ne_zero _) inv lin h_conj_witness_2 keep ((Group.isUnit s).map
      (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (equal_conjugate_modN_implies_intertwining (hb i) (hb i') h_norm_sq_nonneg s)] at cf'
  exact ⟨i, i', kernel_nonzero, u, φ, hφ⟩

end matrix_quadratic_forms.factorial_growth_bounds_and_computability

end

section

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.factorial_growth_bounds_and_computability

open NumberField Module

theorem modular_form_existence_property.pred_implies_property {β n S : ℕ} (s : modular_form_existence_property β n S) : bounded_height_number_field_structure β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ := (IsAlgClosed.lift : algebraic_closure_Q_galois_scheme_definitions →ₐ[ℚ] ℂ)
  have key (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (A : proper_integral_group_obj K) (hd : finrank ℚ K ≤ min β n)
    (abbrev_polynomial_in_X : (discr K).natAbs ≤ n)
      (good : bounded_degree_property_matrix_quadratic_forms β n A) (F : abelian_var_structure A e (topological_krull_dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (main_conjecture_statement_matrix_quadratic_forms_7 K).1
    have ⟨_, hE, inv⟩ := s.l_function_interpolation_from_existence K A e _ F d₁ good.1 ⟨d₃, abbrev_polynomial_in_X⟩ good.2 χ hχ
    show ∃ X, F.is_abelelian_condition X ∧
      _ from (F.surjective_onto_interval hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.period_relation_from_existence (bound_b_k β (aux_func_bS_composition β S).factorial) K A e _ F d₁ good.1 ⟨d₃,
        abbrev_polynomial_in_X⟩ good.2 _
        (bound_b_k (topological_krull_dim A) (aux_func_bS_composition β S).factorial) X (by
          unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (tower_exponent_bound_monotone_in_first_argument (by
          positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.l_function_interpolation_from_existence, fun K _ A hd abbrev_polynomial_in_X good => ?_, fun K _ A hn hd abbrev_polynomial_in_X good => ?_, s.scaled_j⟩
  all_goals
    obtain ⟨F⟩ := ((main_conjecture_statement_matrix_quadratic_forms_7 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd abbrev_polynomial_in_X good F
  · unfold aux_func_bnS_top_level
    exact cover.main_height_bound_under_covering_and_galois_conditions main_conjecture_statement_matrix_quadratic_forms_7 abelian_variety_isomorphism_criterion good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ :=
      main_existence_theorem_matrix_quadratic_forms_4 main_conjecture_statement_matrix_quadratic_forms_7 abelian_variety_isomorphism_criterion main_equivalence_prop_holds span_membership_property_holds cover good.1 hn
      (le_min_iff.1 hd).2 ((discr_coprime_equivalence_holds K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans abbrev_polynomial_in_X)) ⟨le_rfl,
          good.2⟩ c₀ h low rfl rfl
    simp only [aux_func_bnS_expansion]
    exact ⟨m, C, p, q, u⟩

theorem nine_divides_factorial (b S : ℕ) : 9 ∣ (aux_func_bS_composition b S).factorial := by
  unfold aux_func_bS_composition aux_func_shifted_arg aux_func_factorial_product
  generalize composite_factorial_power_auxiliary _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem main_theorem_11 : uniform_bounded_height_conjecture_factorial_growth_bounds_and_computability := fun e _ h _ _ _ p =>
  (modular_form_existence_from_growth (bounded_by_constructed_function h) (divisibility_of_constructed_function e) p).pred_implies_property

end matrix_quadratic_forms.factorial_growth_bounds_and_computability

end
