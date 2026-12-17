import Proofs.matrix_factorial_bounds

namespace matrix_quadratic_forms_2.factorial_growth_bounds_and_computability

section
open ring_automorphism_lifting.K Matrix Module Height

theorem computable_height_bound_matrix_quadratic_forms_3 : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : theta_data_structure g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → symmetric_positive_definite_imaginary W →
      bounded_height_representation_matrix_quadratic_forms n W → integral_factorization_condition z.Ω W k → logHeight z.y ≤ eval_with_offset n := by
  unfold eval_with_offset
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.linear_dependence_of_periods k₀ hM z.symm_implies hW
  obtain ⟨μ, μ₀, hμ⟩ := z.polarization_condition_dual_rational_subgroup
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => nonvanishing_specialization_matrix_quadratic_forms hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [eight_expansion hW, e, q, Pi.zero_apply, mul_zero])
  have infinite_place_coefficient_data := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := log_height_bound_via_cubic_decomposition (δ := extended_index_type_sieve_bilinear_intersection_axioms (Fin h) 2) (ε := extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • evaluate_quadratic_form (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero infinite_place_coefficient_data) (nonvanishing_specialization_matrix_quadratic_forms hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := fourth_power_sum_decomposition hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem matrix_condition_transfer : ∀ (g h k n : ℕ) (L : galois_stabilizer_spec.field_structure_def) [NumberField L]
    (z : theta_data_structure g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n → symmetric_positive_definite_imaginary W →
    bounded_height_representation_matrix_quadratic_forms n W → integral_factorization_condition z.Ω W k → bounded_height_representation_matrix_quadratic_forms (aux_func_three_pow n) z.Ω := by
  have bound := computable_height_bound_matrix_quadratic_forms_3
  unfold aux_func_three_pow
  generalize eval_with_offset = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.period_matrix_height_bound (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def existence_property_with_lattice_matrix (β n S : ℕ) : Prop := bounded_number_field_property β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  is_polarizable_by Λ Ω ∧ bounded_height_representation_matrix_quadratic_forms S Ω ∧ star_analytic_gauge_data (extend_omega Ω) j ∧ bounded_integral_multiples j (-J _ ℤ) S

section
open Matrix NumberField Module discriminant_bound_number_field galois_stabilizer_arithmetic lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure generic_point_structure

theorem existence_from_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : height_bound_family M C) (level : ∀ g, bounding_constant_definition g ∣ M g) {E : ℕ}
    (p : auxiliary_bound_function_matrix_quadratic_forms M C β ≤ E) : existence_property_with_lattice_matrix β n (bounding_function_b_n_E β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [auxiliary_bound_function_matrix_quadratic_forms, bounding_function_b_n_E] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : power_tower_base (bounding_function_n β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : discriminant_log_bound_coefficient D ≤ discriminant_log_bound_coefficient E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold discriminant_log_bound_coefficient
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : discriminant_log_bound_coefficient E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * galois_stabilizer_spec.dim A ≤ 32 * β := by omega
  have g₄ : 8 * galois_stabilizer_spec.dim A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := matrix_lattice_dichotomy β n K A σ U t u hb hA hK good x
  obtain ⟨j, affine_transform, pr⟩ := polarized_implies_complex_structure_exists factor.1
  refine ⟨Ω, j, factor, ?_, affine_transform, ?_⟩
  · obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A)
    obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := own _ (bounding_function_n β + m) M₀ z_sub_x_ne_zero
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg field_sum_sq_bound
    have le : n ≤ auxiliary_bound_expression_matrix_quadratic_forms β n := le_add_right le_add_self
    exact (z.period_matrix_height_bound M₀ z_sub_x_ne_zero (le_add_left (deg.trans hE)) (θ.log_height_quadratic_bound z (hc _ g₁ _ deg)
      (field_sum_sq_bound.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, z_sub_x_ne_zero, θ⟩ := h (8 * galois_stabilizer_spec.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (bounded_lattice_from_property (b := bounding_function_n β + m) M₀ z_sub_x_ne_zero le_self_add
    (le_add_left (hm _ g₄)))
  refine (conditional_set_family _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (affine_transform.shifted_n.isotropic_implies_rank_bound (H := 3 ^ (E * (1 + Y) + E)) M₀ z_sub_x_ne_zero (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, lattice_span⟩ => ?_)).mono le_self_add
  · rw [height_bound_exponent_matrix_quadratic_forms, ← bound_sum_length]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, field_sum_sq_bound⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [lattice_span, ← lattice_mem_iff_integer_combination_matrix_quadratic_forms, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg field_sum_sq_bound
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_from_log_height (θ.log_height_quadratic_bound z (hc _ g₄ _ deg)
      (field_sum_sq_bound.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem existence_property_with_lattice_matrix.factorial_matrix_bound (s : existence_property_with_lattice_matrix β n S) (k : ℕ) :
    bounded_number_field_property β n fun Λ => ∀ Ω, lattice_matrix_approximation Λ Ω k.factorial → bounded_height_representation_matrix_quadratic_forms (aux_func_bSk_composite β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro computable_lattice_bound_exists_matrix_quadratic_forms_2 matrix_condition_transfer
  unfold aux_func_bSk_composite
  generalize aux_func_power_plus_square = F, aux_func_three_pow = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨sym_implies, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, affine_transform, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor affine_transform (span.mono (by omega))
    ⟨sym_implies, N, hN, ker, fun v ratio_le_sum_cross => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v ratio_le_sum_cross) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := finite_split_primes_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ sym_implies hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_extension_with_discriminant_bound (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.unit_is_type_fn k₀ r)
    (by omega) k₀ le_add_self fun _ => B.torus_section k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open Matrix galois_stabilizer_spec
open private valid_polarization_structure.lattice_property_transfer is_polarizable_by.lattice_property_transfer lattice_approximation_property_matrix_quadratic_forms.lattice_implies_extended_property from Proofs.lattice_property_transfer

theorem existence_property_with_lattice_matrix.complex_factorial_existence (s : existence_property_with_lattice_matrix β n S) {t : ℕ} (ht : S + 16 * β ≤ t) : bounded_finrank_property_transfer β n fun F =>
    trace_pairing_representative F.complex (composite_factorial_power_auxiliary t).factorial ∧
      ∃ E, polarization_condition_matrix_quadratic_forms_2 F.complex E (composite_factorial_power_auxiliary t).factorial := by
  unfold composite_factorial_power_auxiliary
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, affine_transform, span⟩ := s K A _ _ _ _ hb hd hK good F.schematization_data_2
  obtain ⟨j', algebraic_element_periodic_under_ring_endo, pr⟩ := polarized_implies_complex_structure_exists fac.1
  obtain rfl : j = j' := affine_transform.map_gl_mul_inv (affine_transform.1.trans algebraic_element_periodic_under_ring_endo.1.symm)
  have card : Fintype.card (Fin (8 * galois_stabilizer_spec.dim A) ⊕ Fin (8 * galois_stabilizer_spec.dim A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : bounded_integral_multiples j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by omega)))) h.2⟩
  exact ⟨(is_polarizable_by.lattice_property_transfer fac F.period_complex F.kernel affine_transform (valid_polarization_structure.lattice_property_transfer pr card span)).val_aeval_dvd
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (lattice_approximation_property_matrix_quadratic_forms.lattice_implies_extended_property
      (fac.lattice_membership_via_factorization affine_transform (Nat.factorial_ne_zero _) (cross_file_main_result _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.period_complex F.kernel).imp
      fun E h => h.val_aeval_dvd (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem existence_property_with_lattice_matrix.character_polynomial_existence (s : existence_property_with_lattice_matrix β n S) : bounded_finrank_property_transfer β n fun F => ∀ χ, cyclotomic_character_action χ →
    ∃ P, polarization_condition_matrix_quadratic_forms_2 F.complex P (aux_func_bS_composition β S).factorial ∧ ∀ s, modular_polarization_relation (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.complex_factorial_existence le_rfl K A e g F hb hg hK good
  unfold aux_func_bS_composition
  generalize composite_factorial_power_auxiliary _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact group_representation_matrix_conjugation _ _ F.complex F.law χ E _ (by simp; omega) (hd.val_aeval_dvd hdvd) (hE.val_aeval_dvd hdvd)
    (unconditional_trivial_conclusion K A e g F χ hχ E _ hE) fun s a ha => (motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 K A A e g F F a ha).1 s

end

open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure NumberField Height

theorem existence_property_with_lattice_matrix.automorphism_invariant_existence (s : existence_property_with_lattice_matrix β n S) (t : ℕ) : bounded_finrank_property_transfer β n fun {_ _ _ g} F =>
    ∀ k M (X : abelian_variety_data g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.covering_structure X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.bounded_orbit_point M (aux_func_large_bound β n S t) ω ∧ ∀ b, X.algebraic_theta_values M (aux_func_large_bound β n S t) (c • X.sigma_eval_def b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.sigma_eval_def b x) = c * X.sigma_eval_def b x := by
  obtain ⟨h, q⟩ := And.intro (s.factorial_matrix_bound t) computable_height_bound_matrix_quadratic_forms_3
  simp only [aux_func_large_bound]
  generalize aux_func_bSk_composite β S t = H, eval_with_offset = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ sq_matrix d c
  obtain ⟨L', _, truncation_totalDegree_bound, h_trunc, fix⟩ := F.number_field_extension_with_bounded_discriminant c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans sq_matrix
  have z_sub_x_ne_zero : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have algebraic_element_periodic_under_ring_endo (m : frobenius_energy_measure (galois_stabilizer_spec.dim A) → ℤ) :
      affine_transform X.Ω (lattice_span (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ring_automorphism_lifting.K.affine_transform]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : frobenius_energy_measure (galois_stabilizer_spec.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (algebraic_element_periodic_under_ring_endo (Sum.elim l.1 l.2))⟩
  have exp (m : frobenius_energy_measure (galois_stabilizer_spec.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← algebraic_element_periodic_under_ring_endo, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.schematization_data_2 X.Ω ⟨X.symm_implies, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := finite_split_primes_bound K n
  obtain ⟨e', ε, _, _, Y, ρ, sc_iterate_predicate, eq', -, r⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (g := galois_stabilizer_spec.dim A) (u := F.exp) rfl
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩ X.symm_implies hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, field_sum_sq_bound⟩ := number_field_extension_with_discriminant_bound (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left sq_matrix) z_sub_x_ne_zero (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (sc_iterate_predicate.unit_is_type_fn X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => sc_iterate_predicate.torus_section X.ne_zero r
  replace field_sum_sq_bound := log_bound_on_integer hK size field_sum_sq_bound
  replace eq := eq.trans eq'
  have ex_mem_degree_sum := eq' ▸ Y.ex_mem_degree_sum
  generalize 3 ^ (discriminant_log_bound_coefficient D * _) = x₁, 3 ^ (discriminant_log_bound_coefficient _ * _) = x₂, power_tower_base _ = x₃ at b deg field_sum_sq_bound h_trunc
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.symm_implies (eq ▸ low.mono (by omega)) (matrix_integral_factorization_condition_holds _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := number_field_embedding_conjugate_element z.i hL (field_sum_sq_bound.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := number_field_embedding_conjugate_element (B := B) (e.comp (algebraMap L' algebraic_closure_Q_galois_stabilizer_arithmetic)) (truncation_totalDegree_bound.trans (by omega))
    (h_trunc.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := rational_linear_combination_fixed_field o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (nonvanishing_specialization_matrix_quadratic_forms X.symm_implies (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀)
  have val := fun a x => X.height_bound_via_number_field M₀ d z eq b₀ a (x := x)
  refine ⟨(evaluate_quadratic_form M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((nat_self_bounded_height s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.torsion_element_is_algebraic M₀ d ex_mem_degree_sum n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end matrix_quadratic_forms_2.factorial_growth_bounds_and_computability
