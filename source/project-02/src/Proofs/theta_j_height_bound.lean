import Proofs.shafarevich_lattice_norm
import Proofs.affine_morphism_lift

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.differentiable_lattice_structure multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.galois_evaluation_ideal_2 multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Complex Filter Topology

def every_element_is_norm_of_some_abelian : Prop :=
  ∀ g ≠ 0, ∃ (K : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField K) (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K),
  topological_krull_dim A = g ∧ ¬ torsion_fixed_by_automorphism A w

open Cardinal in
private theorem complex_padic_alg_closure_iso (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have le : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans_eq (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ aleph0_lt_continuum)
    (Cardinal.eq.1 (mk_complex.trans
    (le_antisymm ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)) ?_)))
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le le aleph0_le_continuum)

variable {τ : ℂ} (j : ℂ →+* PadicAlgCl 3)

private theorem j_invariant_unit_norm (r : ℚ) : ‖j (complex_exponential_factor r)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * r.den) (by positivity)).1 ?_
  rw [← norm_pow, ← map_pow, ← zpow_natCast, ← exp_int_mul_2, periodic_mod_two (t := 0) r.num,
    complex_exp_zero, map_one, norm_one]
  rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]
  push_cast
  ring

noncomputable def scaled_theta_value (τ : ℂ) (r : ℕ) (m n : ℤ) : ℂ :=
  gauss_sum_shifted (diagonal fun _ : Unit => τ) (fun _ => m / (2 * r), fun _ => n / (2 * r))

theorem theta_quartic_identity_matrix_quadratic_forms_3 (h : 0 < τ.im) (ne : ∀ s t, pair_to_index s t ≠ pair_to_index 1 1 →
    theta_component_matrix_quadratic_forms s t τ ≠ 0) (x : phase_space_pair Unit) :
    4 * gauss_sum_shifted (diagonal fun _ => τ) ((1 / 2 : ℝ) • x) ^ 4 = ∑ b ∈ [(0, 0), (0, 1),
      (1, 0)].toFinset, theta_component_matrix_quadratic_forms b.1 b.2 τ ^ 3 *
      (evaluation_2 2 (diagonal fun _ => τ) x (pair_to_index b.1 b.2) + evaluation_2 2 (diagonal fun _ =>
        τ) (-x) (pair_to_index b.1 b.2)) := by
  have h₁ := diagonal_satisfies_condition (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_component_relations h
  obtain ⟨c, hc, hc'⟩ := quartic_coefficient_identity h₁
  have sum : ∀ f : pair_of_fin_functions Unit 2 → ℂ, ∑ b,
    f b = f (pair_to_index 0 0) + f (pair_to_index 0 1) + (f (pair_to_index 1 0) + f (pair_to_index 1 1)) := fun f => by
    rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have p : complex_exponential_factor 1 = -1 := by simpa using integer_power_neg_one 1
  have m : complex_exponential_factor (-1) = -1 := by simpa using integer_power_neg_one (-1)
  have k : ∀ s t, pair_to_index s t ≠ pair_to_index 1 1 → c (pair_to_index s t) = 2 * theta_component_matrix_quadratic_forms s t τ ^ 3 := fun s t o => by
    have := hc' (pair_to_index s t)
    simp only [sum, ← theta_component_matrix_quadratic_forms.eq_1, e₁] at this
    refine mul_right_cancel₀ (ne s t o) (this.trans ?_)
    fin_cases s <;> fin_cases t <;> simp [symplectic_form_gaussian_sum_identities, pair_to_index, scale_lattice_point, cast_integer_to_real_pair,
      pair_nat_to_int_cast, dotProduct, complex_exp_zero, p, m] at o ⊢
    exacts [by linear_combination -e₂, by linear_combination e₂, by linear_combination e₂]
  have a := hc x
  have b := hc (-x)
  rw [smul_neg, theta_neg_eq] at b
  rw [sum, k 0 0 (by decide), k 0 1 (by decide), k 1 0 (by decide)] at a b
  rw [theta_odd_negation h₁] at b
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unique] at a b
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map, List.sum_cons, List.sum_nil]
  push_cast at a b
  linear_combination (a + b) / 2

theorem j_height_bound_at_dyadic (h : 0 < τ.im) (n₁ : theta_component_matrix_quadratic_forms 1 0 τ ≠ 0) (small : ‖j (theta_component_matrix_quadratic_forms 1 0 τ)‖ < ‖j
    (theta_component_matrix_quadratic_forms 0 0 τ)‖) (k : ℕ)
    (m n : ℤ) : ‖j (scaled_theta_value τ (2 ^ k) m n)‖ ≤ ‖j (theta_component_matrix_quadratic_forms 0 0 τ)‖ ∧
      (Odd m → ‖j (scaled_theta_value τ (2 ^ k) m n)‖ < ‖j (theta_component_matrix_quadratic_forms 0 0 τ)‖) := by
  have h₁ := diagonal_satisfies_condition (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_component_relations h
  have pos := (norm_nonneg _).trans_lt small
  have eq : ‖j (theta_component_matrix_quadratic_forms 0 1 τ)‖ = ‖j (theta_component_matrix_quadratic_forms 0 0 τ)‖ :=
    (pow_left_inj₀ (norm_nonneg _) pos.le four_ne_zero).1 (by
    rw [← norm_pow, ← norm_pow]
    refine valuation_subring_data_reduced_basis_valuation.norm_eq_of_strict_sub_bound ?_
    rw [← map_pow, ← map_pow, ← map_sub, sub_eq_of_eq_add e₂, map_pow, map_pow, norm_pow, norm_pow]
    gcongr)
  induction k generalizing m n with
  | zero =>
    obtain ⟨s, a, rfl⟩ : ∃ (s : Fin 2) (a : ℤ), m = s + 2 * a :=
      ⟨⟨(m % 2).toNat, by omega⟩, m / 2, by simp; omega⟩
    obtain ⟨t, b, rfl⟩ : ∃ (t : Fin 2) (b : ℤ), n = t + 2 * b :=
      ⟨⟨(n % 2).toNat, by omega⟩, n / 2, by simp; omega⟩
    have e : scaled_theta_value τ (2 ^ 0) (s + 2 * a) (t + 2 * b) = complex_exponential_factor
      (a * b - (a * (t : ℕ) - b * (s : ℕ)) / 2 : ℚ) * theta_component_matrix_quadratic_forms s t τ := by
      rw [scaled_theta_value, show (_, _) = scale_lattice_point (pair_to_index s t) + cast_integer_to_real_pair (fun _ => a,
        fun _ => b) by
        ext <;> simp [scale_lattice_point, pair_to_index, cast_integer_to_real_pair] <;> ring,
          theta_shift_transformation_gaussian_sum_identities h₁, ← integer_power_neg_one, ← is_additive_to_multiplicative, theta_component_matrix_quadratic_forms]
      congr 2
      simp [symplectic_form_gaussian_sum_identities, scale_lattice_point, pair_to_index, cast_integer_to_real_pair, dotProduct]
      ring
    rw [e, map_mul, norm_mul, j_invariant_unit_norm, one_mul]
    fin_cases s <;> fin_cases t <;> simp [eq, e₁, small, small.le, pos, pos.le]
  | succ k ih =>
    have two : (2 : ℝ) ^ k ≠ 0 := by positivity
    have value : ∀ (m n : ℤ) s t, ‖j (evaluation_2 2 (diagonal fun _ => τ) (fun _ => m / (2 * 2 ^ k),
      fun _ => n / (2 * 2 ^ k))
        (pair_to_index s t))‖ = ‖j (scaled_theta_value τ (2 ^ k) (m + (s : ℕ) * 2 ^ k) (n + (t : ℕ) * 2 ^ k))‖ :=
          fun m n s t => by
      rw [equals_matrix_quadratic_forms h₁, gauss_kernel_twist, map_mul, norm_mul, scaled_theta_value]
      convert one_mul _ using 2
      · refine .trans ?_ (j_invariant_unit_norm j (((s : ℕ) * n - (t : ℕ) * m) / (4 * 2 ^ k)))
        congr 3
        simp [symplectic_form_gaussian_sum_identities, scale_lattice_point, pair_to_index, dotProduct]
        ring
      · congr 2
        ext <;> simp [scale_lattice_point, pair_to_index] <;> field_simp
    have e := congrArg (‖j ·‖) (theta_quartic_identity_matrix_quadratic_forms_3 h (by
      simp only [Fin.forall_fin_two]
      exact ⟨⟨fun _ => (map_ne_zero j).1 (norm_pos_iff.1 pos), fun _ =>
        (map_ne_zero j).1 (norm_pos_iff.1 (eq ▸ pos))⟩,
        fun _ => n₁, fun o => (o rfl).elim⟩) (fun _ => m / (2 * 2 ^ k), fun _ => n / (2 * 2 ^ k)))
    have four : ‖(4 : PadicAlgCl 3)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 4)
      (not_lt.1 (mt (padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd (n := 4)).1 (by decide)))
    rw [show (1 / 2 : ℝ) • _ = ((fun _ => m / (2 * (2 ^ (k + 1) : ℕ)), fun _ =>
      n / (2 * (2 ^ (k + 1) : ℕ))) : phase_space_pair Unit) by
      ext <;> simp <;> ring, ← scaled_theta_value, show -_ = ((fun _ => (-m : ℤ) / (2 * 2 ^ k), fun _ =>
        (-n : ℤ) / (2 * 2 ^ k)) :
        phase_space_pair Unit) by ext <;> simp [neg_div], List.sum_toFinset _ (by decide)] at e
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, map_add, map_mul, map_pow,
      map_ofNat, norm_mul,
      norm_pow, four, one_mul] at e
    have le := fun s t => valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle ((value m n s t).trans_le (ih _ _).1)
      ((value (-m) (-n) s t).trans_le (ih _ _).1)
    have lt := fun (o : Odd m) t =>
      valuation_subring_data_reduced_basis_valuation.norm_add_strict_triangle ((value m n 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
      ((value (-m) (-n) 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
    refine ⟨le_of_pow_le_pow_left₀ four_ne_zero pos.le (e.trans_le (valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle ?_
      (valuation_subring_data_reduced_basis_valuation.norm_add_nonstrict_triangle ?_ ?_))),
      fun o => lt_of_pow_lt_pow_left₀ 4 pos.le (e.trans_lt (valuation_subring_data_reduced_basis_valuation.norm_add_strict_triangle ?_
        (valuation_subring_data_reduced_basis_valuation.norm_add_strict_triangle ?_ ?_)))⟩ <;>
      rw [norm_mul, norm_pow, pow_succ _ 3]
    exacts [by gcongr; exact le _ _, by rw [eq]; gcongr; exact le _ _, by gcongr; exact le _ _,
      by gcongr; exact lt o _, by rw [eq]; gcongr; exact lt o _,
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by gcongr) (le _ _) (by positivity) pos]

theorem exists_algebraic_theta_ratio_with_small_j_norm : ∃ τ : ℂ, 0 < τ.im ∧ IsAlgebraic ℚ (theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ) ∧
    theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ ≠ 0 ∧ ‖j (theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ)‖ < 1 := by
  obtain ⟨u, ⟨alg, u₀⟩, hu⟩ :=
    (algebraic_numbers_dense_in_complex.sdiff_finite (Set.finite_singleton 0)).inter_nhds_nonempty
    (interior_mem_nhds.2 eisenstein_ratio_image_is_nhds)
  have t₁ := (tendsto_const_nhds (x := u)).div ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (x := (3⁻¹ : ℂ))
    (by norm_num)).const_add 1) (by simp)
  have t₂ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    ((padic_norm_bounds.padic_algcl_nat_norm_lt_one_iff_dvd (p := 3) (n := 3)).2 dvd_rfl))
  have t₃ := ((t₂.const_mul (j u)).div (t₂.add_const 1) (by simp)).norm
  rw [add_zero, div_one] at t₁
  obtain ⟨m, ⟨τ, h, e⟩, lt⟩ := ((t₁.eventually (mem_interior_iff_mem_nhds.1 hu)).and
    (t₃.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp)))).exists
  have ne : ((3 ^ m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  replace e : theta_component_matrix_quadratic_forms 1 0 τ / theta_component_matrix_quadratic_forms 0 0 τ = u * (3 ^ m : ℕ) / (3 ^ m + 1 : ℕ) := e.trans (by
    push_cast at ne ⊢
    simp only [Pi.div_apply, inv_pow]
    field_simp)
  refine ⟨τ, h, ?_⟩
  rw [e]
  exact ⟨(alg.mul (isAlgebraic_natCast _)).mul (isAlgebraic_natCast _).inv,
    div_ne_zero (mul_ne_zero u₀ (by simp)) ne, by simpa [map_ofNat] using lt⟩

theorem existence_of_number_field_with_kernel_condition {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω)
    (key : ∀ M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : height_data_structure_matrix_quadratic_forms g M L),
        z.Ω = Ω) (e : alg_closure_Q →+* ℂ) :
    ∃ (K : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField K) (A : proper_integral_group_obj K) (F : abelian_var_structure A e g),
      lattice_omega_condition F.exp.ker Ω 1 := by
  obtain ⟨Λ, hΛ, k⟩ := lattice_and_ring_hom_property h
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have tor : analytic_theta_conditions e Λ (gauss_sum_full_term 4 _) :=
    ⟨k.diff, k.ne, k.inj, k.derivative_injectivity, k.q_bounded_closed_is_compact, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, membership_iff_l_exists] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ :=
      height_preserving_approximation_holds g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => galois_automorphisms_alg_closure.algebraic_element_in_image_of_e e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : local_contribution_at_prime (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [local_contribution_at_prime, lattice_map_smul_gaussian_sum_identities, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show evaluation_2 4 _ _ = gauss_sum_eval_scaled 4 _ a from funext fun b =>
      equals_matrix_quadratic_forms h _ b, h.gaussian_expansion,
      ← eq_inv_smul_iff₀ (complex_exp_never_zero _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := existence_number_field_abelian tor
  obtain rfl : topological_krull_dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g :=
    (hu.finrank_equals_index_count tor).trans (by simp)
  obtain ⟨F⟩ := ((main_conjecture_statement_matrix_quadratic_forms_7 K).2 ⟨A.X, A.grp, A.proper, A.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.continuous_equiv_from_sections tor (w := F.exp) ⟨F.schematization_data.1, F.schematization_data.2, F.schematization_data.3, F.schematization_data.4⟩
  have mem : ∀ v, LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v ∈ F.exp.ker ↔ v ∈ lattice_from_matrix_cols Ω :=
    fun v => by
    obtain ⟨a, rfl⟩ := P.surjective v
    have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = P (cast_integer_to_real_pair (m ∘ .inl,
      m ∘ .inr)) := fun m => by
      rw [hP, fromCols_mulVec, one_mulVec]
      rfl
    rw [← hP] at hΛ
    rw [LinearMap.toMatrix'_mulVec]
    exact (Eq.congr_left ((hT _).trans (congrArg u (T.apply_symm_apply _)))).trans
      ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (membership_iff_l_exists.trans
        ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e₁ (Sum.elim l.1 l.2)).trans (congrArg P hl).symm⟩,
          fun ⟨m, hm⟩ => ⟨_, P.injective (hm.symm.trans (e₁ m))⟩⟩)))
  refine ⟨K, ‹_›, _, F, h, _, ?_, fun z => (mem z).1, fun z hz => nsmul_mem ((mem z).2 hz) 1⟩
  rw [LinearMap.det_toMatrix']
  exact T.symm.toLinearEquiv.isUnit_det'.ne_zero

theorem every_element_is_norm_in_abelian_extension : every_element_is_norm_of_some_abelian := by
  intro g g₀
  obtain ⟨j⟩ := (complex_padic_alg_closure_iso 3).map RingEquiv.toRingHom
  obtain ⟨τ, h, alg, u₀, small⟩ := exists_algebraic_theta_ratio_with_small_j_norm j
  have key := fun M => existence_of_number_field_element_with_given_omega h alg (fun e => by
    have := congrArg (‖j ·‖) (mul_right_cancel₀ u₀ (((pow_succ _ 4).symm.trans e).trans
      (one_mul _).symm))
    simp only [map_pow, norm_pow, map_one, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg _) small four_ne_zero).ne this) g (M := M)
  obtain ⟨n₁, n₀⟩ := div_ne_zero_iff.1 u₀
  rw [map_div₀, norm_div, div_lt_one (norm_pos_iff.2 ((map_ne_zero j).2 n₀))] at small
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : alg_closure_Q →+* ℂ := (IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] ℂ)
  obtain ⟨K, _, A, F, cover⟩ := existence_of_number_field_with_kernel_condition (diagonal_satisfies_condition h) key e
  obtain ⟨L, _, _, z, hz⟩ := key 8 (by decide) (by decide)
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  choose y hy using fun b => galois_automorphisms_alg_closure.algebraic_element_in_image_of_e e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (z.y b)).algHom z.i.toRatAlgHom)
  rw [hz, show z.i ∘ z.y = e ∘ y from funext fun b => (hy b).symm] at hκ
  let E : prime_above_structure (valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals ((j.comp e).comp (algebraMap K _))) :=
    ⟨3, j.comp e, fun _ => Iff.rfl⟩
  refine ⟨K, ‹_›, A, valuation_subring_data_reduced_basis_valuation.height_one_spectrum_ideal_padic_norm_valuation_ideals ((j.comp e).comp (algebraMap K _)), F.dim_eq,
    fun good => ?_⟩
  obtain ⟨b, t, hb, b₀, le⟩ := ((F.membership_equiv_number_field one_ne_zero cover ⟨κ, infinite_place_coefficient_data, hκ⟩
    (mt (conductor_dvd_iff_rational_integer_in_ideal E 2).1 (show ¬ 3 ∣ 2 by decide))).1 good E).1 0 (1, 0)
  obtain ⟨c, c₀, hc⟩ := theta_factorization_diagonal (ν := Fin g) h
  have value : ∀ b : pair_of_fin_functions (Fin g) 8, ‖j κ‖ * ‖E.e (y b)‖ =
      ‖j c‖ * ∏ i, ‖j (scaled_theta_value τ (2 ^ 2) ((pair_nat_to_int_cast b).1 i) ((pair_nat_to_int_cast b).2 i))‖ :=
        fun b => by
    rw [← norm_mul, ← norm_prod, ← norm_mul, ← map_prod, ← map_mul]
    refine congrArg (‖·‖) ((map_mul j _ _).symm.trans (congrArg j ((congrFun hκ b).symm.trans
      ((hc _).trans ?_))))
    norm_num [scaled_theta_value, scale_lattice_point, pair_nat_to_int_cast]
  replace le := mul_le_mul_of_nonneg_left le (norm_nonneg (j κ))
  have ne := mul_ne_zero (norm_ne_zero_iff.2 ((map_ne_zero j).2 infinite_place_coefficient_data)) (norm_ne_zero_iff.2
    ((map_ne_zero E.e).2 b₀))
  rw [value] at ne
  rw [value, value, mul_le_mul_iff_right₀ (norm_pos_iff.2 ((map_ne_zero j).2 c₀))] at le
  refine le.not_gt (Finset.prod_lt_prod_of_nonempty₀ (fun i hi => (norm_nonneg _).lt_of_ne'
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) i hi)) (fun i _ => ?_) ⟨⟨0, g₀.bot_lt⟩,
      Finset.mem_univ _⟩)
  refine ((j_height_bound_at_dyadic j h n₁ small 2 _ _).2 ⟨t.1 i, by
    rw [hb]; simp [pair_nat_to_int_cast, add_comm]⟩).trans_eq ?_
  simp [scaled_theta_value, theta_component_matrix_quadratic_forms, pair_to_index, scale_lattice_point, pair_nat_to_int_cast]

end matrix_quadratic_forms
