module
public import Proofs.complex_poly_evaluation
public import Proofs.derivation_basis_conjecture
public import Proofs.alg_indep_adjoin_basis
public import Proofs.separable_derivation_basis

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial MeasureTheory Filter Topology complex_poly_evaluation

private theorem alternating_map_matrix_det_gaussian_theta_transformations {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → M) :
    f (fun j => ∑ k, A j k • w k) = A.det • f w := by
  classical
  have h1 : f (fun j => ∑ k, A j k • w k) =
      ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    have := (f : MultilinearMap R (fun _ : Fin n => M) N).map_sum (fun j k => A j k • w k)
    rw [AlternatingMap.coe_multilinearMap] at this
    rw [this]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (f : MultilinearMap R (fun _ : Fin n => M) N).map_smul_univ (fun j => A j (p j))
      (fun j => w (p j))
  have h2 : ∑ p : Fin n → Fin n, (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_).symm
    have hnb : ¬ Function.Injective p := fun hi =>
      hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, Finite.injective_iff_bijective.1 hi⟩)
    rw [f.map_eq_zero_of_not_injective (fun j => w (p j))
      (fun hi => hnb (Function.Injective.of_comp (f := w) hi)), smul_zero]
  have h3 : ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin n => Function.Bijective p),
        (∏ j, A j (p j)) • f (fun j => w (p j)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, A j (σ j)) • f (fun j => w (σ j)) :=
    Finset.sum_bij (fun p h => Equiv.ofBijective p (Finset.mem_filter.1 h).2)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => by injection h)
      (fun b _ => ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.bijective⟩,
        Equiv.coe_fn_injective rfl⟩) fun _ _ => rfl
  rw [h1, h2, h3, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : f (fun j => w (σ j)) = Equiv.Perm.sign σ • f w := f.map_perm w σ
  rw [hp]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]

private theorem kaehler_diffs_of_transcendence_basis_span {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero L] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    LinearIndependent K (fun j => KaehlerDifferential.D L K (x j)) ∧
      Submodule.span K (Set.range fun j => KaehlerDifferential.D L K (x j)) = ⊤ := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have := hx.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin L (Set.range x)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact derivation_basis_conjecture_package_gaussian_theta_transformations_2 main_result_wrapper_gaussian_theta_transformations derivation_basis_preserved_under_separable_extension_instance L K g x
    ⟨hx, inferInstance⟩

private theorem dual_derivations_for_transcendence_basis_gaussian_theta_transformations_3 {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero L]
    {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ δ : Fin g → Derivation L K K, (∀ k l, δ k (x l) = if l = k then 1 else 0) ∧
      ∀ a, KaehlerDifferential.D L K a = ∑ k, δ k a • KaehlerDifferential.D L K (x k) := by
  classical
  obtain ⟨hli, exists_integer_valued_element_sharing_kernel⟩ := kaehler_diffs_of_transcendence_basis_span x hx
  let b := Module.Basis.mk hli exists_integer_valued_element_sharing_kernel.ge
  have hb : ∀ k, b k = KaehlerDifferential.D L K (x k) := fun k => by
    simp [b, Module.Basis.mk_apply]
  refine ⟨fun k => (b.coord k).compDer (KaehlerDifferential.D L K), fun k l => ?_, fun a => ?_⟩
  · change b.coord k (KaehlerDifferential.D L K (x l)) = _
    rw [← hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · change _ = ∑ k, b.coord k (KaehlerDifferential.D L K a) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D L K a)]
    simp only [Module.Basis.coord_apply, hb]

private theorem exterior_power_det_formula {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (δ : Fin g → Derivation L K K)
    (hδ : ∀ a, KaehlerDifferential.D L K a =
      ∑ k, δ k a • KaehlerDifferential.D L K (m.coord k : K)) (r : Fin g → K) :
    exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (r j)) =
      ((Matrix.of fun j k => δ k (r j)).det / (m.coeff : K)) • m.canonical_kahler_generator L K := by
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have height_bound_bilinear : (fun j => KaehlerDifferential.D L K (r j)) = fun j =>
      ∑ k, (Matrix.of fun j k => δ k (r j)) j k • KaehlerDifferential.D L K (m.coord k : K) := by
    funext j
    rw [hδ (r j)]
    simp only [Matrix.of_apply]
  rw [height_bound_bilinear, alternating_map_matrix_det_gaussian_theta_transformations, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, div_mul_cancel₀ _ hc]
  simp only [RingHom.id_apply]

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (shift_pair g M) L →ₐ[L] F}
  {hM : 0 < M}

private def entropy_swap_bounds (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ))
    (x : Fin g → intermediate_field_from_ratio hM ρ) (a : intermediate_field_from_ratio hM ρ) : Prop :=
  ∀ᶠ z in cozero_open_filter g, HasFDerivAt (field_elem_eval i τ a)
    (∑ k, field_elem_eval i τ (δ k a) z • fderiv ℂ (field_elem_eval i τ (x k)) z) z

private theorem chain_rule_holds_for_basis_elements (hS : torsion_valuation_setup i τ ρ)
    {δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ)}
    {x : Fin g → intermediate_field_from_ratio hM ρ}
    (h_delta_orthogonality : ∀ k l, δ k (x l) = if l = k then 1 else 0) (l : Fin g) : entropy_swap_bounds i τ δ x (x l) := by
  filter_upwards [field_elem_eval_algebra_map (hM := hM) hS (1 : L),
    field_elem_eval_algebra_map (hM := hM) hS (0 : L), field_elem_eval_differentiable hS (x l)]
    with z coordinate_satisfies_H norm_nonneg_z hd
  simp only [map_one, map_zero] at coordinate_satisfies_H norm_nonneg_z
  have log_height_bound_2 : ∀ k, field_elem_eval i τ (δ k (x l)) z • fderiv ℂ (field_elem_eval i τ (x k)) z =
      if l = k then fderiv ℂ (field_elem_eval i τ (x k)) z else 0 := by
    intro k
    rw [h_delta_orthogonality k l]
    split_ifs <;> simp [coordinate_satisfies_H, norm_nonneg_z]
  simp_rw [log_height_bound_2]
  simpa using hd.hasFDerivAt

private theorem chain_rule_holds_for_constants (hS : torsion_valuation_setup i τ ρ)
    {δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ)}
    {x : Fin g → intermediate_field_from_ratio hM ρ} (l : L) :
    entropy_swap_bounds i τ δ x (algebraMap L (intermediate_field_from_ratio hM ρ) l) := by
  filter_upwards [field_elem_eval_algebra_map (hM := hM) hS (0 : L),
    cozero_filter_nhdr_eventually (field_elem_eval_algebra_map (hM := hM) hS l)] with z norm_nonneg_z hn
  simp only [map_zero] at norm_nonneg_z
  simp only [Derivation.map_algebraMap, norm_nonneg_z, zero_smul, Finset.sum_const_zero]
  exact (hasFDerivAt_const (i l) z).congr_of_eventuallyEq hn

private theorem chain_rule_additive (hS : torsion_valuation_setup i τ ρ)
    {δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ)}
    {x : Fin g → intermediate_field_from_ratio hM ρ} {a b : intermediate_field_from_ratio hM ρ}
    (ha : entropy_swap_bounds i τ δ x a) (hb : entropy_swap_bounds i τ δ x b) : entropy_swap_bounds i τ δ x (a + b) := by
  filter_upwards [ha, hb, cozero_filter_nhdr_eventually (field_elem_eval_add hS a b),
    Filter.eventually_all.2 fun k => field_elem_eval_add hS (δ k a) (δ k b)] with z hza hzb hn hk
  have h := (hza.add hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [map_add, hk, add_smul, Finset.sum_add_distrib]

private theorem derivation_relation_mul (hS : torsion_valuation_setup i τ ρ)
    {δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ)}
    {x : Fin g → intermediate_field_from_ratio hM ρ} {a b : intermediate_field_from_ratio hM ρ}
    (ha : entropy_swap_bounds i τ δ x a) (hb : entropy_swap_bounds i τ δ x b) : entropy_swap_bounds i τ δ x (a * b) := by
  have hk : ∀ᶠ z in cozero_open_filter g, ∀ k, field_elem_eval i τ (δ k (a * b)) z =
      field_elem_eval i τ a z * field_elem_eval i τ (δ k b) z + field_elem_eval i τ b z * field_elem_eval i τ (δ k a) z := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [field_elem_eval_add hS (a * δ k b) (b * δ k a), field_elem_eval_mul hS a (δ k b),
      field_elem_eval_mul hS b (δ k a)] with z h1 h2 h3
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1, h2, h3]
  filter_upwards [ha, hb, cozero_filter_nhdr_eventually (field_elem_eval_mul hS a b), hk] with z hza hzb hn hk
  have h := (hza.mul hzb).congr_of_eventuallyEq hn
  convert h using 1
  simp only [hk, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem derivation_relation_inv (hS : torsion_valuation_setup i τ ρ)
    {δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ)}
    {x : Fin g → intermediate_field_from_ratio hM ρ} {a : intermediate_field_from_ratio hM ρ}
    (ha : entropy_swap_bounds i τ δ x a) : entropy_swap_bounds i τ δ x a⁻¹ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h := chain_rule_holds_for_constants (δ := δ) (x := x) hS (0 : L)
    rw [map_zero] at h
    rwa [inv_zero]
  have hk : ∀ᶠ z in cozero_open_filter g, ∀ k, field_elem_eval i τ (δ k a⁻¹) z =
      -((field_elem_eval i τ a z)⁻¹ ^ 2 * field_elem_eval i τ (δ k a) z) := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [field_elem_eval_neg hS (a⁻¹ ^ 2 * δ k a), field_elem_eval_mul hS (a⁻¹ ^ 2) (δ k a),
      eval_pow_complex_poly_evaluation hS a⁻¹ 2, field_elem_eval_inv hS a] with z h1 h2 h3 h4
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul, h1, h2, h3, h4]
  filter_upwards [ha, field_elem_eval_ne_zero hS ha0, cozero_filter_nhdr_eventually (field_elem_eval_inv hS a), hk]
    with z hza kernel_nonzero hn hk
  have h := ((hasFDerivAt_inv kernel_nonzero).comp z hza).congr_of_eventuallyEq hn
  convert h using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem derivation_relation_polynomial_root (hS : torsion_valuation_setup i τ ρ)
    {δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ)}
    {x : Fin g → intermediate_field_from_ratio hM ρ} {a : intermediate_field_from_ratio hM ρ}
    (q : Polynomial (intermediate_field_from_ratio hM ρ)) (hq : ∀ n, entropy_swap_bounds i τ δ x (q.coeff n))
    (h0 : q.eval a = 0) (h1 : q.derivative.eval a ≠ 0) : entropy_swap_bounds i τ δ x a := by
  classical
  set s := Finset.range (q.natDegree + 1) with hs
  have homogeneous_form_eval_diophantine_approximation_main_2 : q.eval a = ∑ n ∈ s, q.coeff n * a ^ n := Polynomial.eval_eq_sum_range a
  have homogeneous_poly_deriv_at_zero : q.derivative.eval a =
      ∑ n ∈ s, q.coeff n * (n : intermediate_field_from_ratio hM ρ) * a ^ (n - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range]
    intro n
    simp
  set D := ∑ n ∈ s, q.coeff n * (n : intermediate_field_from_ratio hM ρ) * a ^ (n - 1) with hd_def
  have hD : D ≠ 0 := by rwa [homogeneous_poly_deriv_at_zero] at h1
  set u : Fin g → intermediate_field_from_ratio hM ρ := fun k => ∑ n ∈ s, a ^ n * δ k (q.coeff n)
    with hu_def
  have delta_pow_ne_zero : ∀ k, δ k a = -u k * D⁻¹ := by
    intro k
    have h := congrArg (δ k) h0
    rw [homogeneous_form_eval_diophantine_approximation_main_2, map_sum, map_zero] at h
    have log_height_bound_2 : ∀ n ∈ s, δ k (q.coeff n * a ^ n) = a ^ n * δ k (q.coeff n) +
        q.coeff n * (n : intermediate_field_from_ratio hM ρ) * a ^ (n - 1) * δ k a := by
      intro n _
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_add_distrib, ← Finset.sum_mul] at h
    rw [← div_eq_mul_inv, eq_div_iff hD]
    simp only [hu_def]
    linear_combination h
  have e1 : ∀ᶠ w in cozero_open_filter g,
      (∑ n ∈ s, field_elem_eval i τ (q.coeff n) w * field_elem_eval i τ a w ^ n) = 0 := by
    filter_upwards [field_elem_eval_algebra_map (hM := hM) hS 0, field_elem_eval_finset_sum hS s (fun n => q.coeff n * a ^ n),
      (eventually_all_finset s).2 fun n _ => field_elem_eval_mul hS (q.coeff n) (a ^ n),
      (eventually_all_finset s).2 fun n _ => eval_pow_complex_poly_evaluation hS a n] with w hw0 h_bound_43 h_eval_bound_7 h_poly_eval_3
    simp only [map_zero] at hw0
    rw [← h0, homogeneous_form_eval_diophantine_approximation_main_2, h_bound_43] at hw0
    rw [← hw0]
    exact Finset.sum_congr rfl fun n hn => by rw [h_eval_bound_7 n hn, h_poly_eval_3 n hn]
  have h_finrank_sum_eq := cozero_filter_nhdr_eventually e1
  have def_adjoint_commutator : ∀ᶠ w in cozero_open_filter g, field_elem_eval i τ D w =
      ∑ n ∈ s, field_elem_eval i τ (q.coeff n) w * (n : ℂ) * field_elem_eval i τ a w ^ (n - 1) := by
    filter_upwards [field_elem_eval_finset_sum hS s (fun n => q.coeff n * (n : intermediate_field_from_ratio hM ρ) * a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => field_elem_eval_mul hS (q.coeff n * (n : intermediate_field_from_ratio hM ρ)) (a ^ (n - 1)),
      (eventually_all_finset s).2 fun n _ => field_elem_eval_mul hS (q.coeff n) (n : intermediate_field_from_ratio hM ρ),
      (eventually_all_finset s).2 fun n _ => field_elem_eval_algebra_map (hM := hM) hS (n : L),
      (eventually_all_finset s).2 fun n _ => eval_pow_complex_poly_evaluation hS a (n - 1)] with w hsum hm1 exponential_inverse_for_level_two hc hp
    rw [hd_def, hsum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := hc n hn
    rw [map_natCast, map_natCast] at hn'
    rw [hm1 n hn, exponential_inverse_for_level_two n hn, hn', hp n hn]
  have exists_derivative_operator : ∀ᶠ w in cozero_open_filter g, ∀ k, field_elem_eval i τ (u k) w =
      ∑ n ∈ s, field_elem_eval i τ a w ^ n * field_elem_eval i τ (δ k (q.coeff n)) w := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [field_elem_eval_finset_sum hS s (fun n => a ^ n * δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => field_elem_eval_mul hS (a ^ n) (δ k (q.coeff n)),
      (eventually_all_finset s).2 fun n _ => eval_pow_complex_poly_evaluation hS a n] with w hsum hm hp
    rw [hu_def]
    simp only
    rw [hsum]
    exact Finset.sum_congr rfl fun n hn => by rw [hm n hn, hp n hn]
  have h_delta_eq : ∀ᶠ w in cozero_open_filter g, ∀ k,
      field_elem_eval i τ (δ k a) w = -field_elem_eval i τ (u k) w * (field_elem_eval i τ D w)⁻¹ := by
    refine eventually_all.2 fun k => ?_
    filter_upwards [field_elem_eval_mul hS (-u k) D⁻¹, field_elem_eval_neg hS (u k), field_elem_eval_inv hS D]
      with w hm hn hi
    rw [delta_pow_ne_zero k, hm, hn, hi]
  filter_upwards [h_finrank_sum_eq, def_adjoint_commutator, exists_derivative_operator, h_delta_eq, field_elem_eval_ne_zero hS hD, field_elem_eval_differentiable hS a,
    (eventually_all_finset s).2 fun n _ => hq n] with z norm_nonneg_z h_fixed_point hzu h_extra_43 h_bound_36 h_extra_45 h_witness_91
  set dX : Fin g → (Fin g → ℂ) →L[ℂ] ℂ := fun k => fderiv ℂ (field_elem_eval i τ (x k)) z with h_diff_at_zero
  set derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities := fderiv ℂ (field_elem_eval i τ a) z with hda
  have hderiv : HasFDerivAt (fun w => ∑ n ∈ s, field_elem_eval i τ (q.coeff n) w * field_elem_eval i τ a w ^ n)
      (∑ n ∈ s, (field_elem_eval i τ (q.coeff n) z • ((n • field_elem_eval i τ a z ^ (n - 1)) • derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities) +
        field_elem_eval i τ a z ^ n • ∑ k, field_elem_eval i τ (δ k (q.coeff n)) z • dX k)) z := by
    refine HasFDerivAt.fun_sum fun n hn => ?_
    exact (h_witness_91 n hn).mul (h_extra_45.hasFDerivAt.pow n)
  have house_zero_eq_zero_house_function_and_theta_polynomials : HasFDerivAt (fun w => ∑ n ∈ s, field_elem_eval i τ (q.coeff n) w * field_elem_eval i τ a w ^ n)
      (0 : (Fin g → ℂ) →L[ℂ] ℂ) z :=
    (hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq norm_nonneg_z
  have hf' := hderiv.unique house_zero_eq_zero_house_function_and_theta_polynomials
  have hgoal : (∑ k, field_elem_eval i τ (δ k a) z • dX k) = derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities := by
    ext v
    have boolean_component_weight := congrArg (fun f : (Fin g → ℂ) →L[ℂ] ℂ => f v) hf'
    simp only [FunLike.coe_sum, FunLike.coe_add,
      FunLike.coe_smul, FunLike.coe_zero, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, nsmul_eq_mul] at boolean_component_weight
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, h_extra_43, hzu, h_fixed_point]
    rw [h_fixed_point] at h_bound_36
    set D' := ∑ n ∈ s, field_elem_eval i τ (q.coeff n) z * (n : ℂ) * field_elem_eval i τ a z ^ (n - 1)
    have hW : (∑ k, -(∑ n ∈ s, field_elem_eval i τ a z ^ n * field_elem_eval i τ (δ k (q.coeff n)) z) * D'⁻¹ *
        dX k v) = -(∑ n ∈ s, field_elem_eval i τ a z ^ n *
          ∑ k, field_elem_eval i τ (δ k (q.coeff n)) z * dX k v) * D'⁻¹ := by
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_)
      ring
    have hV : D' * derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities v + ∑ n ∈ s, field_elem_eval i τ a z ^ n *
        ∑ k, field_elem_eval i τ (δ k (q.coeff n)) z * dX k v = 0 := by
      rw [← boolean_component_weight, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hW]
    field_simp
    linear_combination -hV
  rw [hgoal]
  exact h_extra_45.hasFDerivAt

private theorem derivation_relation_transcendence_basis [CharZero L] (hS : torsion_valuation_setup i τ ρ)
    {δ : Fin g → Derivation L (intermediate_field_from_ratio hM ρ) (intermediate_field_from_ratio hM ρ)}
    {x : Fin g → intermediate_field_from_ratio hM ρ}
    (h_delta_orthogonality : ∀ k l, δ k (x l) = if l = k then 1 else 0) (hx : IsTranscendenceBasis L x)
    (a : intermediate_field_from_ratio hM ρ) : entropy_swap_bounds i τ δ x a := by
  set E := IntermediateField.adjoin L (Set.range x)
  have hE : ∀ e ∈ E, entropy_swap_bounds i τ δ x e := by
    intro e he
    induction he using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact chain_rule_holds_for_basis_elements hS h_delta_orthogonality l
    | algebraMap l => exact chain_rule_holds_for_constants hS l
    | add y z _ _ hy hz => exact chain_rule_additive hS hy hz
    | inv y _ hy => exact derivation_relation_inv hS hy
    | mul y z _ _ hy hz => exact derivation_relation_mul hS hy hz
  have : Algebra.IsAlgebraic E (intermediate_field_from_ratio hM ρ) := hx.isAlgebraic_field
  have : CharZero (intermediate_field_from_ratio hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (intermediate_field_from_ratio hM ρ)).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : Algebra.IsSeparable E (intermediate_field_from_ratio hM ρ) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hsep : (minpoly E a).Separable := Algebra.IsSeparable.isSeparable E a
  refine derivation_relation_polynomial_root hS ((minpoly E a).map (algebraMap E _)) (fun n => ?_) ?_ ?_
  · rw [Polynomial.coeff_map]
    exact hE _ (minpoly E a |>.coeff n).2
  · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E a
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval E a)

end Analytic

theorem main_result_16 : ax_lindemann_weierstrass_imp_aeval_and_spanning := by
  intro hAn h_aeval_nonzero g M hM τ hτ L _ i F _ _ ρ hρ m r
  have hS : torsion_valuation_setup i τ ρ := ⟨hρ, fun c => differentiableOn_univ.1 (hAn g M τ hτ c).differentiableOn,
    fun Q hQ => h_aeval_nonzero g M τ hτ L i Q hQ⟩
  have : CharZero L := RingHom.charZero i
  obtain ⟨δ, h_delta_orthogonality, hδ⟩ := dual_derivations_for_transcendence_basis_gaussian_theta_transformations_3 (fun j => (m.coord j : intermediate_field_from_ratio hM ρ))
    m.isTranscendenceBasis
  set A : Matrix (Fin g) (Fin g) (intermediate_field_from_ratio hM ρ) := Matrix.of fun j k => δ k (r j) with hA
  have hc : (m.coeff : intermediate_field_from_ratio hM ρ) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  refine ⟨A.det / (m.coeff : intermediate_field_from_ratio hM ρ), exterior_power_det_formula m δ hδ r, ?_⟩
  apply cozero_filter_ae
  have hT : ∀ᶠ z in cozero_open_filter g, ∀ j, HasFDerivAt (field_elem_eval i τ (r j))
      (∑ k, field_elem_eval i τ (δ k (r j)) z •
        fderiv ℂ (field_elem_eval i τ (m.coord k : intermediate_field_from_ratio hM ρ)) z) z :=
    eventually_all.2 fun j => derivation_relation_transcendence_basis hS h_delta_orthogonality m.isTranscendenceBasis (r j)
  filter_upwards [hT, eval_matrix_det hS A,
    field_elem_eval_mul hS (A.det / (m.coeff : intermediate_field_from_ratio hM ρ)) (m.coeff : _)]
    with z hz differentiability_of_matrix_determinant hmul
  rw [div_mul_cancel₀ _ hc] at hmul
  have h_matrix_def : (Matrix.of fun j k : Fin g => fderiv ℂ (field_elem_eval i τ (r j)) z (Pi.single k 1)) =
      (Matrix.of fun j k => field_elem_eval i τ (A j k) z) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (field_elem_eval i τ (m.coord j : intermediate_field_from_ratio hM ρ)) z (Pi.single k 1)) := by
    ext j k
    simp only [Matrix.of_apply]
    rw [(hz j).fderiv]
    simp [Matrix.mul_apply, hA]
  change field_elem_eval i τ (A.det / (m.coeff : intermediate_field_from_ratio hM ρ)) z *
      (field_elem_eval i τ (m.coeff : intermediate_field_from_ratio hM ρ) z *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (field_elem_eval i τ (m.coord j : intermediate_field_from_ratio hM ρ)) z (Pi.single k 1)).det) =
      (Matrix.of fun j k : Fin g => fderiv ℂ (field_elem_eval i τ (r j)) z (Pi.single k 1)).det
  rw [h_matrix_def, Matrix.det_mul, ← mul_assoc, ← hmul, differentiability_of_matrix_determinant]

end bounded_height_framework.gaussian_theta_transformations
