import Proofs.abelian_variety_equiv
import Proofs.voronoi_lattice_morphism
import Proofs.height_proportionality_relation
import Proofs.abelian_lattice_bound

namespace matrix_quadratic_forms_2.height_approximation_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module CategoryTheory AlgebraicGeometry shimura_data_matrix_quadratic_forms Filter MonObj
open abelian_variety_computability (intermediate_field_Q_abelian_variety_classification proper_integral_group_scheme local_solutions_and_height_equality theta_value_is_algebraic_multiple)

variable {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m : ℕ}

private def lift_coefficient_tuple (c : A.affine_cover_data_matrix_quadratic_forms m) : affine_cover_data_matrix_quadratic_forms A.alg_to_integral_structure.forget_to_base_structure.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def to_additive_character (P : A.number_field_p_adic_transfer) : valuation_ring_structure A.alg_to_integral_structure.forget_to_base_structure (RingHom.id K) := Additive.ofMul P

omit [NumberField K] in
private theorem additive_character_respects_power (P : A.number_field_p_adic_transfer) (j : ℤ) : to_additive_character (P ^ j) = j • to_additive_character P := rfl

private theorem domain_height_monotone {g D D' : ℕ} {H H' : ℝ} {Ω : abelian_variety_computability.symmetric_positive_definite_complex_matrix g} (h : theta_value_is_algebraic_multiple Ω D H)
    (hD : D ≤ D') (hH : H ≤ H') : theta_value_is_algebraic_multiple Ω D' H' := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hD, c.trans hH⟩

private theorem bounded_height_and_action_data.lam_ge_1 {g k Γ} {X : shimura_data_matrix_quadratic_forms g k Γ} {D H} (h : X.bounded_height_and_action_data D H) : 1 ≤ H := by
  obtain ⟨S, -, h⟩ := h.dirichlet_theorem
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans h

private theorem set_determines_modular_form.mono {g k Γ} {X : shimura_data_matrix_quadratic_forms g k Γ} {S T} (h : set_determines_modular_form X S) (le : S ⊆ T) :
    set_determines_modular_form X T := fun r r₀ hr F hF z => h r r₀ hr F hF fun x hx => z x (le hx)

private theorem graph_characterization_via_function (feasible_set_def : local_solutions_and_height_equality) (free : field_range_compositum) (rules : lattice_scaling_hermitian_bounds) (morphism_preserves_height_properties_via_composition : log_integral_estimates)
    (principal : lattice_quotient_lifting) (reduce_to_single_pivot : period_domain_height_bound_variant) (lift : hermitian_kernel_lattice_decomposition) (law : surjectivity_of_witness_map) (decomposition_mono : witness_structure_properties)
    (point : polynomial_evaluation_injectivity) {e C} (invariant_2 : adelic_transcendence_setup e C) {c : A.affine_cover_data_matrix_quadratic_forms m} {P : A.number_field_p_adic_transfer} {q : ℝ}
    (hq : c.asymptotic_quadratic_growth P q) {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {U} {t : Fin (dim A.alg_to_integral_structure.forget_to_base_structure) → _}
    {u : _ →+ valuation_ring_structure _ (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} (hu : schematization_data (X := A.alg_to_integral_structure.forget_to_base_structure) (U := U) t u) :
    ∃ (k : ℕ) (Z : abelian_cover_data (lift_coefficient_tuple c) u k) (X : _) (a : _) (W : shimura_data_matrix_quadratic_forms (8 * A.topological_krull_dim_nat_ramification_uniformization) 1 _) (ψ : Hom X W)
      (χ : Hom W X), Z.quotient_structure_theta_galois_modular_2 (e := ε) X ∧ (∀ j : ℤ, Z.cover_factors_through_P (j • to_additive_character P) (j • a) ∧
        (j • a ∈ X.lattice_from_period_matrix_abelian_variety_classification ↔ j • to_additive_character P = 0)) ∧ ψ.isometry_reflects_lattice ∧
        (∀ x, χ.real (ψ.real x) = x) ∧ 0 ≤ q ∧ W.punctured_disk_root_topology (ψ.real a) (iterate_triple_third_component e C (8 * A.topological_krull_dim_nat_ramification_uniformization) (finrank ℚ K)) q := by
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (lift_coefficient_tuple c) U t u hu
  obtain ⟨X, hX⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨bounded_degree_polynomial_representation_height_integrality_etal, ne, -⟩ := decomposition_mono K _ ε m _ U t u hu k Z X hX
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z X (to_additive_character P) hX
  obtain ⟨W, ψ, χ, hψ, hχ⟩ := principal _ _ _ X
  have index := index_nonzero_and_bounded (K := K) (e := ε)
  have height : X.subquadratic_height_growth a q := by
    refine (rules _ _ _ X a q fixed).1 2 _ Z.quartic_form_product index.1 bounded_degree_polynomial_representation_height_integrality_etal ne fun δ δ₀ => ?_
    filter_upwards [hq.eventually_lt_const (show q < q + δ / 4 by linarith), eventually_gt_atTop 0] with j hj j₀
    intro L _ _ i y hy
    obtain ⟨⟨x, hx⟩, e₁, -⟩ := ((feasible_set_def.1 K A).2 (P ^ j)).2 m c
    obtain ⟨⟨x', hx'⟩, e₂, -⟩ := ((feasible_set_def.1 K A).2 (P ^ j)⁻¹).2 m c
    obtain ⟨w, hw, e₃⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    have e₄ := free _ L K i _ _ y w hy hw
    have L₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    rw [e₁ x hx, e₂ x' hx', div_lt_iff₀ (by positivity), ← add_div] at hj
    rw [← div_le_iff₀' L₀, e₄, e₃, mul_div_assoc]
    push_cast
    linarith
  have pass := morphism_preserves_height_properties_via_composition _ _ _ W _ _ X ψ a hψ
  exact ⟨k, Z, X, a, W, ψ, χ, hX, fun j => ⟨(ha j).1, (ha j).2.1⟩, hψ, hχ, height.1,
    reduce_to_single_pivot e C invariant_2 _ _ W _ _ q index.1 index.2 (pass.1.2 fixed) ((pass.2 index.1 fixed q).2 height)⟩

omit [NumberField K] in
private theorem nonarchimedean_extension (σ : K →+* ℂ) : ∃ ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_stabilizer_arithmetic := .tower_top (K := ℚ) K
  exact ⟨_, (IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[K] ℂ).comp_algebraMap⟩

private theorem existence_of_embedding_data (A : proper_integral_group_scheme K) : ∃ (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (U : _) (t : Fin (dim A.alg_to_integral_structure.forget_to_base_structure) → _)
    (u : _ →+ valuation_ring_structure _ (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))), schematization_data (X := A.alg_to_integral_structure.forget_to_base_structure) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) := ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((abelian_variety_computability.feasible_set_def.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem scaled_iterated_value_upper_bounds (e C : ℕ → ℕ → ℕ) (g d : ℕ) : 128 * iterate_triple_third_component e C (8 * g) d ≤ scaled_iterated_value e C g d ∧
    d * iterate_triple_third_component e C (8 * g) d ≤ scaled_iterated_value e C g d := by
  unfold scaled_iterated_value
  constructor <;> gcongr <;> omega

private theorem property_transfer_via_int_isomorphism {g k G Γ} {X : shimura_data_matrix_quadratic_forms g k Γ} {W : shimura_data_matrix_quadratic_forms G 1 Γ} {ψ : Hom X W} {χ : Hom W X}
    (h : ∀ x, χ.real (ψ.real x) = x) {ν : ℕ} {a} (o : ν • ψ.real a ∈ W.lattice_from_period_matrix_abelian_variety_classification) : ν • a ∈ X.lattice_from_period_matrix_abelian_variety_classification := by
  have := χ.hom_preserves_voronoi o
  rwa [map_nsmul, h] at this

private theorem dense_range_of_endomorphism_orbit (dense : periodic_function_vanishing) (h_additive_extension : monoid_hom_additive_extension) {c : A.affine_cover_data_matrix_quadratic_forms m}
    {P : A.number_field_p_adic_transfer} {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {U} {t : Fin (dim A.alg_to_integral_structure.forget_to_base_structure) → _} {u : _ →+ valuation_ring_structure _ (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))}
    (hu : schematization_data (X := A.alg_to_integral_structure.forget_to_base_structure) (U := U) t u) {k} {Z : abelian_cover_data (lift_coefficient_tuple c) u k} {X} (hX : Z.quotient_structure_theta_galois_modular_2 (e := ε) X)
    {a} (ha : Z.cover_factors_through_P ((1 : ℤ) • to_additive_character P) ((1 : ℤ) • a)) (h : proper_integral_group_scheme.IsDense (proper_integral_group_scheme.rational_submodule_of_morphism P)) :
    set_determines_modular_form X (.range fun ρ : Hom X X => ρ.real a) := by
  rw [one_smul, one_smul] at ha
  choose ρ hρ using fun f => h_additive_extension K _ ε m _ U t u hu k Z X f hX
  refine (dense K _ ε m _ U t u hu k Z X _ (fun f : A.toGrp ⟶ A.toGrp => to_additive_character (P ≫ f.hom.hom)) (fun f => (ρ f).real a)
    hX (fun f => ?_) fun O hO => ?_).mono (Set.range_comp_subset_range ρ fun ρ : Hom X X => ρ.real a)
  · refine (congrArg (·.left) (hρ f a)).trans ?_
    exact (congrArg (· ≫ f.hom.hom.left) ha).trans (Category.assoc _ _ _)
  · obtain ⟨_, ⟨f, rfl⟩, hf⟩ := h O hO
    exact ⟨f, hf⟩

private theorem linear_combination_preservation_height_approximation_main {B : ℕ → ℕ → ℕ} (option_condition : abelian_variety_computability.dense_orbit_prime_bound B) {c'}
    (linear : abelian_variety_computability.theta_algebraicity_bound_property c') : abelian_variety_computability.dense_orbit_lattice_cover fun g d => B g d * (c' (g, d, 1) + 1) := by
  intro K _ A m c P q hq g₀ h σ Λ hΛ
  obtain ⟨S, hS, sum⟩ := option_condition K A m c P q hq g₀ h
  obtain ⟨h₁, h₂⟩ := linear K A S σ Λ 1 hS hΛ one_ne_zero
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  beta_reduce
  generalize B A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K) = B at sum ⊢
  generalize c' (A.topological_krull_dim_nat_ramification_uniformization, finrank ℚ K, 1) = D at h₁ h₂ ⊢
  have B₁ : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at sum
    linarith)
  have hD : D ≤ B * (D + 1) := by nlinarith
  have hH : D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) ≤
      (B * (D + 1) : ℕ) * (q + Real.log |(discr K : ℝ)|) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hD) D₀
    have := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) D)
    push_cast at *
    nlinarith
  exact ⟨h₁.imp fun _ o => ⟨o.1, domain_height_monotone o.2 hD hH⟩, fun Ω o => domain_height_monotone (h₂ Ω o) hD hH⟩

omit [NumberField K] in
private theorem kernel_bound_via_matrix_factorization {B : proper_integral_group_object_galois_stabilizer_arithmetic K} {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k g' k' : ℕ} {c : affine_cover_data_matrix_quadratic_forms B.X (Fin m)}
    {u : (Fin g → ℂ) →+ valuation_ring_structure B (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} {Z : abelian_cover_data c u k} {X} (hX : Z.quotient_structure_theta_galois_modular_2 X)
    {Ω : abelian_variety_computability.symmetric_positive_definite_complex_matrix g'} {N : Matrix (Fin g') (Fin g) ℂ} {Q : Matrix (Fin g) (Fin g') ℂ} (h_q_mul_n_eq_scalar : Q * N = k' • 1)
    (hN : ∀ x ∈ X.lattice_from_period_matrix_abelian_variety_classification, ∃ l, N *ᵥ affine_transform X.Ω x = affine_transform Ω.1 (lattice_span l))
    (hQ : ∀ l, ∃ x ∈ X.lattice_from_period_matrix_abelian_variety_classification, Q *ᵥ affine_transform Ω.1 (lattice_span l) = affine_transform X.Ω x) : abelian_variety_computability.lattice_intertwining u.ker Ω k' := by
  have unit := Z.det_ne_zero.isUnit
  obtain ⟨R, hR⟩ := Z.symm_implies.lift_equiv_from_images
  rw [hX.period] at hN hQ
  refine ⟨N * Z.linear⁻¹, Z.linear * Q, ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h_q_mul_n_eq_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv _ unit]
  · obtain ⟨x, hx⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    rw [hR] at hx
    obtain ⟨l, hl⟩ := hN x ((hX.periods x).2 (by
      rw [Z.opens_range_cover, hx, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      exact hz))
    exact ⟨Sum.elim l.1 l.2, (lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion Ω.1 _).symm.trans (hl.symm.trans (by rw [hx, mulVec_mulVec]))⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, e₁⟩ := hQ (n ∘ Sum.inl, n ∘ Sum.inr)
    rw [lattice_reindexing_linear_maps.finite_cover_structure.matrix_column_identity_galois_lattice_torsion] at e₁
    have := (hX.periods x).1 hx
    rw [Z.opens_range_cover, ← e₁, mulVec_mulVec] at this
    exact this

section

variable (feasible_set_def : local_solutions_and_height_equality) (free : field_range_compositum) (rules : lattice_scaling_hermitian_bounds) (morphism_preserves_height_properties_via_composition : log_integral_estimates)
  (principal : lattice_quotient_lifting) (reduce_to_single_pivot : period_domain_height_bound_variant) (lift : hermitian_kernel_lattice_decomposition) (law : surjectivity_of_witness_map) (decomposition_mono : witness_structure_properties)
  (point : polynomial_evaluation_injectivity) {e C : ℕ → ℕ → ℕ} (invariant_2 : adelic_transcendence_setup e C)
include feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2

private theorem property_of_height_approximation_main_2 : abelian_variety_computability.torsion_or_size_bound (scaled_iterated_value e C) := fun K _ A m c P q hq => by
  obtain ⟨ε, U, t, u, hu⟩ := existence_of_embedding_data A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, w_measure, hν, h⟩ :=
    graph_characterization_via_function feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2 hq hu
  have B := (scaled_iterated_value_upper_bounds e C A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K)).1
  refine h.imp (fun o => ⟨ν, w_measure, by omega, ?_⟩) fun ⟨_, _, _, _, Y, _, _, _, _, low⟩ => (bounded_height_and_action_data.lam_ge_1 low).trans ?_
  · have := (ha ν).2.1 (natCast_zsmul a ν ▸ property_transfer_via_int_isomorphism hχ o)
    rwa [natCast_zsmul] at this
  · gcongr
    omega

variable (lift_to_QD : ultraproduct_transfer_framework) (dense : periodic_function_vanishing) (h_additive_extension : monoid_hom_additive_extension)
include lift_to_QD dense h_additive_extension

private theorem growth_condition_of (n_lt_T_bound : padic_norm_height_bounds) (good : spectral_map_injectivity) :
    abelian_variety_computability.dense_orbit_prime_bound (scaled_iterated_value e C) := fun K _ A m c P q hq g₀ h => by
  obtain ⟨ε, U, t, u, hu⟩ := existence_of_embedding_data A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, w_measure, -, hν⟩ :=
    graph_characterization_via_function feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2 hq hu
  obtain ⟨off, on⟩ := lift_to_QD _ _ _ X a ν g₀ w_measure.ne' (dense_range_of_endomorphism_orbit dense h_additive_extension hu hX (ha 1).1 h)
  obtain ⟨g', -, k', -, Y, φ, b, -, hb, low⟩ := hν.resolve_left fun o => off (property_transfer_via_int_isomorphism hχ o)
  obtain ⟨S, hS, sum⟩ := low.dirichlet_theorem
  obtain ⟨T, hT, out⟩ := (n_lt_T_bound K).2.2 S
  replace hb := χ.hom_preserves_voronoi hb
  rw [map_sub, map_nsmul, hχ] at hb
  refine ⟨T, fun w hw => abelian_variety_computability.property_transfer_via_forget.2 (abelian_variety_classification.property_transfer_via_forget.2 (good K _ ε m _ U t u hu k Z X S w hX
    (on _ _ Y (χ.comp φ) b hb S hS) (out w hw))), ?_⟩
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (scaled_iterated_value_upper_bounds e C A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K)).2) q₀
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left sum (zero_le_one.trans d₁)]

private theorem evaluation_of_sl2_at_point (inside : theta_map_rational_linear) (classical : root_of_unity_height_bounds) {c : A.affine_cover_data_matrix_quadratic_forms m} {P : A.number_field_p_adic_transfer} {q : ℝ}
    (hq : c.asymptotic_quadratic_growth P q) (g₀ : dim A.alg_to_integral_structure.forget_to_base_structure ≠ 0)
    (h : proper_integral_group_scheme.IsDense (proper_integral_group_scheme.cyclic_subgroup_range P)) {ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {U} {t : Fin (dim A.alg_to_integral_structure.forget_to_base_structure) → _}
    {u : _ →+ valuation_ring_structure _ (ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))} (hu : schematization_data (X := A.alg_to_integral_structure.forget_to_base_structure) (U := U) t u) :
    ∃ h ≤ 8 * A.topological_krull_dim_nat_ramification_uniformization, ∃ (Ω : abelian_variety_computability.symmetric_positive_definite_complex_matrix h) (k : ℕ), 0 < k ∧
      k ≤ scaled_iterated_value e C A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K) ∧ abelian_variety_computability.lattice_intertwining u.ker Ω k ∧ theta_value_is_algebraic_multiple Ω
        (scaled_iterated_value e C A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K)) (scaled_iterated_value e C A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K) * q) := by
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, hψ, hχ, q₀, ν, w_measure, -, hν⟩ :=
    graph_characterization_via_function feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2 hq hu
  have off := (lift_to_QD _ _ _ X a ν g₀ w_measure.ne' (dense_range_of_endomorphism_orbit dense h_additive_extension hu hX (ha 1).1 fun O hO =>
    (h O hO).imp fun _ o => ⟨((feasible_set_def.1 K A).2 P).1 o.1, o.2⟩)).1
  obtain ⟨g', hg', k', hk', Y, φ, b, hφ, hb, low⟩ := hν.resolve_left fun o => off (property_transfer_via_int_isomorphism hχ o)
  obtain ⟨N, Q, h_q_mul_n_eq_scalar, hN, hQ⟩ := inside _ _ _ X _ W ψ χ g' k' Y φ a b ν hψ hχ hφ w_measure.ne'
    (dense K _ ε m _ U t u hu k Z X ℤ (fun j => j • to_additive_character P) (fun j => j • a) hX (fun j => (ha j).1) fun O hO => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h O hO
      exact ⟨j, by rw [← additive_character_respects_power]; exact hj⟩) hb
  obtain ⟨L, _, _, i, y, hy, deg, height⟩ := low.evaluate_quadratic_form
  have B := (scaled_iterated_value_upper_bounds e C A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K)).1
  refine ⟨g', hg', ⟨Y.Ω, Y.symm_implies⟩, k', Y.ne_zero.bot_lt, by omega, kernel_bound_via_matrix_factorization hX h_q_mul_n_eq_scalar hN hQ,
    domain_height_monotone (classical g' ⟨Y.Ω, Y.symm_implies⟩ L i y hy) (by omega) ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 B) q₀
  push_cast at this
  linarith

private theorem property_of_height_approximation_main_3 (inside : theta_map_rational_linear) (classical : root_of_unity_height_bounds) :
    abelian_variety_computability.dense_orbit_intertwined_cover (scaled_iterated_value e C) := fun K _ A m c P q hq g₀ h σ Λ hΛ => by
  obtain ⟨ε, rfl⟩ := nonarchimedean_extension σ
  obtain ⟨u, U, t, rfl, h₁, h₂, h₃, h₄⟩ := hΛ
  exact evaluation_of_sl2_at_point feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2 lift_to_QD dense h_additive_extension
    inside classical hq g₀ h (t := t) (u := u) ⟨h₁, h₂, h₃, h₄⟩

end

theorem multinomial_color_sum : local_solutions_and_height_equality → field_range_compositum → lattice_scaling_hermitian_bounds → log_integral_estimates → lattice_quotient_lifting → padic_norm_height_bounds → period_domain_height_bound_variant →
    ultraproduct_transfer_framework → theta_map_rational_linear → hermitian_kernel_lattice_decomposition → surjectivity_of_witness_map → witness_structure_properties → polynomial_evaluation_injectivity → periodic_function_vanishing → monoid_hom_additive_extension → spectral_map_injectivity →
    root_of_unity_height_bounds → uniform_filtration_lift_structure :=
  fun feasible_set_def free rules morphism_preserves_height_properties_via_composition principal n_lt_T_bound reduce_to_single_pivot lift_to_QD inside lift law decomposition_mono point dense h_additive_extension good
    classical _ _ invariant_2 =>
  have option_condition := growth_condition_of feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2 lift_to_QD dense
    h_additive_extension n_lt_T_bound good
  ⟨property_of_height_approximation_main_2 feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2, option_condition,
    property_of_height_approximation_main_3 feasible_set_def free rules morphism_preserves_height_properties_via_composition principal reduce_to_single_pivot lift law decomposition_mono point invariant_2 lift_to_QD dense h_additive_extension
      inside classical, fun _ => linear_combination_preservation_height_approximation_main option_condition⟩

end matrix_quadratic_forms_2.height_approximation_main
