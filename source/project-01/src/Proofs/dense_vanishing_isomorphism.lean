import Proofs.matrix_quadratic_forms_height
import Proofs.computable_growth_regularity
import Proofs.galois_torsion_fixed_points

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec ring_automorphism_lifting.K CategoryTheory AlgebraicGeometry Matrix

variable {K : field_structure_def} {A A' : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ} {ι : Type}

private theorem affine_cover_data_matrix_quadratic_forms.dense_extension_of_vanishing (c : affine_cover_data_matrix_quadratic_forms A.X ι) {σ U} {t : Fin g → _} {u : _ →+ valuation_ring_structure A σ}
    (x : schematization_data (U := U) t u) {y : (Fin g → ℂ) → ι → ℂ} (hy : Continuous y) (y₀ : ∀ z, y z ≠ 0) {D} (hD : Dense D)
    (h : ∀ z ∈ D, c.lifts_to (u z).additive_spec_hom_left_component (y z)) (z : Fin g → ℂ) : c.lifts_to (u z).additive_spec_hom_left_component (y z) := by
  let c' : vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry A.X ι :=
    { U := c.domain, t := c.ratio, regular_add_scalar := c.affine, cover := c.cover, one := c.chosen_section_at_j_is_one, inf := c.inf_eq,
      mul := c.ratio_mul, gen := c.generate }
  obtain ⟨-, j, hj, -⟩ := c'.local_ring_point_factorization_exists (u z).additive_spec_hom_left_component
  have key (i) : y z i = y z j * ev (u z).additive_spec_hom_left_component (c.domain j) (c.ratio j i) := by
    obtain ⟨o, d⟩ := x.c_prime_is_valid (c.domain j) (c.ratio j i)
    refine Set.EqOn.of_subset_closure (f := fun w => y w i)
      (g := fun w => y w j * ev (u w).additive_spec_hom_left_component (c.domain j) (c.ratio j i)) (fun w hw => ?_) (by fun_prop)
      (((continuous_apply j).comp hy).continuousOn.mul d.continuousOn) Set.inter_subset_left
      (hD.open_subset_closure_inter o) hj
    obtain ⟨k₁, k₂⟩ := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.fin2_decompose c' (h w hw.2) j
    exact k₂ (k₁.1 hw.1) i
  exact ⟨j, hj, Ne.isUnit fun n => y₀ z (funext fun i => by rw [key, n, zero_mul, Pi.zero_apply]), key⟩

private theorem abelian_variety_multiplicative_structure.rational_period_dense_range (F : abelian_variety_multiplicative_structure A e g) :
    DenseRange fun q : frobenius_energy_measure g → ℚ => F.period *ᵥ fun i => (q i : ℂ) :=
  F.period_complex.2.2.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)

variable [NumberField K]

open private abelian_variety_multiplicative_structure.kernel_period_integer_matrix star_analytic_gauge_data.c_eq_one_mod_n abelian_variety_multiplicative_structure.torsion_finite_add_order
  from Proofs.birational_pullback_chart in
private theorem abelian_variety_multiplicative_structure.admissible_schemes_isomorphic (F : abelian_variety_multiplicative_structure A e g) (F' : abelian_variety_multiplicative_structure A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : stabilizer_of_intermediate_field K) (P : main_structure_unitary_approximation_setup A) (P' : main_structure_unitary_approximation_setup A') z w, IsOfFinAddOrder P → valuation_ring_structure.map A e rfl P = F.exp z →
      valuation_ring_structure.map A' e rfl P' = F'.exp (T z) → valuation_ring_structure.map A e rfl (s • P) = F.exp w → valuation_ring_structure.map A' e rfl (s • P') = F'.exp (T w)) :
    ∃ f : A.X ≅ A'.X, ∀ q : frobenius_energy_measure g → ℚ, (F.exp (F.period *ᵥ fun i => (q i : ℂ))).additive_spec_hom_left_component ≫ f.hom.left =
      (F'.exp (T (F.period *ᵥ fun i => (q i : ℂ)))).additive_spec_hom_left_component := by
  obtain ⟨a, ha⟩ := abelian_variety_multiplicative_structure.kernel_period_integer_matrix F F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := abelian_variety_multiplicative_structure.kernel_period_integer_matrix F' F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (star_analytic_gauge_data.c_eq_one_mod_n F.period_complex ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (equivalence_via_complex_matrix_factorization F.period_complex F'.period_complex).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.torsion_relation_gives_compatible_map F' linear
  have value : ∀ q, valuation_ring_structure.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (valuation_ring_structure.map A' e rfl : main_structure_unitary_approximation_setup A' →+ _) := axiom_bundle.map_injective_for_fields (lattice_reindexing_linear_maps.finite_cover_structure.embed_real_vector A') e rfl
  obtain ⟨f, ψ, hf, hψ⟩ := (motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 K A A' e g F F' a linear).2 unit fun s =>
    (abelian_variety_multiplicative_structure.torsion_equiv_iff_torsion_agreement hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.frobenius_action s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (abelian_variety_multiplicative_structure.torsion_finite_add_order F N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  refine ⟨f, fun q => ?_⟩
  rw [← value, ← F.map_torsion, hφ, ← hψ]
  exact (Category.assoc _ _ _).trans
    (congrArg (spec_map_of_ring_hom_abelian_variety_classification e ≫ ·) (congrArg CommaMorphism.left (hf (F.torsion q))).symm)

open private affine_cover_data_matrix_quadratic_forms.reindex_T affine_cover_data_matrix_quadratic_forms.pullback_chart_iff from Proofs.birational_pullback_chart in
private theorem abelian_variety_multiplicative_structure.covering_structure.exists_nonempty_level [Fintype ι] {F : abelian_variety_multiplicative_structure A e g} {X : abelian_variety_data g k _ _}
    (cover : F.covering_structure X) {ψ : ι → V (Fin g) → ℂ} (s : X.theta_span_condition_theta_galois_modular ψ)
    (instance_construction_discriminant_height_main : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ c : affine_cover_data_matrix_quadratic_forms A.X ι, ∀ a, c.lifts_to (X.map a).additive_spec_hom_left_component fun i => ψ i (16 • a) := by
  obtain ⟨f, Λ, h⟩ := s.period_matrix_implies_approximation
  have tor := h.tor (e := e) instance_construction_discriminant_height_main
  obtain ⟨B, c, u, hu⟩ := tor.existence_with_galois_condition K fun σ hσ =>
    h.torsion_implies_extension s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((motive_character_torsion_finiteness_result K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.schematization_data_2.1, F'.schematization_data_2.2, F'.schematization_data_2.3, F'.schematization_data_2.4⟩
  obtain ⟨N, N₀, hN⟩ := cover.1
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have val (z) : F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (L.symm z) := (hT _).trans (congrArg u (by simp))
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (affine_transform X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (val _).trans (congrArg u (L.symm_apply_apply _))⟩
  obtain ⟨φ, hφ⟩ := F.admissible_schemes_isomorphic F' (L.symm.trans T.symm.toLinearEquiv) (fun z => by
    obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _) fun γ Q Q' z w fin hQ hQ' hw => by
      obtain ⟨a, ha, ha'⟩ := rep z
      obtain ⟨b, hb, hb'⟩ := rep w
      obtain ⟨σ, hσ⟩ := group_action_lifting.T.over_morphism_nonempty e γ.1
      obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
      rw [hb']
      refine (hu.implies_4 (g := γ) hσ (hQ'.trans ha') _).2 (h.alt_preserves_relation s
        (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
        (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) ?_)
      rw [← ha, ← hb, ← hQ, ← hw]
      exact cover.action_commutes_with_map_matrix_quadratic_forms_3 hσ Q
  let c' : affine_cover_data_matrix_quadratic_forms B.X ι := ⟨c.U, c.t, c.regular_add_scalar, c.cover, c.one, c.inf, c.mul, c.gen⟩
  have all := (affine_cover_data_matrix_quadratic_forms.reindex_T c' φ).dense_extension_of_vanishing F.schematization_data_2 (y := fun z => f (L.symm z))
    (h.embeds.differentiable.continuous.comp L.symm.toLinearMap.continuous_of_finiteDimensional)
    (fun z => h.embeds.ne_zero _) F.rational_period_dense_range (by
      rintro _ ⟨q, rfl⟩
      rw [affine_cover_data_matrix_quadratic_forms.pullback_chart_iff, hφ, val]
      exact hu.co _)
  refine ⟨affine_cover_data_matrix_quadratic_forms.reindex_T c' φ, fun a => ?_⟩
  obtain ⟨d, d₀, hd⟩ := h.value a
  have := all (L (affine_transform X.Ω a))
  rw [L.symm_apply_apply, hd, affine_cover_data_matrix_quadratic_forms.pullback_chart_iff] at this
  rw [hN, affine_cover_data_matrix_quadratic_forms.pullback_chart_iff]
  exact (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.tale_point_data.smul c this).2 ⟨(Units.mk0 d d₀)⁻¹, (inv_smul_smul₀ d₀ _).symm⟩

theorem main_result_155 : existence_of_structured_data_matrix_quadratic_forms := by
  rintro K _ A e g F χ E k _ hχ hE k₀ inv N₀ ⟨n, rfl⟩
  have n₀ : n ≠ 0 := right_ne_zero_of_mul N₀
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨X, ⟨L, L₀, hL⟩, act⟩ := F.finite_ball_covering hχ hE k₀ inv
  obtain ⟨Y, sym_implies, hact, hY⟩ := X.scaling_action_existence n₀
  have cover : F.covering_structure Y := ⟨⟨((n : ℝ)⁻¹ : ℝ) • L, by rw [det_smul_of_tower]; simp [L₀, n₀], fun a => by
    rw [hY, hL, sym_implies, omega_form_smul, mulVec_smul, smul_mulVec]
    rfl⟩, hact ▸ act⟩
  have M₀ : 16 * (k * n) * (k * n) ≠ 0 := by positivity
  obtain ⟨B, κ, ω, infinite_place_coefficient_data, split, low⟩ := cover.galois_invariant_construction M₀ (dvd_mul_right _ _)
  obtain ⟨m, -, ψ, s, hψ⟩ := abelian_variety_data.bounded_family_existence M₀ dvd_rfl split infinite_place_coefficient_data (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨c, hc⟩ := cover.exists_nonempty_level s fun i => (hψ i).instance_construction_discriminant_height_main
  obtain ⟨ker, exp⟩ := X.map_kernel_characterization (u := fun z => F.exp (L *ᵥ z)) hL
  have up (x : V (Fin g)) : Y.map (n • x) = F.exp (L *ᵥ affine_transform X.Ω x) := by
    rw [hY, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ r₀, hL]
  have level (x : V (Fin g)) : 16 • n • x = ((16 * n : ℕ) : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul, mul_smul]
  refine ⟨m, ⟨⟨F.fin2_decompose, F.parameter, F.exp, X.Ω, L, c, fun l x => ψ l (((16 * n : ℕ) : ℝ) • x), F.dim_eq, F.schematization_data_2,
    X.symm_implies, L₀, k₀, ker, exp, fun l => ?_, fun l x hx => funext fun y => ?_, fun b => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨f, hf, val⟩ := (s.isTheta l).1
    refine ⟨fun z => f (((16 * n : ℕ) : ℂ) • z), by fun_prop, fun x => ?_⟩
    simp only [val, sym_implies, Prod.smul_fst, real_to_complex_smul, omega_form_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_natCast]
    congr 2
    push_cast
    ring
  · have := congrFun ((s.isTheta l).2 _ ((up x).trans hx)) (((16 * n : ℕ) : ℝ) • y)
    rw [← this, level, sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, smul_add, sym_smul_left_complex_exponential_fundamentals_3, sym_smul_right_complex_exponential_fundamentals_3]
    congr 2
    push_cast
    ring
  · obtain ⟨v, ratio_le_sum_cross⟩ := s.theta_constant_factorization (t := scaled_y0 b) fun y hy => by
      obtain ⟨l, hl⟩ := X.integral _ ((hY y).symm.trans hy)
      rw [(inv_smul_eq_iff₀ r₀).1 hl, approximation_hypotheses_valuation_definitions.eq_scaled_up, smul_smul, sym_smul_left_complex_exponential_fundamentals_3, sym_smul_right_complex_exponential_fundamentals_3, sym_lattice_formula]
      generalize (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ l.2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ l.1 = z
      exact ⟨z, by push_cast; field_simp⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, funext fun x => ?_⟩
    rw [theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies, ← sym_implies, ratio_le_sum_cross, Finset.sum_apply]
    rfl
  · have := hc (n • x)
    rwa [up, level] at this

end matrix_quadratic_forms_2
