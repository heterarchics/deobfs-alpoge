import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.main_implication_framework

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

section Map

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem map_preserves_span_valuation_power_approximation {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S : Set W} {y : W}
    (hy : y ∈ Submodule.span (V.comap (algebraMap F K)) S) : M y ∈ Submodule.span V (M '' S) := by
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => simp
  | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
  | smul c z _ hz =>
    have hc : algebraMap F K c ∈ V := c.2
    have h1 : c • z = (c : F) • z := (algebraMap_smul F c z).symm
    have h2 : algebraMap F K c • M z = (⟨algebraMap F K c, hc⟩ : V) • M z :=
      algebraMap_smul K (⟨algebraMap F K c, hc⟩ : V) (M z)
    rw [h1, hM, h2]
    exact Submodule.smul_mem _ _ hz

theorem semilinear_map_preserves_span_equality {W W' : Type} [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module K W']
    (V : ValuationSubring K) [Module (V.comap (algebraMap F K)) W]
    [IsScalarTower (V.comap (algebraMap F K)) F W] [Module V W'] [IsScalarTower V K W'] (M : W →+ W')
    (hM : ∀ (c : F) y, M (c • y) = algebraMap F K c • M y) {S T : Set W}
    (h : Submodule.span (V.comap (algebraMap F K)) S = Submodule.span (V.comap (algebraMap F K)) T) :
    Submodule.span V (M '' S) = Submodule.span V (M '' T) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact map_preserves_span_valuation_power_approximation V M hM (h ▸ Submodule.subset_span hs)
  · rintro _ ⟨s, hs, rfl⟩
    exact map_preserves_span_valuation_power_approximation V M hM (h.symm ▸ Submodule.subset_span hs)

variable (F K) in
def extend_scalars_rho (ρ : ℕ) : multiplicative_submultiplicative F ρ →+ multiplicative_submultiplicative K ρ where
  toFun g := (fun j => algebraMap F K (g.1 j), algebraMap F K g.2)
  map_zero' := Prod.ext (funext fun j => by simp) (by simp)
  map_add' g g' := Prod.ext (funext fun j => by simp) (by simp)

theorem extend_scalars_rho_is_semiclinear {ρ : ℕ} (c : F) (g : multiplicative_submultiplicative F ρ) : extend_scalars_rho F K ρ (c • g) = algebraMap F K c • extend_scalars_rho F K ρ g :=
  Prod.ext (funext fun j => by simp [extend_scalars_rho, Algebra.smul_def]) (by simp [extend_scalars_rho, Algebra.smul_def])

variable (F K) in
def extend_scalars_pair : F × F →+ K × K :=
  AddMonoidHom.prodMap (algebraMap F K).toAddMonoidHom (algebraMap F K).toAddMonoidHom

theorem extend_scalars_pair_is_semiclinear (c : F) (g : F × F) : extend_scalars_pair F K (c • g) = algebraMap F K c • extend_scalars_pair F K g :=
  Prod.ext (by simp [extend_scalars_pair, Algebra.smul_def]) (by simp [extend_scalars_pair, Algebra.smul_def])

end Map

section extended_structure_prop_extended_scheme_height_properties

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem valuation_sigma_equals_sup {ρ : ℕ} {P Q : Set (Fin ρ → Ω)} {G : Finset (multiplicative_submultiplicative F ρ)} {V : ValuationSubring F} {u x σ : F}
    (h : hyperbolic_graph_data P Q G V u x σ) : V.valuation σ = G.sup fun g => V.valuation g.2 := by
  obtain ⟨p, -, -, w, hs⟩ := h
  let π := LinearMap.snd V (Fin ρ → F) F
  have h1 : ∀ g ∈ G, V.valuation g.2 ≤ V.valuation σ := by
    intro g hg
    have hg' : g ∈ Submodule.span V (G : Set (multiplicative_submultiplicative F ρ)) := Submodule.subset_span hg
    rw [hs] at hg'
    have h2 : π g ∈ (Submodule.span V ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})).map π :=
      Submodule.mem_map_of_mem hg'
    rw [Submodule.map_span] at h2
    have h3 : Submodule.span V (π '' ((fun e => u • up F e) '' P ∪ {(u / x) • up F p, (w, σ)})) ≤
        Submodule.span V ((({σ} : Finset F)) : Set F) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ⟨e, -, rfl⟩ | hz
      · simp [π, up]
      · rcases hz with rfl | rfl
        · simp [π, up]
        · exact Submodule.subset_span (by simp [π])
    have h4 := (mem_valuation_ideal_iff V {σ} g.2).1 (h3 h2)
    simpa using h4
  have h5 : (w, σ) ∈ Submodule.span V (G : Set (multiplicative_submultiplicative F ρ)) := by
    rw [hs]; exact Submodule.subset_span (Or.inr (by simp))
  have reduction_coordinate_height_dichotomy : π (w, σ) ∈ (Submodule.span V (G : Set (multiplicative_submultiplicative F ρ))).map π := Submodule.mem_map_of_mem h5
  rw [Submodule.map_span] at reduction_coordinate_height_dichotomy
  have h7 : π '' (G : Set (multiplicative_submultiplicative F ρ)) = ((G.image Prod.snd : Finset F) : Set F) := by
    simp [π, Finset.coe_image]
  rw [h7] at reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero := (mem_valuation_ideal_iff V (G.image Prod.snd) σ).1 reduction_coordinate_height_dichotomy
  rw [Finset.sup_image] at z_sub_x_ne_zero
  exact le_antisymm z_sub_x_ne_zero (Finset.sup_le h1)

end extended_structure_prop_extended_scheme_height_properties

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.main_implication_framework

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.main_implication_framework

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

section Gen

variable {Ω F K : Type} [Field Ω] [Field F] [Field K] [Algebra F K]

theorem valuation_preserved_under_algebra_map_semilinear_scalar_extension (hG : valuation_divisibility_axioms) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : (fun i : s => g i.1) ≠ 0) {u : F}
    (hu : (V.comap (algebraMap F K)).valuation u = s.sup fun i => (V.comap (algebraMap F K)).valuation (g i)) :
    good_element_structure_derivation_valuation_approximation (mk_word (algebraMap F K ∘ fun i : s => g i.1)) V (algebraMap F K u) := by
  have kernel_nonzero : (algebraMap F K ∘ fun i : s => g i.1) ≠ 0 := by
    intro h; apply hg; funext i; simpa using congrFun h i
  rw [(hG K V).2.2.2 _ _ _ kernel_nonzero]
  obtain ⟨a, -, h1, h2⟩ := comap_valuation_sup_achieved V (algebraMap F K) s g
  rw [(comap_valuation_eq_iff_extended_scheme_cofinal_bounds V (algebraMap F K) u a).1 (hu.trans h1), ← h2, Finset.univ_eq_attach]
  exact (Finset.sup_attach s _).symm

theorem tau_satisfies_divisibility_condition (hG : valuation_divisibility_axioms) [IsAlgClosed K] [Algebra Ω K] (V : ValuationSubring K) (t : Ω) (c : K) :
    good_element_structure_derivation_valuation_approximation (ef K t) V c ↔ V.valuation c = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [ef, (hG K V).2.2.2 _ _ _ (by intro h; simpa using congrFun h 0)]
  simp [Fin.univ_succ]

variable [Algebra Ω F] [Algebra Ω K] [IsScalarTower Ω F K]

theorem extend_scalars_up_commutes {ρ : ℕ} (c : F) (e : Fin ρ → Ω) :
    extend_scalars_rho F K ρ (c • up F e) = algebraMap F K c • up K e := by
  rw [extend_scalars_rho_is_semiclinear]
  congr 1
  exact Prod.ext (funext fun j => by simp [extend_scalars_rho, up, IsScalarTower.algebraMap_apply Ω F K]) (by simp [extend_scalars_rho, up])

theorem coefficient_map_commutes {ρ : ℕ} (κ : Fin ρ → Ω) (g : multiplicative_submultiplicative F ρ) : valuation_subring_ring_hom_quadratic_adjoin_valuation κ (extend_scalars_rho F K ρ g) = extend_scalars_pair F K (valuation_subring_ring_hom_quadratic_adjoin_valuation κ g) :=
  Prod.ext (by simp [valuation_subring_ring_hom_quadratic_adjoin_valuation, extend_scalars_rho, extend_scalars_pair, Algebra.smul_def, map_sum, IsScalarTower.algebraMap_apply Ω F K]) rfl

theorem semilinear_pair_map_compatibility {a a' : F → F} {A A' : K → K}
    (h : ∀ φ, A (algebraMap F K φ) = algebraMap F K (a φ) ∧ A' (algebraMap F K φ) = algebraMap F K (a' φ))
    (s φ : F) : extend_scalars_pair F K (s • ratio_pair a a' φ) = algebraMap F K s • ratio_pair A A' (algebraMap F K φ) :=
  Prod.ext (by simp [extend_scalars_pair, ratio_pair, (h φ).1, Algebra.smul_def]) (by simp [extend_scalars_pair, ratio_pair, (h φ).2, Algebra.smul_def])

end Gen

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.main_implication_framework

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions main_implication_framework
open scoped NNReal Classical Matrix

theorem inter_section_prop_j_h_k : prop_j_h_k := by
  intro k valuation_extension_property_via_adjoin hG h_intro_39 theta_in_nonunits L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hBI A A' n d ν hA hF normalized_cross_term hball
  have : IsAlgClosed K := hx.closed
  obtain ⟨b₀⟩ := k.nonempty_scheme_height_bounds hB
  have h_sieve_bound_2 : ext_is_good E n d := (hF b₀).adm
  obtain ⟨⟨h_last_bound, -⟩, hH⟩ := h_intro_39 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hH n d h_sieve_bound_2
  have hcomap : ∀ (b : ring_hom_data L t) (V : ValuationSubring K), adjoin_simple_condition b.1 V → adjoin_simple_condition b.1 (V.comap (algebraMap F K)) :=
    fun b V hV a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV a ha
  have key : ∀ (b : ring_hom_data L t) (V : ValuationSubring K), adjoin_simple_condition b.1 V → ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧
      good_element_structure_derivation_valuation_approximation (sigma_embedding_s_component K d) V (algebraMap F K u) ∧
      good_element_structure_derivation_valuation_approximation (sigma_embedding_t_component t K E) V (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ∧
      good_element_structure_derivation_valuation_approximation (-sigma_embedding_combined t K E d) V (algebraMap F K x) ∧ algebraMap F K x ∈ V ∧
      hyperbolic_graph_data {v | ν b v ≤ 1} (e_image_finset d) (((g_image_finset d).image (extend_scalars_rho F K ρ) : Finset (multiplicative_submultiplicative K ρ)) : Set (multiplicative_submultiplicative K ρ)) V
        (algebraMap F K u) (algebraMap F K x) (algebraMap F K σ) ∧
      (V.comap (algebraMap F K)).valuation σ = sign_of_bool d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation u = value_group_s d (V.comap (algebraMap F K)) ∧
      (V.comap (algebraMap F K)).valuation σ ^ 3 * level_weight t E (V.comap (algebraMap F K)) =
        (V.comap (algebraMap F K)).valuation (x * u) ^ 3 * E.l.sup (V.comap (algebraMap F K)).valuation := by
    intro b V hV
    obtain ⟨u, x, σ, hu, hx0, hσ, transcendence_basis_implies_intermediate_field_generation, hxV, h_approx_cond_2, heq⟩ := (hF b).submodule_family_from_aux _ (hcomap b V hV)
    obtain ⟨-, hgen, house_pow_le_pow_house, -⟩ := hG K V
    have hlast := valuation_sigma_equals_sup h_approx_cond_2
    rw [g_image_finset, Finset.sup_image] at hlast
    have diff_times_count : good_element_structure_derivation_valuation_approximation (sigma_embedding_s_component K d) V (algebraMap F K u) := valuation_preserved_under_algebra_map_semilinear_scalar_extension hG V d (fun i => i.s) hs0 transcendence_basis_implies_intermediate_field_generation
    have shift_preserves_span_pair : good_element_structure_derivation_valuation_approximation (mk_word (algebraMap F K ∘ fun i : d => i.1.g.2)) V (algebraMap F K σ) :=
      valuation_preserved_under_algebra_map_semilinear_scalar_extension hG V d (fun i => i.g.2) hg0 hlast
    obtain ⟨a, -, imaginary_part_inequality, -⟩ := comap_valuation_sup_achieved V (algebraMap F K) E.l fun q => q
    have product_gaussian_measure : good_element_structure_derivation_valuation_approximation (mk_word (algebraMap F K ∘ fun q : E.l => q.1)) V (algebraMap F K a) :=
      valuation_preserved_under_algebra_map_semilinear_scalar_extension hG V E.l (fun q => q) h_last_bound imaginary_part_inequality.symm
    have h_norm_sq_nonneg : algebraMap Ω F t ∈ V.comap (algebraMap F K) ↔ algebraMap Ω K t ∈ V := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    let τ : F := if algebraMap Ω F t ∈ V.comap (algebraMap F K) then 1 else algebraMap Ω F t
    have g_nonzero_tau : τ ≠ 0 := by
      simp only [τ]
      split_ifs with h
      · exact one_ne_zero
      · exact fun h0 => h (h0 ▸ (V.comap (algebraMap F K)).zero_mem)
    have hτ' : (V.comap (algebraMap F K)).valuation τ =
        max 1 ((V.comap (algebraMap F K)).valuation (algebraMap Ω F t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, max_eq_left (((V.comap (algebraMap F K)).valuation_le_one_iff _).2 h)]
      · exact (max_eq_right (le_of_lt (not_le.1 (mt ((V.comap (algebraMap F K)).valuation_le_one_iff _).1 h)))).symm
    have hτ : V.valuation (algebraMap F K τ) = max 1 (V.valuation (algebraMap Ω K t)) := by
      simp only [τ]
      split_ifs with h
      · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 (h_norm_sq_nonneg.1 h))]
      · rw [← IsScalarTower.algebraMap_apply]
        exact (max_eq_right (le_of_lt (not_le.1 (mt (V.valuation_le_one_iff _).1 (mt h_norm_sq_nonneg.2 h))))).symm
    have seq_q_param_toM : good_element_structure_derivation_valuation_approximation (ef K t) V (algebraMap F K τ) := (tau_satisfies_divisibility_condition hG V t _).2 hτ
    have h_const_apply : level_weight t E (V.comap (algebraMap F K)) = (V.comap (algebraMap F K)).valuation τ ^ E.k := by
      rw [hτ']; rfl
    have heq' : (V.comap (algebraMap F K)).valuation (σ ^ 3 * τ ^ E.k) =
        (V.comap (algebraMap F K)).valuation ((x * u) ^ 3 * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, ← h_const_apply, ← imaginary_part_inequality]
      exact heq
    have h_nullstellensatz_eq := (comap_valuation_eq_iff_extended_scheme_cofinal_bounds V (algebraMap F K) _ _).1 heq'
    simp only [map_mul, map_pow] at h_nullstellensatz_eq
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hfσ : algebraMap F K σ ≠ 0 := (map_ne_zero _).2 hσ
    have hfτ : algebraMap F K τ ≠ 0 := (map_ne_zero _).2 g_nonzero_tau
    have g1 : good_element_structure_derivation_valuation_approximation (mk_word (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • ef K t) V
        (algebraMap F K a / algebraMap F K τ ^ E.k) := ((hgen _ _ product_gaussian_measure).2.2.2 _ _ ((house_pow_le_pow_house _ _ E.k).1 seq_q_param_toM)).2
    have g2 : good_element_structure_derivation_valuation_approximation (mk_word (algebraMap F K ∘ fun q : E.l => q.1) - (E.k : ℚ) • ef K t) V
        ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      refine ((hgen _ _ g1).2.2.1 _).2 ?_
      rw [map_pow, map_div₀, map_div₀, map_mul, map_pow, div_pow,
        div_eq_div_iff (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 hfu) ((map_ne_zero _).2 hfx)))
          (pow_ne_zero _ ((map_ne_zero _).2 hfτ)), h_nullstellensatz_eq, mul_pow, mul_pow]
      ac_rfl
    have galois_factor_multiplicative : good_element_structure_derivation_valuation_approximation (((3 : ℕ) : ℚ) • sigma_embedding_t_component t K E) V ((algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) ^ 3) := by
      rw [sigma_embedding_t_component, smul_smul]
      norm_num
      exact g2
    have defect_function := (house_pow_le_pow_house _ _ 3).2 (by norm_num) galois_factor_multiplicative
    have analytic_zeta_polynomial_dependence_result := ((hgen _ _ diff_times_count).2.2.2 _ _ defect_function).1
    have integer_null_vector_existence_result : good_element_structure_derivation_valuation_approximation (sigma_embedding_combined t K E d) V _ := ((hgen _ _ analytic_zeta_polynomial_dependence_result).2.2.2 _ _ shift_preserves_span_pair).2
    have auxiliary_lie_divisor_coefficient_bound := (hgen _ _ integer_null_vector_existence_result).2.1
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) / algebraMap F K σ =
        (algebraMap F K x)⁻¹ := by
      field_simp
    rw [hθ, inv_inv] at auxiliary_lie_divisor_coefficient_bound
    refine ⟨u, x, σ, hu, hx0, hσ, diff_times_count, defect_function, auxiliary_lie_divisor_coefficient_bound, hxV, ?_, hlast.trans rfl, transcendence_basis_implies_intermediate_field_generation, heq⟩
    obtain ⟨p, hp, hp₀, w, hs⟩ := h_approx_cond_2
    have ramsey_ball_eq : bounded_degree_set b.1 d = {v | ν b v ≤ 1} := Set.ext fun v => (hball b v).symm
    refine ⟨p, ramsey_ball_eq ▸ hp, hp₀, fun j => algebraMap F K (w j), ?_⟩
    have h := semilinear_map_preserves_span_equality V (extend_scalars_rho F K ρ) extend_scalars_rho_is_semiclinear hs
    rw [Finset.coe_image, h, Set.image_union, Set.image_image, Set.image_insert_eq, Set.image_singleton, ramsey_ball_eq]
    simp only [extend_scalars_up_commutes, map_div₀]
    rfl
  refine ⟨⟨1, one_ne_zero, fun V hV u' hu' => ?_⟩, (g_image_finset d).image (extend_scalars_rho F K ρ), ⟨normalized_cross_term, ?_, ?_, ?_⟩⟩
  ·
    obtain ⟨b, hb⟩ := (valuation_extension_property_via_adjoin.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, -, -, monomial_basis_function, hxV, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have main_hypotheses_implication_lie_lattice_entry_bounds := (hgen _ _ monomial_basis_function).2.1
    rw [neg_neg] at main_hypotheses_implication_lie_lattice_entry_bounds
    have frame_derivative_formula := ((hgen _ _ main_hypotheses_implication_lie_lattice_entry_bounds).2.2.1 u').1 hu'
    rw [← V.valuation_le_one_iff, map_div₀, map_one, frame_derivative_formula, map_inv₀, one_div, inv_inv]
    exact (V.valuation_le_one_iff _).2 hxV
  · intro b V hV
    obtain ⟨u, x, σ, hu, hx0, -, diff_times_count, defect_function, monomial_basis_function, hxV, h_approx_cond_2, -⟩ := key b V hV
    refine ⟨_, _, _, diff_times_count, defect_function, monomial_basis_function, hxV, ?_⟩
    have hfu : algebraMap F K u ≠ 0 := (map_ne_zero _).2 hu
    have hfx : algebraMap F K x ≠ 0 := (map_ne_zero _).2 hx0
    have hθ : algebraMap F K u * (algebraMap F K σ / (algebraMap F K u * algebraMap F K x)) * algebraMap F K x =
        algebraMap F K σ := by
      field_simp
    rw [hθ]
    exact h_approx_cond_2
  · refine nonempty_prop_monotone (theta_in_nonunits L Ω F t hB hg ρ r E η ξ hE n d h_sieve_bound_2) fun b hb V hV => ?_
    obtain ⟨h_comap_exists, comap_membership, hpe⟩ := hb.2.2.2.2 _ (hcomap b V hV)
    obtain ⟨u, x, σ, -, -, -, -, -, monomial_basis_function, -, -, hsg, transcendence_basis_implies_intermediate_field_generation, heq⟩ := key b V hV
    have h_comap_ne_zero : level_weight t E (V.comap (algebraMap F K)) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have morphism_evaluation_at_points : sign_of_bool d (V.comap (algebraMap F K)) ^ 3 * level_weight t E (V.comap (algebraMap F K)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ comap_membership) h_comap_ne_zero
    rw [hsg, map_mul, mul_pow, transcendence_basis_implies_intermediate_field_generation, mul_assoc, ← hpe] at heq
    have h3 : (V.comap (algebraMap F K)).valuation (x ^ 3) = (V.comap (algebraMap F K)).valuation 1 := by
      rw [map_pow, map_one]
      exact mul_right_cancel₀ morphism_evaluation_at_points (heq.symm.trans (one_mul _).symm)
    have h_scaled_height := (comap_valuation_eq_iff_extended_scheme_cofinal_bounds V (algebraMap F K) _ _).1 h3
    rw [map_pow, map_one, map_pow] at h_scaled_height
    obtain ⟨-, hgen, house_pow_le_pow_house, -⟩ := hG K V
    have main_hypotheses_implication_lie_lattice_entry_bounds := (hgen _ _ monomial_basis_function).2.1
    rw [neg_neg] at main_hypotheses_implication_lie_lattice_entry_bounds
    have secondary_hypotheses_implication : good_element_structure_derivation_valuation_approximation (((3 : ℕ) : ℚ) • sigma_embedding_combined t K E d) V (1 ^ 3) := by
      refine ((hgen _ _ ((house_pow_le_pow_house _ _ 3).1 main_hypotheses_implication_lie_lattice_entry_bounds)).2.2.1 _).2 ?_
      rw [one_pow, map_one, map_pow, map_inv₀, inv_pow, h_scaled_height, map_one, inv_one]
    exact (house_pow_le_pow_house _ _ 3).2 (by norm_num) secondary_hypotheses_implication
  · refine ⟨(d.image ExtData.φ).image (algebraMap F K), fun V hV u' hu' g hg => ?_⟩
    obtain ⟨b, hb⟩ := (valuation_extension_property_via_adjoin.under L Ω t hB K V).1.1 hV
    obtain ⟨u, x, σ, -, -, -, diff_times_count, -, -, -, -, -, transcendence_basis_implies_intermediate_field_generation, -⟩ := key b V hb
    obtain ⟨-, hgen, -, -⟩ := hG K V
    have hu0 := (hgen _ _ hu').1
    have frame_derivative_formula := ((hgen _ _ diff_times_count).2.2.1 u').1 hu'
    obtain ⟨g_at_base, hg0, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg0
    have nonvanishing_log_representation := (hF b).log _ (hcomap b V hb) i hi
    have hm := map_preserves_span_valuation_power_approximation V (extend_scalars_pair F K) extend_scalars_pair_is_semiclinear nonvanishing_log_representation
    rw [coefficient_map_commutes]
    refine Submodule.span_le.2 ?_ hm
    rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
    rw [semilinear_pair_map_compatibility hA]
    have hle : V.valuation (algebraMap F K i'.s) ≤ V.valuation u' := by
      rw [frame_derivative_formula]
      refine (comap_valuation_le_iff_extended_scheme_cofinal_bounds V (algebraMap F K) _ _).1 ?_
      rw [transcendence_basis_implies_intermediate_field_generation]
      exact Finset.le_sup (f := fun i => (V.comap (algebraMap F K)).valuation i.s) hi'
    have hmem : algebraMap F K i'.s / u' ∈ V := (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu0).1 hle
    have he : algebraMap F K i'.s • ratio_pair A A' (algebraMap F K i''.φ) =
        (algebraMap F K i'.s / u') • (u' • ratio_pair A A' (algebraMap F K i''.φ)) := by
      rw [smul_smul, div_mul_cancel₀ _ hu0]
    rw [he]
    exact valuation_ring_smul_mem hmem (Submodule.subset_span ⟨_, Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi'')), rfl⟩)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
