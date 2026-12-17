module
public import Proofs.ideal_sheaf_height_bounds
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace IsDedekindDomain
  bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace eight_hypothesis_chain_to_conclusion

variable {k : Type} [Field k] [NumberField k]

private def specialized_aeval (V : V_structure k) (b : Fin (V.M + 1))
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : V.K :=
  aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

omit [NumberField k] in
private theorem homogeneous_aeval_div_by_power {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) {d : ℕ} (hG : G.IsHomogeneous d) (y : Fin n → K) (c : K) :
    aeval (fun i => y i / c) (G.map (algebraMap (𝓞 k) k)) =
      aeval y (G.map (algebraMap (𝓞 k) k)) / c ^ d := by
  classical
  simp only [aeval_def, eval₂_map]
  rw [eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have total_coeff_degree : ∑ i, α i = d := by
    have h := hG (mem_support_iff.1 hα)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]

omit [NumberField k] in
private theorem rescaled_eval_satisfies_condition (V : V_structure k) {x : V.X} {b : Fin (V.M + 1)}
    (hx : x ∈ (V.base_change_index b).1) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    formally_rational_at_point x (specialized_aeval V b g) := by
  refine (V.formal_rationality_iff b _).2 ?_ x hx
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

omit [NumberField k] in
private theorem eval_point_commutes_with_aeval (V : V_structure k) {F : Type} [Field F] [Algebra k F]
    (P : (vector_space_to_module V).pointed_stalk_hom F) {n : ℕ} (t : Fin n → V.K) (ht : ∀ i, formally_rational_at_point P.pt (t i))
    (p : MvPolynomial (Fin n) k) :
    formally_rational_at_point P.pt (aeval t p) ∧ P.gen_element_of_index_schanuel_main_existence (aeval t p) = aeval (fun i => P.gen_element_of_index_schanuel_main_existence (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨valuation_on_constants (V := vector_space_to_module V) P.pt a, P.evaluation_on_constants a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨(stalk_image_subring P.pt).add_mem hp.1 hq.1, by rw [P.derivation_map_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨(stalk_image_subring P.pt).mul_mem hp.1 (ht i), by rw [P.evaluation_multiplicative_quadratic_form_evaluation_properties hp.1 (ht i), hp.2]⟩

omit [NumberField k] in
private theorem dehomogenize_eval_eq_aeval_coord_ratio (V : V_structure k) {F : Type} [Field F] [Algebra k F]
    (P : (vector_space_to_module V).pointed_stalk_hom F) {b : Fin (V.M + 1)} (hP : P.pt ∈ (V.base_change_index b).1)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    P.gen_element_of_index_schanuel_main_existence (specialized_aeval V b g) =
      aeval (fun i => P.gen_element_of_index_schanuel_main_existence (V.coord i / V.coord b)) (g.map (algebraMap (𝓞 k) k)) :=
  (eval_point_commutes_with_aeval V P _ (fun i => (V.mem_local_ring_iff_aeval b P.pt).1 hP i) _).2

omit [NumberField k] in
private theorem exists_nontrivial_closed_contained_in_affine_chart (V : V_structure k) (b : Fin (V.M + 1)) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x, x ∉ Z → x ∈ (V.base_change_index b).1 := by
  refine ⟨⟨((V.base_change_index b).1 : Set V.X)ᶜ, (V.base_change_index b).1.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ (V.base_change_index b).1 :=
      (V.mem_local_ring_iff_aeval b _).2 fun i => generic_point_defined_everywhere _
    have : genericPoint V.X ∈ (⊤ : Closeds V.X) := trivial
    rw [← h] at this
    exact this hη
  · exact fun x hx => by_contra fun h => hx h

private theorem bounded_basis_existence (V : V_structure k) (D : V.X.IdealSheafData) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (V.M + 1)) (𝓞 k)), (∀ i, V.ideal_sheaf_polynomial_vanishing D (g i)) ∧
      ∀ G, V.ideal_sheaf_polynomial_vanishing D G → G ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hsS, h_deformation⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {G : MvPolynomial (Fin (V.M + 1)) (𝓞 k) | V.ideal_sheaf_polynomial_vanishing D G}).1
      (IsNoetherian.noetherian (Ideal.span {G | V.ideal_sheaf_polynomial_vanishing D G}))
  refine ⟨s.card, fun i => (s.equivFin.symm i : MvPolynomial _ _),
    fun i => hsS (s.equivFin.symm i).2, fun G hG => ?_⟩
  have hrange : Set.range (fun i => (s.equivFin.symm i : MvPolynomial (Fin (V.M + 1)) (𝓞 k))) =
      (s : Set _) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hmem : G ∈ Ideal.span {G | V.ideal_sheaf_polynomial_vanishing D G} := Ideal.subset_span hG
  rw [hrange]
  change G ∈ Submodule.span _ _ at hmem
  rw [h_deformation] at hmem
  exact hmem

omit [NumberField k] in
private theorem aeval_le_one_of_le_one {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F) (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (c : MvPolynomial (Fin n) (𝓞 k)) :
    w.valuation F (aeval z (c.map (algebraMap (𝓞 k) k))) ≤ 1 := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact w.valuation_le_one (K := F) ⟨algebraMap k F a, IsIntegral.algebraMap a.2⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz j)

omit [NumberField k] in
private theorem valuation_aeval_ideal_element_lt_one {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) (𝓞 k)) (G : MvPolynomial (Fin n) (𝓞 k))
    (hG : G ∈ Ideal.span (Set.range g)) (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F)
    (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (hg : ∀ i, w.valuation F (aeval z ((g i).map (algebraMap (𝓞 k) k))) < 1) :
    w.valuation F (aeval z (G.map (algebraMap (𝓞 k) k))) < 1 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (aeval_le_one_of_le_one w z hz c)) hx

omit [NumberField k] in
private theorem finite_height_one_where_homogeneous_nonvanishing {F : Type} [Field F] [NumberField F] [Algebra k F] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) (e : ℕ) (hG : G.IsHomogeneous e) (y : Fin n → F)
    (hy : aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) :
    {w : HeightOneSpectrum (𝓞 F) | ∃ b, y b ≠ 0 ∧
      (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
      w.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1}.Finite := by
  set conjunction_prop_special_vectors_and_weights := aeval y (G.map (algebraMap (𝓞 k) k)) with h_g_exists_2
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) conjunction_prop_special_vectors_and_weights⁻¹).union
    (Set.finite_iUnion fun i => HeightOneSpectrum.Support.finite (𝓞 F) (y i))).subset ?_
  rintro w ⟨b, hb, -, hlt⟩
  by_contra hw
  simp only [Set.mem_union, Set.mem_iUnion, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at hw
  obtain ⟨h1, h2⟩ := hw
  rw [homogeneous_aeval_div_by_power G hG y (y b), ← h_g_exists_2, map_div₀, map_pow] at hlt
  have aeval_wronskian_ne_zero : 1 ≤ w.valuation F conjunction_prop_special_vectors_and_weights := by
    rw [map_inv₀] at h1
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).1 h1
  have hyb : w.valuation F (y b) ^ e ≤ 1 := pow_le_one' (h2 b) e
  have hpos : w.valuation F (y b) ^ e ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have : w.valuation F conjunction_prop_special_vectors_and_weights ≤ w.valuation F conjunction_prop_special_vectors_and_weights / w.valuation F (y b) ^ e := by
    rw [le_div_iff₀ (zero_lt_iff.2 hpos)]
    exact mul_le_of_le_one_right' hyb
  exact absurd (aeval_wronskian_ne_zero.trans this) (not_le.2 hlt)

private theorem finite_place_norm_ordering_via_valuation {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (x y : F) :
    theory_with_continuous_lub.norm (.inr w) x ≤ theory_with_continuous_lub.norm (.inr w) y ↔
      w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  change w x ≤ w y ↔ _
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

omit [NumberField k] in
private theorem outside_refinement_implies_outside_support (V : V_structure k) {D : V.X.IdealSheafData}
    {D' : (vector_space_to_module V).divisor_data} (hD : is_regular_embedding D) (h_k_g_snd : ideal_sheaf_divisibility_condition D' D) {x : V.X}
    (hx : x ∉ D'.singular_locus) : x ∉ D.support := by
  intro hxD
  obtain ⟨-, U, hxU, n, f, J, -, h_decomposition_3⟩ := hD x
  have hu := h_k_g_snd U (∏ i ∈ J, f i) x hxU h_decomposition_3
  have hx' : regular_and_invertible (V := vector_space_to_module V) x (D'.eqn x) := by
    simpa [divisor_data.singular_locus] using hx
  have hunit : regular_and_invertible (V := vector_space_to_module V) x
      (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU (∏ i ∈ J, f i))) := by
    have := hu.mul hx'
    rwa [div_mul_cancel₀ _ (divisor_data.divisor_eqn_nonzero _ _)] at this
  rw [is_unit_iff_val_eq_zero] at hunit
  rw [D.mem_support_iff_of_mem hxU] at hxD
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 hxD _ (h_decomposition_3 ▸ Ideal.mem_span_singleton_self _)
    ((Scheme.mem_basicOpen _ _ x hxU).2 hunit)

private theorem exists_power_dehomog_divides_eqn (V : V_structure k) {D : V.X.IdealSheafData}
    {D' : (vector_space_to_module V).divisor_data} (hD : is_regular_embedding D) (h_k_g_snd : ideal_sheaf_divisibility_condition D' D)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (boolean_component_weight : V.ideal_sheaf_polynomial_vanishing D g) (x : V.X)
    (b : Fin (V.M + 1)) (hx : x ∈ (V.base_change_index b).1) :
    ∃ e : ℕ, formally_rational_at_point x (specialized_aeval V b g ^ e / D'.eqn x) := by
  classical
  obtain ⟨-, U, hxU, n, f, J, -, h_decomposition_3⟩ := hD x
  obtain ⟨s, quadratic_form_bound_by_rank, hxs⟩ := U.2.exists_basicOpen_le (V := (V.base_change_index b).1) ⟨x, hx⟩ hxU
  set U' : V.X.affineOpens := V.X.affineBasicOpen s with hU'
  have u_prime_exists : U' ≤ U := V.X.affineBasicOpen_le s
  set h' : Γ(V.X, U'.1) :=
    (V.X.presheaf.map (CategoryTheory.homOfLE u_prime_exists).op).hom (∏ i ∈ J, f i) with hh'
  have h_ideal_vanishes : D.ideal U' = Ideal.span {h'} := by
    rw [← D.map_ideal u_prime_exists, h_decomposition_3, Ideal.map_span, Set.image_singleton]
  have h_x_in_u : x ∈ U'.1 := hxs
  have subset_tequichmuller : ∀ z ∈ U'.1, z ∈ (V.base_change_index b).1 := fun z hz => quadratic_form_bound_by_rank hz
  have : Nonempty U'.1 := ⟨⟨x, h_x_in_u⟩⟩
  obtain ⟨sq, hsq⟩ := (range_membership_iff_pointwise_condition U'.2 (specialized_aeval V b g)).2
    fun z hz => rescaled_eval_satisfies_condition V (subset_tequichmuller z hz) g
  have delta_bound_hypothesis : sq ∈ (Ideal.span {h'}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    let P : PrimeSpectrum Γ(V.X, U'.1) := ⟨p, hpp⟩
    have hz : U'.2.fromSpec P ∈ U'.1 := affine_open_from_spec_mem U'.2 P
    have h_fixed_point : U'.2.fromSpec P ∈ D.support := by
      rw [D.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
      intro a ha hza
      rw [h_ideal_vanishes] at ha
      have h1 : P ∈ U'.2.fromSpec ⁻¹ᵁ V.X.basicOpen a := hza
      rw [U'.2.fromSpec_preimage_basicOpen] at h1
      exact h1 (hp ha)
    obtain ⟨c, hc, cq_ne_zero⟩ := boolean_component_weight.2 _ h_fixed_point b (subset_tequichmuller _ hz)
    let _ : Algebra Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) :=
      TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨U'.2.fromSpec P, hz⟩
    have : IsLocalization.AtPrime (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal :=
      U'.2.isLocalization_stalk' P hz
    have germ_eq_f : algebraMap Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) sq = c := by
      apply stalk_to_function_field_injective_valuation_wronskian_derivation_main (U'.2.fromSpec P)
      refine ((Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hz sq).trans hsq).trans ?_
      exact cq_ne_zero.symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal sq).1 (germ_eq_f ▸ hc)
  obtain ⟨e, he⟩ := delta_bound_hypothesis
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨e, ?_⟩
  have h_eval_inf := h_k_g_snd U' h' x h_x_in_u h_ideal_vanishes
  have hg : algebraMap _ V.K (V.X.presheaf.germ U'.1 x h_x_in_u h') =
      V.X.germToFunctionField U'.1 h' :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_x_in_u h'
  have hq : specialized_aeval V b g ^ e =
      V.X.germToFunctionField U'.1 a * V.X.germToFunctionField U'.1 h' := by
    rw [← hsq, ← map_pow, ← ha, map_mul]
  rw [hq, mul_div_assoc, ← hg]
  exact (stalk_image_subring x).mul_mem ⟨V.X.presheaf.germ U'.1 x h_x_in_u a,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) h_x_in_u a⟩ h_eval_inf.2.1

private theorem homogeneous_dehomog_ratio_is_unit (V : V_structure k) {A : (vector_space_to_module V).divisor_data}
    (hA : coordinate_ratio_condition_valuation_wronskian_derivation_main V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) {x : V.X} {b : Fin (V.M + 1)} (hx : x ∈ (V.base_change_index b).1) :
    ∃ u : V.K, formally_rational_at_point x u ∧ specialized_aeval V 0 g * A.eqn x ^ d = specialized_aeval V b g * u ^ d := by
  have h0 : V.coord 0 ≠ 0 := V.elem_map_nonzero 0
  have hb : V.coord b ≠ 0 := V.elem_map_nonzero b
  have hAx : A.eqn x ≠ 0 := A.divisor_eqn_nonzero x
  have hu := hA b x hx
  refine ⟨A.eqn x / (V.coord 0 / V.coord b), ?_, ?_⟩
  · simpa [inv_div] using hu.2.2
  · have key : specialized_aeval V b g = specialized_aeval V 0 g / (V.coord b / V.coord 0) ^ d := by
      rw [specialized_aeval, specialized_aeval, ← homogeneous_aeval_div_by_power g hg _ _]
      simp only [div_div_div_cancel_right₀ h0]
    rw [key]
    field_simp
    ring

private theorem vanishing_power_step_up (V : V_structure k)
    {D' A : (vector_space_to_module V).divisor_data} (hA : coordinate_ratio_condition_valuation_wronskian_derivation_main V A)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ} (hg : g.IsHomogeneous d) (e : ℕ) (x : V.X)
    (h : formally_rational_at_point x (specialized_aeval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    formally_rational_at_point x
      (specialized_aeval V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.teichmuller_cover x
  obtain ⟨u, hu, h_eventually_nhds⟩ := homogeneous_dehomog_ratio_is_unit V hA g hg hb
  have hreg : formally_rational_at_point x (specialized_aeval V 0 g * A.eqn x ^ d) := by
    rw [h_eventually_nhds]
    exact (stalk_image_subring x).mul_mem (rescaled_eval_satisfies_condition V hb g) ((stalk_image_subring x).pow_mem hu d)
  have : specialized_aeval V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ)) =
      specialized_aeval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (specialized_aeval V 0 g * A.eqn x ^ d) := by
    simp only [zpow_natCast, add_mul, one_mul, pow_add, pow_one]
    ring
  rw [this]
  exact (stalk_image_subring x).mul_mem h hreg

private theorem exists_vanishing_power_for_sheaf_element (V : V_structure k) {D : V.X.IdealSheafData}
    {D' A : (vector_space_to_module V).divisor_data} (hD : is_regular_embedding D) (h_k_g_snd : ideal_sheaf_divisibility_condition D' D)
    (hA : coordinate_ratio_condition_valuation_wronskian_derivation_main V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (boolean_component_weight : V.ideal_sheaf_polynomial_vanishing D g) (x : V.X) :
    ∃ e : ℕ, formally_rational_at_point x
      (specialized_aeval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.teichmuller_cover x
  obtain ⟨e, he⟩ := exists_power_dehomog_divides_eqn V hD h_k_g_snd g boolean_component_weight x b hb
  obtain ⟨u, hu, h_eventually_nhds⟩ := homogeneous_dehomog_ratio_is_unit V hA g hg hb
  refine ⟨e, ?_⟩
  have : specialized_aeval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) =
      specialized_aeval V b g ^ e / D'.eqn x * (u ^ d) ^ e := by
    rw [zpow_natCast, zpow_neg_one, pow_mul']
    have : specialized_aeval V 0 g ^ e * ((D'.eqn x)⁻¹ * (A.eqn x ^ d) ^ e) =
        (specialized_aeval V 0 g * A.eqn x ^ d) ^ e * (D'.eqn x)⁻¹ := by ring
    rw [this, h_eventually_nhds]
    ring
  rw [this]
  exact (stalk_image_subring x).mul_mem he ((stalk_image_subring x).pow_mem ((stalk_image_subring x).pow_mem hu d) e)

omit [NumberField k] in
private theorem vanishing_extends_to_open_neighborhood (V : V_structure k)
    {D' A : (vector_space_to_module V).divisor_data} (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (d e : ℕ) (x : V.X)
    (h : formally_rational_at_point x (specialized_aeval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U,
      formally_rational_at_point y (specialized_aeval V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨U₁, hx₁, h₁⟩ := definedness_locally_persistent h
  obtain ⟨U₂, hx₂, h₂⟩ := D'.locally x
  obtain ⟨U₃, hx₃, h₃⟩ := A.locally x
  refine ⟨U₁ ⊓ U₂ ⊓ U₃, ⟨⟨hx₁, hx₂⟩, hx₃⟩, fun y hy => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, common_multiple⟩ := hy
  obtain ⟨rep_zero_witness, h_d_eq_eval, hAx, is_integral_y⟩ : D'.eqn x ≠ 0 ∧ D'.eqn y ≠ 0 ∧ A.eqn x ≠ 0 ∧ A.eqn y ≠ 0 :=
    ⟨D'.divisor_eqn_nonzero x, D'.divisor_eqn_nonzero y, A.divisor_eqn_nonzero x, A.divisor_eqn_nonzero y⟩
  have : specialized_aeval V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)) =
      specialized_aeval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (D'.eqn x / D'.eqn y) * ((A.eqn x / A.eqn y)⁻¹) ^ (e * d) := by
    rw [zpow_natCast, zpow_natCast, zpow_neg_one, zpow_neg_one, inv_div]
    have hn : A.eqn x ^ (e * d) ≠ 0 := pow_ne_zero _ hAx
    rw [div_pow]
    field_simp
  rw [this]
  exact (stalk_image_subring y).mul_mem ((stalk_image_subring y).mul_mem (h₁ y hy₁) (h₂ y hy₂).2.1)
    ((stalk_image_subring y).pow_mem (h₃ y common_multiple).2.2 _)

private theorem uniform_vanishing_power_exists (V : V_structure k) {D : V.X.IdealSheafData}
    {D' A : (vector_space_to_module V).divisor_data} (hD : is_regular_embedding D) (h_k_g_snd : ideal_sheaf_divisibility_condition D' D)
    (hA : coordinate_ratio_condition_valuation_wronskian_derivation_main V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (boolean_component_weight : V.ideal_sheaf_polynomial_vanishing D g) :
    ∃ e : ℕ, ∀ x, formally_rational_at_point x
      (specialized_aeval V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  let R : ℕ → V.X → Prop := fun e y =>
    formally_rational_at_point y (specialized_aeval V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)))
  let O : ℕ → Set V.X := fun e => {y | ∃ U : V.X.Opens, y ∈ U ∧ ∀ z ∈ U, R e z}
  have hO : ∀ e, IsOpen (O e) := fun e => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨U, hy, hU⟩ => ⟨U, fun z hz => ⟨U, hz, hU⟩, U.2, hy⟩
  have hmono : Monotone O := by
    refine monotone_nat_of_le_succ fun e y ⟨U, hy, hU⟩ => ⟨U, hy, fun z hz => ?_⟩
    exact vanishing_power_step_up V (D' := D') hA g hg e z (hU z hz)
  have hcover : (Set.univ : Set V.X) ⊆ ⋃ e, O e := fun x _ => by
    obtain ⟨e, he⟩ := exists_vanishing_power_for_sheaf_element V hD h_k_g_snd hA g hg boolean_component_weight x
    obtain ⟨U, hx, hU⟩ := vanishing_extends_to_open_neighborhood V (D' := D') (A := A) g d e x he
    exact Set.mem_iUnion.2 ⟨e, U, hx, hU⟩
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨e, he⟩ := isCompact_univ.elim_directed_cover O hO hcover hmono.directed_le
  exact ⟨e, fun x => (he (Set.mem_univ x)).elim fun U ⟨hx, hU⟩ => hU x hx⟩

end eight_hypothesis_chain_to_conclusion

open eight_hypothesis_chain_to_conclusion in
theorem hypothesis_chain_eight_main : eight_hypothesis_chain_to_conclusion := by
  intro hPL h_param_11 h_w_le_lift sum_nonneg_2 hSB hHG h_remaining_12 k _ _ V D D' l hD h_k_g_snd hl
  classical
  obtain ⟨A, hA, -⟩ := sum_nonneg_2 k V
  obtain ⟨lambda_slope, inverse_in_a_prime⟩ := h_w_le_lift k (vector_space_to_module V) A
  obtain ⟨r, g, coeff_eval_eq, h_deformation⟩ := bounded_basis_existence V D
  choose d hd using fun i => (coeff_eval_eq i).1
  choose e he using fun i => uniform_vanishing_power_exists V hD h_k_g_snd hA (g i) (hd i) (coeff_eval_eq i)
  obtain ⟨polynomial_closure, hZc, h_nontrivial_closed⟩ := exists_nontrivial_closed_contained_in_affine_chart V 0
  have cone_witt_cond : ∀ i, ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F]
      [Algebra k F] (P : (vector_space_to_module V).pointed_stalk_hom F) (w : theory_with_continuous_lub F), P.pt ∉ Z → specialized_aeval V 0 (g i) ≠ 0 →
        Real.log (w.norm (P.gen_element_of_index_schanuel_main_existence (specialized_aeval V 0 (g i) ^ e i))) ≤
          -l F P w + ((e i * d i : ℕ) : ℝ) * lambda_slope F P w + Real.log (w.bound N) := by
    intro i
    by_cases h0 : specialized_aeval V 0 (g i) = 0
    · exact ⟨polynomial_closure, 1, hZc, fun F _ _ _ P w _ h => absurd h0 h⟩
    obtain ⟨Z, N, morphism_evaluation_at_points, hb⟩ := hSB k (vector_space_to_module V) (Fin 2) ![D', A] ![l, lambda_slope]
      ![-1, ((e i * d i : ℕ) : ℤ)] (specialized_aeval V 0 (g i) ^ e i)
      (by intro j; fin_cases j <;> simpa) (pow_ne_zero _ h0)
      (by intro x; simpa [Fin.prod_univ_two] using he i x)
    refine ⟨Z, N, morphism_evaluation_at_points, fun F _ _ _ P w hP _ => ?_⟩
    have := hb F P w hP
    simpa [Fin.sum_univ_two] using this
  choose definable_by_bounded_degree_polynomials galois_height_and_weighted_combinations h_coeff_bounded_3 h_family_bound using cone_witt_cond
  have h_a_2 : ∀ x b, x ∈ (V.base_change_index b).1 → ∃ u : V.K, regular_and_invertible (V := vector_space_to_module V) x u ∧
      A.eqn x = V.coord 0 / V.coord b * u := by
    intro x b hx
    have h := hA b x hx
    refine ⟨(V.coord 0 / V.coord b / A.eqn x)⁻¹, h.mem_inv_x, ?_⟩
    have h1 : V.coord 0 / V.coord b ≠ 0 := div_ne_zero (V.elem_map_nonzero 0) (V.elem_map_nonzero b)
    rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1]
  obtain ⟨integer_monoid_algebra, approximation_height_bounds, CA, center_support_prop, hgen⟩ := hHG k (vector_space_to_module V) A lambda_slope (V.M + 1)
    (fun j => V.coord j / V.coord 0) inverse_in_a_prime
    (by
      intro j x
      obtain ⟨b, hb⟩ := V.teichmuller_cover x
      obtain ⟨u, hu, h_tendsto_sum⟩ := h_a_2 x b hb
      have : V.coord j / V.coord 0 * A.eqn x ^ 1 = V.coord j / V.coord b * u := by
        rw [pow_one, h_tendsto_sum]
        field_simp [V.elem_map_nonzero 0, V.elem_map_nonzero b]
      change formally_rational_at_point x (V.coord j / V.coord 0 * A.eqn x ^ 1)
      rw [this]
      exact (stalk_image_subring x).mul_mem ((V.mem_local_ring_iff_aeval b x).1 hb j) hu.2.1)
    (by
      intro x
      obtain ⟨b, hb⟩ := V.teichmuller_cover x
      obtain ⟨u, hu, h_tendsto_sum⟩ := h_a_2 x b hb
      refine ⟨b, ?_⟩
      have : V.coord b / V.coord 0 * A.eqn x = u := by
        rw [h_tendsto_sum]
        field_simp [V.elem_map_nonzero 0, V.elem_map_nonzero b]
      rw [this]
      exact hu)
  obtain ⟨weight_module_invariance, h_z_eq_eval, h_invariance⟩ := (h_remaining_12 k (vector_space_to_module V)).2.1 D'
  obtain ⟨quotient_eval_jacobian_determinant, jac_det_field, h_jacobian_det⟩ := (h_remaining_12 k (vector_space_to_module V)).2.2 (Fin r) definable_by_bounded_degree_polynomials h_coeff_bounded_3
  obtain ⟨Z, morphism_evaluation_at_points, h_le_to_nat⟩ := (h_remaining_12 k (vector_space_to_module V)).2.2 (Fin 4) ![quotient_eval_jacobian_determinant, integer_monoid_algebra, polynomial_closure, weight_module_invariance]
    (by intro j; fin_cases j <;> simpa)
  have h_jacobian_bound_3 : quotient_eval_jacobian_determinant ≤ Z := by simpa using h_le_to_nat 0
  have int_monoid_algebra_le_z : integer_monoid_algebra ≤ Z := by simpa using h_le_to_nat 1
  have poly_closure_le : polynomial_closure ≤ Z := by simpa using h_le_to_nat 2
  have weight_invariance_le_z : weight_module_invariance ≤ Z := by simpa using h_le_to_nat 3
  refine ⟨Z, ∏ i, (approximation_height_bounds ^ (e i * d i) * galois_height_and_weighted_combinations i), morphism_evaluation_at_points, ?_⟩
  intro F _ _ _ P c h_poly_cond hc
  have hP0 : P.pt ∈ (V.base_change_index 0).1 := h_nontrivial_closed _ fun h => h_poly_cond (poly_closure_le h)
  have h_product_bound_4 : P.pt ∉ D'.singular_locus := fun h => h_poly_cond (weight_invariance_le_z (h_invariance h))
  have shift_span_pair_third : P.pt ∉ integer_monoid_algebra := fun h => h_poly_cond (int_monoid_algebra_le_z h)
  have hPs : ∀ i, P.pt ∉ definable_by_bounded_degree_polynomials i := fun i h => h_poly_cond (h_jacobian_bound_3 (h_jacobian_det i h))
  set u : Fin (V.M + 1) → F := fun j => P.gen_element_of_index_schanuel_main_existence (V.coord j / V.coord 0) with hu
  have hu0 : u 0 = 1 := by
    simp only [hu, div_self (V.elem_map_nonzero 0)]
    rw [← map_one (algebraMap k V.K), pointed_stalk_hom.evaluation_on_constants, map_one]
  have h_y_le_u_sq : (c • fun i => P.gen_element_of_index_schanuel_main_existence (V.coord i / V.coord 0)) = fun j => c * u j :=
    funext fun j => by simp [hu]
  rw [h_y_le_u_sq]
  refine ⟨?_, ?_⟩
  · have hxD : P.pt ∉ D.support := outside_refinement_implies_outside_support V hD h_k_g_snd h_product_bound_4
    obtain ⟨G, gb_result, h_extra_prop_2, h_group, h_unipotent_radical_subgroup⟩ := h_param_11 k V D P.pt hxD
    obtain ⟨cc, hcc, h_cc_bound⟩ := h_unipotent_radical_subgroup 0 hP0
    have h_g_eq_3 : aeval u (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [← dehomogenize_eval_eq_aeval_coord_ratio V P hP0 G, pointed_stalk_hom.evaluation_nonzero_iff_valuation]
      have : specialized_aeval V 0 G = algebraMap _ V.K cc := h_cc_bound.symm
      rw [this]
      exact is_unit_iff_val_eq_zero.2 hcc
    have hy : aeval (fun j => c * u j) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      intro h0
      apply h_g_eq_3
      have := homogeneous_aeval_div_by_power G h_extra_prop_2 (fun j => c * u j) c
      simp only [mul_div_cancel_left₀ _ hc] at this
      rw [this, h0, zero_div]
    refine (finite_height_one_where_homogeneous_nonvanishing G gb_result h_extra_prop_2 _ hy).subset ?_
    intro w hw
    exact hw G h_group
  · intro w hnot
    simp only [V_structure.valuation_polynomial_condition] at hnot
    push Not at hnot
    obtain ⟨G, h_group, hG⟩ := hnot
    set v := w.maximalIdeal.valuation F with boolean_component_weight
    set wp : theory_with_continuous_lub F := .inr w with hwp
    obtain ⟨index_three, -, corollary_Q⟩ := Finset.exists_max_image Finset.univ (fun j => v (c * u j))
      Finset.univ_nonempty
    have hy0 : c * u 0 ≠ 0 := by rw [hu0, mul_one]; exact hc
    have h_yb_ne_zero : c * u index_three ≠ 0 := by
      intro h
      have := corollary_Q 0 (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have h_eventually_eq : u index_three ≠ 0 := right_ne_zero_of_mul h_yb_ne_zero
    have wronskian_valuation_bounds_2 := hG index_three h_yb_ne_zero (fun j => corollary_Q j (Finset.mem_univ _))
    set z : Fin (V.M + 1) → F := fun j => c * u j / (c * u index_three) with hz
    have coeff_bound_2 : ∀ j, v (z j) ≤ 1 := by
      intro j
      rw [hz, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h_yb_ne_zero))).2
        (corollary_Q j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (aeval z ((g i).map (algebraMap (𝓞 k) k))) := by
      by_contra hcon
      push Not at hcon
      exact absurd (valuation_aeval_ideal_element_lt_one g G (h_deformation G h_group) w.maximalIdeal z coeff_bound_2 hcon)
        (not_lt.2 wronskian_valuation_bounds_2)
    obtain ⟨hmul, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, -, -, -⟩ := hPL F
    have norm_mul_2 : ∀ x y, wp.norm (x * y) = wp.norm x * wp.norm y := fun x y => (hmul wp x y).1
    have hnpos : ∀ x, x ≠ 0 → 0 < wp.norm x := fun x hx =>
      lt_of_le_of_ne (hmul wp x x).2.2.1 (Ne.symm fun h => hx ((hmul wp x x).2.2.2.1.1 h))
    have hn1 : wp.norm 1 = 1 := map_one w
    have pow_le_exp_bound : ∀ x (m : ℕ), wp.norm (x ^ m) = wp.norm x ^ m := by
      intro x m
      induction m with
      | zero => simp [hn1]
      | succ m ih => rw [pow_succ, norm_mul_2, ih, pow_succ]
    have h_log_bound_2 : ∀ N N' : ℕ+, Real.log (wp.bound (N * N')) =
        Real.log (wp.bound N) + Real.log (wp.bound N') := by
      intro N N'
      have h1 := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure wp N N').1
      have h2 := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure wp N' N).1
      rw [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure wp N N').2.1, Real.log_mul (by linarith) (by linarith)]
    have h_log_bound_nonneg : ∀ N : ℕ+, 0 ≤ Real.log (wp.bound N) := fun N => Real.log_nonneg (homogeneous_poly_eval_bound_galois_valuation_analytic_structure wp N N).1
    have h_log_bound_mul : ∀ (N : ℕ+) (m : ℕ), Real.log (wp.bound (N ^ m)) = m * Real.log (wp.bound N) := by
      intro N m
      induction m with
      | zero =>
        have h := h_log_bound_2 1 1
        rw [mul_one] at h
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ m ih => rw [pow_succ, h_log_bound_2, ih]; push_cast; ring
    have val_pow_eq : ∀ (f : V.K) (m : ℕ), formally_rational_at_point P.pt f →
        P.gen_element_of_index_schanuel_main_existence (f ^ m) = P.gen_element_of_index_schanuel_main_existence f ^ m ∧ formally_rational_at_point P.pt (f ^ m) := by
      intro f m hf
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), pointed_stalk_hom.evaluation_on_constants, map_one]
        · rw [pow_zero, ← map_one (algebraMap k V.K)]
          exact valuation_on_constants _ _
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, P.evaluation_multiplicative_quadratic_form_evaluation_properties ih.2 hf, ih.1, pow_succ]
        · rw [pow_succ]
          exact (stalk_image_subring P.pt).mul_mem ih.2 hf
    have hzu : z = fun j => u j / u index_three := by
      ext j
      simp only [hz]
      exact mul_div_mul_left _ _ hc
    have h_gz_zero : aeval z ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := fun h => by
      rw [h, map_zero] at hi; exact absurd hi (by simp)
    have hgu : aeval u ((g i).map (algebraMap (𝓞 k) k)) =
        aeval z ((g i).map (algebraMap (𝓞 k) k)) * u index_three ^ d i := by
      rw [hzu, homogeneous_aeval_div_by_power (g i) (hd i) u (u index_three), div_mul_cancel₀ _ (pow_ne_zero _ h_eventually_eq)]
    have complex_sign_to_zmod2 : P.gen_element_of_index_schanuel_main_existence (specialized_aeval V 0 (g i)) = aeval u ((g i).map (algebraMap (𝓞 k) k)) :=
      dehomogenize_eval_eq_aeval_coord_ratio V P hP0 (g i)
    have aeval_ne_zero_3 : aeval u ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [hgu]
      exact mul_ne_zero h_gz_zero (pow_ne_zero _ h_eventually_eq)
    have h_eval_ne_zero_8 : specialized_aeval V 0 (g i) ≠ 0 := ((pointed_stalk_hom.evaluation_nonzero_iff_valuation P).1 (complex_sign_to_zmod2 ▸ aeval_ne_zero_3)).1
    have quadratic_form_bound_by_rank := h_family_bound i F P wp (hPs i) h_eval_ne_zero_8
    rw [(val_pow_eq _ (e i) (rescaled_eval_satisfies_condition V hP0 (g i))).1, complex_sign_to_zmod2, pow_le_exp_bound, hgu, norm_mul_2, pow_le_exp_bound,
      Real.log_pow, Real.log_mul (hnpos _ h_gz_zero).ne' (pow_pos (hnpos _ h_eventually_eq) _).ne',
      Real.log_pow] at quadratic_form_bound_by_rank
    have h_log_norm_nonneg : 0 ≤ Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) := by
      apply Real.log_nonneg
      rw [← hn1]
      exact (finite_place_norm_ordering_via_valuation w 1 _).2 (by rw [map_one]; exact hi)
    have norm_max_at_index : ∀ j, wp.norm (u j) ≤ wp.norm (u index_three) := by
      intro j
      have h := (finite_place_norm_ordering_via_valuation w (c * u j) (c * u index_three)).2 (corollary_Q j (Finset.mem_univ _))
      have hcpos := hnpos c hc
      change wp.norm (c * u j) ≤ wp.norm (c * u index_three) at h
      rw [norm_mul_2, norm_mul_2] at h
      exact le_of_mul_le_mul_left h hcpos
    have hsup : (⨆ j, wp.norm (u j)) = wp.norm (u index_three) :=
      le_antisymm (ciSup_le norm_max_at_index)
        (le_ciSup (f := fun j => wp.norm (u j)) (Set.finite_range _).bddAbove index_three)
    have hA' := ((hgen F P shift_span_pair_third).1 wp)
    change |lambda_slope F P wp - Real.log (⨆ j, wp.norm (u j))| ≤ _ at hA'
    rw [hsup] at hA'
    have h_a_double_prime := (abs_le.1 hA').2
    have H_product_rule : Real.log (wp.bound (approximation_height_bounds ^ (e i * d i) * galois_height_and_weighted_combinations i)) ≤
        Real.log (wp.bound (∏ i, (approximation_height_bounds ^ (e i * d i) * galois_height_and_weighted_combinations i))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        h_log_bound_2 (approximation_height_bounds ^ (e i * d i) * galois_height_and_weighted_combinations i)]
      linarith [h_log_bound_nonneg (∏ j ∈ Finset.univ.erase i, (approximation_height_bounds ^ (e j * d j) * galois_height_and_weighted_combinations j))]
    rw [h_log_bound_2, h_log_bound_mul] at H_product_rule
    have key : ((e i * d i : ℕ) : ℝ) * lambda_slope F P wp ≤ ((e i * d i : ℕ) : ℝ) *
        (Real.log (wp.norm (u index_three)) + Real.log (wp.bound approximation_height_bounds)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hcast : ((e i * d i : ℕ) : ℝ) = (e i : ℝ) * d i := by push_cast; ring
    rw [hcast] at key H_product_rule quadratic_form_bound_by_rank
    have log_norm_nonneg : 0 ≤ (e i : ℝ) * Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) :=
      mul_nonneg (Nat.cast_nonneg _) h_log_norm_nonneg
    change l F P wp ≤ _
    nlinarith [quadratic_form_bound_by_rank, key, H_product_rule, log_norm_nonneg]

end bounded_height_framework.distance_completeness
