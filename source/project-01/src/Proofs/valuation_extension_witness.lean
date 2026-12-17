import Proofs.valuation_height_comap

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_membership_derivation_extension
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set
variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}
  {D' : τ ⊕ κ → Derivation k R R}

theorem monoid_inequality_bound (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (rel : derivation_approximation_framework.poly_property_implication) (pow : derivation_approximation_framework.steinberg_definition) (diag : derivation_approximation_framework.valuation_subring_membership_criterion_derivation_approximation_framework) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (tangent_struct : tangent_space_structure t D₀) (rel_n_e_definable : tangent_space_structure y D) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom Ω R) (gt : transcendence_basis_derivation_property Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : transcendence_basis_special_element k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (unit_type_decidable : IsTranscendenceBasis k u) (iterated_power_tower_bounded_height_finiteness : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : good_reduction_existence ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    (good : good_basis_data k t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀ ∨ p = 1 ∧ proper_analytic_action_data O (algebraMap Ω R (u i₀))) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (wronskian_2x2 D₀ u) * wronskian_2x2 D w ^ (n + 1)) ^ m) ∈ O := by
  have := mv_poly_zero_coeff k Ω
  obtain ⟨integrality_condition_galois_lattice_torsion, cross_product_pair_polynomial_degree_height_tower⟩ := adjugate_matrix_from_b main_result_6_2 tangent_struct.fg unit_type_decidable
  obtain ⟨arithmetic_expression_p_a_N, mono_product_construction⟩ := adjugate_matrix_from_b main_result_6_2 rel_n_e_definable.fg iterated_power_tower_bounded_height_finiteness
  have ring_int_embedding := (valuation_ratio_of_bases main_result_6_2 tangent_struct cross_product_pair_polynomial_degree_height_tower).1
  have aeval_ring_hom_transcendence_composite_result := (valuation_ratio_of_bases main_result_6_2 rel_n_e_definable mono_product_construction).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R rel_n_e_definable.fg holds_commutation_under_algebra_map L _ ι P
  have monotone_in_g_independence_valuation := field_extension_finitely_generated.trans tangent_struct.fg fL
  obtain ⟨E, lift_to_zmod_p_pow⟩ := adjugate_matrix_from_b main_result_6_2 fL (tb κ y rel_n_e_definable.tb)
  obtain ⟨def_weighted_class, weighted_derivative_combination⟩ := adjugate_matrix_from_b main_result_6_2 monotone_in_g_independence_valuation (transcendence_basis_glue tangent_struct.tb lift_to_zmod_p_pow.tb)
  obtain ⟨D₁, f₁⟩ := adjugate_matrix_from_b main_result_6_2 monotone_in_g_independence_valuation (transcendence_basis_glue unit_type_decidable (tb κ w iterated_power_tower_bounded_height_finiteness))
  obtain ⟨d1, d2⟩ := diag k Ω R τ κ u w arithmetic_expression_p_a_N tangent_struct.fg unit_type_decidable mono_product_construction holds_commutation_under_algebra_map gt O i₀ hd n L ι P
  have e := sum_product_algebra_identity (fun _ => AlgHom.id Ω R) a φ p β (wronskian_2x2 D₀ u) (wronskian_2x2 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_comap_bound => ?_
  obtain ⟨height_data_distance, -, -, -, le, -⟩ := valuation_extension_property_instance k L monotone_in_g_independence_valuation _ O' _ _ h_comap_bound.1
  obtain ⟨x, hx, q⟩ := good def_weighted_class weighted_derivative_combination O' height_data_distance
  have hb := height_bound_preserved_under_comap (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_comap_bound.2 0]
    simp) hβ
  have index_three : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((height_pos_derivation_approximation_framework _ _).trans_le hb)
  have hx1 : O'.valuation (wronskian_2x2 D₁ x * algebraMap Ω L p) ≤ 1 := by
    rcases hp with rfl | ⟨rfl, un⟩
    · exact ((le D₁ f₁ x).2 hx).le
    · rw [map_one, mul_one]
      exact wronskian_valuation_bound_derivation_valuation_bounds_6 x fun _ => Finset.prod_le_one' fun _ _ => (O'.valuation_le_one_iff _).2 (d2 un O' h_comap_bound D₁ f₁ _ _ trivial (hx _))
  rw [(valuation_ratio_of_bases main_result_6_2 weighted_derivative_combination f₁).2 x, main_existence_theorem_homogeneous_approximation_4 rel tangent_struct lift_to_zmod_p_pow weighted_derivative_combination, power_sum_product_bound rel_n_e_definable ι lift_to_zmod_p_pow] at q
  rw [sum_product_algebra_identity, divisibility_iff_dvd _ (mul_ne_zero (pow_ne_zero _ index_three) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 ring_int_embedding)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 aeval_ring_hom_transcendence_composite_result)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (mul_le_mul' (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) le_rfl).trans ?_
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_assoc, map_mul]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_of_le_one_right' hx1) m)

theorem vanishing_lifting (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (rel : derivation_approximation_framework.poly_property_implication) (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) (pow : derivation_approximation_framework.steinberg_definition) (implies_valuation_bound_transcendence_basis_replacement : derivation_approximation_framework.valuation_over_or_comap) (diag : derivation_approximation_framework.valuation_subring_membership_criterion_derivation_approximation_framework)
    (wp : product_separation_structure k) (tangent_struct : tangent_space_structure t D₀) (rel_n_e_definable : tangent_space_structure y D) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom Ω R) (gt : transcendence_basis_derivation_property Ω R) (g₀ : transcendence_basis_derivation_property k Ω)
    (f' : tangent_space_structure (Sum.elim (algebraMap Ω R ∘ t) y) D') {ι' : Type} [Fintype ι'] (b' : ι' → Ω) (N : ℕ) :
    ∃ M, ∃ G ≠ 0, full_data_transcendence_bounded_freeness D' M (fun O => (ht (algebraMap Ω R ∘ b') O ^ N)⁻¹) G := by
  have := mv_poly_zero_coeff k Ω
  obtain ⟨m, m0, c, l, r, b, ψ, hψ, H⟩ := wp Ω R τ κ t y D tangent_struct.fg tangent_struct.tb rel_n_e_definable holds_commutation_under_algebra_map gt
  obtain ⟨m₁, m1, s, s0, hs⟩ := (sigma_tendsto_at_top k Ω tangent_struct.fg τ t D₀ tangent_struct _ (Sum.elim b b')).1 g₀
  obtain ⟨n, hn⟩ : ∃ n, c * m₁ + N ≤ (n + 1) * m := ⟨_, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m0)⟩
  obtain ⟨L, _, _, ι, P⟩ := pow.1 Ω R rel_n_e_definable.fg (Fin (n + 1 + 1))
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨m₁ * ((n + 1 + 1) * m), _, mul_ne_zero (pow_ne_zero m₁ ne) (pow_ne_zero ((n + 1) * m) ((map_ne_zero (algebraMap Ω R)).2 s0)), fun O height_data_distance => ?_⟩
  obtain ⟨β, -, index_three, eβ⟩ := height_attained (Sum.elim b b') (O.comap (algebraMap Ω R))
  have box_power : algebraMap Ω R β ≠ 0 := (map_ne_zero _).2 index_three
  have hb : ht (algebraMap Ω R ∘ b') O ≤ O.valuation (algebraMap Ω R β) :=
    height_bound_preserved_under_comap _ rfl ((log_height_monomial_bound (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)).trans eβ.ge)
  refine property_scaling_step (β := algebraMap Ω R β ^ N) ?_ (pow_pos (height_pos_derivation_approximation_framework _ _) _) ((pow_le_pow_left' hb N).trans_eq (map_pow _ _ _).symm)
  rcases div_valuation_eq_one k R f'.fg _ _ D' f' O height_data_distance with h | ⟨v, i, ratio_le_sum_cross, -⟩
  · exact property_base_case_valuation_membership_derivation_extension h (by positivity) _
  rcases implies_valuation_bound_transcendence_basis_replacement k Ω R f'.fg τ κ t v O i tangent_struct.tb ratio_le_sum_cross with o | ⟨u, w, i₀, hd, hd₀, valuation_bound_7, iterated_power_tower_bounded_height_finiteness⟩
  · have derivation_on_ideal : derivation_on_ideal_derivation_extension_algebraic Ω O := ⟨height_data_distance.1, o⟩
    refine ((range_x_subset_elim_x_y rel rel_n_e_definable f').2 O derivation_on_ideal _ _ _).2 ?_
    have h : ∑ J, a J • ∏ i, ψ (J i) ∈ pred_submodule D ((n + 1 + 1) * m) 1 Ω o := sum_mem fun J _ => smul_mem _ _ (show tale_point_data D O _ _ 1 by
      simpa using pred_finset_prod Finset.univ (m := fun _ => m) (γ := fun _ => 1) fun i _ => hψ (J i) O derivation_on_ideal)
    rw [mul_assoc, mul_comm (_ ^ m₁), ← map_pow, ← map_pow, ← map_mul]
    exact (tale_point_data.pow h m₁).smul (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (o _))
  obtain ⟨integrality_condition_galois_lattice_torsion, cross_product_pair_polynomial_degree_height_tower⟩ := adjugate_matrix_from_b main_result_6_2 tangent_struct.fg hd₀.1
  obtain ⟨arithmetic_expression_p_a_N, mono_product_construction⟩ := adjugate_matrix_from_b main_result_6_2 rel_n_e_definable.fg iterated_power_tower_bounded_height_finiteness
  have ring_int_embedding := (valuation_ratio_of_bases main_result_6_2 tangent_struct cross_product_pair_polynomial_degree_height_tower).1
  have wronskian_ne_zero : algebraMap Ω R (wronskian_2x2 D₀ u) ≠ 0 := (map_ne_zero _).2 ring_int_embedding
  have aeval_ring_hom_transcendence_composite_result := (valuation_ratio_of_bases main_result_6_2 rel_n_e_definable mono_product_construction).1
  have valuation_extension_2 := (valuation_extension_property_instance k Ω tangent_struct.fg τ _ u i₀ hd₀).1
  have h2 : algebraMap Ω R β * algebraMap Ω R s / algebraMap Ω R (wronskian_2x2 D₀ u) ^ m₁ ∈ O := by
    have := ((height_function_diameter_properties_from_analyticity k Ω tangent_struct.fg τ t D₀ tangent_struct _ valuation_extension_2).2.1 u i₀ m₁ s _ hd₀ valuation_bound_7).1 (hs _ valuation_extension_2)
    rw [le_inv_mul_iff₀ (height_pos_derivation_approximation_framework _ _), ← eβ, ← map_pow, ← map_mul] at this
    simpa only [map_mul, map_pow, divisibility_iff_dvd _ (pow_ne_zero m₁ wronskian_ne_zero)] using lift_mv_poly (algebraMap Ω R) rfl this
  have h4 : 1 / algebraMap Ω R β ∈ O := (divisibility_iff_dvd _ box_power).2 ((map_one _).trans_le ((height_one_le_derivation_approximation_framework _ _).trans hb))
  have h1 := fun p => monoid_inequality_bound main_result_6_2 valuation_extension_property_instance rel pow diag tangent_struct rel_n_e_definable holds_commutation_under_algebra_map gt hd hd₀.1 iterated_power_tower_bounded_height_finiteness P good (β := β) (p := p)
    ((log_height_monomial_bound (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)).trans eβ.ge)
  have e := main_existence_theorem_homogeneous_approximation_4 rel tangent_struct rel_n_e_definable f' u w
  by_cases un : proper_analytic_action_data O (algebraMap Ω R (u i₀))
  · have pair_element := mul_ne_zero wronskian_ne_zero aeval_ring_hom_transcendence_composite_result
    refine valuation_divisibility_criterion_valuation_membership_derivation_extension (valuation_extension_property_instance k R f'.fg _ O _ _ hd).2.1 (e ▸ pair_element) (linear_combination_polynomials O box_power (by simp) wronskian_ne_zero aeval_ring_hom_transcendence_composite_result (e ▸ pair_element) (h1 1 (.inr ⟨rfl, un⟩)) h2 ?_ h4 hn)
    rw [e, map_one, mul_one, div_self (pow_ne_zero _ pair_element)]
    exact O.one_mem
  · obtain ⟨u', p, q, h3⟩ := abs_val main_result_6_2 valuation_extension_property_instance f' hd un n
    exact valuation_divisibility_criterion_valuation_membership_derivation_extension p q (linear_combination_polynomials O box_power (hd.1.1.ne_zero (.inl i₀)) wronskian_ne_zero aeval_ring_hom_transcendence_composite_result q (h1 _ (.inl rfl)) h2 (e ▸ h3) h4 hn)

theorem one_2 (model : derivation_approximation_framework.exists_auxiliary_structure) (init : derivation_approximation_framework.factorization_with_degree_bound) (tangent_struct : tangent_space_structure t D₀) (rel_n_e_definable : tangent_space_structure y D) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom Ω R) (gt : transcendence_basis_derivation_property Ω R)
    (f' : tangent_space_structure (Sum.elim (algebraMap Ω R ∘ t) y) D') : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → Ω) (e c : ℕ) (θ : R), 0 < e ∧ θ ≠ 0 ∧ range t ⊆ range b' ∧
      ∀ f ∈ insert 1 (range y), full_data_transcendence_bounded_freeness D' e (fun O => ht (algebraMap Ω R ∘ b') O ^ c) (θ * f) := by
  have := mv_poly_zero_coeff k Ω
  obtain ⟨M, x, θ, e, N, ex_mem_degree_sum⟩ := model Ω R rel_n_e_definable.fg κ y D rel_n_e_definable gt
  obtain ⟨l, b, n, g, hg, tb, H⟩ := init k Ω R τ κ t y D tangent_struct.fg tangent_struct.tb rel_n_e_definable holds_commutation_under_algebra_map gt M x θ e N ex_mem_degree_sum 1 0 (by simp) _ le_rfl
  obtain ⟨c, hc⟩ := H Unit
  have P : good_reduction_existence fun _ : Unit => AlgHom.id Ω R :=
    ⟨top_unique fun a _ => le_iSup (fun _ : Unit => (AlgHom.id Ω R).fieldRange) () (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩), by simp⟩
  have hx : ∀ j, ∃ a : Fin n → Ω, ∑ i, a i • g i = θ * x j := fun j => (mem_span_range_iff_exists_fun Ω).1 (show _ ∈ card_product_bound_T Ω g by
    rw [hg, multiplicative_submultiplicative, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero, pow_one]
    exact mul_mem_mul (mem_span_singleton_self θ) (subset_span ⟨j, rfl⟩))
  choose a ha using hx
  let ε : τ ⊕ Unit × κ ≃ τ ⊕ κ := .sumCongr (.refl τ) (.uniqueProd κ Unit)
  have weighted_homogeneous_sum_height_bounds : tangent_space_structure (k := k) (Z t y fun _ : Unit => AlgHom.id Ω R) (D' ∘ ε) := by
    convert relation_equivariant_under_reindex f' ε using 1
    ext (i | i) <;> rfl
  refine ⟨Fin l ⊕ Fin M × Fin n, inferInstance, Sum.elim b fun p => a p.1 p.2, e, c + 1, θ, ex_mem_degree_sum.pos, ex_mem_degree_sum.ne,
    tb.trans (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩), fun f hf O height_data_distance => ?_⟩
  obtain ⟨j, rfl⟩ := ex_mem_degree_sum.mem hf
  rw [← ha]
  refine sum_mem (S := pred_submodule D' e _ k height_data_distance.2) fun i _ => ?_
  have h := property_equivariant_under_reindex ε (hc R _ P (fun _ => i) _ weighted_homogeneous_sum_height_bounds O height_data_distance)
  simp only [mul_one, add_zero, Finset.univ_unique, Finset.prod_singleton, AlgHom.id_apply] at h
  rw [Algebra.smul_def]
  refine h.smul ((mul_le_mul' ?_ (pow_le_pow_left' (log_height_monomial_bound ?_) c)).trans_eq (pow_succ' _ _).symm)
  · exact valuation_le_height (algebraMap Ω R ∘ Sum.elim b fun p : Fin M × Fin n => a p.1 p.2) O (.inr (j, i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

theorem valuation_extension_main_consequence (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (rel : derivation_approximation_framework.poly_property_implication) (sigma_tendsto_at_top : derivation_approximation_framework.omitted_set_continuity) (pow : derivation_approximation_framework.steinberg_definition) (implies_valuation_bound_transcendence_basis_replacement : derivation_approximation_framework.valuation_over_or_comap)
    (model : derivation_approximation_framework.exists_auxiliary_structure) (init : derivation_approximation_framework.factorization_with_degree_bound) (diag : derivation_approximation_framework.valuation_subring_membership_criterion_derivation_approximation_framework) : derivation_approximation_framework.algebraic_independence_transfer_derivation_approximation_framework := by
  intro k _ _ wp Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D fg tb rel_n_e_definable holds_commutation_under_algebra_map gt g₀
  obtain ⟨D₀, tangent_struct⟩ := adjugate_matrix_from_b main_result_6_2 fg tb
  obtain ⟨D', f'⟩ := adjugate_matrix_from_b main_result_6_2 (field_extension_finitely_generated.trans fg rel_n_e_definable.fg) (transcendence_basis_glue tb rel_n_e_definable.tb)
  obtain ⟨ι', _, b', e, c, θ, e0, t0, sub, hθ⟩ := one_2 model init tangent_struct rel_n_e_definable holds_commutation_under_algebra_map gt f'
  obtain ⟨M, G, germ_at_zero, hG⟩ := vanishing_lifting main_result_6_2 valuation_extension_property_instance div_valuation_eq_one height_function_diameter_properties_from_analyticity rel sigma_tendsto_at_top pow implies_valuation_bound_transcendence_basis_replacement diag wp tangent_struct rel_n_e_definable holds_commutation_under_algebra_map gt g₀ f' b' (c + 1)
  refine (sigma_tendsto_at_top k R f'.fg _ _ D' f' _ _).2 f'.tb.isAlgebraic_field (M + e) (Nat.add_pos_right _ e0) _ (mul_ne_zero germ_at_zero t0) fun O height_data_distance => ?_
  obtain ⟨β, mem, -, eβ⟩ := height_attained (Sum.elim (algebraMap Ω R ∘ t) y) O
  refine property_scaling_step ?_ (height_pos_derivation_approximation_framework _ _) eβ.ge
  have h : ∀ a, O.valuation a ≤ ht (algebraMap Ω R ∘ b') O → ∀ f ∈ insert 1 (range y), tale_point_data D' O (M + e) (G * θ * (a * f)) 1 := fun a p f q => by
    rw [show G * θ * (a * f) = a * (G * (θ * f)) by ring]
    refine ((hG O height_data_distance).mul (hθ f q O height_data_distance)).smul ((mul_le_mul' p le_rfl).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ', inv_mul_cancel₀ (pow_pos (height_pos_derivation_approximation_framework _ _) _).ne']
  have o := (map_one O.valuation).trans_le (height_one_le_derivation_approximation_framework (algebraMap Ω R ∘ b') O)
  rcases mem with rfl | ⟨i | i, rfl⟩
  · simpa only [mul_one] using h 1 o 1 (.inl rfl)
  · obtain ⟨j, hj⟩ := sub ⟨i, rfl⟩
    simpa only [mul_one, Function.comp, hj, Sum.elim_inl] using h _ (valuation_le_height _ O j) 1 (.inl rfl)
  · simpa only [one_mul, Sum.elim_inr] using h 1 o _ (.inr ⟨i, rfl⟩)
end derivation_approximation_framework.valuation_membership_derivation_extension
