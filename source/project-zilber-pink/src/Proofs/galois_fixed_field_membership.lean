import Proofs.galois_span_eigenvectors

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
open Matrix almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L Complex Submodule
open Top (filtration_structure_filtration_weight_decomposition main_hypothesis_bundle_derivation_property_equivalence)
variable {D : data_bundle_almost_complex_lattice_automorphic} {E : filtration_structure_filtration_weight_decomposition} {p : main_hypothesis_bundle_derivation_property_equivalence D E} {x : vec_2 D.n ℂ} {𝔱 : nat_le_mul_class D.n}

theorem fixed_field_membership (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (K : Subfield ℂ) (k : Countable K) {c : ℂ} (h : ∀ σ : fixed_weight_structure, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K k
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, s, rfl⟩; exact h σ s))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s, -, ⟨L, _, l1, choice_q_H_pi_bound⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s _)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (choice_q_H_pi_bound 0 1)
  exact (e.trans (div_one c) : q.1 = c) ▸ q.2
theorem fixing_group (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (cm : matrix_entrywise_bounded_analytic E) {K : filtration_structure_filtration_weight_decomposition} (l : K ≤ E) {c : ℂ} (h : ∀ σ : fixed_weight_structure, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K :=
  have := cm.1
  fixed_field_membership a2 K.toSubfield ((Module.finBasis ℚ E).equivFun.injective.comp (IntermediateField.inclusion_injective l)).countable h
theorem integral_adjoin_is_field (i : IsIntegral ℚ I) : matrix_entrywise_bounded_analytic (IntermediateField.adjoin ℚ {I}) := by
  have m := IntermediateField.mem_adjoin_simple_self ℚ I
  refine ⟨IntermediateField.adjoin.finiteDimensional i, ⟨I, m, by simp⟩, fun σ a k => ?_⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    obtain rfl : a = I := k
    obtain e | e : σ I = I ∨ σ I = -I := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, I_sq, map_neg, map_one])
    exacts [⟨e.symm ▸ m, by simp [e]⟩, ⟨e.symm ▸ neg_mem m, by simp [e]⟩]
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem symmetric_matrix_orthogonality_galois_span_eigenvectors {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (Fin r → ℤ)} {v : Fin r → ℤ} (c : finite_type_cartan_matrix A) (witt_trunc_lift : Aᵀ = A)
    (ne : ∃ μ ∈ 𝓜, μ ≠ 0) (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (z : ∀ μ ∈ 𝓜, v ⬝ᵥ μ = 0) (l) : (v ᵥ* A) l = 0 := by
  have u := c.con {l | ∃ μ ∈ 𝓜, μ l ≠ 0} (let ⟨μ, a, b⟩ := ne; let ⟨l, d⟩ := Function.ne_iff.1 b; ⟨l, μ, a, d⟩)
    fun i ⟨μ, a, b⟩ j d => (eq_or_ne (μ j) 0).elim (fun e => ⟨_, h μ a i, by
      show μ j - A j ⬝ᵥ Pi.single i (μ i) ≠ 0
      rw [dotProduct_single, e, zero_sub, neg_ne_zero, show A j i = A i j from congrFun₂ witt_trunc_lift i j]
      exact mul_ne_zero d b⟩) fun e => ⟨μ, a, e⟩
  obtain ⟨μ, a, b⟩ := u.ge (Set.mem_univ l)
  have := z _ (h μ a l)
  rw [dotProduct_sub, z μ a, zero_sub, neg_eq_zero, dotProduct_mulVec, dotProduct_single] at this
  exact (mul_eq_zero.1 this).resolve_right b
theorem membership_via_bilinear_vanishing_galois_span_eigenvectors (al : p.holds_free_lattice_evaluation) : x ∈ T p ↔ ∀ σ, B D.L (S σ (unit_conjugate D.y₀)) x = 0 := by
  refine ⟨fun h σ => T_is_isotropic (submodule_T_satisfies_opaque_property p σ _ (y_zero_in_T p)) h, fun h => T_is_maximal_isotropic fun t a => ?_⟩
  let V := LinearMap.ker (dotProductEquiv ℂ _ (transpose_relation D.L ℂ *ᵥ B D.L t x))
  refine eq_zero_of_mulVec_eq_zero (M_nonsingular D.mem) (dotProduct_eq_zero_iff.1 (all p (V := V) fun j σ y m => ?_))
  obtain ⟨q, R⟩ := exists_root_at_places D.mem (bilinear_form_preserves_component p j)
  refine mem_comap.1 (R.span.trans ((span_le (p := V.comap (S σ))).2 fun y c => ?_) m)
  show (transpose_relation D.L ℂ *ᵥ B D.L t x) ⬝ᵥ S σ y = 0
  rw [dotProduct_comm]
  obtain ⟨i, rfl⟩ | ⟨-, v, v0, -, w⟩ := c
  · have := ad_skew_orthogonality (L := D.L) t (S σ (hi_expand (p.P j) i)) x
    rw [← b_eq_ad_mul_vec, T_is_isotropic a (submodule_T_satisfies_opaque_property p σ _ (basis_element_in_T p j i)), zero_dotProduct, eq_comm, neg_eq_zero] at this
    exact this
  obtain ⟨τ, d⟩ : ∃ τ, v ⬝ᵥ (p.P j).μ τ ≠ 0 := by_contra fun z => by
    obtain ⟨l, p_adic_prime_nonzero⟩ := nonzero_weight_nonzero_image (p.P j) v0
    exact p_adic_prime_nonzero (Int.cast_eq_zero.2 (symmetric_matrix_orthogonality_galois_span_eigenvectors (𝓜 := Set.range (p.P j).μ) (p.P j).eval_shift_hom.1 (p.opaque_composition_claim j).2.1
      (Set.exists_range_iff.2 (p.opaque_composition_claim j).2.2.2) (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩)
      (Set.forall_mem_range.2 fun τ => by_contra fun d => z ⟨τ, d⟩) l))
  have e := congrArg (fun u => S σ (S τ.symm u)) (w.eigenvalue_equation_for_P_e p.cm τ)
  simp only [s_preserves_b, s_smul_compat, s_symm_inverse_right] at e
  refine det_nat_abs_pos (b := 0) e ?_ ((add_zero _).trans_ne ((map_ne_zero σ).2 ((map_ne_zero τ.symm).2
    (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)))))
  rw [b_jacobi_identity, T_is_isotropic (submodule_T_satisfies_opaque_property p σ _ (submodule_T_satisfies_opaque_property p _ _ (y_zero_in_T p))) a, s_composition, h]
  simp
theorem t_is_image_of_T_p (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (al : p.holds_free_lattice_evaluation) (b : growth_param_conditions D D.y₀ 𝔱) : 𝔱 = integrality_conditions_main (T p) :=
  have le : 𝔱 ≤ integrality_conditions_main (T p) := fun _ m => (membership_via_bilinear_vanishing_galois_span_eigenvectors al).2 fun σ => bilinear_on_spans (V := ⊥) (fun u c w d => by
    rw [← rational_ad_mul_compat_complex, (b.2.1 u).1 c w d]; exact lt_a_zero_eq_zero) (linear_map_preserves_set σ _ (maps_into_submodule.2 b.1.2.2)) (mem_span_iff_x.2 m)
  le.antisymm fun a m => (b.2.1 a).2 fun c d => (A_one_is a2 a).1 m c (le d)
theorem d_fixes_t {c} (b : growth_param_conditions D c 𝔱) : D.exists_commute 𝔱 = 𝔱 := Submodule.ext fun a =>
  mem_iff_ad_zero.trans ((b.2.1 a).trans (forall₂_congr fun x _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero])).symm
theorem bilinear_form_eigenvector (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {a} (m : a ∈ integrality_conditions_main (T p)) (j i) : ∃ l ∈ E, B D.L (A.le_pow_base_bound a) ((p.P j).e i) = l • (p.P j).e i := by
  obtain ⟨l, e⟩ := (mem_torus_iff_diagonal p).1 m j (.refl ℂ) i
  replace e : B D.L (A.le_pow_base_bound a) ((p.P j).e i) = l • (p.P j).e i := e.symm
  refine ⟨l, fixing_group a2 p.cm le_rfl fun σ s => ?_, e⟩
  have := congrArg (S σ) e
  rw [s_preserves_b, conjugate_rational_is_id, s_smul_compat, show S σ ((p.P j).e i) = (p.P j).e i from funext fun k => s _ ((three_way_shifted_sum _).spectral_sum_mul_e i k), e] at this
  exact (smul_left_injective ℂ ((three_way_shifted_sum _).e0 i) this).symm
theorem e_le_k_via_span_condition (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {K : filtration_structure_filtration_weight_decomposition} (le : K ≤ E) (j i) {Γ : Set (vec_2 D.n ℚ)} (g : integrality_conditions_main (T p) ≤ span ℚ Γ) (g' : ∀ a ∈ Γ, a ∈ integrality_conditions_main (T p))
    (h : ∀ a ∈ Γ, ∀ l ∈ E, B D.L (A.le_pow_base_bound a) ((p.P j).e i) = l • (p.P j).e i → l ∈ K) : E ≤ K := fun z h_z_mem_e => fixing_group a2 p.cm le fun σ s => by
  have t := three_way_shifted_sum (p.P j)
  have h2 : B D.L (hi_expand (p.P j) i) ((p.P j).e i) ≠ 0 := (t.ad_B_E_L_identity i).trans_ne (smul_ne_zero two_ne_zero (t.e0 i))
  have ind : ∀ V : Submodule ℂ (vec_2 D.n ℂ), (∀ a ∈ Γ, A.le_pow_base_bound a ∈ V) → hi_expand (p.P j) i ∈ V := fun V h =>
    span_le_iff.2 (fun u c => (span_le (p := integrality_conditions_main V)).2 h (g c)) ((stable_span_eq_self a2 (submodule_T_satisfies_opaque_property p)).ge (basis_element_in_T p j i))
  obtain ⟨a, m, l, lE, p_adic_prime_nonzero, e⟩ : ∃ a ∈ Γ, ∃ l ∈ E, l ≠ 0 ∧ B D.L (A.le_pow_base_bound a) ((p.P j).e i) = l • (p.P j).e i := by_contra fun z =>
    h2 (ind (LinearMap.ker ((B D.L).flip ((p.P j).e i))) fun a m => let ⟨l, lE, e⟩ := bilinear_form_eigenvector a2 (g' a m) j i
      e.trans (smul_eq_zero_of_left (by_contra fun d => z ⟨a, m, l, lE, d, e⟩) _))
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (mem_comap.1 (ind ((ℂ ∙ ((p.P j).e i, S σ ((p.P j).e i))).comap
    (((B D.L).flip ((p.P j).e i)).prod ((B D.L).flip (S σ ((p.P j).e i))))) fun a m => by
      obtain ⟨l, lE, e⟩ := bilinear_form_eigenvector a2 (g' a m) j i
      have := congrArg (S σ) e
      rw [s_preserves_b, conjugate_rational_is_id, s_smul_compat, s l (h a m l lE e)] at this
      exact mem_comap.2 (mem_span_singleton.2 ⟨l, Prod.ext e.symm this.symm⟩)))
  have c1 : c • (p.P j).e i = B D.L (hi_expand (p.P j) i) ((p.P j).e i) := congrArg Prod.fst hc
  have c2 : c • S σ ((p.P j).e i) = B D.L (hi_expand (p.P j) i) (S σ ((p.P j).e i)) := congrArg Prod.snd hc
  have pl := ((p.opaque_composition_claim j).1 σ).resolve_right fun z => smul_ne_zero (left_ne_zero_of_smul (c1.trans_ne h2)) (s_nonzero_preservation (t.e0 i)) (c2.trans (by
    rw [b_antisymmetric, b_jacobi_identity, show B D.L (S σ ((p.P j).e i)) ((p.P j).e i) = 0 from (z i i).1,
      show B D.L (S σ ((p.P j).e i)) ((p.P j).f i) = 0 from (z i i).2]
    simp))
  have sk : star l = -l := (ad_L_anticommutes_with D.mem (t := int_to_rat_coe a) (real_embed_injective ((real_embed_preserves_ad _ _).trans ((T_is_isotropic (y_zero_in_T p) (g' a m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 (t.e0 i) e
  have map_to_V : star z ∈ E := (p.cm.2.2 matrix_conjugate z h_z_mem_e).1
  have e1 := pl _ (add_mem h_z_mem_e map_to_V) (by rw [star_add, star_star, add_comm])
  have e2 := pl _ (div_mem (sub_mem h_z_mem_e map_to_V) lE) (by rw [star_div₀, star_sub, star_star, sk, div_neg, ← neg_div, neg_sub])
  rw [map_div₀, s l (h a m l lE e), div_left_inj' p_adic_prime_nonzero, map_sub] at e2
  rw [map_add] at e1
  linear_combination (e1 + e2) / 2
theorem pair_preserves_property_F {n r : ℕ} {L : structure_alt_jac n} {J U} {A : Matrix (Fin r) (Fin r) ℤ} {P P' : root_data_structure L J E A U} (F : P.normalization_structure)
    (h : ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i) : P'.normalization_structure := fun σ => (F σ).imp_right fun z i j => by
  obtain ⟨l, a, -⟩ := h i
  obtain ⟨m, b, c⟩ := h j
  have integer_matrix_one : B L (S σ (P.e i)) (P.e j) = 0 := (z i j).1
  have total_scale : B L (S σ (P.e i)) (P.f j) = 0 := (z i j).2
  rw [c, map_smul, smul_eq_zero_iff_right (left_ne_zero_of_smul (b.symm.trans_ne (P'.mem j).1))] at total_scale
  show B L (S σ (P'.e i)) (P'.e j) = 0 ∧ B L (S σ (P'.e i)) (P'.f j) = 0
  rw [a, b, s_smul_compat, map_smul (B L), LinearMap.smul_apply, LinearMap.smul_apply, map_smul, integer_matrix_one, total_scale, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors
