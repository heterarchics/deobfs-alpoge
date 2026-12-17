import Proofs.inductive_dimension_interpolation

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ}
theorem is_rat_int_smul (θ : A → κ → ℂ) (c₀ : κ) (a : A) : F.proportional_entries_from θ c₀ a = (θ a c₀)⁻¹ • θ a := by
  ext c; simp [F.proportional_entries_from, div_eq_inv_mul]
theorem existence_nonvanishing_coordinate {𝒯 : Finset (Finset κ)} (hm : F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) (hd : F.homogeneous_span_condition θ F.algebraic_closure_Q_in_C X) {x : κ → ℂ} {c₀ : κ}
    (h1 : x c₀ = 1) (hT : ∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) (hr : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      Over F.algebraic_closure_Q_in_C P → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.proportional_entries_from θ c₀ q = x := by
  obtain ⟨q, hq, s, hs, e⟩ := hm.image x (fun h => by simp [h] at h1) hT fun k P hP h0 => by
    refine Submodule.span_induction (p := fun Q _ => eval x Q = 0) (fun Q h => hr k Q h.1 h.2.1 h.2.2) (map_zero _)
      (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (hd k P hP h0)
  have h2 : s * θ q c₀ = 1 := by rw [← h1, e]; rfl
  refine ⟨q, hq, right_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [is_rat_int_smul, e, (eq_inv_of_mul_eq_one_left h2)]
theorem over_prod_closed {σ : Type} (K : Subfield ℂ) (T : Finset σ) : Over K (∏ i ∈ T, MvPolynomial.X i : MvPolynomial σ ℂ) :=
  over_subfield_iff_liftable.2 ⟨∏ i ∈ T, MvPolynomial.X i, by simp⟩
theorem limit_point_condition.spectrum_ncard {x : ℕ → κ → ℂ} {ξ : κ → ℂ} (h : limit_point_condition K 𝒰 x ξ) {P : MvPolynomial κ ℂ} (hP : Over K P) :
    eval ξ P ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P ≠ 0 := by
  rw [Ne, h P hP]; exact Ultrafilter.eventually_not.symm
theorem limit_of_realization {𝒯 : Finset (Finset κ)} (hm : F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) (hd : F.homogeneous_span_condition θ F.algebraic_closure_Q_in_C X) (hK : F.algebraic_closure_Q_in_C ≤ K) {p : ℕ → A}
    (hp : ∀ m, p m ∈ X) {c₀ : κ} {T : Finset κ} (hT : T ∈ 𝒯)
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0) {ξ : κ → ℂ}
    (h : limit_point_condition K 𝒰 (fun m => F.proportional_entries_from θ c₀ (p m)) ξ) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.proportional_entries_from θ c₀ q = ξ := by
  refine existence_nonvanishing_coordinate hm hd ?_ ⟨T, hT, ?_⟩ fun k P a b c => (h P fun m => hK (b m)).2 (Eventually.of_forall fun m => ?_)
  · have := (h (MvPolynomial.X c₀ - 1) (over_subfield_iff_liftable.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩)).2
      (ev.mono fun m y => by simp [F.proportional_entries_from, y.1])
    simpa [sub_eq_zero] using this
  · have := (h.spectrum_ncard (over_prod_closed K T)).2 (ev.mono fun m y => by
      simp only [map_prod, eval_X, F.proportional_entries_from]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 y.2 i hi) y.1)
    simpa only [map_prod, eval_X] using this
  · simp only [is_rat_int_smul, hom_preserves_smul a, c _ (hp m), mul_zero]
theorem ultrafilter_coordinate_nonvanishing [Fintype κ] {𝒯 : Finset (Finset κ)} (hm : F.presentation_data_descent_data_frobenius_lifting X θ 𝒯) (𝒰 : Ultrafilter ℕ) {p : ℕ → A} (hp : ∀ m, p m ∈ X) :
    ∃ c₀, ∃ T ∈ 𝒯, ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0 := by
  obtain ⟨c₀, -, h1⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun c m => θ (p m) c ≠ 0)
    Set.finite_univ).1 (Eventually.of_forall fun m => (Function.ne_iff.1 (hm.ne _ (hp m))).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨T, hT, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun T m => ∏ i ∈ T, θ (p m) i ≠ 0)
    𝒯.finite_toSet).1 (Eventually.of_forall fun m => hm.Z_F_family _ (hp m))
  exact ⟨c₀, T, hT, h1.and h2⟩
theorem homogeneous_eval_vanishing_limit {κ' : Type} {p : ℕ → A} {q : A} {c₀ : κ} (h : limit_point_condition K 𝒰 (fun m => F.proportional_entries_from θ c₀ (p m)) (F.proportional_entries_from θ c₀ q))
    (h0 : θ q c₀ ≠ 0) {P : MvPolynomial κ' ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (o : Over K P) (π : κ' → κ)
    {t : κ' → ℂ} (ht : ∀ i, t i ∈ K) : eval (fun i => θ q (π i) * t i) P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (fun i => θ (p m) (π i) * t i) P = 0 := by
  have e : ∀ a, θ a c₀ ≠ 0 → (eval (fun i => F.proportional_entries_from θ c₀ a (π i) * t i) P = 0 ↔ eval (fun i => θ a (π i) * t i) P = 0) :=
    fun a ha => by
      have : (fun i => F.proportional_entries_from θ c₀ a (π i) * t i) = (θ a c₀)⁻¹ • fun i => θ a (π i) * t i := by
        ext i; simp only [F.proportional_entries_from, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hom_preserves_smul hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero ha))]
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 :=
    ((h.spectrum_ncard (over_X K c₀)).1 (by simp [F.proportional_entries_from, h0])).mono fun m y z => by simp [F.proportional_entries_from, z] at y
  have := h.bind_2 (fun i => MvPolynomial.X (π i) * C (t i)) (fun i => (over_X K _).mul (over_C (ht i))) P o
  simp only [map_mul, eval_X, eval_C] at this
  rw [← e q h0, this]
  exact eventually_congr (ev.mono fun m y => e _ y)
theorem finite_subset_vanishing {𝓕 : Set (A → ℂ)} (hN : F.filter_structure_irreducible_component_dimension_3 X 𝓕) {T : Set (A → ℂ)} (hT : T ⊆ 𝓕) :
    ∃ s ⊆ T, s.Finite ∧ ∀ τ ∈ X, (∀ f ∈ s, f τ = 0) → ∀ f ∈ T, f τ = 0 := by
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  refine ⟨s, hs, hf, fun τ h h' f hf' => ?_⟩
  have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
    fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
  exact (this ⟨h, h'⟩).2 f (Or.inl rfl)
end

theorem opaque_property_theta_series_lie_algebra_2 (G : composite_prop_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) : chart_compatibility_condition_theta_series_lie_algebra := by
  intro g r M c 𝒯 hg K 𝒰 p hK hQ hp
  obtain ⟨⟨hl_bound, hm⟩, hd⟩ := b.exists_reduction_family_2 g r M c 𝒯 hg
  refine ⟨fun p' hp' => ?_, fun 𝔲 D => ⟨fun q hq c₀ h0 h => ⟨hq, fun f hf => ?_⟩, fun q h => ⟨?_, fun q' h' => h.sign_type_product_evaluation h'⟩⟩⟩
  · obtain ⟨c₀, T, hT, ev⟩ := ultrafilter_coordinate_nonvanishing hm 𝒰 hp
    obtain ⟨c_prime, T', hT', eval2_vanishing_specialized⟩ := ultrafilter_coordinate_nonvanishing hm 𝒰 hp'
    obtain ⟨ξ, hξ⟩ := (k.deg_preserving_emb _ K 𝒰 (fun m => Sum.elim (F.proportional_entries_from (co M) c₀ (p m)) (F.proportional_entries_from (co M) c_prime (p' m))) hK).1
    obtain ⟨q, a1, a2, a3⟩ := limit_of_realization hm hd hQ hp hT ev (hξ.comp Sum.inl)
    obtain ⟨q', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := limit_of_realization hm hd hQ hp' hT' eval2_vanishing_specialized (hξ.comp Sum.inr)
    refine ⟨q, a1, q', bound_iterated, c₀, c_prime, a2, k_leq_R_bound, ?_⟩
    rw [a3, card_le_two_pow_T]
    convert hξ using 1
    ext (_ | _) <;> rfl
  · obtain ⟨e, P, h1, h2, rfl⟩ := ((b.transc_rank_props g r M c 𝒯 hg 𝔲 D).2.1 K).1 hf
    simpa using homogeneous_eval_vanishing_limit h h0 h1 h2 id (t := fun _ => 1) fun _ => K.one_mem
  · obtain ⟨s, s1, s2, cancellation_mod_three⟩ := finite_subset_vanishing (D.bdd_above_implies G) (T := {f ∈ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K | f q = 0})
      fun f hf => equivalence_class_monotone_in_K _ (Set.subset_univ _) hf.1
    exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
      ⟨hp m, fun f hf h0 => cancellation_mod_three _ (hp m) y f ⟨hf, h0⟩⟩

theorem alg_closed_countable_extension (s : Finset ℂ) : ∃ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ ∧
    IsAlgClosed K ∧ Countable K ∧ (∀ j, κ j ∈ K) ∧ (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) ∧
    (s : Set ℂ) ⊆ K := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  have := (s.finite_toSet.subset h2).fintype
  let e := (Fintype.equivFin I).symm
  have hr : Set.range (fun j => (e j : ℂ)) = I := by
    rw [show (fun j => (e j : ℂ)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ]; simp
  have hc : Countable (Subfield.closure I) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max I).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hs : ∀ x ∈ Algebra.adjoin ℚ I, x ∈ Subfield.closure I := fun x hx =>
    Algebra.adjoin_induction (fun x h => Subfield.subset_closure h) (fun q => SubfieldClass.ratCast_mem _ q)
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  refine ⟨_, fun j => e j, (algebraicClosure (Subfield.closure I) ℂ).toSubfield, h1.comp e e.injective,
    (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
    ((Algebraic.countable (Subfield.closure I) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
    fun j => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (e j).2⟩ : Subfield.closure I)),
    fun t ht => by rw [hr]; exact mem_algebraicClosure_iff.1 ht, fun t ht => mem_algebraicClosure_iff.2 ?_⟩
  obtain ⟨P, hP, h⟩ := h3 t ht
  let f : Algebra.adjoin ℚ I →+* Subfield.closure I := (Algebra.adjoin ℚ I).val.toRingHom.codRestrict _ fun x => hs x x.2
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h⟩

theorem opaque_property_theta_series_lie_algebra_3 (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (inverse_p_power_tendsto_zero : chart_compatibility_condition_theta_series_lie_algebra) (em : extension_rank_statement) : main_transfer := by
  intro cls st weighted_homog_coeff_homogeneous g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (chain_threshold_structure.tower_le_prod (b.sym_sub_nonempty g) (chain_threshold_structure.tower_le_prod (b.spectral_dim_formula g) (chain_threshold_structure.tower_le_prod (em g) (weighted_homog_coeff_homogeneous g))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, em, core⟩ r 𝔲 D V hV hc
  by_contra hinf
  have hs : D.Spec := (al r 𝔲 D).1
  obtain ⟨s, cauchy_schwarz_conj_dot⟩ := ((G.f.valuation_bounds_3 _ _ (extended_siegel_domain g r) D.θ).1 V hV.1).1
  obtain ⟨n, κ, K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := alg_closed_countable_extension s
  have base_exp_two_b_pow_b : F.ring_like_structure_on_relation (extended_siegel_domain g r) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K) V := uniform_eqicontinuity_widen_family (Subfield.closure_le.2 bounded_isotropic_set_cardinality) cauchy_schwarz_conj_dot
  have VX : V ⊆ extended_siegel_domain g r := by obtain ⟨T, -, rfl⟩ := base_exp_two_b_pow_b; exact fun _ h => h.1
  have lie_adjoint_and_bilinear_forms := G.f.lie_adjoint_bilinear_forms _ _ _ D.θ D.𝒯 D.model
  have weighted_matrix_sum := b.transc_rank_props g r M c 𝒯 hg
  have sub : ∀ T ∈ extended_siegel_domain g r, F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g r) D.theta_specialization (D.unit_avoidance_subset K T) := fun T hT => (lie_adjoint_and_bilinear_forms.2 (weighted_matrix_sum 𝔲 D).1 K matrix_left_inverse T hT).1
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ D.unit_avoidance_subset K T → D.specialized_invariant_int (D.unit_avoidance_subset K T) ≤ D.specialized_invariant_int (W m).1 → (W m).1 = D.unit_avoidance_subset K T :=
    fun m T hT h1 h2 => by
      by_contra kernel_nonzero
      exact absurd ((W m).2.2.2 _ (sub T (VX hT)) (h1.ssubset_of_ne kernel_nonzero) (trunc_sub_x base_exp_two_b_pow_b hT)) (not_lt.2 h2)
  choose p p1 p2 using fun m => lie_adjoint_and_bilinear_forms.1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 unit_shift_lemma)
  have complex_coeq_id : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp : ∀ m, p m ∈ extended_siegel_domain g r := fun m => VX (complex_coeq_id m)
  have h_finset_exists : ∀ m, (W m).1 = D.unit_avoidance_subset K (p m) := fun m => opt m _ (complex_coeq_id m) (p2 m) (by
    have e1 : D.specialized_invariant_int (W m).1 = D.good_dim (D.closure_transfer_across_spans (p m)) - D.good_dim (W m).1 :=
      ((G.f.gaussian_sum_period_domain_2 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K matrix_left_inverse _ (hp m)).2 _ (p1 m) (p2 m)
    have e2 : D.good_dim (W m).1 ≤ D.good_dim (D.unit_avoidance_subset K (p m)) := D.degree_monotone_in_subset G (p2 m)
    rw [e1, cell_lifting_data.dimension_identity G hs K (hp m)]
    omega)
  have pl := inverse_p_power_tendsto_zero g r M c 𝒯 hg K (hyperfilter ℕ) p unit_shift_lemma (algebraic_closure_le_intermediate K) hp
  obtain ⟨q₀, hq₀, h_q_bound_7, -, c₀, lam_times_minkowski_nonneg, n0, -, h_last_bound_8⟩ := pl.1 p hp
  have iterate_F_dominates_small_levels : limit_point_condition K (hyperfilter ℕ) (fun m => F.proportional_entries_from (co M) c₀ (p m)) (F.proportional_entries_from (co M) c₀ q₀) := h_last_bound_8.comp Sum.inl
  have h_prob_indep_3 := ((pl.2 𝔲 D).1 q₀ hq₀ c₀ n0 iterate_F_dominates_small_levels).lift_zero_mem base_exp_two_b_pow_b (Eventually.of_forall complex_coeq_id)
  let φ : neighborhood_structure r ℚ →ₗ[ℚ] neighborhood_structure (r + n) ℚ :=
    { toFun := fun S => (zero_linear_map r n)ᵀ * S * zero_linear_map r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (zero_linear_map r n)ᵀ * S * zero_linear_map r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  obtain ⟨𝔮, T₀, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := (st _ _ _ _ _ hc D.symm).2.2.2 n _ hu
  obtain ⟨D'⟩ := mu (r + n) _ (subalgebra_elements_symmetric l a2 a1.2.1)
  obtain ⟨γ, hγ, val_in_ring_of_int⟩ := a_le_t_minus_invR_times_J_with_Q q₀ ⟨h_prob_indep_3, hq₀⟩
  have hq := group_action_preserves_subset G l (bounded_element_satisfies_condition l hγ) hq₀
  obtain ⟨t, t0, etale_and_subring⟩ := (((b.ps_val_galois g r M c 𝒯 hg).mem γ).1 hγ).2 q₀ hq₀
  generalize multiplicative_action_instance γ.1 q₀ = q at val_in_ring_of_int hq etale_and_subring
  have n1 : co M q c₀ ≠ 0 := by rw [etale_and_subring]; exact mul_ne_zero t0 n0
  have scaled_lambda : F.proportional_entries_from (co M) c₀ q₀ = F.proportional_entries_from (co M) c₀ q := by
    ext i; simp only [F.proportional_entries_from, etale_and_subring, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  rw [scaled_lambda] at iterate_F_dominates_small_levels
  have lim := (pl.2 𝔲 D).1 q hq c₀ n1 iterate_F_dominates_small_levels
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => matrix_right_inverse.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu matrix_right_inverse K w matrix_left_inverse pair_four_eq_neg_2 K_difference_in_span hw
  obtain ⟨k, hk⟩ := (e2 q hq).2
  obtain ⟨π, τ, h_pre, h_map_ring_hom_eq⟩ := e1 k
  have lim' : D'.structure_good_function F.algebraic_closure_Q_in_C (hyperfilter ℕ) (fun m => pair_shift (p m) (w k)) (pair_shift q (w k)) := ⟨(h_map_ring_hom_eq q hq).1, fun f hf => by
    obtain ⟨e, P, h1, h2, rfl⟩ := ((b.transc_rank_props g (r + n) M c 𝒯 hg _ D').2.1 F.algebraic_closure_Q_in_C).1 hf
    have x := homogeneous_eval_vanishing_limit iterate_F_dominates_small_levels n1 h1 (fun m => algebraic_closure_le_intermediate K (h2 m)) π h_pre
    simp only [funext (h_map_ring_hom_eq q hq).2, fun m => funext (h_map_ring_hom_eq _ (hp m)).2]
    exact x⟩
  have cS := cell_lifting_data.spec_gives_finite_vanishing G (al _ _ D').1 (⟨𝔮, T₀, a1, a2, rfl⟩ : D'.is_toric_image_set _)
  have key := core _ _ D' _ _ _ (fun m => (h_map_ring_hom_eq _ (hp m)).1) lim'
    ((st _ _ _ _ _ a3 D'.symm).1 _ (trunc_sub_x cS (element_in_closure _ (a1.kernel_membership_iff_stability.2 (val_in_ring_of_int _)))))
  have height_data_distance : ∀ T ∈ extended_siegel_domain g r, D.good_dim (D.unit_avoidance_subset K T) = rank_in_subset K (D.θ T) := fun T hT => (((weighted_matrix_sum 𝔲 D).2.1 K).2.2 T hT).2.2.1 matrix_left_inverse
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = D.unit_avoidance_subset K q := by
    filter_upwards [key, ((pl.2 𝔲 D).2 q lim).1] with m x y
    refine opt m q (lim.lift_zero_mem base_exp_two_b_pow_b (Eventually.of_forall complex_coeq_id)) (by rw [h_finset_exists]; exact trunc_sub_x (fiber_is_in_equivalence_class _ _ _ _) y) ?_
    rw [dimension_formula_for_limit G l (al _ _ D') (h_map_ring_hom_eq q hq).1, dimension_formula_for_limit G l (al _ _ D') (h_map_ring_hom_eq _ (hp m)).1] at x
    obtain ⟨one_le_y_x, -⟩ := (e2 q hq).1 k
    obtain ⟨y2, h_zero_set_cover⟩ := (e2 _ (hp m)).1 k
    have def_delta_weighted_term := cell_lifting_data.degree_plus_finrank_identity_for_torus l (al r 𝔲 D) hq
    have h_self_of_nhds_2 := cell_lifting_data.degree_plus_finrank_identity_for_torus l (al r 𝔲 D) (hp m)
    rw [h_finset_exists, cell_lifting_data.dimension_identity G hs K hq, cell_lifting_data.dimension_identity G hs K (hp m), height_data_distance q hq, height_data_distance _ (hp m)]
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end theta_series_lie_algebra
