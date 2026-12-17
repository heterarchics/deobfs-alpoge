import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace scheme_main_theorem_implication

theorem valuation_subring_membership_valuation_subring_integral_cover {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    a ∈ (w.maximalIdeal.valuation F).valuationSubring ↔ w a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem valuation_subring_proper {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have hlt : l.valuation F (algebraMap (𝓞 F) F x) < 1 := (l.valuation_lt_one_iff_mem x).2 hx
  have kernel_nonzero : algebraMap (𝓞 F) F x ≠ 0 := by
    simpa using hx0
  have hinv : (algebraMap (𝓞 F) F x)⁻¹ ∈ (l.valuation F).valuationSubring := by
    rw [h]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hinv
  have hpos : 0 < l.valuation F (algebraMap (𝓞 F) F x) := (Valuation.pos_iff _).2 kernel_nonzero
  exact absurd hlt (not_lt.2 ((inv_le_one₀ hpos).1 hinv))

theorem scalar_tower_span_criterion {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (ω : M)
    (hω : Function.Injective fun φ : L => φ • ω) {ι : Type} (f : ι → L) (φ : L) :
    φ • ω ∈ Submodule.span k (Set.range fun j => f j • ω) ↔
      φ ∈ Submodule.span k (Set.range f) := by
  let Φ : L →ₗ[k] M :=
    { toFun := fun φ => φ • ω
      map_add' := fun a b => add_smul a b ω
      map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
  have hr : (Set.range fun j => f j • ω) = Φ '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, h_witness_111⟩
    rwa [hω h_witness_111] at hy
  · intro h
    exact ⟨φ, h, rfl⟩

theorem ideal_span_submodule_membership {E K₁ K : Type} [Field E] [Field K₁] [Field K] [Algebra E K₁] [Algebra E dual_algebraic_closure_Q]
    [Algebra dual_algebraic_closure_Q K] [Algebra K₁ K] [Algebra E K] [IsScalarTower E K₁ K] [IsScalarTower E dual_algebraic_closure_Q K]
    (T : Set K₁) : Submodule.span dual_algebraic_closure_Q (algebraMap K₁ K '' (Submodule.span E T : Set K₁)) =
      Submodule.span dual_algebraic_closure_Q (algebraMap K₁ K '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E dual_algebraic_closure_Q K, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem extremal_degree_bound (arithmetical_definability Q M R L diophantine_approx_class H param_2 h_param_ineq_2 ε ε' d G : ℝ) (hEF : 0 ≤ arithmetical_definability) (hQ : 1 ≤ Q) (hq_exists : Q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ diophantine_approx_class) (hε' : 0 < ε') (h_eps_sq_eq_one : ε' * (|h_param_ineq_2| + 1) = ε)
    (h_height_bound_16 : Q * H ≤ h_param_ineq_2 * L + h_param_ineq_2 * diophantine_approx_class + h_param_ineq_2) :
    arithmetical_definability * Q * (M * ((R + (G + ε') * diophantine_approx_class) / Q + ε' * H) + param_2) ≤
      arithmetical_definability * (M * (R + ε * L + (G + ε) * diophantine_approx_class) + (d * |param_2| + M * (ε' * |h_param_ineq_2|))) := by
  have h_log_height_nonneg_2 : Q ≠ 0 := by positivity
  have h1 : Q * param_2 ≤ d * |param_2| := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (mul_le_mul_of_nonneg_right hq_exists (abs_nonneg _))
  have h2 : h_param_ineq_2 * L + h_param_ineq_2 * diophantine_approx_class + h_param_ineq_2 ≤ |h_param_ineq_2| * L + |h_param_ineq_2| * diophantine_approx_class + |h_param_ineq_2| := by
    have := le_abs_self h_param_ineq_2
    nlinarith [mul_le_mul_of_nonneg_right this hL, mul_le_mul_of_nonneg_right this hD]
  have h3 : ε' * (Q * H) ≤ ε' * (|h_param_ineq_2| * L + |h_param_ineq_2| * diophantine_approx_class + |h_param_ineq_2|) :=
    mul_le_mul_of_nonneg_left (h_height_bound_16.trans h2) hε'.le
  have h5 : ε * L = ε' * |h_param_ineq_2| * L + ε' * L := by rw [← h_eps_sq_eq_one]; ring
  have reduction_coordinate_height_dichotomy : ε * diophantine_approx_class = ε' * |h_param_ineq_2| * diophantine_approx_class + ε' * diophantine_approx_class := by rw [← h_eps_sq_eq_one]; ring
  have h4 : ε' * diophantine_approx_class + ε' * (Q * H) ≤ ε * L + ε * diophantine_approx_class + ε' * |h_param_ineq_2| := by
    nlinarith [mul_nonneg hε'.le hL]
  have h7 : arithmetical_definability * Q * (M * ((R + (G + ε') * diophantine_approx_class) / Q + ε' * H) + param_2) =
      arithmetical_definability * (M * (R + (G + ε') * diophantine_approx_class + ε' * (Q * H)) + Q * param_2) := by
    field_simp
  rw [h7]
  apply mul_le_mul_of_nonneg_left _ hEF
  nlinarith [mul_le_mul_of_nonneg_left h4 hM]

theorem h_vanishes_on_U : weight_exponent_support_bounds := by
  intro hK h_intro_30 h_bounded_4 h_intro_var_34 l_prime_exists h_subalgebra_le h_extra_31 h_mul_in_ideal hPL combined_height h_extra_param hSP h_witness_117 g d ε hg hε
  obtain ⟨n, h_param_ineq_2, h_sp_result⟩ := hSP g hg d
  have hA1 : (0 : ℝ) < |h_param_ineq_2| + 1 := by positivity
  set ε' : ℝ := ε / (|h_param_ineq_2| + 1) with epsilon_def_2
  have hε' : 0 < ε' := div_pos hε hA1
  have h_eps_sq_eq_one : ε' * (|h_param_ineq_2| + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hA1)
  obtain ⟨m₀, hm₀⟩ := h_witness_117 g d n ε' hg hε'
  refine ⟨max m₀ 2, fun m hm => ?_⟩
  obtain ⟨param_2, h_bound_13⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  have exponential_inverse_for_level_two : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨d * |param_2| + (m : ℝ) ^ 2 / 2 * (ε' * |h_param_ineq_2|), ?_⟩
  intro F E _ _ _ _ _ C C' p S r hd g_plus_two_le_error hbase cone_satisfaction hS N t s γ γ' ht hs h_deformation hinf hfin hfinite
  have h_w_le_truncation := (hK.feasible_set_def F C).1
  have h_w_le_lift := (hK.feasible_set_def E C').1
  obtain ⟨i, not_in_separation, index_witness, -⟩ := hK.field_morphism_lift F E C C' p hbase
  obtain ⟨t₀, ht₀, -⟩ := h_w_le_truncation.1
  have ht' : Transcendental E (i t₀) := by
    intro halg
    let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2 : IsAlgebraic F (i t₀) := halg.restrictScalars F
    let residue_field_alg_inst : C.field →ₐ[F] C'.field := { i with commutes' := fun a => not_in_separation a }
    exact ht₀ ((isAlgebraic_algHom_iff residue_field_alg_inst residue_field_alg_inst.toRingHom.injective).1 h2)
  obtain ⟨d₀, d0_property, -, -, h_d0_bound, -⟩ := h_intro_var_34 F C t₀ ht₀
  obtain ⟨d₁, h_d1_exists, -, h_witness_96, -, h_degree_bound_27⟩ := h_intro_var_34 E C' (i t₀) ht'
  have h_d_ne_zero : d₀ ≠ 0 := by
    intro h0; rw [h0] at d0_property; simp at d0_property
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, _, _, X, bound_monotone_exponent, h_dim_extension, hadj, exponent_bound_2, adjacency_bound, h_last_component_28⟩ :=
    h_extra_param F E C.field C'.field i t₀ d₀ d₁ h_w_le_truncation h_w_le_lift not_in_separation index_witness d0_property h_d1_exists
  have hx0 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, exponent_bound_2.symm⟩
  have hadj1 : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (algebraMap C'.field K)) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨i b, h_dim_extension b⟩
  have hx1 : X.x ∈ Set.range (algebraMap C'.field K) := ⟨i t₀, by rw [h_dim_extension, exponent_bound_2]⟩
  have energy_eq : ∀ a : E, algebraMap C'.field K (algebraMap E C'.field a) = algebraMap dual_algebraic_closure_Q K (up a) :=
    fun a => (IsScalarTower.algebraMap_apply E C'.field K a).symm.trans
      (IsScalarTower.algebraMap_apply E dual_algebraic_closure_Q K a)
  obtain ⟨z, G, witness_exists_4, hGH⟩ := h_sp_result F C S hd g_plus_two_le_error cone_satisfaction
  obtain ⟨integral_span_condition, h_def_eq, h_alg_indep_apply, h_extra_condition, span_condition⟩ := hPL F C.field h_w_le_truncation K X d₀ hadj hx0 adjacency_bound n z G witness_exists_4

  have h_le_add : genus_2 dual_algebraic_closure_Q K = g := by
    have adjunction_result := h_subalgebra_le F C.field h_w_le_truncation K X d₀ hadj hx0 adjacency_bound 1
    have hsep : transcendental_separable_field_extension_valuation F t₀ := by
      have _ := (hK.separating_polynomial_def F C.field h_w_le_truncation.1).1 t₀ ht₀
      exact ⟨ht₀, inferInstance⟩
    have hbij := (hK.separating_polynomial_def F C.field h_w_le_truncation.1).2.2 t₀ hsep
    let Φ : C.field →ₗ[F] Ω[C.field⁄F] :=
      { toFun := fun φ => φ • D F C.field t₀
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
    let V : Submodule F C.field := C.triple_from_pair.comap Φ
    have hV : {φ | is_wth_power_form d₀ 1 φ} = (V : Set C.field) := by
      ext φ; exact (h_d0_bound φ).symm
    have trans_basis_struct : finrank F V = C.genus_2 := by
      have e := Submodule.equivMapOfInjective Φ hbij.injective V
      rw [e.finrank_eq, Submodule.map_comap_eq_of_surjective hbij.surjective]
      rfl
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [trans_basis_struct, g_plus_two_le_error]; omega)
    let b := Module.finBasis F V
    let e : Fin (finrank F V) → C.field := fun j => (b j : C.field)
    have hli : LinearIndependent F e := b.linearIndependent.map' V.subtype V.ker_subtype
    have ideal_comap_mem : Submodule.span F (Set.range e) = V := by
      have : Set.range e = V.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    have h_ring_extension := (l_prime_exists F C.field h_w_le_truncation K X d₀ hadj hx0 adjacency_bound).2.2 _ e hli
    have hR1 := adjunction_result.1
    rw [Nat.cast_one] at hR1
    rw [← adjunction_result.2.1, hR1, hV, ← ideal_comap_mem, ideal_span_submodule_membership, ← Set.range_comp, finrank_span_eq_card h_ring_extension,
      Fintype.card_fin, trans_basis_struct, g_plus_two_le_error]

  let r' : FinitePlace F →₀ ℕ := Finsupp.onFinset (S.image FinitePlace.mk)
    (fun w => if w.maximalIdeal ∈ S then r w.maximalIdeal else 0) (by
      intro w hw
      by_cases h : w.maximalIdeal ∈ S
      · exact Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal w⟩
      · simp [h] at hw)
  have hr' : ∀ w, r' w = if w.maximalIdeal ∈ S then r w.maximalIdeal else 0 :=
    fun w => Finsupp.onFinset_apply
  have hsum : r'.sum (fun l k => (k : ℝ) * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image
      (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [FinitePlace.maximalIdeal_mk, hl]
  have h_place_condition : ∀ w : FinitePlace F, 2 * g - 2 ≤ r' w ∨ ∃ ν, special_place_condition integral_span_condition X g w ν ∧ 3 * ν ≤ r' w := by
    intro w
    have mk : ∀ ν, exists_bounded_formally_smooth_model C (w.maximalIdeal.valuation F).valuationSubring ν →
        special_place_condition integral_span_condition X g w ν := by
      intro ν hν
      obtain ⟨k, B, θ, ch, hat⟩ := h_intro_30 F C _ ν d₀ (valuation_subring_proper _) h_d_ne_zero hν
      have := h_extra_31 F C.field h_w_le_truncation K X d₀ hadj hx0 adjacency_bound n integral_span_condition w _ k ν B θ ch (by omega)
        (valuation_subring_membership_valuation_subring_integral_cover w) h_extra_condition hat
      rwa [h_le_add] at this
    by_cases hS' : w.maximalIdeal ∈ S
    · have hr : r' w = r w.maximalIdeal := by rw [hr']; simp [hS']
      rcases hS _ hS' with h | ⟨ν, hν, h3⟩
      · left; rw [hr]; exact h
      · right; exact ⟨ν, mk ν hν, hr ▸ h3⟩
    · right
      refine ⟨0, mk 0 (h_bounded_4 F C _ (valuation_subring_proper _) (cone_satisfaction _ hS')), by omega⟩

  obtain ⟨c, hc0, hc⟩ := combined_height E C' m t (i t₀) (by omega) ht ht'
  have shift_invariance_implies_range : ∀ y, integral_span_condition.is_fixed F y → y ∈ Set.range (algebraMap C'.field K) := fun y hy => by
    obtain ⟨b, hb⟩ := (h_extra_condition y).1 hy
    exact ⟨i b, (h_dim_extension b).trans hb⟩
  have hxt : algebraMap C'.field K (i t₀) = X.x := (h_dim_extension t₀).trans exponent_bound_2.symm
  have h_sum_eq_zero_4 : ∀ a : Fin N → E, ∑ j, up (a j) • algebraMap C'.field K (s j * c) =
      algebraMap C'.field K ((∑ j, a j • s j) * c) := by
    intro a
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, Algebra.smul_def (a j) (s j * c),
      map_mul (algebraMap C'.field K) (algebraMap E C'.field (a j)), energy_eq, Algebra.smul_def]
  have k_char : ∀ y : C'.field, algebraMap C'.field K y ∈ Subfield.closure
      (Set.range (algebraMap C.field K) ∪ Set.range fun a : E => algebraMap dual_algebraic_closure_Q K (up a)) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E (Set.range i)).toSubfield := by
      rw [index_witness]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hy
    have hle : Subfield.closure (Set.range (algebraMap E C'.field) ∪ Set.range i) ≤
        (Subfield.closure (Set.range (algebraMap C.field K) ∪
          Set.range fun a : E => algebraMap dual_algebraic_closure_Q K (up a))).comap (algebraMap C'.field K) := by
      rw [Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨a, (energy_eq a).symm⟩)
      · exact Subfield.subset_closure (Or.inl ⟨b, (h_dim_extension b).symm⟩)
    exact hle hy
  have eval2_homogeneous_scaling_compatible_embedding_lifting : LinearIndependent E fun j => s j * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  have h_s_bound_6 := (l_prime_exists E C'.field h_w_le_lift K X d₁ hadj1 hx1 h_last_component_28).2.2 N _ eval2_homogeneous_scaling_compatible_embedding_lifting
  have hsep : transcendental_separable_field_extension_valuation E (i t₀) := by
    have _ := (hK.separating_polynomial_def E C'.field h_w_le_lift.1).1 (i t₀) ht'
    exact ⟨ht', inferInstance⟩
  have hinj := ((hK.powers E C'.field h_w_le_lift.1 (i t₀) m hsep).1).injective
  have hc1 : ∀ x : C'.field, x • omega_tprod E m (D E C'.field t) =
      (x * c) • omega_tprod E m (D E C'.field (i t₀)) := fun x => (hc x).1
  simp only [hc1] at h_deformation
  have field_ext_intro : {φ | is_wth_power_form d₁ m φ} =
      (Submodule.span E (Set.range fun j => s j * c) : Set C'.field) := by
    ext φ
    change is_wth_power_form d₁ m φ ↔ _
    rw [← h_witness_96 m φ, ← h_deformation]
    exact scalar_tower_span_criterion _ hinj _ φ
  have hsspan : Submodule.span dual_algebraic_closure_Q (Set.range fun j => algebraMap C'.field K (s j * c)) =
      X.R m 0 := by
    rw [(h_subalgebra_le E C'.field h_w_le_lift K X d₁ hadj1 hx1 h_last_component_28 m).1, field_ext_intro, ideal_span_submodule_membership, ← Set.range_comp]
    rfl

  have top_val_eq : ∀ v : InfinitePlace E, (γ v).det ≠ 0 ∧ ∀ i' (σ : dual_algebraic_closure_Q →+* ℂ),
      (∀ a : E, ‖σ (up a)‖ = v a) →
        trace_integral_bound integral_span_condition X σ m (∑ j, up (γ v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hinf v).1, fun i' σ hσ => ?_⟩
    have main_conjunction_third_group_holds : InfinitePlace.mk (σ.comp (algebraMap E dual_algebraic_closure_Q)) = v :=
      InfinitePlace.ext _ _ fun a => by rw [InfinitePlace.apply]; exact hσ a
    have h1 := (hinf v).2 i' _ main_conjunction_third_group_holds
    rw [(hc _).2] at h1
    rw [h_sum_eq_zero_4]
    exact h_mul_in_ideal E C'.field h_w_le_lift K X d₁ hadj1 hx1 h_last_component_28 F n integral_span_condition σ m _ (i t₀) exponential_inverse_for_level_two hxt shift_invariance_implies_range h1
  have nonvanishing_log_representation : ∀ v : FinitePlace E, (γ' v).det ≠ 0 ∧ ∀ i' (v' : AbsoluteValue dual_algebraic_closure_Q ℝ)
      (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) → valuation_subring_iff_abs_val_le_one V v' →
        element_has_weight_w_form X V m (∑ j, up (γ' v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hfin v).1, fun i' v' V hv' hV => ?_⟩
    have h1 := (hfin v).2 i'
    rw [hc1] at h1
    obtain ⟨c', hc', u, hu⟩ := h_degree_bound_27 m _ v.1 h1 (V.comap (algebraMap C'.field K)) fun a => by
      rw [ValuationSubring.mem_comap, energy_eq, hV (up a), hv' a, FinitePlace.coe_apply]
    refine ⟨algebraMap C'.field K c', hc', algebraMap C'.field K u, ?_⟩
    rw [h_sum_eq_zero_4, hu, map_mul, map_pow, map_div₀, h_last_component_28]
  have key := h_bound_13 F E K integral_span_condition X r' N (fun j => algebraMap C'.field K (s j * c)) γ γ'
    (fun a ha => by
      obtain ⟨b, hb⟩ := ha
      exact ⟨algebraMap F E b, by rw [bound_monotone_exponent]; exact hb⟩)
    hd h_le_add ((h_extra_condition X.x).2 hx0) h_place_condition (fun j => span_condition E _ (k_char _)) h_s_bound_6 hsspan top_val_eq nonvanishing_log_representation
    hfinite
  rw [hsum] at key
  refine key.trans ?_

  have h_adjoin_le_q : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hdist : ∑ l ∈ S, ((r l : ℝ) + ε) * Real.log (Ideal.absNorm l.asIdeal : ℝ) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal : ℝ) +
        ε * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => add_mul _ _ _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rcases eq_or_ne (discr F) 0 with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs h)
  simp only [bound] at hGH
  rw [h_adjoin_le_q, hdist]
  exact extremal_degree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast hd) (by positivity)
    (Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _) hD hε' h_eps_sq_eq_one (h_def_eq.trans hGH)

end scheme_main_theorem_implication

theorem scheme_main_theorem_implication : weight_exponent_support_bounds := by
  exact bounded_height_framework.scheme_height_bounds.Scheme.scheme_main_theorem_implication.h_vanishes_on_U

end bounded_height_framework.scheme_height_bounds.Scheme
