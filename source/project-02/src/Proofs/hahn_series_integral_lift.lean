import Proofs.subalgebra_dimension_formula
import Proofs.integral_covering_lifting
import Proofs.hahn_series_algebra_map
import Proofs.valuation_subring_integrality

noncomputable section

open NumberField Module IntermediateField IsLocalRing IsDedekindDomain.HeightOneSpectrum
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle diophantine_approximation_main.valuation_subring_integrality

section
variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)

private def map_data : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem hahn_series_map_algebra_map (a : R) : (algebraMap R R⸨X⸩ a).map ρ = algebraMap S S⸨X⸩ (ρ a) := by
  rw [hahn_algebra_map_single_zero, hahn_algebra_map_single_zero]
  ext n
  by_cases h : n = 0 <;> simp [h]
end

private theorem integrally_closed_iff_denominator_cleared {R K : Type} [CommRing R] [Field K] [Algebra R K] {S : Subalgebra R K} :
    IsIntegrallyClosed S ↔ ∀ y : K, IsIntegral S y → (∃ a ∈ S, a ≠ 0 ∧ a * y ∈ S) → y ∈ S := by
  let j : FractionRing S →ₐ[S] K := IsFractionRing.liftAlgHom (g := Algebra.ofId S K) Subtype.val_injective
  have hj : Function.Injective j := j.toRingHom.injective
  rw [isIntegrallyClosed_iff (FractionRing S)]
  refine ⟨fun H y hy ⟨a, ha, ha0, hay⟩ => ?_, fun H z hz => ?_⟩
  · have e : j (algebraMap S _ ⟨_, hay⟩ / algebraMap S _ ⟨a, ha⟩) = y := by
      rw [map_div₀, j.commutes, j.commutes]
      exact mul_div_cancel_left₀ y ha0
    obtain ⟨c, hc⟩ := H ((isIntegral_algHom_iff j hj).1 (e ▸ hy))
    rw [← e, ← hc, j.commutes]
    exact c.2
  · obtain ⟨b, a, ha, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    have ha0 : a.1 ≠ 0 := fun e => nonZeroDivisors.ne_zero ha (Subtype.ext e)
    refine ⟨⟨_, H _ (hz.map j) ⟨a, a.2, ha0, ?_⟩⟩, hj (j.commutes _)⟩
    rw [map_div₀, j.commutes, j.commutes]
    exact (mul_div_cancel₀ b.1 ha0).symm ▸ b.2

variable {k K : Type} [Field k] [Field K] {g : ℕ}

private theorem integrally_closed_preserved_under_map (basis : ring_span_characterization) (ρ : k →+* K) {C : step_function_structure_matrix_step_filtration_foundations k g} (hC : C.good_hypotheses)
    (h : IsIntegrallyClosed (C.map ρ).ring) : IsIntegrallyClosed C.ring := by
  obtain ⟨hC', -, -, mem, -⟩ := (basis k g C hC).2.2.2.2.2.1 K ρ
  refine integrally_closed_iff_denominator_cleared.2 fun y hy ⟨a, ha, ha0, hay⟩ => ?_
  let φ : C.ring →+* (C.map ρ).ring := ((map_data ρ).comp C.ring.val.toRingHom).codRestrict _ fun z => mem _ z.2
  have h₁ : map_data ρ y ∈ (C.map ρ).ring := integrally_closed_iff_denominator_cleared.1 h _
    (hy.map_of_comp_eq φ (map_data ρ) (RingHom.ext fun _ => rfl))
    ⟨map_data ρ a, mem a ha, (map_ne_zero _).2 ha0, by rw [← map_mul]; exact mem _ hay⟩
  rw [(basis k g C hC).1]
  refine (map_data ρ).injective ((((basis K g _ hC').1 _).1 h₁).trans (Eq.symm ?_))
  refine ((map_data ρ).toAddMonoidHom.map_finsum_of_preimage_zero (fun x hx => (map_eq_zero (map_data ρ)).1 hx) _).trans
    (finsum_congr fun l => ?_)
  ext n
  exact map_mul ρ (y.coeff _) ((C.f l).coeff n)

variable [Algebra k K]

private abbrev intermediate_field_algebra_inst (L : IntermediateField k K) : Algebra k L := inferInstance

private theorem subalgebra_admissibility.lift {j : K →ₐ[k] k⸨X⸩} {A : Subalgebra k k⸨X⸩} (h : subalgebra_admissibility j A) :
    ∃ ψ : A →ₐ[k] K, (∀ a, j (ψ a) = a) ∧ Function.Injective ψ ∧ ∀ f, ∃ a b, f = ψ a / ψ b := by
  let ψ : A →ₐ[k] K := (AlgEquiv.ofInjectiveField j).symm.toAlgHom.comp (Subalgebra.inclusion h.1)
  have hψ : ∀ a, j (ψ a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion h.1 a))
  refine ⟨ψ, hψ, fun a b e => Subtype.ext (by rw [← hψ a, e, hψ]), fun f => ?_⟩
  obtain ⟨c, hc, hc0, hcf⟩ := h.2 f
  refine ⟨⟨_, hcf⟩, ⟨c, hc⟩, j.toRingHom.injective ?_⟩
  change j f = j _
  rw [map_div₀, hψ, hψ]
  exact (mul_div_cancel_left₀ _ hc0).symm

private theorem finrank_eq_span_dim {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (ψ : A →ₐ[k] K)
    (inj : Function.Injective ψ) (div : ∀ f, ∃ a b, f = ψ a / ψ b) (y : A) [Module.Finite (Algebra.adjoin k {y}) A] :
    finrank k⟮ψ y⟯ K = finrank (Algebra.adjoin k {y}) A := by
  have image : (Algebra.adjoin k {y}).map ψ = Algebra.adjoin k {ψ y} := ψ.map_adjoin_singleton y
  have mem : ∀ r : Algebra.adjoin k {y}, ψ r ∈ k⟮ψ y⟯ := fun r =>
    algebra_adjoin_le_adjoin k {ψ y} (image.le ⟨r, r.2, rfl⟩)
  letI : Algebra A K := ψ.toRingHom.toAlgebra
  letI : Algebra (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    ((ψ.toRingHom.comp (Algebra.adjoin k {y}).val.toRingHom).codRestrict _ mem).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k {y}) k⟮ψ y⟯ K := .of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : FaithfulSMul (Algebra.adjoin k {y}) k⟮ψ y⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  haveI : IsFractionRing A K := .of_field _ _ div
  haveI : IsFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ := .of_field _ _ fun z => by
    obtain ⟨r, hr, s, hs, e⟩ := mem_adjoin_iff_div.1 z.2
    obtain ⟨a, ha, rfl⟩ := image.ge hr
    obtain ⟨b, hb, rfl⟩ := image.ge hs
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext e⟩
  exact congrArg Cardinal.toNat (Algebra.IsAlgebraic.rank_of_isFractionRing (Algebra.adjoin k {y}) k⟮ψ y⟯ A K)

private theorem frame_degree_eq_nm (s : main_structure_prop) (hg : 0 < g) {j : K →ₐ[k] k⸨X⸩} {C : step_function_structure_matrix_step_filtration_foundations k g} (hC : C.good_hypotheses)
    (h : subalgebra_admissibility j C.ring) {φ : K} (hφ : j φ = C.f (2 * g)) : finrank k⟮φ⟯ K = 2 * g := by
  obtain ⟨ψ, hψ, inj, div⟩ := h.lift
  let y : C.ring := ⟨C.f (2 * g), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  obtain ⟨fin, rank⟩ := ((s.h_order_valuation k g _).2 C hC rfl).2.2 (2 * g) y ((s.ring_span_char k g C hC).2.1 _ le_rfl) (by omega)
  obtain rfl : φ = ψ y := j.toRingHom.injective (hφ.trans (hψ y).symm)
  rw [finrank_eq_span_dim ψ inj div, rank]

private theorem alg_equiv_transfer_absolute_value_property (s : main_structure_prop) (val_ev_dominated_by_const : integral_closure_condition_integral_closure_valuation_correspondence) (degree_plus_one_le_val_plus_bound : herbrand_dimension_formula) (hg : 0 < g) (O : ValuationSubring k)
    [PerfectField (ResidueField O)] {w : AbsoluteValue k ℝ} (hO : ∀ a, a ∈ O ↔ w a ≤ 1) {D : step_function_structure_matrix_step_filtration_foundations O g} (hD : D.good_hypotheses)
    (closed : IsIntegrallyClosed (D.map (residue O)).ring) {j : K →ₐ[k] k⸨X⸩}
    (fraction_ring_representation : subalgebra_admissibility j (D.map O.subtype).ring) : local_growth_realization K g w := by
  obtain ⟨ψ, hψ, inj, div⟩ := fraction_ring_representation.lift
  have hj : Function.Injective j := j.toRingHom.injective
  letI : Algebra (D.map O.subtype).ring K := ψ.toRingHom.toAlgebra
  haveI : FaithfulSMul (D.map O.subtype).ring K := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : IsFractionRing (D.map O.subtype).ring K := .of_field _ _ div
  obtain ⟨V, red, ker, H⟩ := val_ev_dominated_by_const k K O g D hD
  obtain ⟨valid, -, -, mem, -⟩ := (s.ring_span_char O g D hD).2.2.2.2.2.1 k O.subtype
  obtain ⟨valid', -, -, mem', -⟩ := (s.ring_span_char O g D hD).2.2.2.2.2.1 _ (residue O)
  have lift : ∀ y ∈ D.ring, ∃ h : V, j h = y.map O.subtype ∧ red h = y.map (residue O) := fun y hy => by
    obtain ⟨h, e, e'⟩ := (H ⟨_, mem y hy⟩).2.1 y hy rfl
    exact ⟨h, (congrArg j e).trans (hψ _), e'⟩
  have const : ∀ a, algebraMap k K a ∈ V ↔ a ∈ O := fun a => by
    rw [← ψ.commutes]
    refine (H (algebraMap k _ a)).1.trans ?_
    change bounded_support_step O (algebraMap k k⸨X⸩ a) ↔ _
    rw [hahn_algebra_map_single_zero]
    exact ⟨fun h => by simpa using h 0, fun h n => by by_cases e : n = 0 <;> simp [e, h]⟩
  have h_red_eq_algebra_map : ∀ c : O, red ⟨_, (const c).2 c.2⟩ = algebraMap _ _ (residue O c) := fun c => by
    obtain ⟨h, e, e'⟩ := lift _ (D.ring.algebraMap_mem c)
    rw [hahn_series_map_algebra_map] at e e'
    rw [← e']
    exact congrArg red (Subtype.ext (hj ((j.commutes _).trans e.symm)))
  have inv : ∀ h : V, red h ≠ 0 → h.1 ≠ 0 ∧ h.1⁻¹ ∈ V := fun h e => by
    refine ⟨fun e₀ => e (by rw [show h = 0 from Subtype.ext e₀, map_zero]), ?_⟩
    rw [← V.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 (mt (ker h).2 e))
  let L : IntermediateField (ResidueField O) (ResidueField O)⸨X⸩ := Subfield.toIntermediateField
    { red.range with
      inv_mem' := by
        rintro _ ⟨h, rfl⟩
        by_cases e : red h = 0
        · exact ⟨0, by rw [e, inv_zero, map_zero]⟩
        · refine ⟨⟨_, (inv h e).2⟩, eq_inv_of_mul_eq_one_left ?_⟩
          rw [← map_mul, ← red.map_one]
          exact congrArg red (Subtype.ext (inv_mul_cancel₀ (inv h e).1)) }
    fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      exact ⟨_, h_red_eq_algebra_map c⟩
  letI := intermediate_field_algebra_inst L
  have exists_field_with_adjoin_eq_top_and_trdeg_bound : subalgebra_admissibility L.val (D.map (residue O)).ring := by
    refine ⟨Algebra.adjoin_le ?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      obtain ⟨h, -, e⟩ := lift (D.f l) (Algebra.subset_adjoin ⟨l, rfl⟩)
      exact ⟨⟨_, h, e⟩, rfl⟩
    rintro ⟨_, h, rfl⟩
    change ∃ c ∈ (D.map (residue O)).ring, c ≠ 0 ∧ c * red h ∈ (D.map (residue O)).ring
    by_cases e : red h = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [e, mul_zero]; exact zero_mem _⟩
    obtain ⟨a, b, hab⟩ := div h.1
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 (hab.symm.trans_ne (inv h e).1)
    have split : ∀ y, ψ y ≠ 0 → ∃ (c : k) (u : V), red u ≠ 0 ∧ red u ∈ (D.map (residue O)).ring ∧
        ψ y = algebraMap k K c * u := fun y hy => by
      obtain ⟨c, y₀, hy₀, ne, e⟩ := (H y).2.2 fun e => hy (by rw [e, map_zero])
      obtain ⟨u, e₁, e₂⟩ := lift y₀ hy₀
      exact ⟨c, u, e₂.trans_ne ne, e₂ ▸ mem' _ hy₀,
        hj (by rw [hψ, map_mul, j.commutes, e₁, e, smul_eq_algebraMap_mul])⟩
    obtain ⟨α, u, hu, hu', exists_derivative_operator⟩ := split a ha
    obtain ⟨β, v, frame_derivative_formula, hv', ev⟩ := split b hb
    have hβ : algebraMap k K β ≠ 0 := left_ne_zero_of_mul (ev.symm.trans_ne hb)
    have key : v.1 * h.1 = algebraMap k K (α / β) * u := by
      have := (inv v frame_derivative_formula).1
      rw [hab, exists_derivative_operator, ev, map_div₀]
      field_simp
    have hc : α / β ∈ O := by
      rw [← const, ← mul_div_cancel_right₀ (algebraMap k K (α / β)) (inv u hu).1, ← key, div_eq_mul_inv]
      exact mul_mem (mul_mem v.2 h.2) (inv u hu).2
    refine ⟨red v, hv', frame_derivative_formula, ?_⟩
    rw [← map_mul, show v * h = ⟨_, (const _).2 hc⟩ * u from Subtype.ext key, map_mul, h_red_eq_algebra_map ⟨_, hc⟩]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) hu'
  obtain ⟨φ, hφ, hφ'⟩ := lift (D.f (2 * g)) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have cardinality_delta_norm_bounds := (s.h_order_valuation _ g _).2 _ valid' rfl
  refine ⟨V, ResidueField O, L, inferInstance, inferInstance, inferInstance, red.codRestrict L fun h => ⟨h, rfl⟩, φ,
    fun a => (const a).trans (hO a), fun ⟨_, h, e⟩ => ⟨h, Subtype.ext e⟩, Set.ext fun x => ⟨?_, ?_⟩,
    (degree_plus_one_le_val_plus_bound _ L g L.val _ ⟨cardinality_delta_norm_bounds.1, cardinality_delta_norm_bounds.2.1⟩ closed exists_field_with_adjoin_eq_top_and_trdeg_bound).1, fun ⟨c, e⟩ => ?_,
    (frame_degree_eq_nm s hg valid' exists_field_with_adjoin_eq_top_and_trdeg_bound (φ := ⟨_, φ, rfl⟩) hφ').trans (frame_degree_eq_nm s hg valid fraction_ring_representation hφ).symm⟩
  · rintro ⟨⟨_, h⟩, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, Subtype.ext (h_red_eq_algebra_map ⟨a, (const a).1 h⟩).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨_, ⟨_, rfl⟩, Subtype.ext (h_red_eq_algebra_map c)⟩
  · have e' : algebraMap _ _ c = (D.map (residue O)).f (2 * g) := (congrArg Subtype.val e).trans hφ'
    have one := ((s.ring_span_char _ g _ valid').2.1 _ le_rfl).1
    rw [← e', hahn_algebra_map_single_zero, HahnSeries.coeff_single_of_ne (by omega)] at one
    exact zero_ne_one one

theorem main_result_cells (cells : pair_with_step_bound) (val_ev_dominated_by_const : integral_closure_condition_integral_closure_valuation_correspondence) (degree_plus_one_le_val_plus_bound : herbrand_dimension_formula) : number_field_construction := by
  intro F _ _ g A hg hA
  have s := cells.height_with_iff
  obtain ⟨C, Φ, hC, -, -, discr, -, hΦ, good⟩ := cells.subalgebra_normalization F g A hg hA
  letI := intermediate_field_algebra_inst (adjoin F (A : Set F⸨X⸩))
  have fraction_ring_representation : subalgebra_admissibility (adjoin F (A : Set F⸨X⸩)).val A := by
    refine ⟨fun y hy => ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩, fun f => ?_⟩
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.1 f.2
    rw [Algebra.adjoin_eq] at ha hb
    change ∃ c ∈ A, c ≠ 0 ∧ c * f.1 ∈ A
    by_cases h : b = 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp [e, h]⟩
    · exact ⟨b, hb, h, by rwa [e, mul_div_cancel₀ _ h]⟩
  have closed : IsIntegrallyClosed A := by
    have h := integrally_closed_preserved_under_map s.ring_span_char _ hC ((discr _ (algebraMap F (AlgebraicClosure F))).1 ⟨(), by simp⟩)
    rw [← hΦ] at h
    exact .of_equiv (Φ.subalgebraMap A).symm.toRingEquiv
  obtain ⟨genus_2, order, regular⟩ := degree_plus_one_le_val_plus_bound F _ g _ A hA.2 closed fraction_ring_representation
  refine ⟨_, inferInstance, inferInstance, _, genus_2, order, regular, fun w hw => ?_⟩
  obtain ⟨O, D, μ, Ψ, hO, hD, global_height_bound_from_element, iso⟩ := good w hw
  let τ : O →+* valuationSubringAtPrime F w.maximalIdeal :=
    O.subtype.codRestrict _ fun a => (ring_iff_finite_sum_expansion w _).2 ((hO _).1 a.2)
  have valid := ((s.ring_span_char O g D hD).2.2.2.2.2.1 _ τ).1
  haveI := residue_field_finite_module w
  let κ := ResidueField (valuationSubringAtPrime F w.maximalIdeal)
  refine alg_equiv_transfer_absolute_value_property s val_ev_dominated_by_const degree_plus_one_le_val_plus_bound hg _ (ring_iff_finite_sum_expansion w) valid (integrally_closed_preserved_under_map s.ring_span_char
    (algebraMap κ (AlgebraicClosure κ)) ((s.ring_span_char _ g _ valid).2.2.2.2.2.1 _ _).1
      ((global_height_bound_from_element _ (((algebraMap κ (AlgebraicClosure κ)).comp (residue _)).comp τ)).1
        ⟨(), (map_one _).trans_ne one_ne_zero⟩)) (j := (Φ.trans Ψ).toAlgHom.comp (adjoin F (A : Set F⸨X⸩)).val) ?_
  have ring : ((D.map τ).map (valuationSubringAtPrime F w.maximalIdeal).subtype).ring =
      A.map (Φ.trans Ψ).toAlgHom := by
    refine iso.2.symm.trans ?_
    rw [← hΦ, Subalgebra.map_map]
    rfl
  rw [ring]
  refine ⟨?_, fun f => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, subset_adjoin _ _ hy⟩, rfl⟩
  · obtain ⟨c, hc, hc0, hcf⟩ := fraction_ring_representation.2 f
    exact ⟨_, ⟨c, hc, rfl⟩, (map_ne_zero _).2 hc0, _, hcf, map_mul _ _ _⟩

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
