import Proofs.ultraproduct_fiber_transfer

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.ultraproduct_field_properties

open reduced_basis_valuation IntermediateField Filter

open scoped Classical

theorem transcendental_adjoin_finite_dim {K L : Type} [Field K] [Field L] [Algebra K L] (w : Fin 2 → L)
    (hw : adjoin K (Set.range w) = ⊤) {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0)
    (sup_tangent_det_pos : MvPolynomial.aeval w P = 0) (j j' : Fin 2) (hj : Transcendental K (w j)) (kernel_nonzero : j' ≠ j) :
    FiniteDimensional K⟮w j⟯ L := by
  have not_indep_x : ¬ AlgebraicIndependent K w := fun h => hP (h.eq_zero_of_aeval_eq_zero P sup_tangent_det_pos)
  have halg : IsAlgebraic K⟮w j⟯ (w j') := by
    by_contra pred_trace
    apply not_indep_x
    have h1 : AlgebraicIndepOn K w {j} := (algebraicIndependent_singleton_iff ⟨j, rfl⟩).mpr hj
    have h2 := (AlgebraicIndepOn.insert_iff (x := w) (s := {j}) (i := j') (by simpa using kernel_nonzero)).mpr
      ⟨h1, by rw [Set.image_singleton, ← transcendental_adjoin_iff]; exact pred_trace⟩
    have huniv : (insert j' {j} : Set (Fin 2)) = Set.univ := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases j <;> fin_cases j' <;> fin_cases x <;> simp_all
    rw [huniv] at h2
    exact AlgebraicIndepOn.univ.mp h2
  have hfin := adjoin.finiteDimensional halg.isIntegral
  have htop : adjoin K⟮w j⟯ {w j'} = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := K), adjoin_adjoin_left, ← hw]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      fin_cases j <;> fin_cases j' <;> fin_cases y <;> simp_all
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := K⟮w j⟯) (E := L)).toLinearEquiv.finiteDimensional

theorem ultraproduct_composition {I : Type} {U : Filter I} {A A' : Type} {B : I → Type} [Field A] [Field A']
    [∀ i, Field (B i)] {φ : ∀ i, A → B i} (h : almost_everywhere_ring_hom_scheme_height_bounds U φ) (g : A' →+* A) :
    almost_everywhere_ring_hom_scheme_height_bounds U fun i a => φ i (g a) :=
  ⟨fun a b => by simpa only [map_add] using h.add (g a) (g b),
    fun a b => by simpa only [map_mul] using h.mul (g a) (g b), by simpa only [map_one] using h.one⟩

section Ultra

variable {I : Type} {U : Ultrafilter I} {B : I → Type} [∀ i, Field (B i)] {A : Type} [Field A]
  {π : (∀ i, B i) →+* A}

theorem ultraproduct_eq_iff_ae_eq (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) (f g : ∀ i, B i) :
    π f = π g ↔ ∀ᶠ i in U, f i = g i := by
  rw [← sub_eq_zero, ← map_sub, hπ]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem surj_inv_roundtrip (hs : Function.Surjective π) (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0)
    (f : ∀ i, B i) : ∀ᶠ i in U, Function.surjInv hs (π f) i = f i :=
  (ultraproduct_eq_iff_ae_eq hπ _ _).mp (Function.surjInv_eq hs _)

theorem surj_inv_filter_zero (hs : Function.Surjective π) (hπ : ∀ a, π a = 0 ↔ ∀ᶠ i in U, a i = 0) :
    almost_everywhere_ring_hom_scheme_height_bounds (U : Filter I) fun i (a : A) => Function.surjInv hs a i :=
  ⟨fun a b => (ultraproduct_eq_iff_ae_eq hπ (Function.surjInv hs (a + b)) (Function.surjInv hs a + Function.surjInv hs b)).mp
      (by rw [map_add, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]),
    fun a b => (ultraproduct_eq_iff_ae_eq hπ (Function.surjInv hs (a * b)) (Function.surjInv hs a * Function.surjInv hs b)).mp
      (by rw [map_mul, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]),
    (ultraproduct_eq_iff_ae_eq hπ (Function.surjInv hs 1) 1).mp (by simp [Function.surjInv_eq hs])⟩

end Ultra

theorem mv_polynomial_aeval_expansion_ultraproduct_field_properties {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (w : Fin 2 → S)
    (p : MvPolynomial (Fin 2) R) (s : Finset (Fin 2 →₀ ℕ)) (hs : p.support ⊆ s) :
    MvPolynomial.aeval w p = ∑ m ∈ s, algebraMap R S (p.coeff m) * (w 0 ^ m 0 * w 1 ^ m 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero, map_zero]

theorem algebraic_transfer_along_compatible_ring_hom {K₀ L' : Type} [Field K₀] [CharZero K₀] [Field L'] {κ : Type} (a₀ : κ → K₀)
    (g : L' →+* K₀) (hg : ∀ l, g l ∈ adjoin ℚ (Set.range a₀))
    (halg : ∀ x : K₀, ∃ p : Polynomial L', p ≠ 0 ∧ p.eval₂ g x = 0) :
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a₀)) K₀ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp, hpx⟩ := halg x
  let f : L' →+* adjoin ℚ (Set.range a₀) := g.codRestrict _ hg
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).mpr hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (adjoin ℚ (Set.range a₀)) K₀).comp f = g := RingHom.ext fun _ => rfl
  rw [this]
  exact hpx



end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework.ultraproduct_field_properties

namespace bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework

open reduced_basis_valuation IntermediateField Filter ultraproduct_field_properties

open scoped Classical

theorem abstract_psi_height_implies_psi_exists : prop_imp_exists := by
  intro _ hP I U k F _ _ _ _ z G n κ _ a hG ha
  obtain ⟨K, _, h_property, homomorphism_lift_via_surjection, h_k_lt_z, orthogonality_condition, transition_matrix_existence⟩ := hP I U (fun _ => k)
  have : IsAlgClosed K := orthogonality_condition fun i => alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := k) (F := F i)
  have : CharZero K := transition_matrix_existence fun i => alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) (F := F i)
  obtain ⟨Mf, _, pi_base_change, hFs, h_normalized_ratio, -, -⟩ := hP I U F
  let ψ : (I → k) →+* Mf :=
    pi_base_change.comp (RingHom.pi fun i => (algebraMap k (F i)).comp (Pi.evalRingHom (fun _ => k) i))
  have existence_of_differentiable_determinant_function : RingHom.ker h_property ≤ RingHom.ker ψ := by
    intro f hf
    rw [RingHom.mem_ker, h_k_lt_z] at hf
    rw [RingHom.mem_ker, RingHom.comp_apply, h_normalized_ratio]
    filter_upwards [hf] with i hi
    show algebraMap k (F i) (f i) = 0
    rw [hi, map_zero]
  let ι' : K →+* Mf := h_property.liftOfSurjective homomorphism_lift_via_surjection ⟨ψ, existence_of_differentiable_determinant_function⟩
  have hι' : ∀ f : I → k, ι' (h_property f) = pi_base_change fun i => algebraMap k (F i) (f i) := fun f =>
    h_property.liftOfSurjective_comp_apply homomorphism_lift_via_surjection ⟨ψ, existence_of_differentiable_determinant_function⟩ f
  set sk := Function.surjInv homomorphism_lift_via_surjection with hsk
  set sF := Function.surjInv hFs with hsF
  let truncated_a_prime : κ → K := fun t => h_property (a t)
  let L : IntermediateField ℚ K := adjoin ℚ (Set.range truncated_a_prime)
  let k₀ := AlgebraicClosure L
  have : Module.IsTorsionFree L K := DivisionSemiring.to_moduleIsTorsionFree
  let ι : k₀ →ₐ[L] K := IsAlgClosed.lift
  let : Algebra k₀ Mf := (ι'.comp ι.toRingHom).toAlgebra
  let h_mem_s_3 : Fin 2 → Mf := fun j => pi_base_change fun i => z i j
  let E : IntermediateField k₀ Mf := adjoin k₀ (Set.range h_mem_s_3)
  let z₀ : Fin 2 → E := fun j => ⟨h_mem_s_3 j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  let a₀ : κ → k₀ := fun t => algebraMap L k₀ ⟨truncated_a_prime t, subset_adjoin _ _ ⟨t, rfl⟩⟩
  let φ : I → k₀ → k := fun i c => sk (ι c) i
  let Φ : ∀ i, E → F i := fun i f => sF (f : Mf) i
  have h_partition : ∀ t, ι (a₀ t) = truncated_a_prime t := fun t => ι.commutes _
  have hcoe : ∀ c : k₀, ((algebraMap k₀ E c : E) : Mf) = ι' (ι c) := fun c => rfl
  have h_extra_82 : ∀ c : k₀, ι' (ι c) = pi_base_change fun i => algebraMap k (F i) (sk (ι c) i) := fun c => by
    conv_lhs => rw [← Function.surjInv_eq homomorphism_lift_via_surjection (ι c)]
    exact hι' _
  have delta_eventually_zero : ∀ᶠ i in (U : Filter I), ∀ j, Φ i (z₀ j) = z i j :=
    eventually_all.mpr fun j => surj_inv_roundtrip hFs h_normalized_ratio fun i => z i j
  have h_eventually_eq : ∀ᶠ i in (U : Filter I), ∀ t, φ i (a₀ t) = a t i :=
    eventually_all.mpr fun t => by
      simp only [φ, h_partition]
      exact surj_inv_roundtrip homomorphism_lift_via_surjection h_k_lt_z (a t)
  have htop : adjoin k₀ (Set.range z₀) = ⊤ := by
    apply map_injective E.val
    have hz : E.val '' Set.range z₀ = Set.range h_mem_s_3 := by
      rw [← Set.range_comp]
      rfl
    rw [adjoin_map, hz]
    ext x
    rw [IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, mem_top, rfl⟩
    · rintro ⟨y, -, rfl⟩
      exact y.2
  let box : Finset (Fin 2 →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => n)
  have height_product_bound_height_invariance_and_dependence : ∀ m, m ∈ box ↔ m 0 ≤ n ∧ m 1 ≤ n := fun m => by
    simp [box, Finset.mem_Iic, Finsupp.le_def, Fin.forall_fin_two]
  let tm : ∀ m, m ∈ box → κ := fun m hm => Classical.choose (ha m ((height_product_bound_height_invariance_and_dependence m).1 hm).1 ((height_product_bound_height_invariance_and_dependence m).1 hm).2)
  have htm : ∀ m hm i, (G i).coeff m = a (tm m hm) i := fun m hm =>
    Classical.choose_spec (ha m ((height_product_bound_height_invariance_and_dependence m).1 hm).1 ((height_product_bound_height_invariance_and_dependence m).1 hm).2)
  let G₀ : MvPolynomial (Fin 2) k₀ := ∑ m ∈ box.attach, MvPolynomial.monomial m.1 (a₀ (tm m.1 m.2))
  have hsupp : ∀ i, (G i).support ⊆ box := fun i m hm => by
    have h1 := MvPolynomial.le_totalDegree hm
    have h2 := (hG i).2.2.2
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    exact (height_product_bound_height_invariance_and_dependence m).2 ⟨by omega, by omega⟩
  have existence_special_eigenvector : (fun i => MvPolynomial.aeval (z i) (G i)) = ∑ m ∈ box.attach,
      ((fun i => algebraMap k (F i) (a (tm m.1 m.2) i)) *
        ((fun i => z i 0) ^ m.1 0 * (fun i => z i 1) ^ m.1 1)) := by
    funext i
    rw [Finset.sum_apply, mv_polynomial_aeval_expansion_ultraproduct_field_properties (z i) (G i) box (hsupp i), ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [htm m.1 m.2 i]
    rfl
  have h_aeval_eq_18 : MvPolynomial.aeval h_mem_s_3 G₀ = pi_base_change fun i => MvPolynomial.aeval (z i) (G i) := by
    rw [existence_special_eigenvector, map_sum]
    simp only [map_sum, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    refine Finset.sum_congr rfl fun m _ => ?_
    show ι' (ι (a₀ _)) * _ = _
    rw [map_mul, map_mul, map_pow, map_pow, h_partition, ← hι']
  have coefficients_realizable_as_mvpolynomials : MvPolynomial.aeval z₀ G₀ = 0 := by
    have h1 : E.val (MvPolynomial.aeval z₀ G₀) = 0 := by
      rw [MvPolynomial.comp_aeval_apply]
      change MvPolynomial.aeval h_mem_s_3 G₀ = 0
      rw [h_aeval_eq_18]
      have : (fun i => MvPolynomial.aeval (z i) (G i)) = 0 := funext fun i => (hG i).2.2.1
      rw [this, map_zero]
    exact E.val.toRingHom.injective (h1.trans (map_zero _).symm)
  have h_deg : ∀ m (hm : m ∈ box), G₀.coeff m = a₀ (tm m hm) := fun m hm => by
    simp only [G₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hb
    · intro h
      exact absurd (Finset.mem_attach _ _) h
  have g_zero_ne_zero : G₀ ≠ 0 := by
    have hex : ∀ᶠ i in (U : Filter I), ∃ m ∈ (box : Set (Fin 2 →₀ ℕ)), (G i).coeff m ≠ 0 :=
      .of_forall fun i => by
        obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp (hG i).2.1
        exact ⟨m, hsupp i (MvPolynomial.mem_support_iff.mpr hm), hm⟩
    obtain ⟨m, hmb, hm⟩ := (Ultrafilter.eventually_exists_mem_iff box.finite_toSet).mp hex
    have max_bounded : m ∈ box := hmb
    have kernel_nonzero : truncated_a_prime (tm m max_bounded) ≠ 0 := by
      intro h0
      rw [h_k_lt_z] at h0
      obtain ⟨i, h1, h2⟩ := (hm.and h0).exists
      exact h1 (by rw [htm m max_bounded i]; exact h2)
    intro h0
    have hc := h_deg m max_bounded
    rw [h0] at hc
    apply kernel_nonzero
    rw [← h_partition, ← hc]
    simp
  have h_valuation_filtration : ∃ j, Transcendental k₀ (z₀ j) := by
    by_contra hno
    simp only [not_exists] at hno
    have hc : ∀ j, ∃ c : k₀, algebraMap k₀ E c = z₀ j := fun j => by
      have halg : IsAlgebraic k₀ (z₀ j) := not_not.mp (hno j)
      have : Algebra.IsAlgebraic k₀ k₀⟮z₀ j⟯ := isAlgebraic_adjoin_simple halg.isIntegral
      have hbot := eq_bot_of_isAlgClosed_of_isAlgebraic k₀⟮z₀ j⟯
      have hmem : z₀ j ∈ (⊥ : IntermediateField k₀ E) := hbot ▸ mem_adjoin_simple_self k₀ (z₀ j)
      exact mem_bot.mp hmem
    choose c hc using hc
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ i in (U : Filter I), ∀ j, z i j = algebraMap k (F i) (sk (ι (c j)) i) :=
      eventually_all.mpr fun j => by
        have h1 : h_mem_s_3 j = pi_base_change fun i => algebraMap k (F i) (sk (ι (c j)) i) := by
          rw [← h_extra_82, ← hcoe, hc j]
        exact (ultraproduct_eq_iff_ae_eq h_normalized_ratio _ _).mp h1
    obtain ⟨i, hi⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
    obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F i)
    have hle : adjoin k (Set.range (z i)) ≤ ⊥ := by
      rw [adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      rw [hi j]
      exact IntermediateField.algebraMap_mem _ _
    have hxb : x ∈ (⊥ : IntermediateField k (F i)) := hle ((hG i).1 ▸ mem_top)
    obtain ⟨d, rfl⟩ := mem_bot.mp hxb
    exact hx (isAlgebraic_algebraMap d)
  have h_separation_3 : alg_closed_char_zero_with_transcendental_ext k₀ E := by
    obtain ⟨j, hj⟩ := h_valuation_filtration
    refine ⟨inferInstance, inferInstance, z₀ j, hj, ?_⟩
    exact transcendental_adjoin_finite_dim z₀ htop g_zero_ne_zero coefficients_realizable_as_mvpolynomials j (1 - j) hj (by fin_cases j <;> decide)
  refine ⟨k₀, E, inferInstance, inferInstance, inferInstance, h_separation_3, inferInstance, φ, Φ, z₀, a₀,
    ⟨?_, ?_, ?_, ?_⟩, htop, delta_eventually_zero.and h_eventually_eq, ?_⟩
  · exact ultraproduct_composition (surj_inv_filter_zero homomorphism_lift_via_surjection h_k_lt_z) ι.toRingHom
  · exact ultraproduct_composition (surj_inv_filter_zero hFs h_normalized_ratio) (algebraMap E Mf)
  · intro c
    show ∀ᶠ i in (U : Filter I), sF _ i = _
    rw [hcoe, h_extra_82]
    exact surj_inv_roundtrip hFs h_normalized_ratio _
  · refine ⟨Finset.univ.image z₀, ?_⟩
    filter_upwards [delta_eventually_zero] with i hi
    have : (fun j => Φ i (z₀ j)) = z i := funext hi
    rw [Finset.coe_image, Finset.coe_univ, Set.image_image, Set.image_univ, this]
    exact (hG i).1
  · refine algebraic_transfer_along_compatible_ring_hom a₀ (algebraMap L k₀) (fun l => ?_) (fun x => ?_)
    · let alg_hom_map_2 : k₀ →ₐ[ℚ] K := ι.toRingHom.toRatAlgHom
      have is_unit_preserved_under_ring_map : (adjoin ℚ (Set.range a₀)).map alg_hom_map_2 = L := by
        have hf : ⇑alg_hom_map_2 ∘ a₀ = truncated_a_prime := funext h_partition
        rw [adjoin_map, ← Set.range_comp, hf]
      have hl : (l : K) ∈ (adjoin ℚ (Set.range a₀)).map alg_hom_map_2 := by
        rw [is_unit_preserved_under_ring_map]
        exact l.2
      rw [IntermediateField.mem_map] at hl
      obtain ⟨y, hy, opaque_theorem_in_namespace_Y⟩ := hl
      have : algebraMap L k₀ l = y := ι.toRingHom.injective (by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ι.commutes]
        exact opaque_theorem_in_namespace_Y.symm)
      rw [this]
      exact hy
    · obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) x
      exact ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩

end bounded_height_framework.scheme_height_bounds.ultraproduct_transfer_framework
