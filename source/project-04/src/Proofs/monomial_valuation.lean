import Proofs.algebraic_closure_transfer
import Proofs.valuation_power_transfer
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace reduction_valuation_roth.algebraic_closure_transfer
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω K ι σ ν A : Type} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K] [Fintype ι] [Fintype σ] [Fintype ν]

def homogeneous_valuation_degree (y : ι → Ω) (H : σ → MvPolynomial ι k) (d : ℕ) : Prop := 0 < d ∧ (∀ s, (H s).IsHomogeneous d) ∧
  ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (O : ValuationSubring L), Over k O → algebraic_relation_preserved k y z →
    value_group_of_family O (fun s => aeval z (H s)) = value_group_of_family O z ^ d
def submodule_x {R : Type} [CommRing R] (e : ν → (A →₀ ℕ)) (c : ν → R) : MvPolynomial A R := ∑ i, monomial (e i) (c i)
def polynomial_descends_to_subfield (Ψ : IntermediateField k Ω) (y : ι → Ω) (m : ℕ) (C : MvPolynomial (Fin (m + 1) × ι) Ω) : Prop :=
  ∃ C₀ : MvPolynomial (Fin (m + 1) × ι) Ψ, irreducible_relation_defining_z y m C₀ ∧ map (algebraMap Ψ Ω) C₀ = C

theorem map_commutes_with_monomial_sum {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (e : ν → (A →₀ ℕ)) (c : ν → R) :
    map f (submodule_x e c) = submodule_x e (f ∘ c) := by simp [submodule_x]
theorem coeff_of_monomial_sum_injective {R : Type} [CommRing R] {e : ν → (A →₀ ℕ)} (he : e.Injective) (c : ν → R) :
    (∀ i, (submodule_x e c).coeff (e i) = c i) ∧ ∀ α, α ∉ Set.range e → (submodule_x e c).coeff α = 0 := by
  classical
  refine ⟨fun i => ?_, fun α hα => ?_⟩
  · simp only [submodule_x, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [he.ne hj]
    · simp
  · simp only [submodule_x, coeff_sum, coeff_monomial]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨j, h⟩ hα
theorem reconstruct_from_support {R : Type} [CommRing R] (P : MvPolynomial A R) (s : Finset (A →₀ ℕ)) (h : P.support ⊆ s) :
    submodule_x (fun α : s => (α : A →₀ ℕ)) (fun α => P.coeff α) = P := by
  classical
  rw [submodule_x, Finset.sum_coe_sort s (fun α => monomial α (P.coeff α))]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset h fun α _ hα => ?_).symm
  rw [MvPolynomial.notMem_support_iff.mp hα, monomial_zero]
theorem valuation_of_monomial_sum (O : ValuationSubring Ω) {e : ν → (A →₀ ℕ)} (he : e.Injective) (c : ν → Ω) :
    norm_from_origin O (submodule_x e c) = value_group_of_family O c := by
  obtain ⟨h1, h0⟩ := coeff_of_monomial_sum_injective he c
  apply le_antisymm
  · refine Finset.sup_le fun α hα => ?_
    by_cases hr : α ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hr
      rw [h1 i]
      exact Finset.le_sup (f := fun i => O.valuation (c i)) (Finset.mem_univ i)
    · exact absurd (h0 α hr) (MvPolynomial.mem_support_iff.mp hα)
  · refine Finset.sup_le fun i _ => ?_
    by_cases hc : c i = 0
    · simp [hc]
    · have hi : e i ∈ (submodule_x e c).support := by
        rw [MvPolynomial.mem_support_iff, h1 i]
        exact hc
      have := Finset.le_sup (f := fun α => O.valuation ((submodule_x e c).coeff α)) hi
      rw [h1 i] at this
      exact this
theorem evaluated_polynomial_vanishing {τ : Type} (x : τ → Ω) (f : ι → MvPolynomial τ k) (P : MvPolynomial (A × ι) (MvPolynomial τ k)) :
    divisibility_at_point (fun i => aeval x (f i)) (map (aeval x : MvPolynomial τ k →ₐ[k] Ω).toRingHom P) ↔
      ∀ β, aeval x ((aeval (perm_congr_left_right f) P).coeff β) = 0 := by
  have hf : (fun i => aeval x (f i)) = (aeval x : MvPolynomial τ k →ₐ[k] Ω).toRingHom ∘ f := rfl
  rw [divisibility_at_point, hf, ← map_commutes_with_symmetry_defect_eval]
  constructor
  · intro h β
    simpa [coeff_map] using congrArg (fun Q => Q.coeff β) h
  · intro h
    ext β
    simpa [coeff_map] using h β

section mapped_sub
variable (Ψ : IntermediateField k Ω) {y : ι → Ω} {H : σ → MvPolynomial ι k} {d m : ℕ}
theorem homogeneous_preserves_relation (hH : ∀ s, (H s).IsHomogeneous d) {z : ι → Ω} (h : algebraic_relation_preserved Ψ y z) :
    algebraic_relation_preserved Ψ (fun s => aeval y (H s)) fun s => aeval z (H s) := by
  intro m P hP h0
  have hcomp : ∀ w : ι → Ω, aeval w (bind₁ (fun s => map (algebraMap k Ψ) (H s)) P) =
      aeval (fun s => aeval w (H s)) P := by
    intro w
    rw [aeval_bind₁]
    exact congrArg (fun x => aeval x P) (funext fun s => aeval_map_algebraMap Ψ w (H s))
  rw [← hcomp] at h0 ⊢
  exact h (d * m) _ (hP.aeval _ fun s => (hH s).map _) h0
theorem relation_base_change_algebraic_closure_transfer {z : ι → Ω} (h : algebraic_relation_preserved Ψ y z) : algebraic_relation_preserved k y z := by
  intro n P hP hy
  have hz := h n (map (algebraMap k Ψ) P) (hP.map _) (by rw [aeval_map_algebraMap]; exact hy)
  rwa [aeval_map_algebraMap] at hz
theorem aeval_scaled_homogeneous_algebraic_closure_transfer {R S τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial τ R} {n : ℕ} (hP : P.IsHomogeneous n) (c : S) (x : τ → S) :
    aeval (fun i => c * x i) P = c ^ n * aeval x P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have total_coeff_degree : ∑ i ∈ α.support, α i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hα)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem scalar_tower_relation {τ L : Type} [Field L] (F : Type) [Field F] [Algebra F Ω] [Algebra F L] [Algebra Ω L]
    [IsScalarTower F Ω L] (w : τ → Ω) (T : L) : algebraic_relation_preserved F w fun i => T * algebraMap Ω L (w i) := by
  intro n P hP h0
  rw [aeval_scaled_homogeneous_algebraic_closure_transfer hP, show (fun i => algebraMap Ω L (w i)) = algebraMap Ω L ∘ w from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem exists_preimage_under_homogeneous_substitution [IsAlgClosed Ω] (hH : homogeneous_valuation_degree y H d) {z' : σ → Ω} (h : algebraic_relation_preserved Ψ (fun s => aeval y (H s)) z') :
    ∃ z, algebraic_relation_preserved Ψ y z ∧ z' = fun s => aeval z (H s) := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := existence_bounded_section k Ω
  have : IsScalarTower Ψ Ω L := inferInstance
  have : IsScalarTower k Ψ L := inferInstance
  have hT : Transcendental Ω (t 0 ^ d) := (ht.transcendental 0).pow hH.1
  set w : ι → L := fun i => t 0 * algebraMap Ω L (y i) with h_w_def
  have hw : (fun s => aeval w (H s)) = fun s => t 0 ^ d * algebraMap Ω L (aeval y (H s)) := by
    funext s
    rw [h_w_def, aeval_scaled_homogeneous_algebraic_closure_transfer (hH.2.1 s),
      show (fun i => algebraMap Ω L (y i)) = algebraMap Ω L ∘ y from rfl, aeval_algebraMap_apply]
  have fiber_product_construction : witt_ideal Ψ (fun s => aeval w (H s)) ≤ witt_ideal Ψ z' := by
    rw [hw]
    exact (transcendental_scaling_rank_characterization hT (fun s => aeval y (H s)) z').1 h
  obtain ⟨O, hO, hx, ξ, hc, hxs, -⟩ := choose_witness fiber_product_construction
  have intro_hypothesis : Over k O := fun c => by
    rw [IsScalarTower.algebraMap_apply k Ψ L]
    exact hO _
  have hb := hH.2.2 L w O intro_hypothesis (scalar_tower_relation k y (t 0))
  have h_w_bound : ∀ i, w i ∈ O := by
    have h1 : value_group_of_family O (fun s => aeval w (H s)) ≤ 1 :=
      Finset.sup_le fun s _ => (O.valuation_le_one_iff _).2 (hx s)
    rw [hb, pow_le_one_iff hH.1.ne'] at h1
    exact fun i => (O.valuation_le_one_iff _).1 ((Finset.le_sup (f := fun i => O.valuation (w i))
      (Finset.mem_univ i)).trans h1)
  refine ⟨fun i => ξ ⟨w i, h_w_bound i⟩, algebraic_dependence_transitive_algebraic_closure_transfer (scalar_tower_relation Ψ y (t 0)) fun n P _ hP => ?_, funext fun s => ?_⟩
  · obtain ⟨h0, e⟩ := valuation_ring_hom_commutes_aeval hO ξ hc h_w_bound P
    rw [← e, show (⟨aeval w P, h0⟩ : O) = 0 from Subtype.ext hP, map_zero]
  · obtain ⟨h0, e⟩ := valuation_ring_hom_commutes_aeval hO ξ hc h_w_bound (MvPolynomial.map (algebraMap k Ψ) (H s))
    rw [← hxs s, ← aeval_map_algebraMap Ψ (fun i => ξ ⟨w i, h_w_bound i⟩) (H s), ← e]
    exact congrArg ξ (Subtype.ext (aeval_map_algebraMap Ψ w (H s)).symm)
theorem aeval_homogeneous_smul {P : MvPolynomial ι k} (hP : P.IsHomogeneous d) (c : Ω) (z : ι → Ω) :
    aeval (c • z) P = c ^ d * aeval z P := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have total_coeff_degree : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
  ring

theorem valuation_ideal_subset_under_substitution (hH : ∀ s, (H s).IsHomogeneous d) (hy : y ≠ 0) :
    quotient_set_of_family (fun s => aeval y (H s)) ⊆ algebraic_closure_restricted Ψ (quotient_set_of_family y) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  simp only [Pi.zero_apply] at hj
  have hz : ∀ i, y i / y j ∈ algebraic_closure_restricted Ψ (quotient_set_of_family y) := fun i =>
    mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.mpr (isAlgebraic_algebraMap (⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩ : adjoin Ψ (quotient_set_of_family y)))
  have complex_sign_to_zmod2 : ∀ s, aeval y (H s) = y j ^ d * aeval (fun i => y i / y j) (H s) := by
    intro s
    have hyz : y = y j • fun i => y i / y j := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [← aeval_homogeneous_smul (hH s), ← hyz]
  have hmem : ∀ s, aeval (fun i => y i / y j) (H s) ∈ algebraic_closure_restricted Ψ (quotient_set_of_family y) := by
    intro s
    have : aeval (fun i => y i / y j) (H s) ∈ Algebra.adjoin k (Set.range fun i => y i / y j) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨H s, rfl⟩
    exact Algebra.adjoin_le (S := ((algebraic_closure_restricted Ψ (quotient_set_of_family y)).restrictScalars k).toSubalgebra)
      (by rintro _ ⟨i, rfl⟩; exact hz i) this
  rintro _ ⟨s, t, rfl⟩
  show aeval y (H s) / aeval y (H t) ∈ _
  rw [complex_sign_to_zmod2 s, complex_sign_to_zmod2 t, mul_div_mul_left _ _ (pow_ne_zero _ hj)]
  exact div_mem (hmem s) (hmem t)

theorem valuation_ideal_superset_under_substitution (hH : homogeneous_valuation_degree y H d) (h0 : (fun s => aeval y (H s)) ≠ 0) :
    quotient_set_of_family y ⊆ algebraic_closure_restricted Ψ (quotient_set_of_family fun s => aeval y (H s)) := by
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp h0
  simp only [Pi.zero_apply] at hs₀
  have hint : ∀ i, y i ^ d / aeval y (H s₀) ∈ algebraic_closure_restricted Ψ (quotient_set_of_family fun s => aeval y (H s)) := by
    intro i
    have hI : IsIntegral (adjoin Ψ (quotient_set_of_family fun s => aeval y (H s))).toSubalgebra (y i ^ d / aeval y (H s₀)) := by
      rw [D.integral_iff_valuation_subring]
      intro O hO
      have hk : Over k O := fun c =>
        hO _ (IntermediateField.algebraMap_mem _ (⟨algebraMap k Ω c, Ψ.algebraMap_mem c⟩ : Ψ))
      have fatou_component := hH.2.2 Ω y O hk fun _ _ _ h => h
      have hpos : 0 < O.valuation (aeval y (H s₀)) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hs₀)
      have hle : value_group_of_family O (fun s => aeval y (H s)) ≤ O.valuation (aeval y (H s₀)) := by
        refine Finset.sup_le fun t _ => ?_
        have h1 : aeval y (H t) / aeval y (H s₀) ∈ O := hO _ (subset_adjoin _ _ ⟨t, s₀, rfl⟩)
        have h2 := (O.valuation_le_one_iff _).mpr h1
        rwa [map_div₀, div_le_one₀ hpos] at h2
      have hi : O.valuation (y i) ^ d ≤ value_group_of_family O y ^ d :=
        pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)) d
      refine (O.valuation_le_one_iff _).mp ?_
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hi.trans (fatou_component ▸ hle)
    exact mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.mpr hI.isAlgebraic
  rintro _ ⟨i, j, rfl⟩
  by_cases hj : y j = 0
  · rw [hj, div_zero]
    exact zero_mem _
  have house_pow_le_pow_house : (y i / y j) ^ d ∈ algebraic_closure_restricted Ψ (quotient_set_of_family fun s => aeval y (H s)) := by
    have : (y i / y j) ^ d = (y i ^ d / aeval y (H s₀)) / (y j ^ d / aeval y (H s₀)) := by
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hj)]
    rw [this]
    exact div_mem (hint i) (hint j)
  exact mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.mpr ((mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.mp house_pow_le_pow_house).of_pow hH.1)

theorem valuation_ideal_equality_under_substitution (hH : homogeneous_valuation_degree y H d) (hy : y ≠ 0) :
    (fun s => aeval y (H s)) ≠ 0 ∧ trace_and_rank_formula Ψ (quotient_set_of_family fun s => aeval y (H s)) = trace_and_rank_formula Ψ (quotient_set_of_family y) := by
  have h0 : (fun s => aeval y (H s)) ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have fatou_component := hH.2.2 Ω y ⊤ (fun c => ValuationSubring.mem_top _) fun _ _ _ h => h
    rw [h] at fatou_component
    have house_zero_eq_zero_house_function_and_theta_polynomials : value_group_of_family ⊤ (0 : σ → Ω) ≤ 0 := Finset.sup_le fun _ _ => by simp
    have hpos : 0 < value_group_of_family ⊤ y := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj))
      (Finset.le_sup (f := fun i => (⊤ : ValuationSubring Ω).valuation (y i)) (Finset.mem_univ j))
    exact pow_ne_zero d hpos.ne' (le_antisymm (fatou_component ▸ house_zero_eq_zero_house_function_and_theta_polynomials) zero_le)
  exact ⟨h0, le_antisymm (transcendence_degree_monotone_algebraic_closure_transfer (valuation_ideal_subset_under_substitution Ψ hH.2.1 hy))
    (transcendence_degree_monotone_algebraic_closure_transfer (valuation_ideal_superset_under_substitution Ψ hH h0))⟩
theorem valuation_lt_iff_exists_z [IsAlgClosed Ω] (hH : homogeneous_valuation_degree y H d) {R : MvPolynomial (Fin (m + 1) × σ) Ψ}
    (hR : irreducible_relation_defining_z (fun s => aeval y (H s)) m R) (O : ValuationSubring Ω) (hO : Over k O) (u : Fin (m + 1) × σ → Ω)
    (hu : ∀ a, u a ∈ O) : O.valuation (aeval u R) < norm_from_origin O (map (algebraMap Ψ Ω) R) ↔
      ∃ z : ι → Ω, value_group_of_family O z = 1 ∧ algebraic_relation_preserved Ψ y z ∧ ∀ a, O.valuation (∑ s, u (a, s) * aeval z (H s)) < 1 := by
  rw [valuation_aeval_bound_iff O hR u hu]
  constructor
  · rintro ⟨z', h_zeta_mem_2, hz', hu'⟩
    obtain ⟨z, hz, rfl⟩ := exists_preimage_under_homogeneous_substitution Ψ hH hz'
    refine ⟨z, ?_, hz, hu'⟩
    have h := hH.2.2 Ω z O hO (relation_base_change_algebraic_closure_transfer Ψ hz)
    rw [h_zeta_mem_2] at h
    exact (pow_eq_one_iff_of_nonneg zero_le hH.1.ne').1 h.symm
  · rintro ⟨z, coordinate_satisfies_H, hz, hu'⟩
    refine ⟨fun s => aeval z (H s), ?_, homogeneous_preserves_relation Ψ hH.2.1 hz, hu'⟩
    rw [hH.2.2 Ω z O hO (relation_base_change_algebraic_closure_transfer Ψ hz), coordinate_satisfies_H, one_pow]
theorem aeval_mem_valuation_subring_algebraic_closure_transfer {τ : Type} {O : ValuationSubring Ω} (hO : Over k O) {u : τ → Ω} (hu : ∀ i, u i ∈ O)
    (Q : MvPolynomial τ k) : aeval u Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hu i)

theorem top_valuation_subring_lt_iff_eq_zero {τ : Type} {P : MvPolynomial τ Ω} (hP : P ≠ 0) (a : Ω) :
    (⊤ : ValuationSubring Ω).valuation a < norm_from_origin ⊤ P ↔ a = 0 := by
  have h1 : ∀ b : Ω, b ≠ 0 → (⊤ : ValuationSubring Ω).valuation b = 1 := fun b hb =>
    (ValuationSubring.valuation_eq_one_iff _ ⟨b, ValuationSubring.mem_top b⟩).mp
      (isUnit_iff_exists_inv.mpr ⟨⟨b⁻¹, ValuationSubring.mem_top _⟩, Subtype.ext (mul_inv_cancel₀ hb)⟩)
  have hn : norm_from_origin ⊤ P = 1 := by
    unfold norm_from_origin
    rw [Finset.sup_congr rfl (fun α hα => h1 _ (mem_support_iff.mp hα))]
    exact Finset.sup_const (support_nonempty.mpr hP) 1
  rw [hn]
  constructor
  · intro h
    by_contra hb
    rw [h1 a hb] at h
    exact lt_irrefl _ h
  · rintro rfl
    simp

theorem swap_sum_components [IsAlgClosed Ω] {C : MvPolynomial ι Ψ} {R : MvPolynomial σ Ψ} {δ ρ e : ℕ} (hC : Irreducible C) (hR : R ≠ 0)
    (hδ : C.IsHomogeneous δ) (hρ : R.IsHomogeneous ρ) (θ : σ → MvPolynomial ι k) (hθ : ∀ s, (θ s).IsHomogeneous e)
    (h : ∀ O : ValuationSubring Ω, Over k O → ∀ u : ι → Ω, (∀ i, u i ∈ O) →
      (O.valuation (aeval (fun s => aeval u (θ s)) R) < norm_from_origin O (map (algebraMap Ψ Ω) R) ↔
        O.valuation (aeval u C) < norm_from_origin O (map (algebraMap Ψ Ω) C))) :
    ∃ (t : Ψ) (μ : ℕ), t ≠ 0 ∧ 0 < μ ∧ e * ρ = δ * μ ∧ ∀ O : ValuationSubring Ω, Over k O →
      norm_from_origin O (map (algebraMap Ψ Ω) R) = O.valuation (t : Ω) * norm_from_origin O (map (algebraMap Ψ Ω) C) ^ μ := by
  set P : MvPolynomial ι Ψ := aeval (fun s => map (algebraMap k Ψ) (θ s)) R with h_p_def_3
  have aeval_height_bound_height_valuation_bounds : ∀ u : ι → Ω, aeval u P = aeval (fun s => aeval u (θ s)) R := by
    intro u
    rw [h_p_def_3, ← AlgHom.comp_apply, comp_aeval]
    exact congrArg (fun f => aeval f R) (funext fun s => by simp [aeval_map_algebraMap])
  have hinj : Function.Injective (map (σ := ι) (algebraMap Ψ Ω)) := map_injective _ (algebraMap Ψ Ω).injective
  have r_nonneg : map (algebraMap Ψ Ω) R ≠ 0 := fun h0 =>
    hR (map_injective _ (algebraMap Ψ Ω).injective (h0.trans (map_zero _).symm))
  have valuation_compat_4 : C ≠ 0 := hC.ne_zero
  have map_alg_ne_zero : map (algebraMap Ψ Ω) C ≠ 0 := fun h0 => valuation_compat_4 (hinj (h0.trans (map_zero _).symm))
  have hz : ∀ u : ι → Ω, aeval u P = 0 ↔ aeval u C = 0 := by
    intro u
    have := h ⊤ (fun c => ValuationSubring.mem_top _) u (fun i => ValuationSubring.mem_top _)
    rwa [top_valuation_subring_lt_iff_eq_zero r_nonneg, top_valuation_subring_lt_iff_eq_zero map_alg_ne_zero, ← aeval_height_bound_height_valuation_bounds] at this
  obtain ⟨t, μ, ht, hμ, h_bound_42⟩ := irreducible_nullstellensatz (L := Ω) hC hz
  refine ⟨t, μ, ht, hμ, ?_, ?_⟩
  · have h1 : P.IsHomogeneous (e * ρ) := hρ.aeval _ (fun s => (hθ s).map _)
    have h2 : P.IsHomogeneous (δ * μ) := by
      rw [h_bound_42, smul_eq_C_mul]
      simpa using (hδ.pow μ).C_mul t
    have hP0 : P ≠ 0 := by
      rw [h_bound_42]
      exact smul_ne_zero ht (pow_ne_zero _ valuation_compat_4)
    exact h1.inj_right h2 hP0
  · intro O hO
    obtain ⟨u, hu, hu'⟩ := gauss_valuation_attained O (map (algebraMap Ψ Ω) C)
    rw [eval_map, ← aeval_def] at hu'
    have hle := eval_le_gauss_valuation O (map (algebraMap Ψ Ω) R) (fun s => aeval_mem_valuation_subring_algebraic_closure_transfer hO hu (θ s))
    rw [eval_map, ← aeval_def] at hle
    have independent_on_Z := not_lt.mp (mt (h O hO u hu).mp (by rw [hu']; exact lt_irrefl _))
    rw [le_antisymm independent_on_Z hle, ← aeval_height_bound_height_valuation_bounds, h_bound_42, ← hu']
    simp [Algebra.smul_def]

theorem monomial_substitution_preserves_homogeneous_condition [DecidableEq ι] (hH : homogeneous_valuation_degree y H d) : homogeneous_valuation_degree y (Sum.elim (fun f : Fin d → ι => ∏ j, X (f j)) H) d := by
  obtain ⟨hd, hhom, fatou_component⟩ := hH
  refine ⟨hd, ?_, ?_⟩
  · rintro (f | s)
    · simpa using IsHomogeneous.prod Finset.univ (fun j => (X (f j) : MvPolynomial ι k)) (fun _ => 1)
        fun j _ => isHomogeneous_X k (f j)
    · exact hhom s
  · intro L _ _ z O hO hz
    have h := fatou_component L z O hO hz
    apply le_antisymm
    · apply Finset.sup_le
      rintro (f | s) -
      · simp only [Sum.elim_inl, map_prod, aeval_X]
        calc ∏ j, O.valuation (z (f j)) ≤ value_group_of_family O z ^ (Finset.univ : Finset (Fin d)).card :=
              Finset.prod_le_pow_card _ _ _ fun j _ =>
                Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ (f j))
          _ = value_group_of_family O z ^ d := by simp
      · rw [← h]
        exact Finset.le_sup (f := fun s => O.valuation (aeval z (H s))) (Finset.mem_univ s)
    · rw [← h]
      apply Finset.sup_le
      intro s _
      exact Finset.le_sup (f := fun t => O.valuation (aeval z (Sum.elim (fun f : Fin d → ι => ∏ j, X (f j)) H t)))
        (Finset.mem_univ (Sum.inr s))
theorem multinomial_expansion_identity {R : Type} [CommSemiring R] (d : ℕ) (u z : ι → R) :
    ∑ f : Fin d → ι, (∏ j, u (f j)) * ∏ j, z (f j) = (∑ i, u i * z i) ^ d := by
  rw [← Fin.prod_const d, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem valuation_bound_power_equality_for_equivalent_polys [CharZero k] [IsAlgClosed Ω] (hH : homogeneous_valuation_degree y H d) (hm : trace_and_rank_formula Ψ (quotient_set_of_family y) = m) {C : MvPolynomial (Fin (m + 1) × ι) Ω}
    {C' : MvPolynomial (Fin (m + 1) × σ) Ω} (hC : polynomial_descends_to_subfield Ψ y m C) (hC' : polynomial_descends_to_subfield Ψ (fun s => aeval y (H s)) m C')
    (hδ : C'.totalDegree = C.totalDegree) : ∃ (α : ℕ) (g : Ω), 0 < α ∧ g ∈ Ψ ∧ g ≠ 0 ∧
      ∀ O : ValuationSubring Ω, Over k O → norm_from_origin O C' ^ α = norm_from_origin O C ^ (α * d) * O.valuation g := by
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  obtain ⟨h_exists_19, w_factor, rfl⟩ := hC'
  have : CharZero Ψ := charZero_of_injective_algebraMap (algebraMap k Ψ).injective
  have : Infinite Ψ := Infinite.of_injective (Nat.cast : ℕ → Ψ) Nat.cast_injective
  classical
  have hB := monomial_substitution_preserves_homogeneous_condition hH
  obtain ⟨hy', pred_trace⟩ := valuation_ideal_equality_under_substitution Ψ hB (char_poly_implies_nonzero hC₀)
  obtain ⟨R, hR, -⟩ := algebraic_closure_transfer.exists_char_poly_equiv_divisibility (Ψ := Ψ) hy' (pred_trace.trans hm)
  obtain ⟨δ, h_delta_nonneg, h_closure_bound⟩ := char_poly_is_homogeneous hC₀
  obtain ⟨δ', -, homogeneity_degree⟩ := char_poly_is_homogeneous w_factor
  obtain ⟨ρ, -, hρ⟩ := char_poly_is_homogeneous hR
  have r_nonneg : R ≠ 0 := hR.1.ne_zero
  obtain ⟨t₁, μ₁, ht₁, -, hμ₁, h₁⟩ := swap_sum_components Ψ (e := d) hC₀.1 r_nonneg h_closure_bound hρ
    (fun p : Fin (m + 1) × ((Fin d → ι) ⊕ σ) =>
      Sum.elim (fun f : Fin d → ι => ∏ j, (X (p.1, f j) : MvPolynomial (Fin (m + 1) × ι) k)) (fun _ => 0) p.2)
    (by
      rintro ⟨a, f | s⟩
      · simpa using IsHomogeneous.prod Finset.univ (fun j => (X (a, f j) : MvPolynomial (Fin (m + 1) × ι) k))
          (fun _ => 1) fun j _ => isHomogeneous_X k (a, f j)
      · exact isHomogeneous_zero _ _ _)
    (by
      intro O hO u hu
      rw [valuation_lt_iff_exists_z Ψ hB hR O hO _ ?_, valuation_aeval_bound_iff O hC₀ u hu]
      · refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => ?_
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_prod, aeval_X, map_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
        rw [multinomial_expansion_identity d (fun i => u (a, i)) z, map_pow, pow_lt_one_iff hH.1.ne']
      · rintro ⟨a, f | s⟩
        · simpa [map_prod] using prod_mem fun j _ => hu (a, f j)
        · simp)
  obtain ⟨t₂, μ₂, ht₂, swap_sum_component, hμ₂, h₂⟩ := swap_sum_components Ψ (e := 1) w_factor.1 r_nonneg homogeneity_degree hρ
    (fun p : Fin (m + 1) × ((Fin d → ι) ⊕ σ) =>
      Sum.elim (fun _ => 0) (fun s => (X (p.1, s) : MvPolynomial (Fin (m + 1) × σ) k)) p.2)
    (by
      rintro ⟨a, f | s⟩
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X k (a, s))
    (by
      intro O hO u hu
      rw [valuation_lt_iff_exists_z Ψ hB hR O hO _ ?_, valuation_lt_iff_exists_z Ψ hH w_factor O hO u hu]
      · refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun a => ?_
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, aeval_X, map_zero, zero_mul,
          Finset.sum_const_zero, zero_add]
      · rintro ⟨a, f | s⟩
        · simp
        · simpa using hu (a, s))
  have kernel_nonzero : ∀ {τ : Type} [Fintype τ] {P : MvPolynomial τ Ψ}, P ≠ 0 → map (algebraMap Ψ Ω) P ≠ 0 :=
    fun hP h => hP (map_injective _ (algebraMap Ψ Ω).injective (by simpa using h))
  have delta_prime_eq : δ' = δ := by
    rw [← (homogeneity_degree.map (algebraMap Ψ Ω)).totalDegree (kernel_nonzero w_factor.1.ne_zero), hδ,
      (h_closure_bound.map (algebraMap Ψ Ω)).totalDegree (kernel_nonzero hC₀.1.ne_zero)]
  subst delta_prime_eq
  have hμ : μ₁ = d * μ₂ := by
    rw [one_mul] at hμ₂
    apply Nat.eq_of_mul_eq_mul_left h_delta_nonneg
    rw [← hμ₁, hμ₂]
    ring
  refine ⟨μ₂, ((t₁ / t₂ : Ψ) : Ω), swap_sum_component, SetLike.coe_mem _, by simp [ht₁, ht₂], fun O hO => ?_⟩
  have e := (h₁ O hO).symm.trans (h₂ O hO)
  have fatou_component : O.valuation (t₂ : Ω) ≠ 0 := by simp [ht₂]
  rw [IntermediateField.coe_div, map_div₀, ← mul_div_assoc, eq_div_iff fatou_component, mul_comm _ (O.valuation _), ← e, hμ, mul_comm d μ₂]
  exact mul_comm _ _

variable {Ψ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
theorem polynomial_descends_to_subfield.map (h : polynomial_descends_to_subfield Ψ y m C) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    polynomial_descends_to_subfield Ψ (φ ∘ y) m (MvPolynomial.map (φ : Ω →+* Ω) C) := by
  obtain ⟨C₀, hC₀, rfl⟩ := h
  let e : Ψ ≃+* Ψ :=
    { toFun := fun a => ⟨φ a, (hφ a).2 a.2⟩
      invFun := fun a => ⟨φ.symm a, (hφ (φ.symm a)).1 (by simp)⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  refine ⟨MvPolynomial.map e.toRingHom C₀, char_poly_ring_equiv_transport e (φ : Ω →+* Ω) (fun a => rfl) hC₀, ?_⟩
  rw [MvPolynomial.map_map, MvPolynomial.map_map]
  congr 1
variable [Infinite k]
theorem existence_of_divisor_with_unit_coefficient (hy : y ≠ 0) (hm : trace_and_rank_formula Ψ (quotient_set_of_family y) = m) : ∃ C α, polynomial_descends_to_subfield Ψ y m C ∧ C.coeff α = 1 ∧
    ∀ P : MvPolynomial (Fin (m + 1) × ι) Ω, (∀ β, P.coeff β ∈ Ψ) → divisibility_at_point y P → C ∣ P := by
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  obtain ⟨C₀, hC₀, hdvd⟩ := reduction_valuation_roth.algebraic_closure_transfer.exists_char_poly_equiv_divisibility (Ψ := Ψ) hy hm
  have kernel_nonzero : C₀ ≠ 0 := hC₀.1.ne_zero
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp kernel_nonzero
  refine ⟨map (algebraMap Ψ Ω) ((C₀.coeff α)⁻¹ • C₀), α, ⟨_, char_poly_scalar_multiple hC₀ (inv_ne_zero hα), rfl⟩, ?_, ?_⟩
  · rw [coeff_map, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hα, map_one]
  · intro P hP fatou_component
    obtain ⟨P₀, rfl⟩ := gen_sub_iterate Ψ hP
    refine map_dvd _ ?_
    have h1 : C₀ ∣ P₀ := (hdvd P₀).mp fatou_component
    refine dvd_trans ⟨C (C₀.coeff α), ?_⟩ h1
    rw [smul_eq_C_mul, mul_comm, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
theorem irreducible_implies_and_rank_equality (hy : y ≠ 0) (hC : Irreducible C) (hc : ∀ α, C.coeff α ∈ Ψ) (fatou_component : divisibility_at_point y C)
    (hm : (m : Cardinal) ≤ trace_and_rank_formula Ψ (quotient_set_of_family y)) : polynomial_descends_to_subfield Ψ y m C ∧ trace_and_rank_formula Ψ (quotient_set_of_family y) = m := by
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  obtain ⟨C₀, rfl⟩ := gen_sub_iterate Ψ hc
  obtain ⟨h₁, h₂⟩ := irreducible_char_poly_determines_valuation hy (irreducible_map_reflects _ hC) fatou_component hm
  exact ⟨⟨C₀, h₁, rfl⟩, h₂⟩
theorem polynomial_descends_to_subfield.uniqueness_iff_mutual_membership {y' : ι → Ω} {C' : MvPolynomial (Fin (m + 1) × ι) Ω} (h : polynomial_descends_to_subfield Ψ y m C) (h' : polynomial_descends_to_subfield Ψ y' m C') {α}
    (h1 : C.coeff α = 1) (h_coeff_eq_10 : C'.coeff α = 1) : C' = C ↔ algebraic_relation_preserved Ψ y y' ∧ algebraic_relation_preserved Ψ y' y := by
  obtain ⟨C₀, hC₀, rfl⟩ := h
  obtain ⟨C₀', h_def_c0, rfl⟩ := h'
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin (m + 1) × ι) (algebraMap Ψ Ω)) :=
    MvPolynomial.map_injective _ (algebraMap Ψ Ω).injective
  rw [← char_poly_equivalence_scalar_iff hC₀ h_def_c0, hinj.eq_iff]
  refine ⟨fun e => ⟨1, by rw [e, one_smul]⟩, fun ⟨c, hc⟩ => ?_⟩
  rw [coeff_map] at h1 h_coeff_eq_10
  have e1 : C₀.coeff α = 1 := (algebraMap Ψ Ω).injective (by rw [h1, map_one])
  have h_finrank_sum_eq : C₀'.coeff α = 1 := (algebraMap Ψ Ω).injective (by rw [h_coeff_eq_10, map_one])
  have hc1 : c = 1 := by
    have := congrArg (fun P => P.coeff α) hc
    simp only [coeff_smul, smul_eq_mul, e1, h_finrank_sum_eq, mul_one] at this
    exact this.symm
  rw [hc, hc1, one_smul]
theorem valuation_bound_from_coeff_membership (h0 : C ≠ 0) (hc : ∀ α, C.coeff α ∈ Ψ) (fatou_component : divisibility_at_point y C) : trace_and_rank_formula Ψ (quotient_set_of_family y) ≤ m := by
  obtain ⟨C₀, rfl⟩ := gen_sub_iterate Ψ hc
  by_contra hlt
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  have hcard : (Fintype.card (Fin (m + 1)) : Cardinal) ≤ trace_and_rank_formula Ψ (quotient_set_of_family y) := by
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact Cardinal.add_one_le_of_lt (not_le.mp hlt)
  exact h0 (by rw [valuation_ge_zero_of_zero_poly hcard fatou_component, map_zero])
theorem coefficients_algebraic_over_subfield {ker_cod_restrict : IntermediateField k Ω} (hle : Ψ ≤ ker_cod_restrict) (h : polynomial_descends_to_subfield ker_cod_restrict y m C) (hm : trace_and_rank_formula Ψ (quotient_set_of_family y) = m)
    (hm' : trace_and_rank_formula ker_cod_restrict (quotient_set_of_family y) = m) {α} (h1 : C.coeff α = 1) (β) : IsAlgebraic Ψ (C.coeff β) := by
  have : Infinite Ψ := Infinite.of_injective (algebraMap k Ψ) (algebraMap k Ψ).injective
  have : Infinite ker_cod_restrict := Infinite.of_injective (algebraMap k ker_cod_restrict) (algebraMap k ker_cod_restrict).injective
  obtain ⟨C₀, hC₀, rfl⟩ := h
  have hy : y ≠ 0 := reduction_valuation_roth.algebraic_closure_transfer.char_poly_implies_nonzero hC₀
  obtain ⟨E₀, h_disjoint_surj_2, h_char_poly_div⟩ := reduction_valuation_roth.algebraic_closure_transfer.exists_char_poly_equiv_divisibility (Ψ := ker_cod_restrict) hy hm'
  obtain ⟨D₀, h_eventually_2, h_char_poly_div_2⟩ := reduction_valuation_roth.algebraic_closure_transfer.exists_char_poly_equiv_divisibility (Ψ := Ψ) hy hm
  obtain ⟨c, hc⟩ := (reduction_valuation_roth.algebraic_closure_transfer.char_poly_equivalence_scalar_iff h_disjoint_surj_2 hC₀).2 ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hC₀.1.ne_zero (by simpa using hc)
  have height_invariance_under_field_embedding : map (algebraMap ker_cod_restrict Ω) (map (IntermediateField.inclusion hle).toRingHom D₀) =
      map (algebraMap Ψ Ω) D₀ := by
    rw [MvPolynomial.map_map]
    rfl
  have h_one_le_pow_3 : E₀ ∣ map (IntermediateField.inclusion hle).toRingHom D₀ :=
    (h_char_poly_div _).1 (height_invariance_under_field_embedding ▸ (h_char_poly_div_2 D₀).2 dvd_rfl)
  have hCE : C₀ ∣ E₀ := ⟨MvPolynomial.C c⁻¹, by
    rw [hc, smul_eq_C_mul, mul_comm (MvPolynomial.C c), mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one,
      mul_one]⟩
  have log_height_division_bound : map (algebraMap ker_cod_restrict Ω) C₀ ∣ map (algebraMap Ψ Ω) D₀ :=
    height_invariance_under_field_embedding ▸ map_dvd (MvPolynomial.map (algebraMap ker_cod_restrict Ω)) (hCE.trans h_one_le_pow_3)
  obtain ⟨t, ht, halg⟩ := reduction_valuation_roth.algebraic_closure_transfer.divisor_coefficients_algebraic h_eventually_2.1.ne_zero log_height_division_bound
  have h_is_algebraic_10 : IsAlgebraic Ψ t := by simpa [h1] using halg α
  have := (h_is_algebraic_10.inv).mul (halg β)
  rwa [← mul_assoc, inv_mul_cancel₀ ht, one_mul] at this
end mapped_sub

theorem valuation_subring_pow_commutes {L : Type} [Field L] (O : ValuationSubring L) (y : ν → L) {n : ℕ} (hn : 0 < n) :
    value_group_of_family O (fun i => y i ^ n) = value_group_of_family O y ^ n := by
  unfold value_group_of_family
  have hmono : Monotone (fun x : O.ValueGroup => x ^ n) := fun a b h => pow_le_pow_left' h n
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : O.ValueGroup => x ^ n) hmono
    (by rw [(bot_unique (zero_le (a := (⊥ : O.ValueGroup)))).symm]; exact zero_pow hn.ne')]
  exact Finset.sup_congr rfl fun i _ => map_pow _ _ _

omit [Fintype ν] in
theorem endomorphism_preserves_adjoin (φ : Ω →ₐ[k] Ω) (c : ν → Ω) (hφ : ∀ i, φ (c i) ∈ adjoin k (Set.range c)) {x : Ω}
    (hx : x ∈ adjoin k (Set.range c)) : φ x ∈ adjoin k (Set.range c) := by
  have hle : (adjoin k (Set.range c)).map φ ≤ adjoin k (Set.range c) := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hφ i
  exact hle ⟨x, hx, rfl⟩

omit [Fintype ν] in
theorem adjoin_of_adjoin_is_top_algebraic_closure_transfer (c : ν → Ω) :
    adjoin k (Set.range fun i => (⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range c))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : Ω) ∈ (adjoin k (Set.range fun i => (⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ :
      adjoin k (Set.range c)))).map (adjoin k (Set.range c)).val := by
    rw [adjoin_map, ← Set.range_comp]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [← Subtype.ext hyx]

theorem finite_dimensional_power_adjoin (c : ν → Ω) (h1 : ∃ i, c i = 1) {α : ℕ} (hα : 0 < α) :
    FiniteDimensional (adjoin k (quotient_set_of_family fun i =>
      (⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range c)) ^ α)) (adjoin k (Set.range c)) := by
  obtain ⟨i₀, hi₀⟩ := h1
  set adjoin_range_c : ν → adjoin k (Set.range c) := fun i => ⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩ with adjoin_map_def
  set E := adjoin k (quotient_set_of_family fun i => adjoin_range_c i ^ α)
  have house_one_le_one_house_function_and_theta_polynomials : adjoin_range_c i₀ = 1 := Subtype.ext hi₀
  have hint : ∀ x ∈ Set.range adjoin_range_c, IsIntegral E x := by
    rintro _ ⟨j, rfl⟩
    have h_t2_in_e : adjoin_range_c j ^ α ∈ E := subset_adjoin k _ ⟨j, i₀, by simp [house_one_le_one_house_function_and_theta_polynomials]⟩
    refine ⟨Polynomial.X ^ α - Polynomial.C ⟨_, h_t2_in_e⟩, Polynomial.monic_X_pow_sub_C _ hα.ne', ?_⟩
    simp
  have : Finite (Set.range adjoin_range_c) := Set.finite_range adjoin_range_c
  have hfin : FiniteDimensional E (IntermediateField.adjoin E (Set.range adjoin_range_c)) :=
    IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin E (Set.range adjoin_range_c) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ adjoin k (Set.range adjoin_range_c) := by
      rw [adjoin_map_def, adjoin_of_adjoin_is_top_algebraic_closure_transfer c]
      trivial
    have hle : adjoin k (Set.range adjoin_range_c) ≤ (IntermediateField.adjoin E (Set.range adjoin_range_c)).restrictScalars k :=
      adjoin_le_iff.2 (subset_adjoin E (Set.range adjoin_range_c))
    exact hle hx
  rw [htop] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

omit [Fintype ν] in
theorem valuation_subring_extension_algebraic_closure_transfer (c : ν → Ω) (O : ValuationSubring (adjoin k (Set.range c))) (hO : Over k O) :
    ∃ O' : ValuationSubring Ω, Over k O' ∧ O'.comap (algebraMap (adjoin k (Set.range c)) Ω) = O := by
  obtain ⟨O', h_comap_bound, -⟩ := valuation_subring_extension_comap (L := Ω) O (Empty.elim : Empty → Ω) algebraicIndependent_empty_type
  refine ⟨O', fun a => ?_, h_comap_bound⟩
  have ha : algebraMap k (adjoin k (Set.range c)) a ∈ O'.comap (algebraMap (adjoin k (Set.range c)) Ω) := by
    rw [h_comap_bound]
    exact hO a
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at ha
  exact ha

theorem main_structured_generator_theorem [IsAlgClosed k] [CharZero k] (φ : Ω →ₐ[k] Ω) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hφ : ∀ i, φ (c i) ∈ adjoin k (Set.range c)) {g : Ω} (hg : g ∈ adjoin k (Set.range c)) (h0 : g ≠ 0) {α d : ℕ} (hα : 0 < α)
    (hd : 2 ≤ d) (h : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O (φ ∘ c) ^ α = value_group_of_family O c ^ (α * d) * O.valuation g) :
    ∃ (T : graded_system k) (q : T.ι → Ω) (r : ℕ) (t : Ω), T.d = d ∧ graded_ideal_realized_by_evaluation T q ∧ (∀ i, q i ∈ adjoin k (Set.range c)) ∧
      adjoin k (quotient_set_of_family q) = adjoin k (Set.range c) ∧ t ≠ 0 ∧ φ ∘ q = t • T.ack_le_add_iter q ∧
      (∀ i j, c i * c j ^ r ∈ Submodule.span k (Set.range q)) ∧
      ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O q = value_group_of_family O c ^ (r + 1) := by
  set Φ := adjoin k (Set.range c) with hΦ
  obtain ⟨i₀, hi₀⟩ := h1
  let φ' : Φ →ₐ[k] Φ :=
    { toFun := fun x => ⟨φ (x : Ω), endomorphism_preserves_adjoin φ c hφ x.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ (x : Ω) y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ (x : Ω) y)
      commutes' := fun a => Subtype.ext (φ.commutes a) }
  let adjoin_range_c : ν → Φ := fun i => ⟨c i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let a : ν → Φ := fun i => adjoin_range_c i ^ α
  have house_one_le_one_house_function_and_theta_polynomials : adjoin_range_c i₀ = 1 := Subtype.ext hi₀
  have ha : a ≠ 0 := fun h' => by
    have := congrFun h' i₀
    simp [a, house_one_le_one_house_function_and_theta_polynomials] at this
  have : FiniteDimensional (adjoin k (quotient_set_of_family a)) Φ := finite_dimensional_power_adjoin c ⟨i₀, hi₀⟩ hα
  let h_char_coeff_range_2 : Φ := ⟨g, hg⟩
  have h_neq_zero : h_char_coeff_range_2 ≠ 0 := fun h' => h0 (congrArg Subtype.val h')
  have hca : algebraMap Φ Ω ∘ a = fun i => c i ^ α := rfl
  have every_mv_polynomial_is_bounded : ∀ O : ValuationSubring Φ, Over k O → value_group_of_family O (φ' ∘ a) = value_group_of_family O a ^ d * O.valuation h_char_coeff_range_2 := by
    intro O hO
    obtain ⟨O', h_comap_bound, rfl⟩ := valuation_subring_extension_algebraic_closure_transfer c O hO
    have e1 : algebraMap Φ Ω ∘ (φ' ∘ a) = fun i => (φ ∘ c) i ^ α := by
      funext i
      exact map_pow φ (c i) α
    have key := (comap_valuation_sup_power_iff (algebraMap Φ Ω) O' a (φ' ∘ a) d 1 h_char_coeff_range_2).2 (by
      rw [e1, hca, valuation_subring_pow_commutes O' (φ ∘ c) hα, valuation_subring_pow_commutes O' c hα, pow_one, h O' h_comap_bound, ← pow_mul]
      rfl)
    rwa [pow_one] at key
  obtain ⟨T, q', r₀, h_poly_ideal, hr₀, htop, hgen, h_valuation_ctrl, h_deformation⟩ := existence_of_special_tuple_with_valuation_control φ' a ha h_char_coeff_range_2 h_neq_zero d hd every_mv_polynomial_is_bounded
  have hr : α * r₀ - 1 + 1 = α * r₀ := Nat.sub_add_cancel (Nat.mul_pos hα hr₀)
  have hcoe : ∀ P : MvPolynomial T.ι k, ((aeval q' P : Φ) : Ω) = aeval (fun i => (q' i : Ω)) P := fun P => by
    simp
  refine ⟨T, fun i => (q' i : Ω), α * r₀ - 1, g ^ r₀, h_poly_ideal, ?_, fun i => (q' i).2, ?_, pow_ne_zero _ h0, ?_, ?_, ?_⟩
  · intro m P hP
    rw [hgen m P hP, ← hcoe]
    exact ⟨fun h' => by simp [h'], fun h' => Subtype.ext h'⟩
  · have log_height_rational_bound : quotient_set_of_family (fun i => (q' i : Ω)) = Φ.val '' quotient_set_of_family q' := by
      ext x
      constructor
      · rintro ⟨i, j, rfl⟩
        exact ⟨q' i / q' j, ⟨i, j, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
        exact ⟨i, j, by simp⟩
    rw [log_height_rational_bound, ← adjoin_map, htop]
    ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  · funext i
    have := congrArg (fun f => ((f i : Φ) : Ω)) h_valuation_ctrl
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, geometric_setup_reduction_valuation_roth.ack_le_add_iter]
    rw [← hcoe]
    exact this
  · intro i j
    have hs : adjoin_range_c i * adjoin_range_c j ^ (α * r₀ - 1) ∈ Submodule.span k (Set.range q') := by
      rw [h_deformation]
      intro O hO
      have hle : ∀ l, O.valuation (adjoin_range_c l) ≤ value_group_of_family O adjoin_range_c := fun l =>
        Finset.le_sup (f := fun l => O.valuation (adjoin_range_c l)) (Finset.mem_univ l)
      calc O.valuation (adjoin_range_c i * adjoin_range_c j ^ (α * r₀ - 1))
          = O.valuation (adjoin_range_c i) * O.valuation (adjoin_range_c j) ^ (α * r₀ - 1) := by rw [map_mul, map_pow]
        _ ≤ value_group_of_family O adjoin_range_c * value_group_of_family O adjoin_range_c ^ (α * r₀ - 1) := mul_le_mul' (hle i) (pow_le_pow_left' (hle j) _)
        _ = value_group_of_family O a ^ r₀ := by
          rw [← pow_succ', hr, valuation_subring_pow_commutes O adjoin_range_c hα, pow_mul]
    have := Submodule.mem_map_of_mem (f := (Φ.val : Φ →ₐ[k] Ω).toLinearMap) hs
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  · intro O hO
    have h_exists_10 : Over k (O.comap (algebraMap Φ Ω)) := fun x => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hO x
    have fatou_component := valuation_power_relation_reduction_valuation_roth_2 (k := k) (fun s => h_deformation s) _ h_exists_10
    have key := (comap_valuation_sup_power_iff (algebraMap Φ Ω) O a q' r₀ 1 1).1 (by rw [fatou_component, pow_one, map_one, mul_one])
    rw [pow_one, map_one, map_one, mul_one, hca, valuation_subring_pow_commutes O c hα, ← pow_mul, ← hr] at key
    exact key
theorem aeval_scaled_by_scalar {M : Type} [CommRing M] [Algebra k M] (a : σ → k) (z : σ → M) (s : M) :
    aeval (fun t => z t * s) (∑ t, C (a t) * X t : MvPolynomial σ k) =
      aeval z (∑ t, C (a t) * X t : MvPolynomial σ k) * s := by
  simp [Finset.sum_mul, mul_assoc]

theorem aeval_divided_by_generator_in_adjoin (a : σ → k) (z : σ → K) (l : σ) :
    aeval z (∑ t, C (a t) * X t : MvPolynomial σ k) / z l ∈ adjoin k (quotient_set_of_family z) := by
  simp only [map_sum, map_mul, aeval_C, aeval_X, Finset.sum_div]
  refine sum_mem fun t _ => ?_
  rw [mul_div_assoc]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨t, l, rfl⟩)

theorem weighted_sum_scalar_pullout {R : Type} [CommRing R] (e : ν → (A →₀ ℕ)) (a : R) (b : ν → R) :
    submodule_x e (fun i => a * b i) = C a * submodule_x e b := by
  simp [submodule_x, Finset.mul_sum, C_mul_monomial]

theorem solution_mul_constant_preserved {M : Type} [Field M] {z : ι → M} {P : MvPolynomial (A × ι) M} (h : divisibility_at_point z P) (a : M) :
    divisibility_at_point z (C a * P) := by
  unfold divisibility_at_point at *
  rw [map_mul, h, mul_zero]

theorem valuation_comap_order_preserved {F : Type} [Field F] (f : Ω →+* F) (O : ValuationSubring F) {a b : Ω}
    (h : (O.comap f).valuation a ≤ (O.comap f).valuation b) : O.valuation (f a) ≤ O.valuation (f b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · have : a = 0 := by simpa using h
    simp [this]
  · have hab : (O.comap f).valuation (a / b) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, map_div₀,
      ← ValuationSubring.valuation_le_one_iff, map_div₀] at hab
    have hb' : O.valuation (f b) ≠ 0 := by simpa using hb
    exact (div_le_one₀ (zero_lt_iff.2 hb')).1 hab

theorem bounded_rational_function_roots [Infinite k] {m r : ℕ} {y : ι → Ω} {q : σ → Ω} {c : ν → Ω} {e : ν → (Fin (m + 1) × ι →₀ ℕ)}
    (he : e.Injective) (fatou_component : divisibility_at_point y (submodule_x e c)) (hs : ∀ i j, c i * c j ^ r ∈ Submodule.span k (Set.range q))
    (hq : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O q = value_group_of_family O c ^ (r + 1)) {y' : ι → K} {q' : σ → K}
    (h : weighted_homogeneous_ideal k y q ≤ witt_ideal k (Sum.elim y' q')) (h0 : q' ≠ 0) : trace_and_rank_formula (adjoin k (quotient_set_of_family q')) (quotient_set_of_family y') ≤ m := by
  classical
  choose a ha using fun i j => (Submodule.mem_span_range_iff_exists_fun k).1 (hs i j)
  set L : ν → ν → MvPolynomial σ k := fun i j => ∑ t, C (a i j t) * X t with hL
  set F := FractionRing (MvPolynomial (Fin 2) Ω)
  set T₀ : F := algebraMap (MvPolynomial (Fin 2) Ω) F (X 0)
  set T₁ : F := algebraMap (MvPolynomial (Fin 2) Ω) F (X 1)
  set x₀ : ι ⊕ σ → MvPolynomial (Fin 2) Ω := Sum.elim (fun i => C (y i) * X 0) (fun t => C (q t) * X 1)
  set x : ι ⊕ σ → F := fun p => algebraMap (MvPolynomial (Fin 2) Ω) F (x₀ p) with hx
  have hxl : ∀ i, x (Sum.inl i) = algebraMap Ω F (y i) * T₀ := fun i => by
    simp [x, x₀, T₀, IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 2) Ω) F]
  have hxr : ∀ t, x (Sum.inr t) = algebraMap Ω F (q t) * T₁ := fun t => by
    simp [x, x₀, T₁, IsScalarTower.algebraMap_apply Ω (MvPolynomial (Fin 2) Ω) F]
  have hxL : ∀ i j, aeval x (rename Sum.inr (L i j)) = algebraMap Ω F (c i * c j ^ r) * T₁ := fun i j => by
    rw [aeval_rename, show x ∘ Sum.inr = fun t => algebraMap Ω F (q t) * T₁ from funext hxr,
      aeval_scaled_by_scalar, ← ha i j]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k Ω F]
  have hle : witt_ideal k x ≤ witt_ideal k (Sum.elim y' q') := by
    refine le_trans (fun P hP => ?_) h
    simp only [witt_ideal, weighted_homogeneous_ideal, RingHom.mem_ker] at hP ⊢
    have : aeval x P = algebraMap (MvPolynomial (Fin 2) Ω) F (aeval x₀ P) := by
      rw [hx, ← aeval_algebraMap_apply]; rfl
    rw [this] at hP
    exact (IsFractionRing.injective (MvPolynomial (Fin 2) Ω) F) (by simpa using hP)
  have hprime : (witt_ideal k (Sum.elim y' q')).IsPrime := by unfold witt_ideal; exact RingHom.ker_isPrime _
  obtain ⟨O, intro_hypothesis, deriv_pair, h_shift_result_2⟩ := reduction_valuation_roth.D.shift_by_neg_mean x hprime hle
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
  have v_eval_ratio_eq : O.valuation (x (Sum.inr l)) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (deriv_pair _)) (not_lt.1 fun hlt => hl ?_)
    have := (h_shift_result_2 (X (Sum.inr l))).2 (by simpa using hlt)
    simpa [witt_ideal] using this
  have q_ne_zero_2 : q l ≠ 0 := by
    rintro zero_character_bounded_denominator
    rw [hxr, zero_character_bounded_denominator, map_zero, zero_mul, map_zero] at v_eval_ratio_eq
    exact zero_ne_one v_eval_ratio_eq
  set O' := O.comap (algebraMap Ω F)
  have h_comap_bound : Over k O' := fun b => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact intro_hypothesis b
  have hqc := hq O' h_comap_bound
  have hlq : O'.valuation (q l) ≤ value_group_of_family O' c ^ (r + 1) :=
    hqc ▸ Finset.le_sup (f := fun t => O'.valuation (q t)) (Finset.mem_univ l)
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, value_group_of_family O' c = O'.valuation (c j) := by
    refine Finset.exists_mem_eq_sup _ ?_ _
    rcases Finset.univ.eq_empty_or_nonempty (α := ν) with coroot_commutes_with_other_e | coroot_commutes_with_other_e
    · have : value_group_of_family O' c = 0 := by simp [value_group_of_family, coroot_commutes_with_other_e]; rfl
      rw [this, zero_pow (Nat.succ_ne_zero r)] at hlq
      exact absurd (le_antisymm hlq  zero_le) (by simpa using q_ne_zero_2)
    · exact coroot_commutes_with_other_e
  rw [hj, ← map_pow] at hlq
  have hcmp := valuation_comap_order_preserved (algebraMap Ω F) O hlq
  have h_ne_zero_9 : aeval q' (L j j) ≠ 0 := by
    have hmem : aeval x (rename Sum.inr (L j j)) ∈ O := by
      simp only [hL, map_sum, map_mul, rename_C, rename_X, aeval_C, aeval_X]
      exact sum_mem fun t _ => mul_mem (intro_hypothesis _) (deriv_pair _)
    have independent_on_Z : 1 ≤ O.valuation (aeval x (rename Sum.inr (L j j))) := by
      rw [hxL, ← pow_succ', map_mul, ← v_eval_ratio_eq, hxr, map_mul]
      exact mul_le_mul_left hcmp (O.valuation T₁)
    have hnot := fun hlt => (not_lt.2 independent_on_Z) ((h_shift_result_2 _).1 hlt)
    intro k_nonneg
    apply hnot
    simp [witt_ideal, aeval_rename, k_nonneg]
  have h_boolean_weight : divisibility_at_point (fun i => aeval x ((X (Sum.inl i) : MvPolynomial (ι ⊕ σ) k)))
      (map (aeval x).toRingHom (submodule_x e fun i => rename Sum.inr (L i j))) := by
    have h1 : divisibility_at_point (fun i => algebraMap Ω F (y i) * T₀) (map (algebraMap Ω F) (submodule_x e c)) := by
      have := symmetry_defect_scaling_invariant ((symmetry_defect_invariant_under_ring_map (algebraMap Ω F) y (submodule_x e c)).2 fatou_component) T₀
      convert this using 1
      funext i
      simp [mul_comm]
    have h2 : map (aeval x).toRingHom (submodule_x e fun i => rename Sum.inr (L i j)) =
        C (algebraMap Ω F (c j ^ r) * T₁) * map (algebraMap Ω F) (submodule_x e c) := by
      rw [map_commutes_with_monomial_sum, map_commutes_with_monomial_sum, ← weighted_sum_scalar_pullout]
      congr 1
      funext i
      change aeval x (rename Sum.inr (L i j)) = _ * algebraMap Ω F (c i)
      rw [hxL, map_mul]
      ring
    rw [h2]
    simpa [hxl] using solution_mul_constant_preserved h1 (algebraMap Ω F (c j ^ r) * T₁)
  have nat_abs_bound := symmetry_defect_monotone_in_rank hle (fun i => (X (Sum.inl i) : MvPolynomial (ι ⊕ σ) k)) _ h_boolean_weight
  have hy : (fun i => aeval (Sum.elim y' q') (X (Sum.inl i) : MvPolynomial (ι ⊕ σ) k)) = y' := by
    funext i
    simp
  have hP : map (aeval (Sum.elim y' q')).toRingHom (submodule_x e fun i => rename Sum.inr (L i j)) =
      submodule_x e (fun i => aeval q' (L i j)) := by
    rw [map_commutes_with_monomial_sum]
    congr 1
    funext i
    change aeval _ (rename _ _) = _
    rw [aeval_rename, Sum.elim_comp_inr]
  rw [hy, hP] at nat_abs_bound
  have hv' : divisibility_at_point y' (submodule_x e (fun i => (q' l)⁻¹ * aeval q' (L i j))) := by
    rw [weighted_sum_scalar_pullout]
    exact solution_mul_constant_preserved nat_abs_bound _
  have hC : submodule_x e (fun i => (q' l)⁻¹ * aeval q' (L i j)) ≠ 0 := by
    intro k_nonneg
    have := congrArg (fun P : MvPolynomial (Fin (m + 1) × ι) K => P.coeff (e j)) k_nonneg
    simp only [(coeff_of_monomial_sum_injective he _).1, AddMonoidAlgebra.coeff_zero] at this
    exact mul_ne_zero (inv_ne_zero hl) h_ne_zero_9 this
  have hc : ∀ α, (submodule_x e (fun i => (q' l)⁻¹ * aeval q' (L i j))).coeff α ∈ adjoin k (quotient_set_of_family q') := by
    intro α
    by_cases hα : α ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hα
      rw [(coeff_of_monomial_sum_injective he _).1, inv_mul_eq_div]
      exact aeval_divided_by_generator_in_adjoin (a i j) q' l
    · rw [(coeff_of_monomial_sum_injective he _).2 α hα]
      exact zero_mem _
  exact valuation_bound_from_coeff_membership (Ψ := adjoin k (quotient_set_of_family q')) (y := y')
    (C := submodule_x e (fun i => (q' l)⁻¹ * aeval q' (L i j))) hC hc hv'

theorem finite_diagonalization_non_infinite {F : Type} [Finite F] {s : Set ℕ} (hs : ¬ multivariate_ideal_membership s) (p : ℕ → F → Prop) (h : ∀ u ∈ s, ∃ v, p u v) :
    ∃ v, ¬ multivariate_ideal_membership {u | u ∈ s ∧ p u v} := by
  classical
  by_contra hc
  push Not at hc
  have key : ∀ t : Finset F, multivariate_ideal_membership {u | u ∈ s ∧ ∃ v ∈ t, p u v} := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine multivariate_ideal_membership.finite_set_has_bounded_density (Set.finite_empty.subset ?_)
      rintro u ⟨-, v, fatou_component, -⟩
      simp at fatou_component
    | insert a t _ ih =>
      refine (multivariate_ideal_membership.stab_union (hc a) ih).mono ?_
      rintro u ⟨hu, v, fatou_component, hp⟩
      rcases Finset.mem_insert.1 fatou_component with rfl | fatou_component
      · exact Or.inl ⟨hu, hp⟩
      · exact Or.inr ⟨hu, v, fatou_component, hp⟩
  have := Fintype.ofFinite F
  refine hs ((key Finset.univ).mono ?_)
  intro u hu
  obtain ⟨v, fatou_component⟩ := h u hu
  exact ⟨hu, v, Finset.mem_univ v, fatou_component⟩
theorem rename_preserves_ideal_membership {L τ υ : Type} [Field L] [Algebra k L] (w : υ → L) (f : τ → υ)
    (g : MvPolynomial τ k) : rename f g ∈ witt_ideal k w ↔ g ∈ witt_ideal k (w ∘ f) := by
  simp only [witt_ideal, RingHom.mem_ker, aeval_rename]

theorem two_sequence_exponential_bound (x : ℕ → σ → Ω) {s : Set ℕ} (hs : ¬ multivariate_ideal_membership s) (N : ℕ → Set ℕ) (hN : ∀ b, multivariate_ideal_membership (N b)) :
    ∃ (b : ℕ) (s' : Set ℕ) (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (z z' : σ → K), 0 < b ∧ ¬ multivariate_ideal_membership s' ∧
      witt_ideal k z = witt_ideal k z' ∧
      (∀ u ∈ s', u ∈ s ∧ u + b ∈ s ∧ u ∉ N b ∧ witt_ideal k (Sum.elim z z') ≤ witt_ideal k (Sum.elim (x (u + b)) (x u))) ∧
      ∀ g ∉ witt_ideal k (Sum.elim z z'), multivariate_ideal_membership {u | u ∈ s' ∧ g ∈ witt_ideal k (Sum.elim (x (u + b)) (x u))} := by
  classical
  obtain ⟨Y, -, h_r_bound_le_qy, h_bound_plus_kappa⟩ := prime_ideal_intersection_property_reduction_valuation_roth (fun u => witt_ideal k (x u)) (fun _ => RingHom.ker_isPrime _) s hs
  obtain ⟨b, hb, hb1⟩ := not_bounded_density_implies_no_shift_pair h_r_bound_le_qy
  have hs₃ : ¬ multivariate_ideal_membership ({n | n ∈ {u | u ∈ s ∧ Y ≤ witt_ideal k (x u)} ∧ n + b ∈ {u | u ∈ s ∧ Y ≤ witt_ideal k (x u)}} \ N b) :=
    fun h => hb1 ((h.stab_union (hN b)).mono fun n hn => by
      by_cases h' : n ∈ N b
      · exact Or.inr h'
      · exact Or.inl ⟨hn, h'⟩)
  obtain ⟨Z, h_div_2, jac_det_field, hZ2⟩ := prime_ideal_intersection_property_reduction_valuation_roth (fun u => witt_ideal k (Sum.elim (x (u + b)) (x u)))
    (fun _ => RingHom.ker_isPrime _) _ hs₃
  obtain ⟨L, _, _, _, w, hw⟩ := D.evaluation_2 h_div_2
  have key : ∀ (f : σ → σ ⊕ σ) (c : ℕ), (∀ u, Sum.elim (x (u + b)) (x u) ∘ f = x (u + c)) →
      (∀ u, u ∈ {n | n ∈ s ∧ Y ≤ witt_ideal k (x n)} ∧ u + b ∈ {n | n ∈ s ∧ Y ≤ witt_ideal k (x n)} →
        u + c ∈ s ∧ Y ≤ witt_ideal k (x (u + c))) → witt_ideal k (w ∘ f) = Y := by
    intro f c hf hc
    ext g
    rw [← rename_preserves_ideal_membership, hw]
    constructor
    · intro hg
      by_contra h_fiberwise_renaming
      refine jac_det_field (((has_bounded_density_shift_iff _ c).2 (h_bound_plus_kappa g h_fiberwise_renaming)).mono fun u hu => ?_)
      obtain ⟨h1, h2⟩ := hc u hu.1.1
      refine ⟨h1, h2, ?_⟩
      have := (rename_preserves_ideal_membership (Sum.elim (x (u + b)) (x u)) f g).1 (hu.2 hg)
      rwa [hf u] at this
    · intro hg
      by_contra h_u_mem
      refine jac_det_field ((hZ2 _ h_u_mem).mono fun u hu => ⟨hu.1, hu.2, ?_⟩)
      rw [rename_preserves_ideal_membership, hf u]
      exact (hc u hu.1.1).2 hg
  have hl : witt_ideal k (w ∘ Sum.inl) = Y :=
    key Sum.inl b (fun u => Sum.elim_comp_inl _ _) fun u hu => hu.2
  have hr : witt_ideal k (w ∘ Sum.inr) = Y :=
    key Sum.inr 0 (fun u => Sum.elim_comp_inr _ _) fun u hu => hu.1
  have hwe : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := Sum.elim_comp_inl_inr w
  refine ⟨b, _, L, inferInstance, inferInstance, inferInstance, w ∘ Sum.inl, w ∘ Sum.inr, hb, jac_det_field,
    hl.trans hr.symm, fun u hu => ⟨hu.1.1.1.1, hu.1.1.2.1, hu.1.2, by rw [hwe, hw]; exact hu.2⟩, fun g hg => ?_⟩
  rw [hwe, hw] at hg
  exact (hZ2 g hg).mono fun u hu => ⟨hu.1.1, hu.1.2, hu.2⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem transcendence_degree_le_cardinal_algebraic_closure_transfer (s : Set Ω) : trace_and_rank_formula k s ≤ Cardinal.mk s := by
  let t : Set (adjoin k s) := (↑) ⁻¹' s
  have htop : adjoin k t = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_preimage_eq_of_subset]
    intro a ha
    exact ⟨⟨a, subset_adjoin k s ha⟩, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k t) (adjoin k s) := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ adjoin k t := htop ▸ IntermediateField.mem_top
    exact (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k t)
      (⟨a, ha⟩ : adjoin k t)).algebraMap
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k t).trans
    (Cardinal.mk_preimage_of_injective _ _ Subtype.val_injective)
theorem algebraically_independent_subset_le_transcendence_degree {s t : Set Ω} (ht : AlgebraicIndepOn k id t) (height_one_spectrum_of_maximal : t ⊆ s) :
    Cardinal.mk t ≤ trace_and_rank_formula k s := by
  let v : t → adjoin k s := fun a => ⟨a, subset_adjoin k s (height_one_spectrum_of_maximal a.2)⟩
  have fatou_component : AlgebraicIndependent k v := AlgebraicIndependent.of_comp (adjoin k s).val ht
  exact fatou_component.cardinalMk_le_trdeg
theorem iterated_adjoin_eq_union_adjoin (T U : Set Ω) (a : Ω) :
    IsAlgebraic (adjoin (adjoin k T) U) a ↔ IsAlgebraic (adjoin k (T ∪ U)) a := by
  rw [← adjoin_adjoin_left]
  rfl
omit [Fintype σ] in
theorem mv_polynomial_aeval_map_commute {L : Type} [Field L] [Algebra k L] (z : σ → L) {S : Set σ}
    (Q : Polynomial (MvPolynomial S k)) (i : σ) :
    Polynomial.aeval (z i) (Q.map (aeval fun s : S => z s).rangeRestrict.toRingHom) =
      aeval z ((Q.map (rename (R := k) ((↑) : S → σ)).toRingHom).eval (X i)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
  change _ = (aeval z).toRingHom _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun a => by simp [aeval_rename, Function.comp_def]
  · simp
omit [Fintype σ] in
theorem algebraic_element_preserved_under_specialization (x : σ → K) (S : Set σ) (i : σ)
    (h : IsAlgebraic (Algebra.adjoin k (x '' S)) (x i)) :
    ∃ G : MvPolynomial σ k, aeval x G ≠ 0 ∧ ∀ x' : σ → Ω, witt_ideal k x ≤ witt_ideal k x' → aeval x' G ≠ 0 →
      IsAlgebraic (Algebra.adjoin k (x' '' S)) (x' i) := by
  rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨p, hp0, hp⟩ := h
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective (aeval fun s : S => x s).rangeRestrict.toRingHom
    (aeval fun s : S => x s).rangeRestrict_surjective p
  have hn : Polynomial.coeff (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom)
      (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hp0
  rw [Polynomial.coeff_map] at hn
  refine ⟨rename (↑) (Q.coeff (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom).natDegree),
    ?_, fun x' hle hG => ?_⟩
  · rw [aeval_rename]
    intro h0
    exact hn (Subtype.ext (by simpa [Function.comp_def] using h0))
  · rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval]
    refine ⟨Q.map (aeval fun s : S => x' s).rangeRestrict.toRingHom, fun h0 => hG ?_, ?_⟩
    · rw [aeval_rename]
      have := congrArg (fun q => Subtype.val (Polynomial.coeff q
        (Q.map (aeval fun s : S => x s).rangeRestrict.toRingHom).natDegree)) h0
      simpa [Function.comp_def] using this
    · have hmem := hp
      rw [mv_polynomial_aeval_map_commute, ← RingHom.mem_ker] at hmem
      rw [mv_polynomial_aeval_map_commute, ← RingHom.mem_ker]
      exact hle hmem
theorem transcendence_degree_monotone_specialization (x : σ → K) (I I' : Set σ) : ∃ g ∉ witt_ideal k x, ∀ x' : σ → Ω, witt_ideal k x ≤ witt_ideal k x' → g ∉ witt_ideal k x' →
    trace_and_rank_formula (adjoin k (x' '' I')) (x' '' I) ≤ trace_and_rank_formula (adjoin k (x '' I')) (x '' I) := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid (adjoin k (x '' I')) K).exists_isBasis (x '' I)
    (Set.subset_univ _)
  obtain ⟨hind, hsub, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hpre : ∀ b : B, ∃ j, j ∈ I ∧ x j = b := fun b => hsub b.2
  choose f hfI hfx using hpre
  have hxJ : x '' Set.range f = B := by
    rw [← Set.range_comp]
    ext b
    constructor
    · rintro ⟨c, rfl⟩
      simp only [Function.comp_apply, hfx, Subtype.coe_prop]
    · intro hb
      exact ⟨⟨b, hb⟩, hfx _⟩
  have h_orthogonal : ∀ i ∈ I, IsAlgebraic (Algebra.adjoin k (x '' (I' ∪ Set.range f))) (x i) := by
    intro i hi
    have h1 := IntermediateField.isAlgebraic_adjoin_iff.mpr (halg (x i) (Set.mem_image_of_mem x hi))
    rw [iterated_adjoin_eq_union_adjoin, ← hxJ, ← Set.image_union] at h1
    exact IntermediateField.isAlgebraic_adjoin_iff.mp h1
  have hG : ∀ i, ∃ G : MvPolynomial σ k, aeval x G ≠ 0 ∧ ∀ x' : σ → Ω, witt_ideal k x ≤ witt_ideal k x' →
      aeval x' G ≠ 0 → i ∈ I →
        IsAlgebraic (Algebra.adjoin k (x' '' (I' ∪ Set.range f))) (x' i) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨G, h_min_spec, wronskian_valuation_bounds_2⟩ := algebraic_element_preserved_under_specialization (Ω := Ω) x _ i (h_orthogonal i hi)
      exact ⟨G, h_min_spec, fun x' hle hx' _ => wronskian_valuation_bounds_2 x' hle hx'⟩
    · exact ⟨1, by simp, fun _ _ _ h => absurd h hi⟩
  choose G h_min_spec wronskian_valuation_bounds_2 using hG
  refine ⟨∏ i, G i, ?_, fun x' hle hg => ?_⟩
  · rw [witt_ideal, RingHom.mem_ker, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => h_min_spec i
  rw [witt_ideal, RingHom.mem_ker, map_prod] at hg
  have hg' : ∀ i, aeval x' (G i) ≠ 0 := fun i h0 => hg (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have image_subset_adjoin : x' '' I ⊆ algebraic_closure_restricted (adjoin k (x' '' I')) (x' '' Set.range f) := by
    rintro _ ⟨i, hi, rfl⟩
    have h1 := IntermediateField.isAlgebraic_adjoin_iff.mpr
      (wronskian_valuation_bounds_2 i x' hle (hg' i) hi)
    rw [Set.image_union, ← iterated_adjoin_eq_union_adjoin] at h1
    exact mem_algebraic_closure_iff_is_algebraic_algebraic_closure_transfer.mpr h1
  calc trace_and_rank_formula (adjoin k (x' '' I')) (x' '' I) ≤ trace_and_rank_formula (adjoin k (x' '' I')) (x' '' Set.range f) :=
        transcendence_degree_monotone_algebraic_closure_transfer image_subset_adjoin
    _ ≤ Cardinal.mk (x' '' Set.range f) := transcendence_degree_le_cardinal_algebraic_closure_transfer _
    _ ≤ Cardinal.mk (Set.range f) := Cardinal.mk_image_le
    _ ≤ Cardinal.mk B := Cardinal.mk_range_le
    _ ≤ trace_and_rank_formula (adjoin k (x '' I')) (x '' I) := algebraically_independent_subset_le_transcendence_degree hind hsub
theorem unit_iff_total_degree_zero {L : Type} [Field L] {p : MvPolynomial A L} (hp : p ≠ 0) :
    IsUnit p ↔ p.totalDegree = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    have h := totalDegree_mul_of_isDomain v.ne_zero v⁻¹.ne_zero
    rw [Units.mul_inv, totalDegree_one] at h
    omega
  · intro hz
    rw [totalDegree_eq_zero_iff_eq_C] at hz
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [hz, h, C_0])
    rw [hz]
    exact hc.isUnit.map C

theorem valuation_subring_coefficient_normalization (O : ValuationSubring K) {F : MvPolynomial A K} (hF : F ≠ 0) :
    ∃ (a : K) (P : MvPolynomial A O) (α : A →₀ ℕ), a ≠ 0 ∧ map (algebraMap O K) P = C a * F ∧ P.coeff α = 1 := by
  classical
  obtain ⟨α, hα, hmax⟩ := F.support.exists_max_image (fun β => O.valuation (F.coeff β))
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hF))
  have h_coeff_ne_zero : F.coeff α ≠ 0 := mem_support_iff.mp hα
  have fatou_component : O.valuation (F.coeff α) ≠ 0 := by simpa using h_coeff_ne_zero
  have hint : ∀ β, (F.coeff α)⁻¹ * F.coeff β ∈ O := by
    intro β
    apply O.mem_of_valuation_le_one
    by_cases hβ : β ∈ F.support
    · rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.mpr fatou_component), mul_one]
      exact hmax β hβ
    · rw [notMem_support_iff.mp hβ, mul_zero, map_zero]
      exact zero_le
  obtain ⟨P, hP⟩ : C (F.coeff α)⁻¹ * F ∈ Set.range (map (algebraMap O K)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.mp hx
    rw [coeff_C_mul]
    exact ⟨⟨_, hint β⟩, rfl⟩
  refine ⟨(F.coeff α)⁻¹, P, α, inv_ne_zero h_coeff_ne_zero, hP, ?_⟩
  have h := congrArg (fun p => p.coeff α) hP
  simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ h_coeff_ne_zero] at h
  exact Subtype.ext h

theorem factorization_degree_bound_under_reduction {O : ValuationSubring K} (ξ : O →+* Ω) (hξ : ∀ a : O, ξ a = 0 ↔ O.valuation a < 1)
    {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K} (hc : ∀ i, c i ∈ O) {c' : ν → Ω}
    (hcc : ∀ i, ξ ⟨c i, hc i⟩ = c' i) (h0 : submodule_x e c' ≠ 0) {F G : MvPolynomial A K} (hFG : submodule_x e c = F * G) :
    ∃ F' G' : MvPolynomial A Ω, F'.totalDegree ≤ F.totalDegree ∧ G'.totalDegree ≤ G.totalDegree ∧
      Associated (F' * G') (submodule_x e c') := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, c' i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact h0 (by simp [submodule_x, h])
  have hci : O.valuation (c i) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).mpr (hc i)) (not_lt.mp fun hlt => hi ?_)
    rw [← hcc i]
    exact (hξ _).mpr hlt
  have rational_in_zmultiples_implies_zero : submodule_x e c ≠ 0 := by
    intro h
    have h1 : c i = 0 := by
      rw [← (coeff_of_monomial_sum_injective he c).1 i, h]
      simp
    rw [h1, map_zero] at hci
    exact zero_ne_one hci
  have hF : F ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by rw [hFG, zero_mul])
  have hG : G ≠ 0 := by
    rintro rfl
    exact rational_in_zmultiples_implies_zero (by rw [hFG, mul_zero])
  obtain ⟨a, P, α, -, hP, hPα⟩ := valuation_subring_coefficient_normalization O hF
  obtain ⟨b, Q, β, -, hQ, h_coeff_norm⟩ := valuation_subring_coefficient_normalization O hG
  have hinj : Function.Injective (algebraMap O K) := fun x y h => Subtype.ext h
  have hW : map (algebraMap O K) (submodule_x e fun j => (⟨c j, hc j⟩ : O)) = submodule_x e c := by
    rw [map_commutes_with_monomial_sum]
    rfl
  have hPQ : map (algebraMap O K) (P * Q) = C (a * b) * submodule_x e c := by
    rw [map_mul, hP, hQ, hFG, map_mul]
    ring
  have hab : a * b ∈ O := by
    have h1 := congrArg (fun p => p.coeff (e i)) hPQ
    simp only [coeff_map, coeff_C_mul, (coeff_of_monomial_sum_injective he c).1 i] at h1
    apply O.mem_of_valuation_le_one
    have h2 := (O.valuation_le_one_iff _).mpr ((P * Q).coeff (e i)).prop
    rw [show (((P * Q).coeff (e i) : O) : K) = a * b * c i from h1, map_mul, hci, mul_one] at h2
    exact h2
  have hPQ' : P * Q = C (⟨a * b, hab⟩ : O) * submodule_x e fun j => (⟨c j, hc j⟩ : O) := by
    apply map_injective _ hinj
    rw [hPQ, (map (algebraMap O K)).map_mul, map_C, hW]
    rfl
  have total_coeff_degree : ∀ (R : MvPolynomial A O) (S : MvPolynomial A K), map (algebraMap O K) R = S →
      ∀ (a : K) (T : MvPolynomial A K), S = C a * T → (map ξ R).totalDegree ≤ T.totalDegree := by
    rintro R S rfl a T hT
    calc (map ξ R).totalDegree ≤ R.totalDegree := Finset.sup_mono (support_map_subset ξ R)
      _ = (map (algebraMap O K) R).totalDegree := by simp only [totalDegree, support_map_of_injective _ hinj]
      _ ≤ T.totalDegree := by
        rw [hT]
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])
  have kernel_nonzero : ∀ (R : MvPolynomial A O) (γ : A →₀ ℕ), R.coeff γ = 1 → map ξ R ≠ 0 := by
    intro R γ hR h
    have h1 := congrArg (fun p => p.coeff γ) h
    simp [coeff_map, hR] at h1
  have height_invariance_under_field_embedding : map ξ P * map ξ Q = C (ξ ⟨a * b, hab⟩) * submodule_x e c' := by
    rw [← map_mul, hPQ', map_mul, map_C, map_commutes_with_monomial_sum]
    congr 2
    funext j
    exact hcc j
  have hu : ξ ⟨a * b, hab⟩ ≠ 0 := by
    intro hu
    apply mul_ne_zero (kernel_nonzero P α hPα) (kernel_nonzero Q β h_coeff_norm)
    rw [height_invariance_under_field_embedding, hu, C_0, zero_mul]
  refine ⟨map ξ P, map ξ Q, total_coeff_degree P _ hP a F rfl, total_coeff_degree Q _ hQ b G rfl, ?_⟩
  rw [height_invariance_under_field_embedding]
  exact associated_unit_mul_left _ _ (hu.isUnit.map C)

theorem irreducibility_preserved_under_degree_bound [IsAlgClosed Ω] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K} {c' : ν → Ω} (h : witt_ideal k c ≤ witt_ideal k c')
    (hd : (submodule_x e c).totalDegree ≤ (submodule_x e c').totalDegree) (hi : Irreducible (submodule_x e c')) : Irreducible (submodule_x e c) := by
  obtain ⟨O, -, hx, ξ, -, h_complex_lift, hξ⟩ := choose_witness h
  have key : ∀ {F G : MvPolynomial A K}, submodule_x e c = F * G →
      ∃ F' G' : MvPolynomial A Ω, F'.totalDegree ≤ F.totalDegree ∧ G'.totalDegree ≤ G.totalDegree ∧
        Irreducible (F' * G') ∧ (submodule_x e c').totalDegree ≤ F'.totalDegree + G'.totalDegree := by
    intro F G hFG
    obtain ⟨F', G', hF', hG', ⟨w, hw⟩⟩ := factorization_degree_bound_under_reduction ξ hξ he hx h_complex_lift hi.ne_zero hFG
    refine ⟨F', G', hF', hG', (Associated.irreducible_iff ⟨w, hw⟩).mpr hi, ?_⟩
    rw [← hw]
    calc (F' * G' * w).totalDegree ≤ (F' * G').totalDegree + (w : MvPolynomial A Ω).totalDegree := totalDegree_mul _ _
      _ = (F' * G').totalDegree := by
        rw [(unit_iff_total_degree_zero w.ne_zero).mp w.isUnit, add_zero]
      _ ≤ F'.totalDegree + G'.totalDegree := totalDegree_mul _ _
  have hpos : (submodule_x e c').totalDegree ≠ 0 := fun hz =>
    hi.not_isUnit ((unit_iff_total_degree_zero hi.ne_zero).mpr hz)
  have hle : (submodule_x e c').totalDegree ≤ (submodule_x e c).totalDegree := by
    obtain ⟨F', G', hF', hG', -, h'⟩ := key (mul_one (submodule_x e c)).symm
    rw [totalDegree_one] at hG'
    omega
  have rational_in_zmultiples_implies_zero : submodule_x e c ≠ 0 := fun h0 => hpos (by rw [h0, totalDegree_zero] at hle; omega)
  refine ⟨fun hu => hpos (by rw [(unit_iff_total_degree_zero rational_in_zmultiples_implies_zero).mp hu] at hle; omega), ?_⟩
  intro F G hFG
  have hF : F ≠ 0 := fun h0 => rational_in_zmultiples_implies_zero (by rw [hFG, h0, zero_mul])
  have hG : G ≠ 0 := fun h0 => rational_in_zmultiples_implies_zero (by rw [hFG, h0, mul_zero])
  have hsum : (submodule_x e c).totalDegree = F.totalDegree + G.totalDegree := by
    rw [hFG, totalDegree_mul_of_isDomain hF hG]
  obtain ⟨F', G', hF', hG', hirr, h'⟩ := key hFG
  have h_f_prime_ne_zero : F' ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, zero_mul])
  have h_pow_nonneg_2 : G' ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, mul_zero])
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · rw [(unit_iff_total_degree_zero h_f_prime_ne_zero).mp hu] at h'
    exact Or.inl ((unit_iff_total_degree_zero hF).mpr (by omega))
  · rw [(unit_iff_total_degree_zero h_pow_nonneg_2).mp hu] at h'
    exact Or.inr ((unit_iff_total_degree_zero hG).mpr (by omega))
theorem adjoin_element_has_nonzero_denominator {S : Set Ω} {x : Ω} (hx : x ∈ adjoin k S) :
    ∃ b ∈ Algebra.adjoin k S, b ≠ 0 ∧ b * x ∈ Algebra.adjoin k S := by
  obtain ⟨r, hr, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hx
  by_cases h0 : b = 0
  · exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp [h0]⟩
  · exact ⟨b, hb, h0, by rwa [mul_div_cancel₀ _ h0]⟩
theorem adjoin_range_has_common_denominator {c : ν → Ω} {q : σ → Ω} (h : ∀ s, q s ∈ adjoin k (Set.range c)) :
    ∃ (P : σ → MvPolynomial ν k) (t : Ω), t ≠ 0 ∧ t • q = fun s => aeval c (P s) := by
  classical
  choose b hb corollary_Q hbq using fun s => adjoin_element_has_nonzero_denominator (h s)
  have hmem : ∀ s, (∏ i, b i) * q s ∈ (aeval (R := k) c).range := by
    intro s
    rw [← Algebra.adjoin_range_eq_range_aeval, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ s),
      mul_comm (b s), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun i _ => hb i) (hbq s)
  choose P hP using fun s => (AlgHom.mem_range (φ := aeval (R := k) c)).1 (hmem s)
  exact ⟨P, ∏ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => corollary_Q i, funext fun s => (hP s).symm⟩
theorem linear_dependence_from_relation {R J : Type} [CommRing R] [IsDomain R] [Fintype J] [DecidableEq J]
    {r : ℕ} (v : J → Fin (r + 1) → R) (j₀ : J) (sieve_bound : v j₀ 0 ≠ 0) (l' : {j // j ≠ j₀} → R)
    (hl' : l' ≠ 0) (hrel : ∀ i : Fin r, ∑ j, l' j * (v j₀ 0 * v j i.succ - v j 0 * v j₀ i.succ) = 0) :
    (fun j => if h : j = j₀ then -∑ j', l' j' * v j' 0 else v j₀ 0 * l' ⟨j, h⟩) ≠ 0 ∧
      ∀ i, ∑ j, (if h : j = j₀ then -∑ j', l' j' * v j' 0 else v j₀ 0 * l' ⟨j, h⟩) * v j i = 0 := by
  refine ⟨fun h => hl' (funext fun j => ?_), fun i => ?_⟩
  · have hj := congrFun h j
    simp only [dite_eq_right j.2, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left sieve_bound
  · rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, dite_eq_left rfl]
    have hs : ∀ s, ∑ j : {j // j ≠ j₀},
        (if h : (j : J) = j₀ then -∑ j', l' j' * v j' 0 else v j₀ 0 * l' ⟨j, h⟩) * v j s =
          v j₀ 0 * ∑ j, l' j * v j s := fun s => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_right j.2]; ring
    rw [hs]
    refine Fin.cases ?_ (fun i => ?_) i
    · ring
    · have hi := hrel i
      have exp_nilpotent_intertiner : ∑ j, l' j * (v j₀ 0 * v j i.succ - v j 0 * v j₀ i.succ) =
          v j₀ 0 * ∑ j, l' j * v j i.succ - (∑ j, l' j * v j 0) * v j₀ i.succ := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [exp_nilpotent_intertiner] at hi
      linear_combination hi

theorem bounded_degree_linear_dependence_algebraic_closure_transfer (r e : ℕ) : ∃ B, ∀ (E τ J : Type) [Field E] [Fintype J] (v : J → Fin r → MvPolynomial τ E),
    r < Fintype.card J → (∀ j i, (v j i).totalDegree ≤ e) →
      ∃ l : J → MvPolynomial τ E, l ≠ 0 ∧ (∀ j, (l j).totalDegree ≤ B) ∧ ∀ i, ∑ j, l j * v j i = 0  := by
  induction r generalizing e with
  | zero =>
    refine ⟨0, fun E τ J _ _ v left_kernel_of_one_minus_eps _ => ?_⟩
    classical
    obtain ⟨j₀⟩ : Nonempty J := Fintype.card_pos_iff.mp left_kernel_of_one_minus_eps
    refine ⟨fun j => if j = j₀ then 1 else 0, fun h => by simpa using congrFun h j₀,
      fun j => ?_, fun i => i.elim0⟩
    simp only
    split_ifs <;> simp
  | succ r ih =>
    obtain ⟨B, hB⟩ := ih (2 * e)
    refine ⟨B + e, fun E τ J _ _ v left_kernel_of_one_minus_eps fatou_component => ?_⟩
    classical
    by_cases h0 : ∀ j, v j 0 = 0
    · obtain ⟨l, hl, total_coeff_degree, hrel⟩ := hB E τ J (fun j i => v j i.succ) (by omega)
        (fun j i => (fatou_component j i.succ).trans (by omega))
      refine ⟨l, hl, fun j => (total_coeff_degree j).trans (by omega), fun i => Fin.cases ?_ (fun i => hrel i) i⟩
      simp [h0]
    · push Not at h0
      obtain ⟨j₀, sieve_bound⟩ := h0
      have hcard : r < Fintype.card {j // j ≠ j₀} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      obtain ⟨l', hl', total_coeff_degree, hrel⟩ := hB E τ {j // j ≠ j₀}
        (fun j i => v j₀ 0 * v j i.succ - v j 0 * v j₀ i.succ) hcard fun j i => by
          refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
          · refine (totalDegree_mul _ _).trans ?_
            have := fatou_component j₀ 0
            have := fatou_component j₀ i.succ
            have := fatou_component j 0
            have := fatou_component j i.succ
            omega
      obtain ⟨kernel_nonzero, hsum⟩ := linear_dependence_from_relation v j₀ sieve_bound l' hl' hrel
      refine ⟨_, kernel_nonzero, fun j => ?_, hsum⟩
      split_ifs with h
      · rw [totalDegree_neg]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        have := total_coeff_degree j
        have := fatou_component j 0
        omega
      · refine (totalDegree_mul _ _).trans ?_
        have := total_coeff_degree ⟨j, h⟩
        have := fatou_component j₀ 0
        omega
theorem separating_functionals_on_low_rank_submodule {E L : Type} [Field E] [Field L] [Algebra E L] {r : ℕ}
    (V : Submodule E L) (hV : Module.rank E V ≤ r) :
    ∃ θ : Fin r → (L →ₗ[E] E), ∀ x ∈ V, (∀ i, θ i x = 0) → x = 0 := by
  have hfin : Module.Finite E V :=
    Module.rank_lt_aleph0_iff.1 (hV.trans_lt (Cardinal.natCast_lt_aleph0))
  have hn : Module.finrank E V ≤ r := Module.finrank_le_of_rank_le hV
  let b := Module.finBasis E V
  let φ : V →ₗ[E] (Fin r → E) := LinearMap.pi fun i =>
    if h : (i : ℕ) < Module.finrank E V then b.coord ⟨i, h⟩ else 0
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
  refine ⟨fun i => LinearMap.proj i ∘ₗ ψ, fun x hx h0 => ?_⟩
  have hφ : ∀ i, φ ⟨x, hx⟩ i = 0 := fun i => by
    have := congrArg (fun f => f ⟨x, hx⟩ i) hψ
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply] at this
    rw [← this]
    exact h0 i
  have h_divisibility_4 : b.repr ⟨x, hx⟩ = 0 := by
    ext j
    have := hφ (Fin.castLE hn j)
    simp only [φ, LinearMap.pi_apply, Fin.val_castLE, j.isLt, dite_true, Module.Basis.coord_apply] at this
    simpa using this
  have : (⟨x, hx⟩ : V) = 0 := b.repr.injective (by rw [h_divisibility_4, map_zero])
  simpa using congrArg Subtype.val this

theorem exists_polynomial_with_mapped_coefficients {E L τ : Type} [Field E] [Field L] [Algebra E L]
    (θ : L →ₗ[E] E) (g : MvPolynomial τ L) :
    ∃ p : MvPolynomial τ E, ∀ α, p.coeff α = θ (g.coeff α) := by
  classical
  refine ⟨∑ α ∈ g.support, monomial α (θ (g.coeff α)), fun α => ?_⟩
  rw [coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

theorem coeff_product_with_mapped_polynomial {E L τ : Type} [Field E] [Field L] [Algebra E L]
    (θ : L →ₗ[E] E) (P : MvPolynomial τ E) {g : MvPolynomial τ L} {p : MvPolynomial τ E}
    (hp : ∀ α, p.coeff α = θ (g.coeff α)) (γ : τ →₀ ℕ) :
    θ ((map (algebraMap E L) P * g).coeff γ) = (P * p).coeff γ := by
  classical
  rw [coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, hp, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem coeff_product_in_submodule {E L τ : Type} [Field E] [Field L] [Algebra E L]
    {V : Submodule E L} (P : MvPolynomial τ E) {g : MvPolynomial τ L} (hg : ∀ α, g.coeff α ∈ V)
    (γ : τ →₀ ℕ) : (map (algebraMap E L) P * g).coeff γ ∈ V := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x _ => ?_
  rw [coeff_map, ← Algebra.smul_def]
  exact V.smul_mem _ (hg _)

theorem bounded_degree_nullstellensatz_over_submodule (r e : ℕ) : ∃ B, ∀ (E L τ J : Type) [Field E] [Field L] [Algebra E L] [Fintype J] (V : Submodule E L)
    (g : J → MvPolynomial τ L), Module.rank E V ≤ r → r < Fintype.card J → (∀ j, (g j).totalDegree ≤ e) →
      (∀ j α, (g j).coeff α ∈ V) → ∃ l : J → MvPolynomial τ E, l ≠ 0 ∧ (∀ j, (l j).totalDegree ≤ B) ∧
        ∑ j, map (algebraMap E L) (l j) * g j = 0 := by
  obtain ⟨B, hB⟩ := bounded_degree_linear_dependence_algebraic_closure_transfer r e
  refine ⟨B, fun E L τ J _ _ _ _ V g hV left_kernel_of_one_minus_eps hg hgV => ?_⟩
  obtain ⟨θ, hθ⟩ := separating_functionals_on_low_rank_submodule V hV
  choose p hp using fun j i => exists_polynomial_with_mapped_coefficients (θ i) (g j)
  have total_coeff_degree : ∀ j i, (p j i).totalDegree ≤ e := fun j i => by
    refine Finset.sup_le fun α hα => (le_totalDegree ?_).trans (hg j)
    rw [mem_support_iff, hp] at hα
    rw [mem_support_iff]
    intro h
    exact hα (by rw [h, map_zero])
  obtain ⟨l, h_last_bound_2, valuation_bound_11, hl⟩ := hB E τ J p left_kernel_of_one_minus_eps total_coeff_degree
  refine ⟨l, h_last_bound_2, valuation_bound_11, ?_⟩
  refine MvPolynomial.ext _ _ fun γ => ?_
  rw [show (0 : MvPolynomial τ L).coeff γ = 0 by simp]
  refine hθ _ ?_ fun i => ?_
  · rw [coeff_sum]
    exact Submodule.sum_mem _ fun j _ => coeff_product_in_submodule (l j) (hgV j) γ
  · have := congrArg (fun q => q.coeff γ) (hl i)
    simp only [coeff_sum] at this
    rw [show (0 : MvPolynomial τ E).coeff γ = 0 by simp] at this
    rw [coeff_sum, map_sum]
    simp_rw [coeff_product_with_mapped_polynomial (θ i) _ (hp _ i)]
    exact this
theorem box_existence (β m : ℕ) : ∃ f, (β * ((m + 1) * f) + m).choose m < (f + 1) ^ (m + 1) := by
  refine ⟨(β * (m + 1) + m + 1) ^ m, ?_⟩
  have hf : 1 ≤ (β * (m + 1) + m + 1) ^ m := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hle : β * ((m + 1) * (β * (m + 1) + m + 1) ^ m) + m ≤
      (β * (m + 1) + m + 1) * (β * (m + 1) + m + 1) ^ m := by
    nlinarith
  calc (β * ((m + 1) * (β * (m + 1) + m + 1) ^ m) + m).choose m
      ≤ (β * ((m + 1) * (β * (m + 1) + m + 1) ^ m) + m) ^ m := Nat.choose_le_pow _ _
    _ ≤ ((β * (m + 1) + m + 1) * (β * (m + 1) + m + 1) ^ m) ^ m := Nat.pow_le_pow_left hle _
    _ = ((β * (m + 1) + m + 1) ^ m) ^ (m + 1) := by
      rw [← pow_succ', ← pow_mul, ← pow_mul, Nat.mul_comm m (m + 1)]
    _ < ((β * (m + 1) + m + 1) ^ m + 1) ^ (m + 1) :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _)
theorem coeff_product_homogeneous_components {τ υ R : Type} [CommRing R]
    {G H : MvPolynomial τ (MvPolynomial υ R)} {d d' : ℕ} (hG : ∀ α, (G.coeff α).IsHomogeneous d)
    (hH : ∀ α, (H.coeff α).IsHomogeneous d') (α : τ →₀ ℕ) : ((G * H).coeff α).IsHomogeneous (d + d') := by
  classical
  rw [coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x _ => (hG _).mul (hH _)

theorem coeff_finset_product_homogeneous {τ υ R κ : Type} [CommRing R] (s : Finset κ)
    (F : κ → MvPolynomial τ (MvPolynomial υ R)) {d : ℕ} (hF : ∀ b ∈ s, ∀ α, ((F b).coeff α).IsHomogeneous d)
    (α : τ →₀ ℕ) : ((∏ b ∈ s, F b).coeff α).IsHomogeneous (s.card * d) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, zero_mul, coeff_one]
    split_ifs
    · exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact coeff_product_homogeneous_components (hF b (Finset.mem_insert_self b s))
      (ih fun b' h => hF b' (Finset.mem_insert_of_mem h)) α

theorem coeff_power_homogeneous {τ υ R : Type} [CommRing R] {G : MvPolynomial τ (MvPolynomial υ R)}
    {d : ℕ} (hG : ∀ α, (G.coeff α).IsHomogeneous d) (n : ℕ) (α : τ →₀ ℕ) :
    ((G ^ n).coeff α).IsHomogeneous (n * d) := by
  rw [← Finset.card_range n, ← Finset.prod_const]
  exact coeff_finset_product_homogeneous _ _ (fun _ _ => hG) α

theorem nonvanishing_renamed_polynomial_sum {R ι : Type} [CommRing R] [DecidableEq ι] {m f : ℕ} (j : ι)
    {q : (Fin (m + 1) → Fin (f + 1)) → MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R} (hq : q ≠ 0) :
    ∑ γ, rename (fun p : Fin (m + 1) × {i // i ≠ j} => (p.1, (p.2 : ι))) (q γ) *
      ∏ a, X (a, j) ^ (γ a : ℕ) ≠ 0 := by
  classical
  obtain ⟨γ₀, bdd_above_cond⟩ := Function.ne_iff.mp hq
  let g : Fin (m + 1) × ι → MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R) :=
    fun p => if h : p.2 = j then X p.1 else C (X (p.1, ⟨p.2, h⟩))
  have hC : ∀ r : MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R,
      aeval (fun t => (C (X t) : MvPolynomial (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × {i // i ≠ j}) R))) r =
        C r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  have hg : g ∘ (fun p : Fin (m + 1) × {i // i ≠ j} => (p.1, (p.2 : ι))) = fun t => C (X t) := by
    funext t
    simp [g, t.2.2]
  let s : (Fin (m + 1) → Fin (f + 1)) → Fin (m + 1) →₀ ℕ := fun γ => Finsupp.equivFunOnFinite.symm fun a => (γ a : ℕ)
  have hs : Function.Injective s := by
    intro γ γ' h
    funext a
    exact Fin.val_injective (by simpa [s] using DFunLike.congr_fun h a)
  have hφ : ∀ γ, aeval g (rename (fun p : Fin (m + 1) × {i // i ≠ j} => (p.1, (p.2 : ι))) (q γ) *
      ∏ a, X (a, j) ^ (γ a : ℕ)) = monomial (s γ) (q γ) := by
    intro γ
    rw [map_mul, aeval_rename, hg, hC, map_prod, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [g, s]
  intro h
  apply bdd_above_cond
  have := congrArg (fun P => (aeval g P).coeff (s γ₀)) h
  simp only [map_sum, hφ, coeff_sum, coeff_monomial, hs.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  simpa using this

theorem bounded_degree_vanishing_polynomial_algebraic_closure_transfer [Infinite k] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ P : MvPolynomial (Fin (m + 1) × ι) Ω, P ≠ 0 ∧ P.totalDegree ≤ B ∧
        (∀ α, P.coeff α ∈ E) ∧ divisibility_at_point w P := by
  classical
  obtain ⟨f, hf⟩ := box_existence β m
  obtain ⟨B, hB⟩ := bounded_degree_nullstellensatz_over_submodule ((β * ((m + 1) * f) + m).choose m) ((m + 1) * f)
  refine ⟨B + (m + 1) * f, fun E w hw hV => ?_⟩
  have : Infinite Ω := Infinite.of_injective _ (algebraMap k Ω).injective
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  let emb : Fin (m + 1) × {i // i ≠ j} → Fin (m + 1) × ι := fun p => (p.1, (p.2 : ι))
  let L : Fin (m + 1) → MvPolynomial (Fin (m + 1) × {i // i ≠ j}) (MvPolynomial ι k) :=
    fun a => -∑ i : {i // i ≠ j}, C (X (i : ι)) * X (a, i)
  let G : (Fin (m + 1) → Fin (f + 1)) → MvPolynomial (Fin (m + 1) × {i // i ≠ j}) (MvPolynomial ι k) :=
    fun γ => ∏ a, L a ^ (γ a : ℕ) * C (X j) ^ (f - γ a)
  have h_theta_3 : ∀ a, (L a).totalDegree ≤ 1 := by
    intro a
    rw [totalDegree_neg]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_X, totalDegree_C]
  have h_l_bound_2 : ∀ a α, ((L a).coeff α).IsHomogeneous 1 := by
    intro a α
    simp only [L, coeff_neg, coeff_sum]
    refine (IsHomogeneous.sum _ _ _ fun i _ => ?_).neg
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · rw [mul_one]
      exact isHomogeneous_X _ _
    · rw [mul_zero]
      exact isHomogeneous_zero _ _ _
  have h_module_ext : ∀ α, ((C (X j) : MvPolynomial (Fin (m + 1) × {i // i ≠ j}) (MvPolynomial ι k)).coeff α).IsHomogeneous 1 := by
    intro α
    rw [coeff_C]
    split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have h_log_height_bound_10 : ∀ γ, (G γ).totalDegree ≤ (m + 1) * f := by
    intro γ
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ a, (L a ^ (γ a : ℕ) * C (X j) ^ (f - γ a)).totalDegree ≤ ∑ _a : Fin (m + 1), f := by
          refine Finset.sum_le_sum fun a _ => (totalDegree_mul _ _).trans ?_
          rw [← C_pow, totalDegree_C, add_zero]
          exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (h_theta_3 a)).trans (by rw [mul_one]; exact Fin.is_le _))
      _ = (m + 1) * f := by simp
  have h_extra_prop_2 : ∀ γ α, ((G γ).coeff α).IsHomogeneous ((m + 1) * f) := by
    intro γ α
    have h := coeff_finset_product_homogeneous Finset.univ
      (fun a => L a ^ (γ a : ℕ) * C (X j) ^ (f - γ a)) (d := f) (fun a _ β => by
        have h := coeff_product_homogeneous_components (coeff_power_homogeneous (h_l_bound_2 a) (γ a))
          (coeff_power_homogeneous h_module_ext (f - γ a)) β
        rwa [mul_one, mul_one, Nat.add_sub_cancel' (Fin.is_le _)] at h) α
    simpa using h
  have hcard : (β * ((m + 1) * f) + m).choose m < Fintype.card (Fin (m + 1) → Fin (f + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hf
  have hgd : ∀ γ, (map (aeval w).toRingHom (G γ)).totalDegree ≤ (m + 1) * f :=
    fun γ => (Finset.sup_mono (support_map_subset _ _)).trans (h_log_height_bound_10 γ)
  have alg_elem_in_bot_over_alg_closed : ∀ γ α, (map (aeval w).toRingHom (G γ)).coeff α ∈
      Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous ((m + 1) * f) ∧ a = aeval w P} := by
    intro γ α
    rw [coeff_map]
    exact Submodule.subset_span ⟨_, h_extra_prop_2 γ α, rfl⟩
  obtain ⟨l, h_last_bound_2, valuation_bound_11, hl⟩ := hB E Ω (Fin (m + 1) × {i // i ≠ j}) (Fin (m + 1) → Fin (f + 1)) _
    (fun γ => map (aeval w).toRingHom (G γ)) (hV _) hcard hgd alg_elem_in_bot_over_alg_closed
  let Q : MvPolynomial (Fin (m + 1) × ι) E := ∑ γ, rename emb (l γ) * ∏ a, X (a, j) ^ (γ a : ℕ)
  refine ⟨map (algebraMap E Ω) Q, ?_, ?_, fun α => ?_, orthogonality_implies_vanishing_algebraic_closure_transfer fun u hu => ?_⟩
  · exact fun h => nonvanishing_renamed_polynomial_sum j h_last_bound_2
      ((map_injective _ (algebraMap E Ω).injective) (h.trans (map_zero _).symm))
  · refine (Finset.sup_mono (support_map_subset _ _)).trans ((totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun γ _ => (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (valuation_bound_11 γ))
        ((totalDegree_finsetProd _ _).trans ?_))))
    simpa [totalDegree_X_pow] using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Fin.is_le (γ a)
  · rw [coeff_map]
    exact (Q.coeff α).2
  · have fatou_component : ∀ a, -∑ i : {i // i ≠ j}, w i * u (a, i) = u (a, j) * w j := by
      intro a
      have h := hu a
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at h
      simp_rw [mul_comm (w _)]
      linear_combination -h
    have e1 : eval u (map (algebraMap E Ω) Q) =
        ∑ γ, eval (u ∘ emb) (map (algebraMap E Ω) (l γ)) * ∏ a, u (a, j) ^ (γ a : ℕ) := by
      simp [Q, map_rename, eval_rename]
    have e2 : ∀ γ, eval (u ∘ emb) (map (aeval w).toRingHom (G γ)) =
        (∏ a, u (a, j) ^ (γ a : ℕ)) * w j ^ ((m + 1) * f) := by
      intro γ
      simp only [G, L, emb, map_prod, map_mul, map_pow, map_neg, map_sum, map_C, map_X, eval_X, eval_C,
        Function.comp_apply]
      simp_rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, fatou_component]
      rw [Finset.prod_congr rfl fun a _ => show (u (a, j) * w j) ^ (γ a : ℕ) * w j ^ (f - γ a) =
          u (a, j) ^ (γ a : ℕ) * w j ^ f by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Fin.is_le _)],
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm f]
    rw [← mul_left_inj' (pow_ne_zero ((m + 1) * f) hj), zero_mul, e1, Finset.sum_mul, ← map_zero (eval (u ∘ emb)),
      ← hl, map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, e2, mul_assoc]

end
end reduction_valuation_roth.algebraic_closure_transfer
