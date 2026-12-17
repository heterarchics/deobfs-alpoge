module
public import Proofs.derivation_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework

open Filter derivation_logarithmic_matrix

private theorem derivation_wronskian_commutes_with_ring_hom {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a g, D' a (f g) = f (D a g))
    (u : Fin s → K) : wronskian_determinant_diophantine_approximation_framework_2_2 D' (f ∘ u) = f (wronskian_determinant_diophantine_approximation_framework_2_2 D u) := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

private theorem wronskian_nonzero_for_transcendence_basis_derivation_valuation_extension {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ}
    {D : Fin s → Derivation ℚ K K} {T : Fin s → K} (hD : dual_derivations_to_transcendence_basis κ D T) : wronskian_determinant_diophantine_approximation_framework_2_2 D T ≠ 0 := by
  have hT : ∀ i, T i ≠ 0 := fun i h => by simpa [h] using hD.2 i i
  have h_matrix_def : (Matrix.of fun a i => D a (T i) / T i) = Matrix.diagonal fun i => (T i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, hD.2 a i, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h]
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  rw [h_matrix_def, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hT i)

private theorem algebraic_closure_algebraicity_via_wronskian {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ}
    {T : Fin s → K} (hT : IsTranscendenceBasis κ T) (u : K) :
    IsAlgebraic ((adjoin_with_base κ T).map (algebraMap K (AlgebraicClosure K)).toRatAlgHom)
      (algebraMap K (AlgebraicClosure K) u) := by
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ adjoin_with_base κ T := by
    intro x hx
    have hx' : x ∈ (Algebra.adjoin κ (Set.range T)).toSubring := hx
    rw [Algebra.adjoin_eq_ring_closure] at hx'
    refine (Subring.closure_le (t := (adjoin_with_base κ T).toSubfield.toSubring)).2 ?_ hx'
    rintro y (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact (le_sup_left : κ ≤ adjoin_with_base κ T) r.2
    · exact (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ adjoin_with_base κ T)
        (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range T)) u := hT.isAlgebraic.isAlgebraic u
  let e : Algebra.adjoin κ (Set.range T) →+*
      ((adjoin_with_base κ T).map (algebraMap K (AlgebraicClosure K)).toRatAlgHom) :=
    { toFun := fun x => ⟨algebraMap K _ x.1, x.1, hsub x.1 x.2, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  refine halg.ringHom_of_comp_eq e (algebraMap K (AlgebraicClosure K)) ?_ ?_
  · intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext ((algebraMap K (AlgebraicClosure K)).injective this)
  · ext x
    rfl

theorem derivation_ratio_size_bound_main : main_implication_chain_5_derivation_valuation_extension := by
  intro lift limit uniform_valuation_bound_valuation_bound_construction instance_construction_discriminant_height_main K _ _ κ s T D hT hD U
  classical
  by_contra hcon
  let frames : Finset (Fin s → K) × Finset K × ℕ × Finset K → Finset (Fin s → K) := fun q =>
    q.1.filter fun τ => wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 ∧ ∀ a, τ a ∈ adjoin_with_base κ T
  let sz_and_ratio_bounds : Finset (Fin s → K) × Finset K × ℕ × Finset K → Finset K := fun q =>
    q.2.2.2.filter fun c => c ∈ (⊥ : IntermediateField ℚ K)
  have key : ∀ q : Finset (Fin s → K) × Finset K × ℕ × Finset K, ∃ σ : ultrametric_data K, σ.tendsto_cubic_bound q.2.1 (sz_and_ratio_bounds q) ∧
      ∀ τ ∈ frames q, ¬ ∀ u ∈ U, ∀ a,
        σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) ≤ σ.μ ^ q.2.2.1 ∧
        (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
          σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) < 1) := by
    intro q
    by_contra h
    refine hcon ⟨frames q, q.2.1, q.2.2.1, fun τ hτ => (Finset.mem_filter.1 hτ).2, sz_and_ratio_bounds q,
      fun c hc => (Finset.mem_filter.1 hc).2, fun σ hσ => ?_⟩
    by_contra h'
    exact h ⟨σ, hσ, fun τ hτ hg => h' ⟨τ, hτ, hg⟩⟩
  choose σ h_good_regime ht_result using key
  let 𝔘 : Ultrafilter (Finset (Fin s → K) × Finset K × ℕ × Finset K) := Ultrafilter.of atTop
  have ev : ∀ q₀ : Finset (Fin s → K) × Finset K × ℕ × Finset K, ∀ᶠ q in (𝔘 : Filter _), q₀ ≤ q := fun q₀ => Ultrafilter.of_le _ (eventually_ge_atTop q₀)
  have hA : ∀ g, ∀ᶠ q in 𝔘, g ∈ (σ q).z.A := fun g =>
    (ev (∅, {g}, 0, ∅)).mono fun q hq => (h_good_regime q).1 g (hq.2.1 (Finset.mem_singleton_self g))
  obtain ⟨O, hO⟩ := limit K _ 𝔘 σ hA
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hle : ∀ g : K, O.valuation (f g) ≤ 1 ↔ ∃ n : ℕ, ∀ᶠ q in 𝔘, (σ q).size g ≤ (σ q).μ ^ n := fun g =>
    (O.valuation_le_one_iff _).trans (hO g).1
  have hunit : ∀ g : K, O.valuation (f g) = 1 → ∀ᶠ q in 𝔘, (σ q).μ = 1 → (σ q).size g = 1 := by
    intro g hg
    obtain ⟨N, hN⟩ := (hle g).1 hg.le
    have hnot : ¬ ∀ n : ℕ, ∀ᶠ q in 𝔘, (σ q).μ ^ n * (σ q).size g < 1 := fun h => by
      have := (hO g).2.2 h
      rw [hg] at this
      exact lt_irrefl _ this
    obtain ⟨n, hn⟩ := not_forall.1 hnot
    filter_upwards [hN, Ultrafilter.eventually_not.2 hn] with q h1 h2 hμ
    rw [hμ, one_pow] at h1
    rw [hμ, one_pow, one_mul] at h2
    exact le_antisymm h1 (not_lt.1 h2)
  have h_eventually_size_ne_one : ∀ g : K, O.valuation (f g) ≠ 1 → ∀ᶠ q in 𝔘, (σ q).size g ≠ 1 := by
    intro g hg
    rcases lt_or_gt_of_ne hg with h | h
    · filter_upwards [(hO g).2.1 h 0] with q hq
      rw [pow_zero, one_mul] at hq
      exact hq.ne
    · have h0 : ¬ ∀ᶠ q in 𝔘, (σ q).size g ≤ (σ q).μ ^ 0 := fun h0 => not_le.2 h ((hle g).2 ⟨0, h0⟩)
      filter_upwards [Ultrafilter.eventually_not.2 h0] with q hq
      rw [pow_zero] at hq
      exact fun h1 => hq h1.le
  have hQ : ∀ r : ℚ, (r : AlgebraicClosure K) ∈ O := by
    intro r
    rw [← map_ratCast f r, ← O.valuation_le_one_iff]
    refine (hle (r : K)).2 ⟨1, (ev (∅, ∅, 0, {(r : K)})).mono fun q hq => ?_⟩
    rw [pow_one]
    refine (h_good_regime q).2 _ (Finset.mem_filter.2 ⟨hq.2.2.2 (Finset.mem_singleton_self _), ?_⟩)
    exact IntermediateField.mem_bot.2 ⟨r, by simp⟩
  choose D₁ obtain_extra using fun a => lift K (D a)
  let K₀ := (adjoin_with_base κ T).map f.toRatAlgHom
  have hK₀ : ∀ y ∈ K₀, ∃ x ∈ adjoin_with_base κ T, f x = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact ⟨x, hx, rfl⟩
  choose finite_subset_k0 w_choice_2 h_all_in_k0 using fun u : K =>
    instance_construction_discriminant_height_main (AlgebraicClosure K) O hQ K₀ (f u) (algebraic_closure_algebraicity_via_wronskian hT u)
  let Ξ : Finset (AlgebraicClosure K) := U.biUnion finite_subset_k0 ∪ Finset.univ.image (f ∘ T)
  have h_stabilizer_3 : ∀ g ∈ Ξ, ∃ x ∈ adjoin_with_base κ T, f x = g := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hg
      exact hK₀ g (w_choice_2 u g hu)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨T i, (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ adjoin_with_base κ T)
        (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩), rfl⟩
  have det_ratio_eq : ∀ u : Fin s → K, wronskian_determinant_diophantine_approximation_framework_2_2 D₁ (f ∘ u) = f (wronskian_determinant_diophantine_approximation_framework_2_2 D u) :=
    derivation_wronskian_commutes_with_ring_hom f D D₁ fun a g => obtain_extra a g
  obtain ⟨τ, D', h_val_bound_7, g_nonzero_tau, hD', hbound⟩ := uniform_valuation_bound_valuation_bound_construction (AlgebraicClosure K) O s D₁ Ξ (f ∘ T)
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (by rw [det_ratio_eq]; exact (map_ne_zero f).2 (wronskian_nonzero_for_transcendence_basis_derivation_valuation_extension hD))
  choose τ' h_tau_prime hτ' using fun a => h_stabilizer_3 (τ a) (h_val_bound_7 a)
  have tau_in_coset : τ = f ∘ τ' := funext fun a => (hτ' a).symm
  rw [tau_in_coset] at g_nonzero_tau hD' hbound
  have h_wronskian_ne_zero : wronskian_determinant_diophantine_approximation_framework_2_2 D τ' ≠ 0 := fun h => g_nonzero_tau (by rw [det_ratio_eq, h, map_zero])
  have h_ratio_in_oval : ∀ u a, f (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ' a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ') = D' a (f u) / f u := by
    intro u a
    rw [hD', map_div₀, ← det_ratio_eq, ← det_ratio_eq, Function.comp_update]
  have h_log_le : ∀ u ∈ U, ∀ a, valuation_condition_on_derivation O (O.valuation (f (τ' a)) ≠ 1) (D' a) (f u) := fun u hu a =>
    h_all_in_k0 u _ (D' a) fun g hg => hbound a g (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, hg⟩))
  have cone_satisfaction : ∀ u ∈ U, ∀ a, ∀ᶠ q in 𝔘,
      (σ q).size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ' a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ') ≤ (σ q).μ ^ q.2.2.1 ∧
      ((σ q).μ = 1 → (σ q).size u = 1 → (σ q).size (τ' a) ≠ 1 →
        (σ q).size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ' a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ') < 1) := by
    intro u hu a
    have hL := h_log_le u hu a
    unfold valuation_condition_on_derivation at hL
    rw [← h_ratio_in_oval] at hL
    obtain ⟨N, hN⟩ := (hle _).1 hL.1
    refine Filter.Eventually.and ?_ ?_
    · filter_upwards [hN, ev (∅, ∅, N, ∅)] with q h1 h2
      exact h1.trans (pow_le_pow_right₀ (σ q).one_le h2.2.2.1)
    · by_cases h_bool_weight : O.valuation (f (τ' a)) = 1
      · filter_upwards [hunit _ h_bool_weight] with q h hμ _ kernel_nonzero
        exact absurd (h hμ) kernel_nonzero
      · by_cases h_u_le_pow13 : O.valuation (f u) = 1
        · filter_upwards [(hO _).2.1 (hL.2 h_bool_weight h_u_le_pow13) 0] with q h _ _ _
          simpa using h
        · filter_upwards [h_eventually_size_ne_one _ h_u_le_pow13] with q h _ h1
          exact absurd h1 h
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ q in 𝔘, ∀ u ∈ U, ∀ a,
      (σ q).size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ' a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ') ≤ (σ q).μ ^ q.2.2.1 ∧
      ((σ q).μ = 1 → (σ q).size u = 1 → (σ q).size (τ' a) ≠ 1 →
        (σ q).size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ' a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ') < 1) :=
    (Filter.eventually_all_finset U).2 fun u hu => Filter.eventually_all.2 (cone_satisfaction u hu)
  have opaque_X_property_from_group_data : ∀ᶠ q in 𝔘, τ' ∈ frames q := (ev ({τ'}, ∅, 0, ∅)).mono fun q hq =>
    Finset.mem_filter.2 ⟨hq.1 (Finset.mem_singleton_self _), h_wronskian_ne_zero, h_tau_prime⟩
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := (cubic_diophantine_bound_for_helper_fn.and opaque_X_property_from_group_data).exists
  exact ht_result q τ' norm_inv_two_rat_le_one integral_valued_implies_bounded_denominator

end bounded_height_framework.V.main_implication_framework
