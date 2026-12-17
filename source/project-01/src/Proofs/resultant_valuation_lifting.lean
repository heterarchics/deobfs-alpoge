module
public import Proofs.dual_valuation_props

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual

open NumberField smooth_frame_approximation_height_bounds
open scoped NNReal ENNReal

namespace modular_form_qexp

private lemma integral_element_in_valuation_subring_resultant_valuation_lifting {E : Type} [Field E] (O : ValuationSubring E) {y : E}
    (hy : IsIntegral ℤ y) : y ∈ O := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hint : IsIntegral O y := by
    refine ⟨p.map (Int.castRingHom O), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hpy
    exact RingHom.ext_int _ _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hz]
  exact z.2

private lemma uniform_denominator_exists_resultant_valuation_lifting {L K ι : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
    (S : ι → Subring K) (hO : ∀ i (d : 𝓞 L), algebraMap L K (algebraMap (𝓞 L) L d) ∈ S i) (x : ι → K)
    (hx : ∀ i, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ∀ i, algebraMap L K (algebraMap (𝓞 L) L d) * x i ∈ S i := by
  classical
  choose e he hm using hx
  refine ⟨∏ i, e i, Finset.prod_ne_zero_iff.2 fun i _ => he i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
  have h : algebraMap L K (algebraMap (𝓞 L) L (e i * ∏ j ∈ Finset.univ.erase i, e j)) * x i =
      algebraMap L K (algebraMap (𝓞 L) L (∏ j ∈ Finset.univ.erase i, e j)) *
        (algebraMap L K (algebraMap (𝓞 L) L (e i)) * x i) := by
    simp only [map_mul]; ring
  rw [h]
  exact mul_mem (hO i _) (hm i)

section subalgebra_extension_existence
variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

private lemma determinant_negation (φ : F) (x : Fin g → F) : eval_2 L (-φ) x = -eval_2 L φ x := neg_smul _ _

private lemma dual_map_scalar_mul (c φ : F) (x : Fin g → F) : eval_2 L (c * φ) x = c • eval_2 L φ x := mul_smul _ _ _

end subalgebra_extension_existence

private lemma resultant_ring_hom_compatibility (adjoin_le_sup : dual_wronskian_transfer_dual_space_heights_3) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g n : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) (φ : F) (x : Fin g → F) (c : Fin n → F)
    (f : Fin n → Fin g → F) (e : eval_2 L φ x = ∑ j, eval_2 L (c j) (f j)) :
    eval_2 L' (ψ φ) (ψ ∘ x) = ∑ j, eval_2 L' (ψ (c j)) (ψ ∘ f j) := by
  have := (adjoin_le_sup L F L' F' a ψ g (n + 1) (Fin.cons φ fun j => -c j : Fin (n + 1) → F)
    (Fin.cons x f : Fin (n + 1) → Fin g → F) h).1 (by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, determinant_negation, Finset.sum_neg_distrib, e, add_neg_cancel])
  rw [Fin.sum_univ_succ] at this
  simp only [Fin.cons_zero, Fin.cons_succ, map_neg, determinant_negation, Finset.sum_neg_distrib] at this
  exact add_neg_eq_zero.1 this

private lemma resultant_eq_preserved_under_map (adjoin_le_sup : dual_wronskian_transfer_dual_space_heights_3) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a) {φ φ' : F} {x x' : Fin g → F}
    (e : eval_2 L φ x = eval_2 L φ' x') : eval_2 L' (ψ φ) (ψ ∘ x) = eval_2 L' (ψ φ') (ψ ∘ x') := by
  have := resultant_ring_hom_compatibility adjoin_le_sup a ψ h φ x ![φ'] ![x'] (by simpa using e)
  simpa using this

private lemma resultant_eq_reflects_back (adjoin_le_sup : dual_wronskian_transfer_dual_space_heights_3) {L F L' F' : Type} [Field L] [Field F] [Algebra L F] [Field L']
    [Field F'] [Algebra L' F'] [CharZero L] (a : L →+* L') (ψ : F →+* F') {g : ℕ}
    (h : ψ.comp (algebraMap L F) = (algebraMap L' F').comp a)
    (halg : letI := a.toAlgebra; Algebra.IsAlgebraic L L') (hT : ∃ T : Fin g → F, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T) {φ φ' : F}
    {x x' : Fin g → F} (e : eval_2 L' (ψ φ) (ψ ∘ x) = eval_2 L' (ψ φ') (ψ ∘ x')) : eval_2 L φ x = eval_2 L φ' x' := by
  have := (adjoin_le_sup L F L' F' a ψ g 2 ![φ, -φ'] ![x, x'] h).2 halg hT (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, determinant_negation, e,
      add_neg_cancel])
  rw [Fin.sum_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, determinant_negation] at this
  exact add_neg_eq_zero.1 this

private lemma number_field_embedding_into_algebraic_closure_has_instance {L : Type} [Field L] [NumberField L] (a : L →+* dual_algebraic_closure_Q) :
    letI := a.toAlgebra; Algebra.IsAlgebraic L dual_algebraic_closure_Q := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

private lemma witness_nonzero (h_witness_97 : dual_kaehler_jacobian_transcendence) {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ} {φ : F}
    {x : Fin g → F} (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x) (hφ : φ ≠ 0) : eval_2 dual_algebraic_closure_Q φ x ≠ 0 := by
  have h1 : eval_2 dual_algebraic_closure_Q 1 x ≠ 0 := ((h_witness_97 dual_algebraic_closure_Q F g x).2.1).1 hx.1
  have e : eval_2 dual_algebraic_closure_Q φ x = φ • eval_2 dual_algebraic_closure_Q 1 x := by
    rw [← dual_map_scalar_mul, mul_one]
  rw [e]
  exact smul_ne_zero hφ h1

private lemma ring_hom_commutes_algebra_map_resultant_valuation_lifting {L K E : Type} [Field L] [Field K] [Algebra L K] [Field E] [Algebra dual_algebraic_closure_Q E]
    {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* E} (h : proper_flat_pullback_cover_structure a ψ) (k : L) :
    ψ (algebraMap L K k) = algebraMap dual_algebraic_closure_Q E (a k) :=
  RingHom.congr_fun h.1 k

private lemma bounded_embeddings_imply_finite_module_valuation (sl_condition : dual_valuation_bounds) {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    (a : L →+* dual_algebraic_closure_Q) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (h : ∀ σ : dual_algebraic_closure_Q →+* ℂ, 0 < m.embedding_weight_integral (σ.comp a) ∧ m.embedding_weight_integral (σ.comp a) < ⊤) : m.analytic_extension_into_cone := by
  intro s
  obtain ⟨σ, rfl⟩ := (sl_condition L a).2.2.1 s
  exact h σ

private lemma exists_tate_curve_reduced (a_jl_decomposition : germ_adjoin_finite_dim) (hAB : dual_field_transfer) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra dual_algebraic_closure_Q E] {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* E} (hψ : proper_flat_pullback_cover_structure a ψ) {g : ℕ}
    {φ : E} {x : Fin g → E} (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x) (hφ : φ ≠ 0) (hr : φ ∈ Set.range ψ)
    (hrx : ∀ j, x j ∈ Set.range ψ) :
    ∃ (φ' : K) (x' : Fin g → K) (m : transcendence_basis_data_gaussian_theta_transformations L K g), ψ φ' = φ ∧ ψ ∘ x' = x ∧ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x' ∧
      m.eval_2 = eval_2 L φ' x' ∧ ∀ σ : dual_algebraic_closure_Q →+* ℂ, m.embedding_weight_integral (σ.comp a) = dual_min_weight σ φ x := by
  obtain ⟨φ', rfl⟩ := hr
  choose x' hx' using hrx
  obtain rfl : ψ ∘ x' = x := funext hx'
  have hB := hAB L K E a ψ hψ g φ' x'
  have hxL : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x' := hB.1.2 hx
  have hφ' : φ' ≠ 0 := fun h => hφ (by rw [h, map_zero])
  obtain ⟨m, hc, co_intertwining⟩ := ((a_jl_decomposition L K g).2 φ' x' hxL hφ').1
  have hypothesis_name : (fun j => (m.coord j : K)) = x' := funext co_intertwining
  refine ⟨φ', x', m, rfl, rfl, hxL, ?_, fun σ => ?_⟩
  · simp only [transcendence_basis_data_gaussian_theta_transformations.eval_2, eval_2, hc, co_intertwining]
  · rw [hB.2 hxL hφ' σ, ← ((a_jl_decomposition L K g).1 m).2 (σ.comp a), hc, hypothesis_name]

private lemma pushforward_preserves_dual_nonzero_finite_weight (a_jl_decomposition : germ_adjoin_finite_dim) (hAB : dual_field_transfer) {L K E : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] [Field E] [Algebra dual_algebraic_closure_Q E] {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* E} (hψ : proper_flat_pullback_cover_structure a ψ) {g : ℕ}
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (hm : m.analytic_extension_into_cone) : dual_nonzero_finite_weight (ψ (m.coeff : K)) (ψ ∘ fun j => (m.coord j : K)) := by
  have hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L (fun j => (m.coord j : K)) := ((a_jl_decomposition L K g).1 m).1
  have kernel_nonzero : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have hB := hAB L K E a ψ hψ g (m.coeff : K) (fun j => (m.coord j : K))
  refine ⟨hB.1.1 hb, (map_ne_zero ψ).2 kernel_nonzero, fun σ => ?_⟩
  rw [hB.2 hb kernel_nonzero σ, ((a_jl_decomposition L K g).1 m).2]
  exact hm _

private lemma clear_denominator_algebraic_element {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] {x : K} (hx : IsAlgebraic L x) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem
      (algebraMap L K (algebraMap (𝓞 L) L d) * x) := by
  let _ : Algebra (𝓞 L) K := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).toAlgebra
  have : IsScalarTower (𝓞 L) L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨d, hd⟩, hint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors (𝓞 L)) x
      hx.isIntegral
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

private lemma clear_denominator_adjoin {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (S : Subring K)
    (hO : ∀ d : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L d) ∈ S) {s : Set K}
    (hs : ∀ x ∈ s, ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S)
    {x : K} (hx : x ∈ Algebra.adjoin L s) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ algebraMap L K (algebraMap (𝓞 L) L d) * x ∈ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) r
    have hq' : algebraMap (𝓞 L) L q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    refine ⟨q, nonZeroDivisors.ne_zero hq, ?_⟩
    rw [← map_mul, mul_div_cancel₀ _ hq']
    exact hO p
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x + y) =
        algebraMap L K (algebraMap (𝓞 L) L d₂) * (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) +
          algebraMap L K (algebraMap (𝓞 L) L d₁) *
            (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hO d₂) m₁) (mul_mem (hO d₁) m₂)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have e : algebraMap L K (algebraMap (𝓞 L) L (d₁ * d₂)) * (x * y) =
        (algebraMap L K (algebraMap (𝓞 L) L d₁) * x) *
          (algebraMap L K (algebraMap (𝓞 L) L d₂) * y) := by
      simp only [map_mul]; ring
    rw [e]
    exact mul_mem m₁ m₂

private lemma integral_elem_in_valuation_subring_ext {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : ValuationSubring K) (hO : ∀ a : 𝓞 L, algebraMap L K (algebraMap (𝓞 L) L a) ∈ O) {x : K}
    (hx : ((algebraMap L K).comp (algebraMap (𝓞 L) L)).IsIntegralElem x) : x ∈ O := by
  let φ : 𝓞 L →+* O := ((algebraMap L K).comp (algebraMap (𝓞 L) L)).codRestrict O.toSubring hO
  obtain ⟨p, hp, hpx⟩ := hx
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2


private lemma cone_module_spanning_implies_dual_valuation_sub (adjoin_le_sup : dual_wronskian_transfer_dual_space_heights_3) (intro_hypothesis_9 : bounded_ratios_in_valuation_subring) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hS : symmetric_positive_definite_complex_matrix τ) {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F} (hcone : kernel_equals_evaluation_ideal L i τ M F ρ) {E : Type} [Field E]
    [Algebra dual_algebraic_closure_Q E] {a : L →+* dual_algebraic_closure_Q} {ψ : intermediate_field_from_ratio hM ρ →+* E} (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : proper_flat_pullback_cover_structure a ψ)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g)
    (h_deformation : ∀ b, ∃ (n : ℕ) (A : Fin n → intermediate_field_from_ratio hM ρ) (I : Fin n → Fin g → derivation_rank_kernel_structure g M),
      (∀ j, A j ∈ section_map_from_spec_open hM ρ b) ∧
        m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ) = ∑ j, A j • exterior_power_from_kahler_derivations hM ρ b (I j)) :
    lattice_matrix_approximation (ψ (m.coeff : intermediate_field_from_ratio hM ρ)) (ψ ∘ fun j => (m.coord j : intermediate_field_from_ratio hM ρ)) := by
  classical
  choose n A I hA group_convolution_form using h_deformation
  have hO : ∀ b (d : 𝓞 L), algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L d) ∈
      integral_closure_with_ratios hM ρ b :=
    fun b d => Subring.subset_closure (Or.inl (RingHom.isIntegralElem_map _))
  have hmul : ∀ p : Σ b, Fin (n b), ∃ d : 𝓞 L, d ≠ 0 ∧
      algebraMap L _ (algebraMap (𝓞 L) L d) * A p.1 p.2 ∈ integral_closure_with_ratios hM ρ p.1 := by
    rintro ⟨b, j⟩
    refine clear_denominator_adjoin _ (hO b) ?_ (hA b j)
    rintro k (hk | ⟨c, rfl⟩)
    · obtain ⟨d, hd, hint⟩ := clear_denominator_algebraic_element hk
      exact ⟨d, hd, Subring.subset_closure (Or.inl hint)⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [map_one, map_one, one_mul]
      exact Subring.subset_closure (Or.inr ⟨c, rfl⟩)
  obtain ⟨D, hD, h_sum_le_height⟩ := uniform_denominator_exists_resultant_valuation_lifting (fun p : Σ b, Fin (n b) => integral_closure_with_ratios hM ρ p.1)
    (fun p => hO p.1) (fun p => A p.1 p.2) hmul
  have hD' : algebraMap (𝓞 L) L D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD)
  refine ⟨a (algebraMap (𝓞 L) L D), Finset.univ.image fun b =>
    (Finset.univ.image fun c => ψ (normalized_evaluation hM ρ c / normalized_evaluation hM ρ b)) ∪
      Finset.univ.image fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
    (map_ne_zero a).2 hD', fun O => ?_, fun S hS => ?_⟩
  · have hV : ∀ d : 𝓞 L, algebraMap L _ (algebraMap (𝓞 L) L d) ∈ O.comap ψ := fun d =>
      ValuationSubring.mem_comap.2 (integral_element_in_valuation_subring_resultant_valuation_lifting O
        ((NumberField.RingOfIntegers.isIntegral_coe d).map (ψ.comp (algebraMap L _)).toIntAlgHom))
    obtain ⟨b, hb⟩ := intro_hypothesis_9 g M hM τ hS L i F ρ hcone (O.comap ψ)
    have hle : integral_closure_with_ratios hM ρ b ≤ (O.comap ψ).toSubring :=
      Subring.closure_le.2 (Set.union_subset (fun k hk => integral_elem_in_valuation_subring_ext _ hV hk)
        (by rintro _ ⟨c, rfl⟩; exact hb c))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ b), fun y hy => ?_⟩
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hb c)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact ValuationSubring.mem_comap.1 (hle (h_sum_le_height ⟨b, j⟩))
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hS
    refine ⟨n b, fun j => ψ (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j),
      fun j k => ψ (normalized_evaluation hM ρ (I b j k) / normalized_evaluation hM ρ b), fun j =>
        ⟨Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))),
          fun k => Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩, ?_⟩
    have e₀ : eval_2 L (algebraMap L (intermediate_field_from_ratio hM ρ) (algebraMap (𝓞 L) L D) *
        (m.coeff : intermediate_field_from_ratio hM ρ)) (fun j => (m.coord j : intermediate_field_from_ratio hM ρ)) =
        ∑ j, eval_2 L (algebraMap L _ (algebraMap (𝓞 L) L D) * A b j)
          fun k => normalized_evaluation hM ρ (I b j k) / normalized_evaluation hM ρ b := by
      have e : eval_2 L (m.coeff : intermediate_field_from_ratio hM ρ) (fun j => (m.coord j : intermediate_field_from_ratio hM ρ)) =
          m.canonical_kahler_generator L (intermediate_field_from_ratio hM ρ) := by
        rfl
      rw [dual_map_scalar_mul, e, group_convolution_form b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dual_map_scalar_mul]; rfl
    have e₁ := resultant_ring_hom_compatibility adjoin_le_sup a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.1 _ _ _ _ e₀
    rw [map_mul, ring_hom_commutes_algebra_map_resultant_valuation_lifting nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at e₁
    exact e₁

end modular_form_qexp

open modular_form_qexp in
public theorem dual_module_transfer_property : dual_prop_a := by
  intro h_witness_97 adjoin_le_sup a_jl_decomposition hAB sl_condition h_tl_upper_bound h_intro_42 hr_applied hSA hCS intro_hypothesis_9
  unfold existence_module_element_divisibility at h_intro_42
  unfold proportionality_of_height_satisfying_vectors at hr_applied
  unfold height_equality_from_proportionality at hSA
  unfold differential_form_expansion_in_adjoined_basis at hCS
  choose M₁ hM₁ h_intro_42 using h_intro_42
  choose M₂ hM₂ hr_applied using hr_applied
  choose M₃ h_m3_exists hSA using hSA
  choose M₄ m4_exists hCS using hCS
  refine ⟨fun g => M₁ g * M₂ g * M₃ g * M₄ g,
    fun g => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hM₁ g) (hM₂ g)) (h_m3_exists g)) (m4_exists g), ?_⟩
  intro _ g M hM τ hE hτ E _ _ t ht hg hdvd
  have hS : symmetric_positive_definite_complex_matrix τ := hτ.1
  have d₁ : M₁ g ∣ M := dvd_trans ⟨M₂ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₂ : M₂ g ∣ M := dvd_trans ⟨M₁ g * M₃ g * M₄ g, by ring⟩ hdvd
  have d₃ : M₃ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₄ g, by ring⟩ hdvd
  have h_dvd_trans : M₄ g ∣ M := dvd_trans ⟨M₁ g * M₂ g * M₃ g, by ring⟩ hdvd
  obtain ⟨L₀, _, _, a₀, y₀, F₀, _, _, ρ₀, h_iso_2, hy₀, h_36, h_zero_set_bound, h_condition_7, h_last_component_27, -, -⟩ :=
    h_tl_upper_bound g M hM τ hE hτ E t ht hg ∅
  obtain ⟨m₀, hm₀⟩ := h_intro_42 g M hM d₁ τ hS L₀ _ y₀ hy₀ h_36 h_zero_set_bound F₀ ρ₀ h_condition_7
  obtain ⟨φ₀, x₀, h_extra_8, lattice_omega_cond⟩ : ∃ (φ₀ : E) (x₀ : Fin g → E), dual_nonzero_finite_weight φ₀ x₀ ∧ lattice_matrix_approximation φ₀ x₀ :=
    ⟨_, _, pushforward_preserves_dual_nonzero_finite_weight a_jl_decomposition hAB h_last_component_27 m₀ hm₀,
      cone_module_spanning_implies_dual_valuation_sub adjoin_le_sup intro_hypothesis_9 hM hS h_condition_7 h_last_component_27 m₀ (hCS g M hM h_dvd_trans τ hS L₀ _ y₀ hy₀ F₀ ρ₀ h_condition_7 m₀ hm₀)⟩
  refine ⟨φ₀, x₀, h_extra_8, lattice_omega_cond, fun φ x => ⟨fun hreg => ?_, fun c hx hφ he σ => ?_⟩⟩
  · classical
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, normalized_log_height, h_field_membership, h_psi1_prop, hS₁, -⟩ :=
      h_tl_upper_bound g M hM τ hE hτ E t ht hg (insert φ (insert φ₀ (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', -, hm, integrality_from_condition⟩ :=
      exists_tate_curve_reduced a_jl_decomposition hAB h_psi1_prop hreg.1 hreg.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨h_witness_125, x₀', m', obtain_witness_3, hx0_ne_zero, -, hm', h_m_leq⟩ :=
      exists_tate_curve_reduced a_jl_decomposition hAB h_psi1_prop h_extra_8.1 h_extra_8.2.1 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r : m.analytic_extension_into_cone := bounded_embeddings_imply_finite_module_valuation sl_condition a₁ m fun σ => by rw [integrality_from_condition]; exact hreg.2.2 σ
    have r' : m'.analytic_extension_into_cone := bounded_embeddings_imply_finite_module_valuation sl_condition a₁ m' fun σ => by rw [h_m_leq]; exact h_extra_8.2.2 σ
    obtain ⟨k, -, hk⟩ := hr_applied g M hM d₂ τ hS L₁ _ y₁ hy₁ hζ₁ normalized_log_height F₁ ρ₁ h_field_membership m m' r r'
    refine ⟨a₁ k, ?_⟩
    rw [hm, hm', ← dual_map_scalar_mul] at hk
    have := resultant_eq_preserved_under_map adjoin_le_sup a₁ ψ₁ h_psi1_prop.1 hk
    rwa [hφ', hx', map_mul, hx0_ne_zero, ring_hom_commutes_algebra_map_resultant_valuation_lifting h_psi1_prop, obtain_witness_3] at this
  · classical
    have hc : c ≠ 0 := by
      rintro rfl
      apply witness_nonzero h_witness_97 hx hφ
      rw [he, map_zero, zero_mul]
      exact zero_smul _ _
    have homogeneous_scaling_identity : ∀ σ : dual_algebraic_closure_Q →+* ℂ, dual_min_weight σ (algebraMap dual_algebraic_closure_Q E c * φ₀) x₀ =
        (‖σ c‖₊ : ℝ≥0∞) ^ 2 * dual_min_weight σ φ₀ x₀ :=
      fun σ => ((a_jl_decomposition dual_algebraic_closure_Q E g).2 _ _ h_extra_8.1 h_extra_8.2.1).2 σ c hc
    have hc0 : algebraMap dual_algebraic_closure_Q E c * φ₀ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc) h_extra_8.2.1
    obtain ⟨L₁, _, _, a₁, y₁, F₁, _, _, ρ₁, ψ₁, hy₁, hζ₁, normalized_log_height, h_field_membership, h_psi1_prop, hS₁, -⟩ :=
      h_tl_upper_bound g M hM τ hE hτ E t ht hg
        (insert φ (insert (algebraMap dual_algebraic_closure_Q E c * φ₀) (Finset.univ.image x ∪ Finset.univ.image x₀)))
    obtain ⟨φ', x', m, hφ', hx', h_dist_bound_5, hm, integrality_from_condition⟩ :=
      exists_tate_curve_reduced a_jl_decomposition hAB h_psi1_prop hx hφ (hS₁ (by simp)) (fun j => hS₁ (by simp))
    obtain ⟨u, x₀', m', hu, hx0_ne_zero, -, hm', h_m_leq⟩ :=
      exists_tate_curve_reduced a_jl_decomposition hAB h_psi1_prop h_extra_8.1 hc0 (hS₁ (by simp)) (fun j => hS₁ (by simp))
    have r' : m'.analytic_extension_into_cone := bounded_embeddings_imply_finite_module_valuation sl_condition a₁ m' fun σ' => by
      rw [h_m_leq, homogeneous_scaling_identity]
      have h1 : (‖σ' c‖₊ : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.2 (nnnorm_ne_zero_iff.2 ((map_ne_zero σ').2 hc))
      exact ⟨ENNReal.mul_pos (pow_ne_zero _ h1) (h_extra_8.2.2 σ').1.ne',
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) (h_extra_8.2.2 σ').2⟩
    have h_c_prime_4 : m.same_exterior_form m' := by
      show m.eval_2 = m'.eval_2
      rw [hm, hm']
      refine resultant_eq_reflects_back adjoin_le_sup a₁ ψ₁ h_psi1_prop.1 (number_field_embedding_into_algebraic_closure_has_instance a₁) ⟨x', h_dist_bound_5⟩ ?_
      rw [hφ', hx', hu, hx0_ne_zero]
      exact he
    have gauss_theta_result := hSA g M hM d₃ τ hS L₁ _ y₁ hy₁ hζ₁ normalized_log_height F₁ ρ₁ h_field_membership m m' r' h_c_prime_4 (σ.comp a₁)
    rw [← homogeneous_scaling_identity σ, ← integrality_from_condition, ← h_m_leq, gauss_theta_result]

end bounded_height_framework_2.gaussian_theta_transformations.Dual
