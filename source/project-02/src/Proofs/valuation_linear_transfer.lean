import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation
open scoped NNReal Classical Matrix

namespace linear_map_valuation_transfer

section Transport

variable {L Ω V₁ V₂ : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]

theorem injective_linear_map_span_lift {E : V₁ →ₗ[Ω] V₂} (hE : Function.Injective E) {U : Submodule Ω V₁} {r : ℕ}
    {f : Fin r → V₂} (hf : Submodule.span Ω (Set.range f) = U.map E) :
    ∃ g : Fin r → V₁, Submodule.span Ω (Set.range g) = U ∧ ∀ i, E (g i) = f i := by
  have hmem : ∀ i, ∃ u ∈ U, E u = f i := fun i =>
    (Submodule.mem_map).1 (hf ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose g _ hg using hmem
  refine ⟨g, Submodule.map_injective_of_injective hE ?_, hg⟩
  rw [Submodule.map_span, ← Set.range_comp, show (E ∘ g) = f from funext hg, hf]

theorem valuation_preserved_under_linear_map {b : Valuation Ω ℝ≥0} {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hν : ∀ v, ν₁ v = ν₂ (E v)) {r : ℕ} {g : Fin r → V₁} {f : Fin r → V₂} (hg : ∀ i, E (g i) = f i)
    (h : orthogonal_basis b ν₂ f) : orthogonal_basis b ν₁ g := by
  intro a
  rw [hν, map_sum]
  simp only [map_smul, hg]
  exact h a

theorem valuation_submodule_transfer_linear_map_valuation_transfer {ν₁ : ring_hom_data L t → V₁ → ℝ≥0} {ν₂ : ring_hom_data L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    (h : admissible_norm ν₂ (U.map E)) : admissible_norm ν₁ U := by
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, f, hs, hon⟩ := h.1 b
    obtain ⟨g, hgs, hg⟩ := injective_linear_map_span_lift hE hs
    exact ⟨r, g, hgs, valuation_preserved_under_linear_map (hν b) hg hon⟩
  · obtain ⟨N, r, f, hs, log_height_rational_bound, a, ha, implies_hecke_eigenvec_and_sl2_triple_3⟩ := h.2
    obtain ⟨g, hgs, hg⟩ := injective_linear_map_span_lift hE hs
    refine ⟨N, r, g, hgs, ?_, a, ha, fun b hb => valuation_preserved_under_linear_map (hν b) hg (implies_hecke_eigenvec_and_sl2_triple_3 b hb)⟩
    intro γ b b' hm c
    rw [hν, hν, map_sum, map_sum]
    simp only [map_smul, hg]
    exact log_height_rational_bound γ b b' hm c

theorem valuation_sum_invariance_under_embedding {ν₁ : V₁ → ℝ≥0} {ν₂ : V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂} (hν : ∀ v, ν₁ v = ν₂ (E v))
    {r : ℕ} (g : Fin r → V₁) : atom_2 Ω ν₁ g = atom_2 Ω ν₂ (E ∘ g) := by
  unfold atom_2
  congr 1
  funext m
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hν, map_sum]
  simp only [map_smul, Function.comp_apply]

theorem valuation_dim_invariance_under_embedding (d₁ : height_function_structure_reduced_basis_valuation L t V₁ V₁ V₁) (d₂ : height_function_structure_reduced_basis_valuation L t V₂ V₂ V₂)
    {ν₁ : ring_hom_data L t → V₁ → ℝ≥0} {ν₂ : ring_hom_data L t → V₂ → ℝ≥0} {E : V₁ →ₗ[Ω] V₂}
    (hE : Function.Injective E) (hν : ∀ b v, ν₁ b v = ν₂ b (E v)) {U : Submodule Ω V₁}
    [FiniteDimensional Ω U] (h₁ : admissible_norm ν₁ U) (h₂ : admissible_norm ν₂ (U.map E)) : volume_of_submodule ν₁ U = volume_of_submodule ν₂ (U.map E) := by
  obtain ⟨hli, homogeneous_submodule_as_span⟩ := basis_linear_independent_and_spans U
  have has_rational_expansion_2 : Submodule.span Ω (Set.range (E ∘ lift_to_extended_index U)) = U.map E := by
    rw [Set.range_comp, ← Submodule.map_span, homogeneous_submodule_as_span]
  have linear_indep_comp : LinearIndependent Ω (E ∘ lift_to_extended_index U) := hli.map' E (LinearMap.ker_eq_bot.2 hE)
  have a₁ := (d₁.basis ν₁ _ (lift_to_extended_index U) (by rw [homogeneous_submodule_as_span]; exact h₁) hli).2.1
  have a₂ := (d₂.basis ν₂ _ (E ∘ lift_to_extended_index U) (by rw [has_rational_expansion_2]; exact h₂) linear_indep_comp).2.1
  rw [homogeneous_submodule_as_span] at a₁
  rw [has_rational_expansion_2] at a₂
  rw [a₁, a₂]
  congr 1
  funext b
  rw [valuation_sum_invariance_under_embedding (hν b)]

end Transport

section represents

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {m : ℕ}

variable (Ω) in
def bounded_hull (e : Fin m → V) : (Fin m → Ω) →ₗ[Ω] V where
  toFun w := ∑ i, w i • e i
  map_add' w w' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, smul_smul]

theorem linear_combination_map_apply_linear_map_valuation_transfer (e : Fin m → V) (w : Fin m → Ω) : bounded_hull Ω e w = ∑ i, w i • e i := rfl

theorem linear_independent_implies_injective_of_linear_map {e : Fin m → V} (he : LinearIndependent Ω e) : Function.Injective (bounded_hull Ω e) := by
  intro w w' h
  have h0 := Fintype.linearIndependent_iff.1 he (w - w') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  funext i
  exact sub_eq_zero.1 (h0 i)

theorem map_is_span (e : Fin m → V) : (⊤ : Submodule Ω (Fin m → Ω)).map (bounded_hull Ω e) = .span Ω (Set.range e) := by
  ext x
  simp [Submodule.mem_span_range_iff_exists_fun, linear_combination_map_apply_linear_map_valuation_transfer]

theorem local_global_approximation (i : Fin m) : (1 : Matrix (Fin m) (Fin m) Ω) i = Pi.single i 1 := by
  funext j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

theorem linear_map_identity_column_gives_basis_vector (e : Fin m → V) (i : Fin m) : bounded_hull Ω e ((1 : Matrix (Fin m) (Fin m) Ω) i) = e i := by
  rw [local_global_approximation, linear_combination_map_apply_linear_map_valuation_transfer, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem map_span_of_identity_columns_eq_span_of_image (e : Fin m → V) (S : Set (Fin m)) :
    (Submodule.span Ω ((1 : Matrix (Fin m) (Fin m) Ω) '' S)).map (bounded_hull Ω e) = .span Ω (e '' S) := by
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj, (linear_map_identity_column_gives_basis_vector e j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, linear_map_identity_column_gives_basis_vector e j⟩

end represents


section Line

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem norm_bot_eq_zero (extended_model : integral_valuation_structure L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : ring_hom_data L t → V → ℝ≥0) :
    volume_of_submodule ν (⊥ : Submodule Ω V) = 0 := by
  have frame_derivative_formula : (fun b => neg_log (atom_2 Ω (ν b) (lift_to_extended_index (⊥ : Submodule Ω V)))) = (0 : ring_hom_data L t → ℝ) := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
    simp [atom_2, neg_log]
  unfold volume_of_submodule
  rw [frame_derivative_formula]
  exact extended_model.integral_axioms_2.zero_2

variable (L t) in
def singleton_norm (b : ring_hom_data L t) (w : Fin 1 → Ω) : ℝ≥0 := b.1 (w 0)

theorem singleton_norm_satisfies_property (b : ring_hom_data L t) : orthogonal_basis b.1 (singleton_norm L t b) (fun _ : Fin 1 => (1 : Fin 1 → Ω)) := by
  intro a
  simp [singleton_norm, Finset.univ_unique]

theorem span_of_constant_one_is_top : Submodule.span Ω (Set.range fun _ : Fin 1 => (1 : Fin 1 → Ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  have hw : w = w 0 • (1 : Fin 1 → Ω) := by
    funext i
    fin_cases i
    simp
  rw [hw]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem singleton_norm_is_bounded_on_top : admissible_norm (singleton_norm L t) (⊤ : Submodule Ω (Fin 1 → Ω)) := by
  refine ⟨fun b => ⟨1, _, span_of_constant_one_is_top, singleton_norm_satisfies_property b⟩, finite_intermediate_fields.app_bot, 1, _, span_of_constant_one_is_top, ?_, 1, one_ne_zero,
    fun b _ => singleton_norm_satisfies_property b⟩
  intro γ b b' hm a
  simp only [singleton_norm, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact hm _

theorem singleton_norm_of_top_is_zero (k : main_prop_structure) (hB : transcendental_extension_setup L t) : volume_of_submodule (singleton_norm L t) (⊤ : Submodule Ω (Fin 1 → Ω)) = 0 := by
  have d := k.combined_axioms.degree L Ω t hB (Fin 1 → Ω) (Fin 1 → Ω) (Fin 1 → Ω)
  have h := (d.line (singleton_norm L t) ⊤ 1 singleton_norm_is_bounded_on_top Submodule.mem_top one_ne_zero).2
  have hs : (Ω ∙ (1 : Fin 1 → Ω)) = ⊤ := by
    rw [← span_of_constant_one_is_top, Set.range_const]
  rw [hs] at h
  rw [h]
  unfold norm_of_vector
  simp only [singleton_norm, Pi.one_apply, map_one, valuation_one_eq_zero_reduced_basis_valuation]
  exact (k.combined_axioms.mean L Ω t hB).integral_axioms_2.zero_2

theorem valuation_of_identity_column_is_zero (k : main_prop_structure) (hB : transcendental_extension_setup L t) (i : Fin 1) :
    borel_step (Ω := Ω) (singleton_norm L t) (1 : Matrix (Fin 1) (Fin 1) Ω) i = 0 := by
  have h1 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j ≤ i}) = ⊤ := by
    rw [eq_top_iff, ← span_of_constant_one_is_top]
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    refine ⟨0, show (0 : Fin 1) ≤ i from (Subsingleton.elim _ _).le, ?_⟩
    funext x
    rw [Subsingleton.elim x 0]
    exact Matrix.one_apply_eq (0 : Fin 1)
  have h2 : Submodule.span Ω ((1 : Matrix (Fin 1) (Fin 1) Ω) '' {j | j < i}) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨j, hj, -⟩
    exact absurd (show j < i from hj) (by simp [Subsingleton.elim j i])
  unfold borel_step
  rw [h1, h2, singleton_norm_of_top_is_zero k hB, norm_bot_eq_zero (k.combined_axioms.mean L Ω t hB)]
  ring

end Line

end linear_map_valuation_transfer

open linear_map_valuation_transfer in
theorem extended_scheme_structure_implies_opaque_property : implication_e_f_i_j := by
  intro k hSub h_sub_3 prop_f_to_i L Ω _ _ _ t hB r ν hν s Ξ κ ε hκ nonvanishing_log_representation hε
  have extended_model : integral_valuation_structure L t := k.combined_axioms.mean L Ω t hB
  have coeff_derivative_map := k.combined_axioms.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  have multi_convolution_from_vector := k.combined_axioms.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hμ := (coeff_derivative_map.derivation_quotient_well_defined_derivation_quotient_extension ν Ξ.mulVecLin ⊤ hν).1
  have hk := hSub L Ω t hB r ν hν s Ξ
  have transition_matrix_existence : 0 ≤ step_mean (lift_scale_factor ν Ξ) := by
    have h := hk ⊥ bot_le
    rwa [norm_bot_eq_zero extended_model] at h
  have hle : ∀ b v, derivation_quotient_rule_derivation_quotient_extension (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) ≤ ν b v := fun b v =>
    csInf_le (OrderBot.bddBelow _) ⟨v, Submodule.mem_top, Matrix.mulVecLin_apply Ξ v, rfl⟩
  have hfac : ∀ a a', Ξ *ᵥ a = Ξ *ᵥ a' → κ ⬝ᵥ a = κ ⬝ᵥ a' := fun a a' h =>
    sub_eq_zero.1 (by rw [← dotProduct_sub]; exact hκ _ (by rw [Matrix.mulVec_sub, h, sub_self]))
  obtain ⟨n', e, hli, homogeneous_submodule_as_span, hsum⟩ := h_sub_3 L Ω t hB (Fin s → Ω) (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) Ξ.mulVecLin ⊤)
    ((⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin) (step_mean (lift_scale_factor ν Ξ)) (ε / 2) hμ hk (half_pos hε)
  rcases n' with _ | n
  ·
    have hz : ∀ v, Ξ *ᵥ v = 0 := fun v => by
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := ⟨v, trivial, rfl⟩
      rw [← homogeneous_submodule_as_span, Set.range_eq_empty, Submodule.span_empty] at h
      exact (Submodule.mem_bot Ω).1 h
    have h_nonneg_expression : κ = 0 := funext fun i => by
      have h := hκ (Pi.single i 1) (hz _)
      rwa [dotProduct_single, mul_one] at h
    refine ⟨0, 0, 0, singleton_norm L t, singleton_norm_is_bounded_on_top, fun b v => ?_, by rw [h_nonneg_expression, Matrix.vecMul_zero],
      ⟨{0}, fun b => ⟨0, by simp, fun v _ => by simp⟩⟩, fun i => (valuation_of_identity_column_is_zero k hB i).ge, ?_⟩
    · rw [Matrix.zero_mulVec]
      simp [singleton_norm]
    · rw [singleton_norm_of_top_is_zero k hB]
      linarith
  ·
    have h_eisenstein_data := linear_independent_implies_injective_of_linear_map hli
    have hrange : (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (bounded_hull Ω e) =
        (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
      rw [map_is_span, homogeneous_submodule_as_span]
    obtain ⟨nu_prime, h_first_obtained⟩ : ∃ nu_prime : ring_hom_data L t → (Fin (n + 1) → Ω) → ℝ≥0,
        ∀ b w, nu_prime b w = derivation_quotient_rule_derivation_quotient_extension (ν b) Ξ.mulVecLin ⊤ (bounded_hull Ω e w) := ⟨_, fun _ _ => rfl⟩
    have hA : admissible_norm nu_prime ⊤ := valuation_submodule_transfer_linear_map_valuation_transfer h_eisenstein_data h_first_obtained (by rw [hrange]; exact hμ)
    obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (bounded_hull Ω e) (LinearMap.ker_eq_bot.2 h_eisenstein_data)
    obtain ⟨π, hπ⟩ : ∃ π : Matrix (Fin (n + 1)) (Fin r) Ω, ∀ v, bounded_hull Ω e (π *ᵥ v) = Ξ *ᵥ v := by
      refine ⟨LinearMap.toMatrix' (P ∘ₗ Ξ.mulVecLin), fun v => ?_⟩
      have h : Ξ *ᵥ v ∈ (⊤ : Submodule Ω (Fin (n + 1) → Ω)).map (bounded_hull Ω e) := by
        rw [hrange]
        exact ⟨v, trivial, rfl⟩
      obtain ⟨w, -, hw⟩ := h
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, Matrix.mulVecLin_apply, ← hw,
        ← LinearMap.comp_apply P (bounded_hull Ω e), hP, LinearMap.id_apply]
    have hpre : ∀ j, ∃ u, Ξ *ᵥ u = e j := fun j => by
      have h : e j ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := homogeneous_submodule_as_span ▸ Submodule.subset_span ⟨j, rfl⟩
      obtain ⟨u, -, hu⟩ := h
      exact ⟨u, hu⟩
    choose u hu using hpre
    obtain ⟨type_var, h_exists_omega⟩ : ∃ type_var : Fin (n + 1) → Ω, ∀ j, type_var j = κ ⬝ᵥ u j := ⟨_, fun _ => rfl⟩
    have h_multiset_product : ∀ w, Ξ *ᵥ (∑ j, w j • u j) = bounded_hull Ω e w := fun w => by
      rw [← Matrix.mulVecLin_apply, map_sum, linear_combination_map_apply_linear_map_valuation_transfer]
      simp only [map_smul, Matrix.mulVecLin_apply, hu]
    have psi_single_dot_v_eq_psi_v : ∀ w, κ ⬝ᵥ (∑ j, w j • u j) = type_var ⬝ᵥ w := fun w => by
      simp only [dotProduct, h_exists_omega, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have v_le_bound_expr : ∀ w a, bounded_hull Ω e w = Ξ *ᵥ a → type_var ⬝ᵥ w = κ ⬝ᵥ a := fun w a h => by
      rw [← psi_single_dot_v_eq_psi_v]
      exact hfac _ _ (by rw [h_multiset_product, h])
    have finite_approx_exists : finite_approximation_set_exists nu_prime type_var := by
      obtain ⟨Z, morphism_evaluation_at_points⟩ := nonvanishing_log_representation
      refine ⟨Z, fun b => ?_⟩
      obtain ⟨c, hc, h_s_c_ne_zero⟩ := morphism_evaluation_at_points b
      refine ⟨c, hc, fun w hw => ?_⟩
      have hmem : bounded_hull Ω e w ∈ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin := by
        rw [← hrange]
        exact ⟨w, trivial, rfl⟩
      obtain ⟨a, -, ha, hna⟩ :=
        ((k.combined_axioms.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).valuation_preserved_2 (ν b) Ξ.mulVecLin ⊤ (hν.1 b)).2 _ hmem
      rw [v_le_bound_expr w a (by rw [← ha, Matrix.mulVecLin_apply])]
      exact h_s_c_ne_zero a (by rw [hna, ← h_first_obtained]; exact hw)
    have diagonal_twist := k.combined_axioms.degree L Ω t hB (Fin (n + 1) → Ω) (Fin (n + 1) → Ω) (Fin (n + 1) → Ω)
    have reduce_polynomial_identity_to_S : ∀ i, borel_step (Ω := Ω) nu_prime (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i =
        borel_step (Ω := Ω) (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) Ξ.mulVecLin ⊤) e i := fun i => by
      have hS : ∀ S : Set (Fin (n + 1)),
          volume_of_submodule nu_prime (Submodule.span Ω ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) '' S)) =
            volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) Ξ.mulVecLin ⊤) (Submodule.span Ω (e '' S)) := fun S => by
        rw [← map_span_of_identity_columns_eq_span_of_image (Ω := Ω) e S]
        exact valuation_dim_invariance_under_embedding diagonal_twist multi_convolution_from_vector h_eisenstein_data h_first_obtained (diagonal_twist.sub _ _ _ hA le_top)
          (multi_convolution_from_vector.sub _ _ _ hμ (by rw [← hrange]; exact Submodule.map_mono le_top))
      unfold borel_step
      rw [hS, hS]
    obtain ⟨ν', hν', hle', imaginary_part_lower, hst', h_block_sign_eq⟩ := prop_f_to_i L Ω t hB (n + 1) nu_prime hA type_var (ε / 2) finite_approx_exists (half_pos hε)
    refine ⟨n, π, type_var, ν', hν', fun b v => ?_, ?_, imaginary_part_lower, hst', ?_⟩
    · calc ν' b (π *ᵥ v) ≤ nu_prime b (π *ᵥ v) := hle' b _
        _ = derivation_quotient_rule_derivation_quotient_extension (ν b) Ξ.mulVecLin ⊤ (Ξ *ᵥ v) := by rw [h_first_obtained, hπ]
        _ ≤ ν b v := hle b v
    · funext i
      have h := v_le_bound_expr (π *ᵥ Pi.single i 1) (Pi.single i 1) (hπ _)
      rwa [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at h
    · simp only [reduce_polynomial_identity_to_S] at h_block_sign_eq
      linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
