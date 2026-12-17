module
public import Proofs.minpoly_height_transfer
public import Proofs.fast_growing_iterate_bounds
public import Proofs.valuation_derivation_extension
public import Proofs.growth_function_iterate_bound
public import Proofs.algebraic_independence_transfer_2
public import Proofs.linear_independence_rank_2
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family.integral_dependence_transfer
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

theorem aeval_ring_hom_commute_integral_dependence_transfer {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem integral_condition_ring_hom_map {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_ring_hom_commute_integral_dependence_transfer, he, map_zero]

theorem approximation_reflected_by_injective_hom {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : bounded_dependence_with_constant g (fun i => f (y i)) (f x)) : bounded_dependence_with_constant g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_ring_hom_commute_integral_dependence_transfer] at he
  rw [he, map_zero]

theorem integral_dep_along_injective_index_map {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : bounded_dependence_with_constant g y' x) :
    bounded_dependence_with_constant g y x := by
  obtain ⟨H, hH, hb, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle.valuation_derivation_height_inequality.rename_height (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact homogeneous_form_eval_diophantine_approximation_main_2

theorem element_x {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : bounded_dependence_with_constant 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, polynomial_l1_norm_height.add_height_succ (polynomial_l1_norm_height.X_var _)
    (polynomial_l1_norm_height.neg_height (polynomial_l1_norm_height.X_var _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem succ_at_one {τ K : Type} [CommRing K] (y : τ → K) : bounded_dependence_with_constant 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, polynomial_l1_norm_height.add_height_succ (polynomial_l1_norm_height.X_var _)
    (polynomial_l1_norm_height.int_coeff_bounded (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem tau_nonzero_when_discriminant_nonzero {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : wronskian_determinant_diophantine_approximation_framework_2_2 d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem integral_dep_solution_with_growth_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h_extra_21 : size_bound_class.inverse_and_integer_relation_preservation G) (hR : size_bound_class.number_field_p_adic_transfer G) (E : alg_indep_data_algebraic_independence_bounding)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, bounded_dependence_with_constant g E.y (A m j)) (hb : ∀ m, bounded_dependence_with_constant g E.y (b m))
    (h_solution_exists : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, bounded_dependence_with_constant (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := h_solution_exists
  obtain ⟨r, f, e, det_bound_divisibility, h_deformation⟩ := size_bound_class.cramer_rule_determinant.exists_nonsingular_sigma A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' degree_le_x
    by_contra kernel_nonzero
    exact det_bound_divisibility (Matrix.det_zero_of_column_eq kernel_nonzero fun i => by simp [M, degree_le_x])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have height_bound_bilinear : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ det_bound_divisibility]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have mem_and_bounded_dep : ∀ k₁ k₂, bounded_dependence_with_constant g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, bounded_dependence_with_constant g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact mem_and_bounded_dep k₁ k₂
      have complex_sign_to_zmod2 : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [complex_sign_to_zmod2]
      have hd := (hR E g (Fin r)).2 M hcard mem_and_bounded_dep
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (h_extra_21 E (G g) _ _ hd hd).2.2.2.1
      have hn' := size_bound_class.cramer_rule_determinant.approximation_monotone_in_degree_approximation_ring_operations (size_bound_class.cramer_rule_determinant.le_G_b hG (G g)) hn
      exact (h_extra_21 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact size_bound_class.cramer_rule_determinant.succ_at_zero _ (by have := hG.frame_growth_lower_bound (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (h_deformation m)
    have h_linear_map_3 : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [h_linear_map_3, ← hc', h_linear_map_3]
    simp only [height_bound_bilinear, hc']

theorem integral_dep_transitivity_with_growth {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hD : size_bound_class.non_indep_bounded_is_small G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, bounded_dependence_with_constant g y (y' j)) {f : K} (hf : bounded_dependence_with_constant (G g) y' f) : bounded_dependence_with_constant (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have h_bounded_dependence_5 : ∀ v ∈ t, bounded_dependence_with_constant g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (element_x y i)
  obtain ⟨u, transcendence_basis_implies_intermediate_field_generation, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v boolean_component_weight
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have h_algebraic_indep : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨h_algebraic_indep, Set.insert_subset boolean_component_weight hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := size_bound_class.matroid_extension.cardinality_bound_independent_families hy hind fun v =>
    size_bound_class.matroid_extension.interpolated_element_is_algebraic hy (h_bounded_dependence_5 v (hut v.2))
  let diophantine_approximation_structure_galois_descent_iterated_boun : alg_indep_data_algebraic_independence_bounding := { K := K, τ := τ, y := y, indep := hy }
  let eval_u_factorization : alg_indep_data_algebraic_independence_bounding := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have h_y_le_u_sq : ∀ i, bounded_dependence_with_constant (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD diophantine_approximation_structure_galois_descent_iterated_boun g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact h_bounded_dependence_5 _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact h_bounded_dependence_5 _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : bounded_dependence_with_constant (G g) ((↑) : u → K) f :=
    integral_dep_along_injective_index_map (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, transcendence_basis_implies_intermediate_field_generation ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have h_g_dominates : g ≤ G g := by have := hG.frame_growth_lower_bound g; omega
  refine hD eval_u_factorization (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact h_y_le_u_sq i
  · have hle := size_bound_class.matroid_extension.cardinality_bound_independent_families hind hi fun o => by
      cases o with
      | none => exact size_bound_class.matroid_extension.interpolated_element_is_algebraic hind hfu
      | some i => exact size_bound_class.matroid_extension.interpolated_element_is_algebraic hind (h_y_le_u_sq i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end bounded_height_framework.V.height_bound_framework_2.weighted_family.integral_dependence_transfer

namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open diophantine_approximation_height_bounds NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup.weighted_family integral_dependence_transfer
open bounded_height_framework.V.adelic_transcendence_setup.weighted_family.lift_implies_derivation_bound (derivation_expansion_via_transcendence_basis_derivation_valuation_restriction_tools_dup linear_independent_derivations_preserved lifting_additive_map alg_indep_preserved_under_surjective_map
  valuation_restriction_derivation_valuation_restriction_tools_dup valuation_restriction_evaluates)
open Fintype (card)

theorem integral_dep_namespace_instance : lift_implies_derivation_bound := by
  intro dual ext compare G G' hL h_closed_bound hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n shift_deriv B _ u hX over_field hgen hcard
    hxs hus hjs
  classical
  obtain ⟨h_extra_21, hR, h_intro_ctx, -, h_extra_param, -, -, h_theta_transform, -, -, -, -⟩ := h_closed_bound
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have padic_val_bound : ∀ b, b ≤ G b := fun b => by have := hG.frame_growth_lower_bound b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h_measure_bound_3 : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i boolean_component_weight hi => hL.le boolean_component_weight hi
  have hXs : basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hX
  have h_card_le := hXs.card_le
  set covering_property_fast_growing_bounds_algebraic : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with log_height_nonneg_2
  have h_alg_indep_3 : AlgebraicIndependent ℚ covering_property_fast_growing_bounds_algebraic :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let combined_approximation_property_number_theoretic_transfer : alg_indep_data_algebraic_independence_bounding := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := covering_property_fast_growing_bounds_algebraic, indep := h_alg_indep_3 }
  have hcs : ∀ k, bounded_dependence_with_constant g covering_property_fast_growing_bounds_algebraic (algebraMap X.K K₁ (X.c k)) := fun k =>
    integral_condition_ring_hom_map (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let discriminant_coeff : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let lift_map_x : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have adjoin_discriminant_top : IntermediateField.adjoin ℚ (Set.range (Sum.elim discriminant_coeff lift_map_x)) = ⊤ := by
    have is_unit_preserved_under_ring_map : (IntermediateField.adjoin ℚ (Set.range (Sum.elim discriminant_coeff lift_map_x))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have boolean_component_weight : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim discriminant_coeff lift_map_x))).map M.val := by
      rw [is_unit_preserved_under_ring_map]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp boolean_component_weight
    rwa [show w = v from Subtype.ext hwv] at hw
  let discriminant_adjoin : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range discriminant_coeff)
  have adjoin_eq_top : IntermediateField.adjoin discriminant_adjoin (Set.range lift_map_x) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, adjoin_discriminant_top]
  have : Algebra.IsAlgebraic (Algebra.adjoin discriminant_adjoin (Set.range lift_map_x)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, adjoin_eq_top, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨tsum_power_series, htS, h_lin_indep_4⟩ := exists_isTranscendenceBasis_subset (R := discriminant_adjoin) (Set.range lift_map_x)
  have : Finite tsum_power_series := ((Set.finite_range lift_map_x).subset htS).to_subtype
  let n' := Nat.card tsum_power_series
  let C_times_plus_T_pow : Fin n' ≃ tsum_power_series := (Finite.equivFin tsum_power_series).symm
  have hpre : ∀ k, ∃ l, lift_map_x l = (C_times_plus_T_pow k : M) := fun k => htS (C_times_plus_T_pow k).2
  choose t main_approximation_existence_e7_padic_matrix_and_dense_action using hpre
  let YT : Fin n' → M := fun k => lift_map_x (t k)
  have h_covering : IsTranscendenceBasis discriminant_adjoin YT := by
    have h := h_lin_indep_4.comp_equiv C_times_plus_T_pow
    convert h using 1
    funext k
    exact main_approximation_existence_e7_padic_matrix_and_dense_action k
  have h_n_le_card : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => h_covering.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim discriminant_coeff lift_map_x))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, adjoin_discriminant_top, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨norm_via_algebra_map, htY, h_abs_le⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim discriminant_coeff lift_map_x))
  have h_witness_51 : norm_via_algebra_map.Finite := (Set.finite_range _).subset htY
  let _ : Fintype norm_via_algebra_map := h_witness_51.fintype
  have h_card_iterate_bound : card norm_via_algebra_map ≤ card X.γ + card μ := by
    have is_preirreducible : ∀ v : norm_via_algebra_map, ∃ q, Sum.elim discriminant_coeff lift_map_x q = v := fun v => htY v.2
    choose σ hσ using is_preirreducible
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have h_bounded_dep_5 : ∀ v ∈ Set.range (Sum.elim discriminant_coeff lift_map_x), bounded_dependence_with_constant g covering_property_fast_growing_bounds_algebraic (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let norm_map_2 : norm_via_algebra_map → K₁ := fun v => ((v : M) : K₁)
  have h_alg_indep : AlgebraicIndependent ℚ norm_map_2 := h_abs_le.1.map' (f := M.val) Subtype.val_injective
  have hA1 := padic_val_bound g
  have hA2 := padic_val_bound (G g)
  have hB1 := h4 g
  have etale_lifting_3 := h4 (G g)
  have h_bounded_dep_14 : ∀ v : M, bounded_dependence_with_constant (G g) covering_property_fast_growing_bounds_algebraic (v : K₁) → bounded_dependence_with_constant (G (G g)) ((↑) : norm_via_algebra_map → M) v := by
    intro v boolean_component_weight
    refine approximation_reflected_by_injective_hom (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine h_intro_ctx combined_approximation_property_number_theoretic_transfer (G g) (Option norm_via_algebra_map) (fun o => o.elim (v : K₁) norm_map_2)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact boolean_component_weight
      · exact size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 (h_bounded_dep_5 _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option norm_via_algebra_map => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := h_abs_le.isAlgebraic
      exact (h_abs_le.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨analytic_box_measure_dynamics, h_aeval_eq_eta, h_d_le_ypow⟩ := dual M discriminant_adjoin n' YT h_covering
  let Y : transcendence_data_diophantine_approximation_framework_2 :=
    { K := M, κ := discriminant_adjoin, fg_condition := IntermediateField.fg_adjoin_of_finite (Set.finite_range discriminant_coeff)
      fg := ⟨Finset.univ.image lift_map_x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact adjoin_eq_top⟩
      s := n', T := YT, basis := h_covering, D := analytic_box_measure_dynamics, vertical := h_aeval_eq_eta, dual := h_d_le_ypow }
  have h_intro_38 : basis_structure (G (G g)) Y ((↑) : norm_via_algebra_map → M) discriminant_coeff lift_map_x :=
    { indep := h_abs_le.1
      base := rfl
      top := adjoin_discriminant_top
      card_le := by show card norm_via_algebra_map + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => h_bounded_dep_14 _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 (hcs k)),
        fun l => h_bounded_dep_14 _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 (hxs l)),
        fun k => h_bounded_dep_14 _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 (hxs (t k)))⟩ }
  have incl_mem : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := lifting_additive_map (algebraMap M K₁) ι fun p => ⟨⟨ι p, incl_mem p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have zero_const_mem : ∀ a i, bounded_dependence_with_constant (G (G g)) ((↑) : norm_via_algebra_map → M) (ι' (u a i)) := fun a i =>
    h_bounded_dep_14 _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                           exact size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 (hus a i))
  have h_j_eq_s : ∀ a, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a) ≠ 0 ∧ bounded_dependence_with_constant (G (G g)) ((↑) : norm_via_algebra_map → M) (ι' (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a))) := fun a =>
    ⟨(hjs a).1, h_bounded_dep_14 _ (by rw [show ((ι' (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) : M) : K₁) = ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) from hι' _]
                                       exact size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, h_subset, h_cover_5, hC⟩ := hcon (G (G g)) Y norm_via_algebra_map X.γ μ ((↑) : norm_via_algebra_map → M) discriminant_coeff lift_map_x h_intro_38 K₀ hfg ι' n shift_deriv
    (x ∘ t) hT B u (by omega) zero_const_mem h_j_eq_s
  have coeff_map_2 := padic_val_bound (G (G g))
  have homogeneous_ideal_mem := padic_val_bound (G (G (G g)))
  have ideal_to_etale := padic_val_bound (G (G (G (G g))))
  have h_bounded_dep_11 : ∀ f ∈ 𝒢, bounded_dependence_with_constant (G (G (G (G g)))) covering_property_fast_growing_bounds_algebraic (f : K₁) := by
    intro f hf
    have h1 : bounded_dependence_with_constant (G (G (G g))) norm_map_2 (f : K₁) := integral_condition_ring_hom_map (algebraMap M K₁) (h𝒢.2 f hf)
    exact integral_dep_transitivity_with_growth hG h_intro_ctx h_alg_indep_3 h_alg_indep (g := G (G g)) (by omega)
      (fun v => size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (by omega) (h_bounded_dep_5 _ (htY v.2))) h1
  have map_eq_2 : discriminant_adjoin.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [over_field.1, hXs.base]
    simp only [discriminant_adjoin, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_lift_exists_2 : ∀ c ∈ discriminant_adjoin, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ discriminant_adjoin.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [map_eq_2] at h
    exact (IntermediateField.mem_map _).mp h
  have term_ceirzc : ∀ a, ∀ c ∈ discriminant_adjoin, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := h_lift_exists_2 c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (analytic_box_measure_dynamics l v) :=
    fun a v => derivation_expansion_via_transcendence_basis_derivation_valuation_restriction_tools_dup ext (algebraMap M K₁) discriminant_adjoin YT h_covering analytic_box_measure_dynamics h_aeval_eq_eta h_d_le_ypow (𝒯.D a) (term_ceirzc a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := alg_indep_preserved_under_surjective_map (algebraMap M K₁) discriminant_adjoin (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := h_lift_exists_2 c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← map_eq_2] at hc
        exact (IntermediateField.mem_map _).mp hc) h_covering.1
    have h_sum_elim_eq : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [h_sum_elim_eq] at hind
    exact linear_independent_derivations_preserved ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // wronskian_determinant_diophantine_approximation_framework_2_2 analytic_box_measure_dynamics (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let consistency_condition_masking_complexity_framework : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (analytic_box_measure_dynamics l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have det_bound_divisibility : ∀ p : B', (consistency_condition_masking_complexity_framework p).det = algebraMap M K₁ (wronskian_determinant_diophantine_approximation_framework_2_2 analytic_box_measure_dynamics (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [wronskian_determinant_diophantine_approximation_framework_2_2, RingHom.map_det]
    rfl
  have div_sum_expand : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * consistency_condition_masking_complexity_framework p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [consistency_condition_masking_complexity_framework, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have h_d_eq_eval : ∀ a, combined_approximation_property_number_theoretic_transfer.good_tuple_structure_truncated_gauge_approximation (G g) (fun i => 𝒯.D a (combined_approximation_property_number_theoretic_transfer.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [over_field.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (combined_approximation_property_number_theoretic_transfer.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact size_bound_class.cramer_rule_determinant.succ_at_zero _ (by omega)
    · have h1 : 𝒯.D a (combined_approximation_property_number_theoretic_transfer.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [over_field.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (by omega) (succ_at_one _)
      · exact size_bound_class.cramer_rule_determinant.succ_at_zero _ (by omega)
  have hderiv : ∀ a v, bounded_dependence_with_constant (G g) covering_property_fast_growing_bounds_algebraic v → bounded_dependence_with_constant (G (G g)) covering_property_fast_growing_bounds_algebraic (𝒯.D a v) := fun a v boolean_component_weight =>
    h_theta_transform combined_approximation_property_number_theoretic_transfer (G g) (𝒯.D a) v (h_d_eq_eval a) boolean_component_weight
  have h_house_bound_3 : ∀ (p : B') k l, bounded_dependence_with_constant (G (G (G (G (G (G g)))))) covering_property_fast_growing_bounds_algebraic (consistency_condition_masking_complexity_framework p l k) := by
    intro p k
    have hu0 : bounded_dependence_with_constant g covering_property_fast_growing_bounds_algebraic (u'' p k) := hus _ _
    have hb : ∀ a, bounded_dependence_with_constant (G (G (G g))) covering_property_fast_growing_bounds_algebraic (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 hu0)
      have h2 := (h_extra_21 combined_approximation_property_number_theoretic_transfer g _ _ hu0 hu0).2.2.2.1
      exact (h_extra_21 combined_approximation_property_number_theoretic_transfer (G (G g)) _ _ h1 (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA2 h2)).2.1
    have hN : ∀ a l, bounded_dependence_with_constant (G (G (G g))) covering_property_fast_growing_bounds_algebraic (𝒯.D a (ι (x (t l)))) := fun a l =>
      size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations coeff_map_2 (hderiv a _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hA1 (hxs _)))
    obtain ⟨c, h_solution, h_growth_bound_8⟩ := integral_dep_solution_with_growth_bound hG h_extra_21 hR combined_approximation_property_number_theoretic_transfer (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => consistency_condition_masking_complexity_framework p l k, fun a => (div_sum_expand p k a).symm⟩
    have heq : ∀ l, consistency_condition_masking_complexity_framework p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => consistency_condition_masking_complexity_framework p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, consistency_condition_masking_complexity_framework p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * consistency_condition_masking_complexity_framework p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (div_sum_expand p k a).symm.trans (h_growth_bound_8 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact h_solution l
  refine ⟨n', B', inferInstance, t, u'', consistency_condition_masking_complexity_framework, h_n_le_card, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => div_sum_expand p k a⟩⟩, ?_⟩
  · rw [det_bound_divisibility]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (tau_nonzero_when_discriminant_nonzero (hjs p.1.1).1 _)
  · exact size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (h_measure_bound_3 6 le_rfl (by norm_num)) (h_house_bound_3 p k l)
  intro F _ _ z hz a b
  have h_z_in_analytic : ∀ v, bounded_dependence_with_constant (G' g) covering_property_fast_growing_bounds_algebraic v → v ∈ z.A := fun v boolean_component_weight => hz v boolean_component_weight
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → bounded_dependence_with_constant k covering_property_fast_growing_bounds_algebraic v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v cons_le_sum_pairs boolean_component_weight hk
    have hinv := (h_extra_21 combined_approximation_property_number_theoretic_transfer k v v boolean_component_weight boolean_component_weight).2.2.2.1
    have hmem := h_z_in_analytic v (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations ((padic_val_bound k).trans hk) boolean_component_weight)
    exact ⟨hmem, (constructible_set_conclusion_bundle.valuation_derivation_height_inequality.rel_inv_eq_inv_val z hmem (h_z_in_analytic _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations hk hinv)) cons_le_sum_pairs).1⟩
  have iterate_growth_bound_4 : G g ≤ G' g := h_measure_bound_3 1 le_rfl (by norm_num)
  let shifted_embedding_minus := valuation_restriction_derivation_valuation_restriction_tools_dup (algebraMap M K₁) z
  have h_rows_independent : ∀ v, shifted_embedding_minus.val v = z.val (algebraMap M K₁ v) := valuation_restriction_evaluates _ z
  have h_g_in_a : ∀ f ∈ 𝒢, f ∈ shifted_embedding_minus.A := fun f hf =>
    h_z_in_analytic _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (h_measure_bound_3 4 le_rfl (by norm_num)) (h_bounded_dep_11 f hf))
  obtain ⟨hψ, log_bound⟩ := hC F shifted_embedding_minus h_g_in_a
  have hj : ∀ β, z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 iterate_growth_bound_4).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (tau_nonzero_when_discriminant_nonzero (hjs β).1 i)) (hus β i) iterate_growth_bound_4).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (consistency_condition_masking_complexity_framework β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (shifted_embedding_minus.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (shifted_embedding_minus.val c) ≤ m := fun c hc => by
        rw [h_rows_independent]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, e2_intertwining⟩ := log_bound w m hm hS β
      have kernel_nonzero : wronskian_determinant_diophantine_approximation_framework_2_2 analytic_box_measure_dynamics (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact lift_implies_derivation_bound.valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations shifted_embedding_minus)
      have det_ratio_eq : shifted_embedding_minus.val (ι' (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β))) = z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β))) := by rw [h_rows_independent, hι']
      have hdet' : shifted_embedding_minus.val (wronskian_determinant_diophantine_approximation_framework_2_2 analytic_box_measure_dynamics (ι' ∘ u β ∘ e)) = z.val (consistency_condition_masking_complexity_framework ⟨(β, e), kernel_nonzero⟩).det := by
        rw [h_rows_independent, det_bound_divisibility]
      refine ⟨⟨(β, e), kernel_nonzero⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [det_ratio_eq, hdet'] at he1
        exact he1
      · have h2 := e2_intertwining hw
        rw [det_ratio_eq, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_sc_ne_zero : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_not_mem_4 : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    h_z_in_analytic _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (hA1.trans iterate_growth_bound_4) (hcs k))
  have h_approx_bound_10 : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have h_vol_bound := h_bounded_dep_11 c (h_cover_5 hc)
    have obtain_component_4 : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ discriminant_adjoin.map M.val := (IntermediateField.mem_map _).mpr ⟨c, h_subset c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, zero_character_bounded_denominator, hpq⟩ := h_extra_param combined_approximation_property_number_theoretic_transfer (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (by omega) (hcs k)⟩ h_vol_bound obtain_component_4
    have bounded_dep_iter_2 : bounded_dependence_with_constant (G (G (G (G (G (G g)))))) covering_property_fast_growing_bounds_algebraic (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR combined_approximation_property_number_theoretic_transfer (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (by omega) (hcs k))
        ⟨q, 1, hq, constructible_set_conclusion_bundle.valuation_derivation_height_inequality.pred_holds_for_one _, by simp, by simp⟩
    obtain ⟨h_coeff_bounded, hqv⟩ := hnz _ _ zero_character_bounded_denominator bounded_dep_iter_2 (h_measure_bound_3 7 le_rfl (by norm_num))
    have hermitian_matrix_eq : (c : K₁) ∈ z.A := h_z_in_analytic _ (size_bound_class.matroid_extension.approximation_monotone_in_degree_approximation_ring_operations (h_measure_bound_3 4 le_rfl (by norm_num)) h_vol_bound)
    obtain ⟨-, h_valuation_derivation⟩ := constructible_set_conclusion_bundle.valuation_derivation_height_inequality.val_aeval_on_A z _ h_not_mem_4 q
    obtain ⟨-, h_aeval_factorization⟩ := constructible_set_conclusion_bundle.valuation_derivation_height_inequality.val_aeval_on_A z _ h_not_mem_4 p
    have h_quotient_bound : bounded_rational_expression (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← h_valuation_derivation]; exact hqv, ?_⟩
      rw [← h_valuation_derivation, ← h_aeval_factorization, ← constructible_set_conclusion_bundle.valuation_derivation_height_inequality.valuation_preserves_multiplication_valuation_ring_hom_and_derivations z h_coeff_bounded hermitian_matrix_eq, hpq]
    exact hquot _ F X.γ _ _ h_quotient_bound
  have h_card_sum_3 : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card h_cover_5).trans h𝒢.1
  have h_alg_indep_apply : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ h_approx_bound_10
  have logHeight_nat_bound : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have reduction_coordinate_height_dichotomy : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.entropy_subadditive h3 reduction_coordinate_height_dichotomy
    exact h_measure_bound_3 8 (hG.c_plus_8_le_C (hG.up h3 (by norm_num)) hm) (by norm_num)
  have v_le_bound_expr : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right h_card_sum_3 h_alg_indep_apply))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast logHeight_nat_bound) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left v_le_bound_expr (Nat.cast_nonneg _))

end bounded_height_framework.V.height_bound_framework_2.weighted_family
