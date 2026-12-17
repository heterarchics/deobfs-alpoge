module
public import Proofs.alg_indep_specialization
public import Proofs.ring_hom_linear_transfer
public import Proofs.option_equiv_poly_derivative
public import Proofs.iterated_approximation_transfer
public import Proofs.automorphism_fixed_point
public import Proofs.double_variable_encoding
public import Proofs.specialization_transcendence
public import Proofs.conj_derivation_linear_map
public import Proofs.periodic_points_subfield
public import Proofs.algebraic_independence_approx
public import Proofs.algebraic_adjoin_transitivity
public import Proofs.algebraic_independence_iterate
public import Proofs.algebraic_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.transitive_chain_implication
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding


private theorem vanishing_order_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_24, h_remaining_21⟩ := hx
  exact ⟨H, h_alg_indep_apply, h_second_component_24.mono h, h_remaining_21⟩

private theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {τ A B F : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (v : τ → A) (p : MvPolynomial τ ℤ) : f (aeval v p) = aeval (fun i => f (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem polynomial_map_rename_eval2_commutes {B κ κ' : Type} [CommRing B] (f : κ → κ') (v : κ' → B)
    (R : Polynomial (MvPolynomial κ ℤ)) (z : B) :
    (R.map (rename f).toRingHom).eval₂ (aeval v).toRingHom z = R.eval₂ (aeval (v ∘ f)).toRingHom z := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => by simp [aeval_rename]

private theorem fixpoint_iterate_eq {E : Type} [Field E] (τ : E ≃+* E) {z : E} (h : τ z = z) (c : ℕ) :
    (τ ^ c) z = z := by
  rw [prop_main_implication_group2.ring_equiv_pow_iterate]
  exact Function.iterate_fixed h c

private theorem algebra_map_composition_property {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (η : n → Ω) (hη : ∀ l, η l ∈ A) : def_specialization E η fun l => φ ⟨η l, hη l⟩ := by
  intro p hp
  have h1 : aeval (fun l => (⟨η l, hη l⟩ : A)) p = 0 := by
    apply Subtype.val_injective
    rw [← A.val_apply, ← tensor_product_transcendence_degree.aeval_alg_hom_commute, ZeroMemClass.coe_zero]
    exact hp
  rw [tensor_product_transcendence_degree.aeval_alg_hom_commute φ (fun l => (⟨η l, hη l⟩ : A)) p, h1, map_zero]

private theorem pair_degree_intermediate_value {Ω τ P : Type} [Field Ω] [CharZero Ω] [Fintype τ] [Finite P]
    (y : τ → Ω) (z : P → Ω) (hz : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z j)) :
    ∃ t : Finset P, t.card ≤ Fintype.card τ ∧
      ∀ x : Ω, IsAlgebraic (gen z) x → IsAlgebraic (gen fun s : t => z s) x := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨t, -, hind, over_field, -⟩ := step_unconditional_bound_a.matrix_spanning_det_nonzero (E := ℚ) (Empty.elim : Empty → Ω) z Finset.univ
    (Empty.elim : Empty → Ω) algebraicIndependent_empty_type algebraicIndependent_empty_type fun c => c.elim
  have he : Set.range (Empty.elim : Empty → Ω) = ∅ := Set.range_eq_empty _
  have hrange : Set.range (Sum.elim (Empty.elim : Empty → Ω) fun s : t => z s) = Set.range fun s : t => z s := by
    rw [Set.Sum.elim_range, he, Set.empty_union]
  have hgen : Set.range (Empty.elim : Empty → Ω) ∪ z '' ↑(Finset.univ : Finset P) = Set.range z := by
    rw [he, Set.empty_union, Finset.coe_univ, Set.image_univ]
  have aeval_injective : AlgebraicIndependent ℚ fun s : t => z s := hind.comp Sum.inr Sum.inr_injective
  refine ⟨t, ?_, fun x hx => ?_⟩
  ·
    let M := AlgebraicIndependent.matroid ℚ Ω
    have hI : M.Indep (Set.range fun s : t => z s) := AlgebraicIndependent.matroid_indep_iff.2 aeval_injective.to_subtype_range
    have hsub : (Set.range fun s : t => z s) ⊆ M.closure (Set.range y) := by
      rintro _ ⟨c, rfl⟩
      rw [AlgebraicIndependent.matroid_closure_eq]
      exact (Subalgebra.mem_algebraicClosure _ _).2 (hz c)
    have h1 := hI.encard_le_eRk_of_subset hsub
    rw [Matroid.eRk_closure_eq] at h1
    have h2 := h1.trans (M.eRk_le_encard _)
    rw [aeval_injective.injective.encard_range] at h2
    have h3 : (Set.range y).encard ≤ ENat.card τ := by
      rw [← Set.image_univ, ← Set.encard_univ]
      exact Set.encard_image_le _ _
    have h4 := h2.trans h3
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h4
    exact_mod_cast h4
  · have h := over_field x (by rw [hgen]; exact hx)
    rwa [hrange] at h


theorem main_galois_descent_result {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hT : hypotheses G) (h_applied_result_2 : matrix_eigenvector_invariance G) (S : number_field_setup)
    {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {ι κ : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (full_theorem_hypotheses_bundle : ι → S.E)
    (m : ℕ) (hind : AlgebraicIndependent ℚ fun t : T' => W t) (hsize : ∀ i, bounded_dependence_with_constant m (fun t : T' => W t) (W i))
    (hspec : def_specialization S.E W full_theorem_hypotheses_bundle)
    (h_subsolution : ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval W h ≠ 0 → aeval full_theorem_hypotheses_bundle h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hr : S.r + 1 ≤ m) (σ : S.E ≃ₐ[S.k] S.E) (s : Ω₁ ≃+* Ω₁) (a b : κ → ι)
    (hab : ∀ j, full_theorem_hypotheses_bundle (b j) = σ (full_theorem_hypotheses_bundle (a j))) (hs : ∀ j, s (W (a j)) = W (b j)) {N : Type} [Fintype N]
    [DecidableEq N] (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω₁ (N → Ω₁))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω₁)).mulVec u) {q : ℕ}
    (e : Fin q → N → Ω₁) (h_partition_block : Fin q → N) (h_intro_97 : ∀ t, e t ∈ V)
    (h_height_bound_34 : ∀ t t', e t (h_partition_block t') = if t = t' then 1 else 0) (h_deformation : ∀ v ∈ V, v = ∑ t, v (h_partition_block t) • e t)
    (hquot : ∀ t i, ∃ A B : MvPolynomial κ ℤ, bounded_height_number_field_structure (G^[20] m) A ∧ bounded_height_number_field_structure (G^[20] m) B ∧
      aeval (W ∘ a) B ≠ 0 ∧ aeval (W ∘ a) B * e t i = aeval (W ∘ a) A)
    (fin_to_index : Fin (S.r + 1) → ι) (valuation_data : S.G.pointed_stalk_hom Ω₁) (h_compat_bounded_9 : valuation_data.compatibility_condition_extension_data_boundedness fun l => W (fin_to_index l)) {o : Fin (S.r + 1)}
    (h_complexity_nn : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.pointed_stalk_hom Ω₁) (prod_monic : Q₀.compatibility_condition_extension_data_boundedness h_complexity_nn) (ring_aut_extension : S.ω.base_point_condition o h_complexity_nn)
    (H : AddSubgroup (S.G.pointed_stalk_hom S.E)) (h_loc_bound : S.lifted_data_construction (valuation_data - Q₀) = H) (T₀ : Finset (Fin (S.r + 1)))
    (h_indep_gen : AlgebraicIndependent ℚ fun t : T₀ => W (fin_to_index t)) {g : ℕ} (hgm : g ≤ m)
    (h_last_11 : ∀ l, bounded_dependence_with_constant g (fun t : T₀ => W (fin_to_index t)) (h_complexity_nn l))
    (gen_is_alg_2 : ∀ l, IsAlgebraic (gen fun sc_inv_lam_pow_c : Fin q × N => e sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) (h_complexity_nn l)) (x : S.G.pointed_stalk_hom S.E)
    (hx : x.compatibility_condition_extension_data_boundedness fun l => full_theorem_hypotheses_bundle (fin_to_index l)) :
    ∃ (common_zero_set_is_bounded : S.G.pointed_stalk_hom S.E) (M : ℕ), x - common_zero_set_is_bounded ∈ H ∧ M ≠ 0 ∧
      M ∣ (G (Fintype.card N)).factorial * (G^[30] m).factorial ∧ (S.base_tag_true σ ^ M) common_zero_set_is_bounded = common_zero_set_is_bounded := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have h_intro_var_49 : has_nat_size.number_field_p_adic_transfer G := hT.1.2.1
  set y : T' → Ω₁ := fun t => W t
  let a_val := A
  choose A B prod_in_weight_submodule h_extra_bound_4 hB0 hAB using hquot
  set Z : Fin q × N → Ω₁ := fun sc_inv_lam_pow_c => e sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2
  have h_bounded_dep_24 : ∀ sc_inv_lam_pow_c, bounded_dependence_with_constant (G^[21] m) y (Z sc_inv_lam_pow_c) := by
    intro sc_inv_lam_pow_c
    have h := number_field_setup.ratio_of_growing_elements h_intro_var_49 hind (W ∘ a) (fun j => vanishing_order_monotone (hG.le_iterate_self 20 m) (hsize (a j)))
      (prod_in_weight_submodule sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) (h_extra_bound_4 sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) (hB0 sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2)
    have he : Z sc_inv_lam_pow_c = aeval (W ∘ a) (A sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) / aeval (W ∘ a) (B sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) :=
      eq_div_of_mul_eq (hB0 sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) (by rw [mul_comm]; exact hAB sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2)
    rw [Function.iterate_succ_apply', he]
    exact h
  have card_bound_9 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T').trans hcard
  have h_card_le_m : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by rw [Fintype.card_fin]; exact hr)
  have h_bounded_dep_6 : ∀ l, bounded_dependence_with_constant (G^[21] m) y (h_complexity_nn l) := by
    intro l
    have h := iterated_approximation_transfer hG hT y hind (fun t : T₀ => W (fin_to_index t)) h_indep_gen (m := 2 * m) (by omega)
      (fun t => vanishing_order_monotone (by omega) (hsize (fin_to_index t))) (h_complexity_nn l) (h_last_11 l)
    refine vanishing_order_monotone ?_ h
    have h2 : 2 * m ≤ G^[1] m := by
      have h1 : m + m ≤ G^[1] m := hG.c_plus_8_le_C (i := 0) (b := m) le_rfl le_rfl
      omega
    exact (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 4 h2).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
  obtain ⟨t, htcard, over_field⟩ := pair_degree_intermediate_value y Z fun sc_inv_lam_pow_c =>
    algebraic_independence_and_fast_growing_iterates.approximant_is_algebraic (E := ℚ) hind (h_bounded_dep_24 sc_inv_lam_pow_c)
  have h_continuous_bound : Fintype.card t + Fintype.card T' + 1 ≤ G^[21] m := by
    have h1 : m + 1 ≤ G^[1] m := hG.lower_tail_sup m
    have h2 : m + 1 + (m + 1) ≤ G^[2] m := hG.c_plus_8_le_C h1 h1
    have h3 : G^[2] m ≤ G^[21] m := hG.lift_iterate_monotone (by norm_num) le_rfl
    rw [Fintype.card_coe]
    omega
  choose R hR1 h_sign_order_bounds hRb degree_relation_bound h_degree_rel using fun l => schanuel_bounded_degree_relation hT (κ := t) y hind (G^[21] m) h_continuous_bound
    (fun s : t => Z s) (fun s => h_bounded_dep_24 s) (h_complexity_nn l) (h_bounded_dep_6 l) (over_field (h_complexity_nn l) (gen_is_alg_2 l))
  have h_witness_114 : ∀ p : MvPolynomial κ ℤ, aeval (full_theorem_hypotheses_bundle ∘ b) p = σ (aeval (full_theorem_hypotheses_bundle ∘ a) p) := fun p => by
    rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems σ]
    exact congrArg (fun v => aeval v p) (funext hab)
  have hWs : ∀ p : MvPolynomial κ ℤ, aeval (W ∘ b) p = s (aeval (W ∘ a) p) := fun p => by
    rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems s]
    exact congrArg (fun v => aeval v p) (funext fun j => (hs j).symm)
  have h_sq_eq : ∀ t i, aeval (full_theorem_hypotheses_bundle ∘ a) (B t i) ≠ 0 := fun t i => by
    rw [← aeval_rename]
    exact h_subsolution _ (((h_extra_bound_4 t i).rename a).mono (hG.lift_iterate_monotone (by norm_num) le_rfl))
      (by rw [aeval_rename]; exact hB0 t i)
  let a' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun sc_inv_lam_pow_c => rename a (A sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2)) fun sc_inv_lam_pow_c => rename b (A sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2)
  let b' : (Fin q × N) ⊕ (Fin q × N) → MvPolynomial ι ℤ :=
    Sum.elim (fun sc_inv_lam_pow_c => rename a (B sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2)) fun sc_inv_lam_pow_c => rename b (B sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2)
  let w : (Fin q × N) ⊕ (Fin q × N) → Ω₁ := Sum.elim Z fun sc_inv_lam_pow_c => s (Z sc_inv_lam_pow_c)
  have hb : ∀ j, aeval full_theorem_hypotheses_bundle (b' j) ≠ 0 := by
    rintro (sc_inv_lam_pow_c | sc_inv_lam_pow_c)
    · change aeval full_theorem_hypotheses_bundle (rename a _) ≠ 0
      rw [aeval_rename]
      exact h_sq_eq _ _
    · change aeval full_theorem_hypotheses_bundle (rename b _) ≠ 0
      rw [aeval_rename, h_witness_114]
      exact (map_ne_zero σ).2 (h_sq_eq _ _)
  have hw : ∀ j, aeval W (b' j) * w j = aeval W (a' j) := by
    rintro (sc_inv_lam_pow_c | sc_inv_lam_pow_c)
    · change aeval W (rename a _) * e sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2 = aeval W (rename a _)
      rw [aeval_rename, aeval_rename]
      exact hAB _ _
    · change aeval W (rename b _) * s (e sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) = aeval W (rename b _)
      rw [aeval_rename, aeval_rename, hWs, hWs, ← map_mul, hAB]
  let f : t → (Fin q × N) ⊕ (Fin q × N) := fun s => Sum.inl (s : Fin q × N)
  have hf : Function.Injective f := fun s s' h => Subtype.ext (Sum.inl_injective h)
  let R' : Fin (S.r + 1) → Polynomial (MvPolynomial ((Fin q × N) ⊕ (Fin q × N)) ℤ) :=
    fun l => (R l).map (rename f).toRingHom
  have leading_coeff_rename : ∀ l, (R' l).leadingCoeff = rename f (R l).leadingCoeff := fun l =>
    Polynomial.leadingCoeff_map_of_injective (rename_injective f hf) _
  have hMb : G (G^[20] m + G (G^[21] m) + Fintype.card t) ≤ G^[50] m := by
    have block_two_two_one : G (G^[21] m) = G^[22] m := (Function.iterate_succ_apply' G 21 m).symm
    have h_pow_le_pow_9 : G^[20] m ≤ G^[22] m := hG.lift_iterate_monotone (by norm_num) le_rfl
    have hc : Fintype.card t ≤ G^[23] m := by
      rw [Fintype.card_coe]
      exact htcard.trans (card_bound_9.trans (hG.le_iterate_self 23 m))
    have h1 : G^[20] m + G (G^[21] m) ≤ G^[23] m := by
      rw [block_two_two_one]
      exact hG.c_plus_8_le_C h_pow_le_pow_9 le_rfl
    have h2 : G^[20] m + G (G^[21] m) + Fintype.card t ≤ G^[24] m := hG.c_plus_8_le_C h1 hc
    exact (hG.iterate_bound_apply_g h2).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have h_lead_ne_zero : ∀ l, aeval (fun s : t => aeval full_theorem_hypotheses_bundle (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
      aeval full_theorem_hypotheses_bundle (rename a (B (s : Fin q × N).1 (s : Fin q × N).2))) (R l).leadingCoeff ≠ 0 := fun l =>
    schur_vanishing_and_height_bounds.schwarz_zippel_nonvanishing_ratio hG hMb W full_theorem_hypotheses_bundle h_subsolution _ _
      (fun s => ⟨(prod_in_weight_submodule _ _).rename a, (h_extra_bound_4 _ _).rename a⟩) (fun s : t => Z s)
      (fun s => by rw [aeval_rename]; exact hB0 _ _)
      (fun s => by rw [aeval_rename, aeval_rename]; exact hAB _ _) _ (hRb l _) (h_degree_rel l)
  have hlead : ∀ l, aeval (fun j => aeval full_theorem_hypotheses_bundle (a' j) / aeval full_theorem_hypotheses_bundle (b' j)) (R' l).leadingCoeff ≠ 0 := fun l => by
    rw [leading_coeff_rename, aeval_rename]
    exact h_lead_ne_zero l
  have hR' : ∀ l, (R' l).eval₂ (aeval w).toRingHom (h_complexity_nn l) = 0 := fun l => by
    rw [polynomial_map_rename_eval2_commutes]
    exact degree_relation_bound l
  obtain ⟨A', φ, h_complexity_bound_2, h_w_ne_zero, h_trace_eq, h_image_in_nhds, hφw, card_le_k⟩ :=
    schur_vanishing_and_height_bounds.universal_property_witt (E := S.E) W full_theorem_hypotheses_bundle hspec a' b' w hb hw h_complexity_nn R' hR' hlead
  have h_periodic_orbit : ∀ z : S.E, ∃ j : ℕ, j ≠ 0 ∧ (σ.toRingEquiv ^ j) z = z := fun z => by
    obtain ⟨j, hj, eval2_eq_upper_half⟩ := prop_main_implication_group2.alg_equiv_periodic_on_algebraic_ext σ z
    exact ⟨j, hj, by rw [prop_main_implication_group2.ring_equiv_pow_iterate]; exact eval2_eq_upper_half⟩
  have complex_sign_to_zmod2 : ∀ sc_inv_lam_pow_c, φ ⟨Z sc_inv_lam_pow_c, h_w_ne_zero (Sum.inl sc_inv_lam_pow_c)⟩ =
      aeval (full_theorem_hypotheses_bundle ∘ a) (A sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) / aeval (full_theorem_hypotheses_bundle ∘ a) (B sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2) := fun sc_inv_lam_pow_c => by
    rw [← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inl sc_inv_lam_pow_c)
  have h_symmetry_swap : ∀ sc_inv_lam_pow_c, φ ⟨s (Z sc_inv_lam_pow_c), h_w_ne_zero (Sum.inr sc_inv_lam_pow_c)⟩ = σ (φ ⟨Z sc_inv_lam_pow_c, h_w_ne_zero (Sum.inl sc_inv_lam_pow_c)⟩) := fun sc_inv_lam_pow_c => by
    rw [complex_sign_to_zmod2, map_div₀, ← h_witness_114, ← h_witness_114, ← aeval_rename, ← aeval_rename]
    exact hφw (Sum.inr sc_inv_lam_pow_c)
  have hfix : ∀ sc_inv_lam_pow_c, (σ.toRingEquiv ^ (G (Fintype.card N)).factorial) (φ ⟨Z sc_inv_lam_pow_c, h_w_ne_zero (Sum.inl sc_inv_lam_pow_c)⟩) =
      φ ⟨Z sc_inv_lam_pow_c, h_w_ne_zero (Sum.inl sc_inv_lam_pow_c)⟩ := fun sc_inv_lam_pow_c => by
    exact iterated_sigma_fixes_element h_applied_result_2 σ.toRingEquiv h_periodic_orbit s a_val hA V hV (A'.restrictScalars ℚ) (φ.restrictScalars ℚ) e h_partition_block
      h_intro_97 h_height_bound_34 h_deformation (fun t i => h_w_ne_zero (Sum.inl (t, i))) (fun t i => h_w_ne_zero (Sum.inr (t, i))) (fun t i => h_symmetry_swap (t, i))
      sc_inv_lam_pow_c.1 sc_inv_lam_pow_c.2
  set J := (G (Fintype.card N)).factorial
  set F := (G^[30] m).factorial with hF
  let c : t → S.E := fun s => φ ⟨Z s, h_w_ne_zero (Sum.inl s)⟩
  have h_fixed_point_4 : ∀ l, (σ.toRingEquiv ^ (J * F)) (φ ⟨h_complexity_nn l, h_trace_eq l⟩) = φ ⟨h_complexity_nn l, h_trace_eq l⟩ := by
    intro l
    set numerator_index_type_filtered_submodule_main_theorem := (R l).map (aeval c).toRingHom with radius_bound_2
    have hlc : (aeval c) (R l).leadingCoeff ≠ 0 := by
      have hc : c = fun s : t => aeval full_theorem_hypotheses_bundle (rename a (A (s : Fin q × N).1 (s : Fin q × N).2)) /
          aeval full_theorem_hypotheses_bundle (rename a (B (s : Fin q × N).1 (s : Fin q × N).2)) := funext fun s => hφw (Sum.inl s)
      rw [hc]
      exact h_lead_ne_zero l
    have h_scaling_ne_zero : numerator_index_type_filtered_submodule_main_theorem ≠ 0 := fun h => hlc (by
      have h' : numerator_index_type_filtered_submodule_main_theorem.coeff (R l).natDegree = (aeval c) (R l).leadingCoeff := Polynomial.coeff_map _ _
      rw [← h', h, Polynomial.coeff_zero])
    have bounded_integral_power_and_root : numerator_index_type_filtered_submodule_main_theorem.IsRoot (φ ⟨h_complexity_nn l, h_trace_eq l⟩) := by
      have h := card_le_k l
      rw [polynomial_map_rename_eval2_commutes] at h
      rw [Polynomial.IsRoot, radius_bound_2, Polynomial.eval_map]
      exact h
    have h_deg : ∀ k, (σ.toRingEquiv ^ J) (numerator_index_type_filtered_submodule_main_theorem.coeff k) = numerator_index_type_filtered_submodule_main_theorem.coeff k := fun k => by
      rw [radius_bound_2, Polynomial.coeff_map]
      change (σ.toRingEquiv ^ J) (aeval c _) = aeval c _
      rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems]
      exact congrArg (fun v => aeval v ((R l).coeff k)) (funext fun s => hfix s)
    have h := automorphism_fixed_point_order_bound (σ.toRingEquiv ^ J) numerator_index_type_filtered_submodule_main_theorem h_scaling_ne_zero h_deg bounded_integral_power_and_root
    have hd : numerator_index_type_filtered_submodule_main_theorem.natDegree ≤ G^[30] m := by
      refine Polynomial.natDegree_map_le.trans ((h_sign_order_bounds l).trans ?_)
      exact (hG.iterate_bound_apply_g (le_refl (G^[21] m))).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hd
    rw [pow_mul, hF, hc', pow_mul]
    exact fixpoint_iterate_eq _ h c'
  let ξ : Fin (S.r + 1) → S.E := fun l => φ ⟨h_complexity_nn l, h_trace_eq l⟩
  have hξ : S.ω.base_point_condition o ξ := relation_preservation_under_scalar_tower S ring_aut_extension (algebra_map_composition_property A' φ h_complexity_nn h_trace_eq)
  obtain ⟨common_zero_set_is_bounded, h_compatibility⟩ : ∃ P : S.G.pointed_stalk_hom S.E, P.compatibility_condition_extension_data_boundedness ξ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := S.ω) S.homogeneous hξ.2.2
    ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hact : (S.base_tag_true σ ^ (J * F)) common_zero_set_is_bounded = common_zero_set_is_bounded := by
    rw [galois_action_on_prime_power]
    have h := equiv_preserves_representation S (σ ^ (J * F)) h_compatibility
    have sigma_fixes_xi : (fun l => (σ ^ (J * F)) (ξ l)) = ξ := funext fun l => by
      have h' := h_fixed_point_4 l
      rw [prop_main_implication_group2.ring_equiv_pow_iterate] at h'
      rw [AlgEquiv.coe_pow]
      exact h'
    rw [sigma_fixes_xi] at h
    exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h h_compatibility
  obtain ⟨analytic_tangent_kernel_series, h_j_le_span, -⟩ := number_field_setup.nonvanishing_extension_lemma S (K := Ω₁) (L := S.E) A'.val Subtype.val_injective φ
  have h1 : (valuation_data, x) ∈ analytic_tangent_kernel_series := by
    refine (h_j_le_span _ _).2 ⟨fun l => ⟨W (fin_to_index l), h_complexity_bound_2 (fin_to_index l)⟩, h_compat_bounded_9, ?_⟩
    have hXs : (fun l => φ ⟨W (fin_to_index l), h_complexity_bound_2 (fin_to_index l)⟩) = fun l => full_theorem_hypotheses_bundle (fin_to_index l) := funext fun l => h_image_in_nhds _
    rw [hXs]
    exact hx
  have h2 : (Q₀, common_zero_set_is_bounded) ∈ analytic_tangent_kernel_series := (h_j_le_span _ _).2 ⟨fun l => ⟨h_complexity_nn l, h_trace_eq l⟩, prod_monic, h_compatibility⟩
  have h3 : (valuation_data - Q₀, x - common_zero_set_is_bounded) ∈ analytic_tangent_kernel_series := analytic_tangent_kernel_series.sub_mem h1 h2
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ := (h_j_le_span _ _).1 h3
  have homogeneous_submodule_as_span := gluing_data_structure_derivation_height_main.pointed_stalk_hom.eq_of_alg_hom_image (E := S.E) A'.val Subtype.val_injective φ z coordinate_satisfies_H hz2
  have hmem : x - common_zero_set_is_bounded ∈ H := by
    rw [← SetLike.mem_coe, ← h_loc_bound]
    exact homogeneous_submodule_as_span
  exact ⟨common_zero_set_is_bounded, J * F, hmem, Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), dvd_rfl, hact⟩


end valuation_height_bounds_3.derivation_height_main.transitive_chain_implication
