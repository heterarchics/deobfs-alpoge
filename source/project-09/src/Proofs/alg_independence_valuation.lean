module
public import Proofs.commuting_derivations_height
public import Proofs.adjoin_comap_field_lift
public import Proofs.places_log_decomposition
public import Proofs.height_subadditivity_bounds
public import Proofs.fast_growing_iterate_bounds
public import Proofs.valuation_ring_hom_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.main_implication_framework
open bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.matrix_word_data
open Fintype (card)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding hb hg, he⟩

private theorem approx_monotone_in_bound_v2 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : bounded_rational_expression g w x)
    (hg : g ≤ g') : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, poly_degree_monotone_algebraic_independence_bounding ha hg, poly_degree_monotone_algebraic_independence_bounding hb hg, h0, he⟩

private theorem algebraic_independence_ring_hom_iff {σ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (e : ℕ) (t : σ → A) : has_small_degree_annihilator e (fun i => f (t i)) ↔ has_small_degree_annihilator e t := by
  have key : ∀ H : MvPolynomial σ ℤ, aeval (fun i => f (t i)) H = f (aeval t H) := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  constructor
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, hf (by rw [← key, he, map_zero])⟩
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, by rw [key, he, map_zero]⟩

private theorem interpolation_ring_hom_equiv {τ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (g : ℕ) (y : τ → A) (x : A) :
    bounded_dependence_with_constant g (fun i => f (y i)) (f x) ↔ bounded_dependence_with_constant g y x := by
  unfold bounded_dependence_with_constant
  rw [← algebraic_independence_ring_hom_iff f hf]
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [this]

private theorem algebraic_independent_union_over_intermediate_field {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι ι' : Type} {u : ι → K}
    {v : ι' → K} (hu : AlgebraicIndependent ℚ u) (h_u_in_kappa : ∀ i, u i ∈ κ) (boolean_component_weight : AlgebraicIndependent κ v) :
    AlgebraicIndependent ℚ (Sum.elim u v) := by
  have h := hu.sumElim_of_tower (S := κ) (y := v) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨u i, h_u_in_kappa i⟩, rfl⟩) boolean_component_weight
  have h' := h.comp (Equiv.sumComm ι ι') (Equiv.injective _)
  convert h' using 1
  funext i
  cases i <;> rfl

private def restrict_valuation_to_subfield {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : valuation_data_diophantine_approximation_framework_2 K ℚ) : valuation_data_diophantine_approximation_framework_2 A ℚ where
  A := z.A.comap (A.val : A →+* K)
  φ := z.φ.comp (((A.val : A →+* K).comp (z.A.comap (A.val : A →+* K)).subtype).codRestrict z.A fun x => x.2)

private theorem restricted_valuation_agrees {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : valuation_data_diophantine_approximation_framework_2 K ℚ) (x : A) :
    (restrict_valuation_to_subfield A z).val x = z.val x := by
  classical
  unfold valuation_data_diophantine_approximation_framework_2.val
  by_cases h : (x : K) ∈ z.A
  · have h' : x ∈ (restrict_valuation_to_subfield A z).A := h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : x ∉ (restrict_valuation_to_subfield A z).A := h
    simp only [h, h', ↓reduceDIte]

private theorem finitely_many_primes_with_nonunit_valuation (prime_count_in_range : finite_places_bijection_primes) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | weighted_norm_adelic_transcendence_setup (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := prime_count_in_range
  have h : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have h_set_eq_singleton : {q : Nat.Primes | weighted_norm_adelic_transcendence_setup (some q) x ≠ 1} =
      e.symm ⁻¹' Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_set_eq_singleton]
  exact h.preimage e.symm.injective.injOn

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : X.bounded_complexity_framework g) (hg : g ≤ g') : X.bounded_complexity_framework g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => evaluation_divisibility_monotone (h.size.1 j) hg,
    fun l => evaluation_divisibility_monotone (h.size.2.1 l) hg, fun i => evaluation_divisibility_monotone (h.size.2.2 i) hg⟩

private theorem bounded_monotone_params {σ : Type} {e e' : ℕ} {r r' : ℝ} {t : σ → ℚ} (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e')
    (hr : r ≤ r') : height_bound_exists_diophantine_approximation_framework_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem iterate_growth_monotone_derivation_lift_properties {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((growth_hierarchy_axioms_holds G hG).2.2.2.1 i j b b hij le_rfl)

private theorem iterate_sum_bound_derivation_lift_properties {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  ((growth_hierarchy_axioms_holds G hG).2.2.2.2.1 i b x y hx hy).1

private theorem iterate_product_bound_derivation_lift_properties {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  ((growth_hierarchy_axioms_holds G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem iterate_power_bound_derivation_lift_properties {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  ((growth_hierarchy_axioms_holds G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem iterate_bound_transfer {G G' : ℕ → ℕ} (h_mult_jacobian : bound_transfer_lemma) (hV : bounded_height_framework.V.height_bound_framework_2.ultrafilter_limit_field_axioms G) (hL : Lift G G')
    {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g : ℕ} {J : ℝ} (hd : X.existence_condition_embedding_conditions_and_enumeration G' g J) {k seq_E6_toM : ℕ} (hk : k ≤ 95) (hg : g ≤ seq_E6_toM)
    (h_g_le_n_2 : seq_E6_toM ≤ G^[k] g) : X.valuation_compatibility_state_machine_expansion seq_E6_toM (G seq_E6_toM) J := by
  have hG := hL.1
  have h_alg_indep_basis := growth_hierarchy_axioms_holds G hG
  have hd' : X.existence_condition_embedding_conditions_and_enumeration G (G seq_E6_toM) J := by
    refine h_mult_jacobian G G' X g (G seq_E6_toM) (k + 1) J hG ?_ ?_ ?_ hd
    · exact hg.trans (h_alg_indep_basis.1 seq_E6_toM).le
    · rw [Function.iterate_succ_apply']
      exact hG.1 h_g_le_n_2
    · intro b _
      exact (h_alg_indep_basis.2.2.2.1 (k + 1 + 3) 99 b b (by omega) le_rfl).trans (hL.2 b)
  obtain ⟨-, -, height_and_eval_zero, hgen⟩ := (hV X (G seq_E6_toM) J).1 hd'
  obtain ⟨hsize, h_bound_7, -⟩ := hd
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (Nat.cast_nonneg _) height_and_eval_zero.1
  refine ⟨structure_degree_bound_monotone hsize hg, ⟨fun l => ?_, fun i => ?_⟩, height_and_eval_zero, hgen⟩
  · exact (h_bound_7.1 l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) left_kernel_of_one_minus_eps)
  · exact (h_bound_7.2 i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) left_kernel_of_one_minus_eps)

private theorem option_sum_injective_map (m s : ℕ) : Function.Injective
    (fun o : Option (Fin m ⊕ Fin s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr) :
      Option (Fin m ⊕ Fin s) → Option (Fin m) ⊕ Fin s) := by
  rintro (_ | (i | i)) (_ | (i' | i')) h <;> simp_all

private theorem algebraic_inequality_bound_derivation_lift_properties {a S M J p g₂ γ : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (j_squared_eq_neg_one : 0 ≤ J)
    (term_ylxhap : 3 * p * p * a ≤ M) (h_pa_le_g2 : 3 * p * a ≤ g₂) (g_pos : 0 < g₂) (hSM : S * M ≤ γ * J) (hγ : γ ≤ p)
    (m_pos_x : 0 < M) (h_main_2 : M ≤ J) : a * (1 + 1 / g₂ * J + S) ≤ J / p := by
  have hp : 0 < p := by linarith
  have t1 : a * p * 3 ≤ J := by nlinarith [mul_nonneg ha hp.le]
  have t2 : a * (1 / g₂ * J) * p * 3 ≤ J := by
    have e : a * (1 / g₂ * J) * p * 3 = (3 * p * a) / g₂ * J := by field_simp
    rw [e]
    exact mul_le_of_le_one_left j_squared_eq_neg_one ((div_le_one g_pos).2 h_pa_le_g2)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : a * S * p * 3 ≤ J := by
    have ceiling_quotient_formula : 3 * a * p * (S * M) ≤ 3 * a * p * (γ * J) :=
      mul_le_mul_of_nonneg_left hSM (by positivity)
    have degree_formula_local_embedding_approximation : 3 * a * p * (γ * J) ≤ 3 * a * p * (p * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ j_squared_eq_neg_one) (by positivity)
    have unit_shift_lemma : 3 * a * p * (p * J) ≤ M * J := by nlinarith
    have : a * S * p * 3 * M ≤ J * M := by nlinarith
    exact le_of_mul_le_mul_right this m_pos_x
  rw [le_div_iff₀ hp]
  nlinarith

theorem lift_preserves_finite_support_height_bound_derivation_lift_properties : sub_implication := by
  intro h_mult_jacobian hDE coproduct_pair_prop h_closed_ball_prop G G' hL hS hV hC algebra_map_injective_2 h_dim_bound_4 X b g t D J τ h_intro_hypothesis hind h_eval_div_mono hD hτ
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  have h_alg_indep_basis := growth_hierarchy_axioms_holds G hG
  obtain ⟨hsize, h_bound_7, g', hg', height_and_eval_zero, h_last_component_7⟩ := id h_intro_hypothesis
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) height_and_eval_zero.1
  have w_taylor_bound : ∀ w k, τ w k ≠ 0 := by
    intro w k h
    apply (hτ w).1
    unfold wronskian_determinant_diophantine_approximation_framework_2_2
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [h]
  rcases Nat.eq_zero_or_pos b with rfl | corollary_Q
  · have h0 : ∀ w, local_height_correction_term X D (τ w) w = 0 := by
      intro w
      have h1 : wronskian_determinant_diophantine_approximation_framework_2_2 D (τ w) = 1 := by
        unfold wronskian_determinant_diophantine_approximation_framework_2_2
        exact Matrix.det_isEmpty
      cases w <;> simp [local_height_correction_term, h1, bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.valuation_one_height_bound_algebraic_independence, weighted_norm_adelic_transcendence_setup]
    simp only [h0]
    refine ⟨by simp, ?_⟩
    rw [finsum_zero]
    positivity
  have norm_inv_two_complex_le_one : X.m + X.s + card X.γ + card X.ι + X.s ≤ g := by simpa [Fintype.card_sum] using hsize.card_le
  have hbs : b ≤ X.s := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h1
    simpa using h1
  have hgg' : g ≤ g' := hg'
  let schwarz_lemma_monotonicity : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hsize.indep }
  have h_card_bound_11 : ∀ k, X.c k ∈ X.κ := fun k => by
    rw [hsize.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let adjoined_root : Fin X.m ⊕ Fin b → X.K := Sum.elim (X.c ∘ X.j) t
  have y_hyp : AlgebraicIndependent ℚ adjoined_root :=
    algebraic_independent_union_over_intermediate_field X.κ (by exact hsize.indep.comp Sum.inl Sum.inl_injective) (fun i => h_card_bound_11 _) hind
  let weighted_finsupp_sum_def : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.m ⊕ Fin b, y := adjoined_root, indep := y_hyp }
  have h_schwarz_mono : ∀ x : X.K, bounded_dependence_with_constant g X.y x → schwarz_lemma_monotonicity.good_tuple_structure_truncated_gauge_approximation g (fun o : Option (Fin X.m ⊕ Fin b) => o.elim x adjoined_root) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show card (Fin X.m ⊕ Fin X.s) ≤ g
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (_ | (i | i))
      · exact hx
      · exact hsize.size.1 _
      · exact h_eval_div_mono i
  have h_alg_map_in_e : ∀ k, bounded_dependence_with_constant (G g) adjoined_root (X.c k) := by
    intro k
    apply hS.2.2.1 schwarz_lemma_monotonicity g (Option (Fin X.m ⊕ Fin b)) _ (h_schwarz_mono _ (hsize.size.1 k))
    intro hz
    have hu : AlgebraicIndependent ℚ (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) := by
      have := hz.comp (fun o : Option (Fin X.m) => o.map Sum.inl) (Option.map_injective Sum.inl_injective)
      convert this using 1
      funext o
      cases o <;> rfl
    have cubic_diophantine_bound_for_helper_fn := algebraic_independent_union_over_intermediate_field X.κ hu (by rintro (_ | i) <;> exact h_card_bound_11 _) X.basis.1
    obtain ⟨H, h0, -, he⟩ := hsize.size.1 k
    have h_eval_zero_5 := cubic_diophantine_bound_for_helper_fn.comp _ (option_sum_injective_map X.m X.s)
    have hcomp : (Sum.elim (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) X.T) ∘
        (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)) =
        fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y := by
      funext o
      rcases o with _ | (i | i) <;> rfl
    rw [hcomp] at h_eval_zero_5
    have morphism_evaluation_at_points : AlgebraicIndependent ℤ (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) :=
      h_eval_zero_5.restrictScalars (R := ℤ) (by exact Int.cast_injective)
    exact h0 ((algebraicIndependent_iff.1 morphism_evaluation_at_points) H he)
  have weighted_sum_bound_sieve_approximation_implications : ∀ k, bounded_dependence_with_constant (G g) adjoined_root (t k) := by
    intro k
    apply hS.2.2.1 schwarz_lemma_monotonicity g (Option (Fin X.m ⊕ Fin b)) _ (h_schwarz_mono _ (h_eval_div_mono k))
    intro hz
    exact absurd (hz.injective (a₁ := none) (a₂ := some (Sum.inr k)) rfl) (by simp)

  have h_poly_eval_bound_2 : gen (Sum.elim X.c t) = adjoin_with_base X.κ t := by
    unfold gen adjoin_with_base
    rw [Set.Sum.elim_range, IntermediateField.adjoin_union, hsize.base]
  have h_p_divides : ∀ x : X.K, x ∈ adjoin_with_base X.κ t → bounded_dependence_with_constant g X.y x → bounded_dependence_with_constant (G (G g)) adjoined_root x := by
    intro x hxA hx
    have hq := hS.2.2.2.2.1 schwarz_lemma_monotonicity g (X.γ ⊕ Fin b) (Sum.elim X.c t) x
      ⟨by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [hsize.size.1 k, h_eval_div_mono k]⟩ hx (h_poly_eval_bound_2 ▸ hxA)
    exact (hS.2.1 weighted_finsupp_sum_def (G g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) x
      (by rintro (k | k); exacts [h_alg_map_in_e k, weighted_sum_bound_sieve_approximation_implications k]) hq
  let A := adjoin_with_base X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, adjoin_element_in_comap_subfield X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := adjoin_generators_is_top_adjoin_and_comap_field_properties X.κ t
  have aeval_injective : AlgebraicIndependent κ' t' := algebraic_independence_preserved_under_comap X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (aeval_injective.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', h_dual_result_2, h_matrix_identity_2⟩ := hDE A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    coproduct_pair_prop A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨h_dual_result_2, h_matrix_identity_2⟩ hD
  have nonvanishing_log_representation : ∀ u : Fin b → A, ((wronskian_determinant_diophantine_approximation_framework_2_2 D' u : A) : X.K) = wronskian_determinant_diophantine_approximation_framework_2_2 D fun k => (u k : X.K) := by
    intro u
    unfold wronskian_determinant_diophantine_approximation_framework_2_2
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  have h_adjoin_in_gen : ∀ {ι : Type} (u : ι → A) (x : A), x ∈ gen u ↔ (x : X.K) ∈ gen (fun i => (u i : X.K)) := by
    intro ι u x
    have is_unit_preserved_under_ring_map : (gen u).map A.val = gen (fun i => (u i : X.K)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← is_unit_preserved_under_ring_map, IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  let c' : X.γ → A := fun k => ⟨X.c k, (le_sup_left : X.κ ≤ A) (h_card_bound_11 k)⟩
  have hbase : κ' = gen c' := by
    ext x
    rw [h_adjoin_in_gen]
    change (x : X.K) ∈ X.κ ↔ _
    rw [hsize.base]
  let Y : transcendence_data_diophantine_approximation_framework_2 :=
    { K := A, κ := κ'
      fg_condition := ⟨Finset.univ.image c', by rw [hbase, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
      fg := ⟨Finset.univ.image t', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := h_dual_result_2, dual := h_matrix_identity_2 }
  let y' : Fin X.m ⊕ Fin b → A := Sum.elim (c' ∘ X.j) t'
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ n (x : A), bounded_dependence_with_constant n y' x ↔ bounded_dependence_with_constant n adjoined_root (x : X.K) := by
    intro n x
    rw [← interpolation_ring_hom_equiv (A.val : A →+* X.K) (A.val : A →+* X.K).injective n y' x]
    have hy : (fun i => (A.val : A →+* X.K) (y' i)) = adjoined_root := by
      funext i
      rcases i with i | i <;> rfl
    rw [hy]
    rfl
  have complexification_tensor_lift : g ≤ G g := (h_alg_indep_basis.1 g).le
  have h2g : g + g ≤ G^[2] g := iterate_growth_monotone_derivation_lift_properties hG (iterate_sum_bound_derivation_lift_properties hG (i := 0) le_rfl le_rfl) (by norm_num)
  have seq_bound : G g ≤ G^[2] g := iterate_growth_monotone_derivation_lift_properties hG (i := 1) le_rfl (by norm_num)
  have field_ext_data : field_extension_data (G^[2] g) Y y' c' t' :=
    { indep := by
        apply AlgebraicIndependent.of_comp A.val
        convert y_hyp using 1
        funext i
        rcases i with i | i <;> rfl
      base := hbase
      top := by
        refine eq_top_iff.2 fun x _ => (h_adjoin_in_gen _ x).2 ?_
        have h1 : (fun i => ((Sum.elim c' t' i : A) : X.K)) = Sum.elim X.c t := by
          funext i
          rcases i with i | i <;> rfl
        rw [h1, h_poly_eval_bound_2]
        exact x.2
      card_le := by
        show card (Fin X.m ⊕ Fin b) + card X.γ + card (Fin b) + b ≤ G^[2] g
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      size := ⟨fun k => (log_height_upper_bound_height_bounds_and_monotonicity _ _).2 (evaluation_divisibility_monotone (h_alg_map_in_e k) seq_bound),
        fun l => (log_height_upper_bound_height_bounds_and_monotonicity _ _).2 (evaluation_divisibility_monotone (weighted_sum_bound_sieve_approximation_implications l) seq_bound), fun i => (log_height_upper_bound_height_bounds_and_monotonicity _ _).2 (evaluation_divisibility_monotone (weighted_sum_bound_sieve_approximation_implications i) seq_bound)⟩ }

  have hg3 : g ≤ G^[3] g := iterate_growth_monotone_derivation_lift_properties hG (i := 0) le_rfl (by norm_num)
  have h_g4_le_a : g ≤ G^[4] g := iterate_growth_monotone_derivation_lift_properties hG (i := 0) le_rfl (by norm_num)
  have h_lift_3 : G g ≤ G^[3] g := iterate_growth_monotone_derivation_lift_properties hG (i := 1) le_rfl (by norm_num)
  have h_rk_apply : ∀ x : A, bounded_dependence_with_constant (G^[3] g) adjoined_root (x : X.K) → bounded_dependence_with_constant (G^[5] g) X.y (x : X.K) := by
    intro x hx
    have hq := hS.2.2.2.2.1 weighted_finsupp_sum_def (G^[3] g) (X.γ ⊕ Fin b) (Sum.elim X.c t) (x : X.K)
      ⟨by show card (Fin X.m ⊕ Fin b) ≤ G^[3] g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [evaluation_divisibility_monotone (h_alg_map_in_e k) h_lift_3, evaluation_divisibility_monotone (weighted_sum_bound_sieve_approximation_implications k) h_lift_3]⟩ hx
        (by rw [h_poly_eval_bound_2]; exact x.2)
    exact (hS.2.1 schwarz_lemma_monotonicity (G^[4] g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) (x : X.K)
      (by rintro (k | k); exacts [evaluation_divisibility_monotone (hsize.size.1 k) h_g4_le_a, evaluation_divisibility_monotone (h_eval_div_mono k) h_g4_le_a]) hq
  let nested_bool_fin_sum_type := Set.range τ
  have h_finite_3 := hC schwarz_lemma_monotonicity g (by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have h_b_finite : nested_bool_fin_sum_type.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin b => {f | bounded_dependence_with_constant g schwarz_lemma_monotonicity.y f}) fun _ => h_finite_3.1).subset ?_
    rintro _ ⟨w, rfl⟩ k -
    exact ((hτ w).2 k).2
  have : Fintype nested_bool_fin_sum_type := h_b_finite.fintype
  have card_lt_bound : card nested_bool_fin_sum_type ≤ G^[2] g := by
    have : Finite {f | bounded_dependence_with_constant g schwarz_lemma_monotonicity.y f} := h_finite_3.1.to_subtype
    have h1 : Nat.card nested_bool_fin_sum_type ≤ Nat.card (Fin b → {f | bounded_dependence_with_constant g schwarz_lemma_monotonicity.y f}) := by
      refine Nat.card_le_card_of_injective (fun β k => ⟨β.1 k, ?_⟩) ?_
      · obtain ⟨w, hw⟩ := β.2
        rw [← hw]
        exact ((hτ w).2 k).2
      · intro β β' h
        apply Subtype.ext
        funext k
        exact congrArg Subtype.val (congrFun h k)
    have e1 : Nat.card (Fin b → {f | bounded_dependence_with_constant g schwarz_lemma_monotonicity.y f}) = {f | bounded_dependence_with_constant g schwarz_lemma_monotonicity.y f}.ncard ^ b := by
      rw [Nat.card_fun, Nat.card_coe_set_eq]
      simp
    have e2 : Nat.card nested_bool_fin_sum_type = card nested_bool_fin_sum_type := Nat.card_eq_fintype_card
    rw [e1, e2] at h1
    calc card nested_bool_fin_sum_type ≤ {f | bounded_dependence_with_constant g schwarz_lemma_monotonicity.y f}.ncard ^ b := h1
      _ ≤ G g ^ b := Nat.pow_le_pow_left h_finite_3.2 b
      _ ≤ G^[2] g := iterate_power_bound_derivation_lift_properties hG (i := 1) le_rfl (by show b ≤ G g; omega)
  let ξ : nested_bool_fin_sum_type → Fin b → A := fun β k => ⟨β.1 k, by obtain ⟨w, hw⟩ := β.2; rw [← hw]; exact ((hτ w).2 k).1⟩
  have h_sized : ∀ β i, bounded_dependence_with_constant (G^[2] g) y' (ξ β i) := by
    intro β i
    obtain ⟨w, hw⟩ := β.2
    rw [log_height_upper_bound_height_bounds_and_monotonicity]
    show bounded_dependence_with_constant (G^[2] g) adjoined_root (β.1 i)
    rw [← hw]
    exact h_p_divides _ ((hτ w).2 i).1 ((hτ w).2 i).2
  have wronskian_cast_eq : ∀ β, ((wronskian_determinant_diophantine_approximation_framework_2_2 Y.D (ξ β) : A) : X.K) = wronskian_determinant_diophantine_approximation_framework_2_2 D β.1 := fun β => nonvanishing_log_representation (ξ β)
  have h_contradiction : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 Y.D (ξ β) ≠ 0 := by
    intro β h
    obtain ⟨w, hw⟩ := β.2
    apply (hτ w).1
    have := wronskian_cast_eq β
    rw [h] at this
    simpa [hw] using this.symm
  obtain ⟨𝒢, h𝒢, hgate⟩ := h_dim_bound_4 (G^[2] g) Y (Fin X.m ⊕ Fin b) X.γ (Fin b) y' c' t' field_ext_data corollary_Q nested_bool_fin_sum_type ξ card_lt_bound
    h_sized h_contradiction
  let z' := restrict_valuation_to_subfield A X.z
  have h_char_bound : ∀ x : A, z'.val x = X.z.val x := restricted_valuation_agrees A X.z
  have hR1 : X.valuation_compatibility_state_machine_expansion (G^[5] g) (G (G^[5] g)) J :=
    iterate_bound_transfer h_mult_jacobian hV hL h_intro_hypothesis (k := 5) (by norm_num) (iterate_growth_monotone_derivation_lift_properties hG (i := 0) le_rfl (by norm_num)) le_rfl
  have valuation_compat_expansion : X.valuation_compatibility_state_machine_expansion (G^[7] g) (G (G^[7] g)) J :=
    iterate_bound_transfer h_mult_jacobian hV hL h_intro_hypothesis (k := 7) (by norm_num) (iterate_growth_monotone_derivation_lift_properties hG (i := 0) le_rfl (by norm_num)) le_rfl
  have bounded_dependence_7 : ∀ f ∈ 𝒢, bounded_dependence_with_constant (G^[5] g) X.y (f : X.K) := fun f hf => h_rk_apply f ((log_height_upper_bound_height_bounds_and_monotonicity _ _).1 (h𝒢.2 f hf))
  have ht_nonneg : ∀ x : ℚ, 0 ≤ ht x := fun x => ((height_basic_properties_hold.1 ℚ).2.2 x x).1
  set g2 : ℕ := 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) + 1 with h_g2_def
  have pow_inequality : G (G^[7] g) ≤ G^[8] g' := h_alg_indep_basis.2.2.2.1 8 8 g g' le_rfl hgg'
  have h1 : g' + 1 ≤ G^[8] g' := iterate_growth_monotone_derivation_lift_properties hG (i := 1) (h_alg_indep_basis.1 g') (by norm_num)
  have h3 : 3 ≤ G^[8] g' := iterate_growth_monotone_derivation_lift_properties hG (i := 3) (le_trans (by norm_num) (h_alg_indep_basis.2.2.2.2.2.1 g')) (by norm_num)
  have coeff_map_2 : 3 * (g' + 1) ≤ G^[9] g' := iterate_product_bound_derivation_lift_properties hG h3 h1
  have p_adic_instances : 3 * (g' + 1) * (g' + 1) ≤ G^[10] g' := iterate_product_bound_derivation_lift_properties hG coeff_map_2 (iterate_growth_monotone_derivation_lift_properties hG h1 (by norm_num))
  have valuation_bound : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G^[11] g' :=
    iterate_product_bound_derivation_lift_properties hG p_adic_instances (iterate_growth_monotone_derivation_lift_properties hG pow_inequality (by norm_num))
  have valuation_descend : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) ≤ G^[12] g' :=
    iterate_sum_bound_derivation_lift_properties hG valuation_bound (show G^[6] g ≤ G^[11] g' from h_alg_indep_basis.2.2.2.1 6 11 g g' (by norm_num) hgg')
  have lie_adj_intertwining : g2 ≤ G^[13] g' := iterate_sum_bound_derivation_lift_properties hG valuation_descend (iterate_growth_monotone_derivation_lift_properties hG (le_trans (by omega) h1) (by norm_num))
  have comm_ge_two : G g2 ≤ G' g' :=
    (show G g2 ≤ G^[14] g' from (hG.1 lie_adj_intertwining).trans_eq (Function.iterate_succ_apply' G 13 g').symm).trans
      ((h_alg_indep_basis.2.2.2.1 14 99 g' g' (by norm_num) le_rfl).trans (hL.2 g'))
  have hN : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G' g' :=
    (iterate_growth_monotone_derivation_lift_properties hG valuation_bound (by norm_num : 11 ≤ 99)).trans (hL.2 g')
  have h_quadratic_form_lattice_bounds : G (G^[7] g) ≤ G' g := (show G^[8] g ≤ G^[99] g from h_alg_indep_basis.2.2.2.1 8 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have h_iterate_le_3 : G^[2] g ≤ G (G^[5] g) := show G^[2] g ≤ G^[6] g from iterate_growth_monotone_derivation_lift_properties hG le_rfl (by norm_num)
  have hδ : (1 : ℝ) ≤ (G (G^[5] g) : ℝ) * (1 / ((g : ℝ) + 1)) := by
    have : g + 1 ≤ G (G^[5] g) :=
      show g + 1 ≤ G^[6] g from iterate_growth_monotone_derivation_lift_properties hG (i := 1) (h_alg_indep_basis.1 g) (by norm_num)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast this
  have g_pos : (0 : ℝ) < g2 := by positivity
  have hr : (1 : ℝ) ≤ g2 * (1 / (g2 : ℝ)) := by rw [mul_one_div_cancel g_pos.ne']
  have h_snd_unpair : G (G^[5] g) + finrank ℚ ℚ ≤ g2 := by rw [Module.finrank_self]; omega
  have h_g_in_a : ∀ f ∈ 𝒢, f ∈ z'.A := fun f hf =>
    show (f : X.K) ∈ X.z.A from hR1.2.2.2 (f : X.K) (evaluation_divisibility_monotone (bounded_dependence_7 f hf) (h_alg_indep_basis.1 _).le)
  have hdisc : (G g2 : ℝ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤ J := by
    rw [NumberField.discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
    exact (Nat.cast_le.2 comm_ge_two).trans height_and_eval_zero.1
  have hconst : ∀ j, (G g2 : ℝ) * ht (z'.val (c' j)) ≤ J := fun j => by
    rw [h_char_bound]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast comm_ge_two) (ht_nonneg _)).trans (height_and_eval_zero.2 j)
  have ht_bound : ∀ f ∈ 𝒢, ht (z'.val f) ≤ (G (G^[5] g) : ℝ) * J := fun f hf => by
    rw [h_char_bound]
    exact ((hV X _ J).2 hR1 _ (bounded_dependence_7 f hf)).2.1
  have hgate' := hgate (G (G^[5] g)) (1 / ((g : ℝ) + 1)) (G (G^[5] g)) h_iterate_le_3 hδ le_rfl ℚ g2 (1 / (g2 : ℝ)) h_snd_unpair
    hr z' J h_g_in_a hdisc hconst ht_bound

  have h_log_house_bound_12 : ¬ height_bound_exists_diophantine_approximation_framework_2 (G (G (G^[5] g))) (1 / (g2 : ℝ) * J) fun i => z'.val (Y.T i) := by
    intro hrel
    have h_alg_extension_eq : height_bound_exists_diophantine_approximation_framework_2 (G^[7] g) (1 / (g2 : ℝ) * J) (X.z.val ∘ t) := by
      have : (fun i => z'.val (Y.T i)) = X.z.val ∘ t := funext fun i => h_char_bound (t' i)
      rw [this] at hrel
      exact hrel
    have h_push_eq := algebra_map_injective_2 X (G^[7] g) b t (1 / (g2 : ℝ) * J) J valuation_compat_expansion hind
      (fun k => evaluation_divisibility_monotone (h_eval_div_mono k) (iterate_growth_monotone_derivation_lift_properties hG (i := 0) le_rfl (by norm_num))) h_alg_extension_eq
    apply h_last_component_7
    right
    refine bounded_monotone_params h_push_eq h_quadratic_form_lattice_bounds ?_
    have ha : (0 : ℝ) ≤ (G (G^[7] g) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ ∑ k, ht (X.z.val (X.c k)) := Finset.sum_nonneg fun k _ => ht_nonneg _
    have hp : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hp1 : (1 : ℝ) ≤ (g' : ℝ) + 1 := by simp
    have term_ylxhap : 3 * ((g' : ℝ) + 1) * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ (G' g' : ℝ) := by exact_mod_cast hN
    have h_pa_le_g2 : 3 * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ g2 := by
      have : 3 * (g' + 1) * G (G^[7] g) ≤ g2 := by
        rw [h_g2_def]
        nlinarith [Nat.zero_le (G (G^[7] g)), Nat.zero_le g']
      exact_mod_cast this
    have hSM : (∑ k, ht (X.z.val (X.c k))) * (G' g' : ℝ) ≤ card X.γ * J := by
      rw [Finset.sum_mul]
      calc ∑ k, ht (X.z.val (X.c k)) * (G' g' : ℝ) ≤ ∑ _k : X.γ, J :=
            Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact height_and_eval_zero.2 k
        _ = card X.γ * J := by simp
    have hγ : (card X.γ : ℝ) ≤ (g' : ℝ) + 1 := by exact_mod_cast (by omega : card X.γ ≤ g' + 1)
    have m_pos_x : (0 : ℝ) < (G' g' : ℝ) := by
      have : 0 < G' g' := lt_of_le_of_lt (Nat.zero_le g') ((h_alg_indep_basis.1 g').trans_le
        (((h_alg_indep_basis.2.2.2.1 1 99 g' g' (by norm_num) le_rfl)).trans (hL.2 g')))
      exact_mod_cast this
    have h_main_2 : (G' g' : ℝ) ≤ J := height_and_eval_zero.1
    exact algebraic_inequality_bound_derivation_lift_properties ha hp1 j_squared_eq_neg_one term_ylxhap h_pa_le_g2 g_pos hSM hγ m_pos_x h_main_2
  let alg_hom_rename : nested_bool_fin_sum_type → ℚ := fun β => z'.val (wronskian_determinant_diophantine_approximation_framework_2_2 Y.D (ξ β))
  let u : nested_bool_fin_sum_type → Fin b → ℚ := fun β i => z'.val (ξ β i)
  let cidx : Option Nat.Primes → nested_bool_fin_sum_type := fun w => ⟨τ w, w, rfl⟩
  have hu0 : ∀ β k, u β k ≠ 0 := by
    intro β k
    obtain ⟨w, hw⟩ := β.2
    show z'.val (ξ β k) ≠ 0
    rw [h_char_bound]
    show X.z.val (β.1 k) ≠ 0
    rw [← hw]
    exact ((hV X _ J).2 hR1 _ (evaluation_divisibility_monotone ((hτ w).2 k).2
      (iterate_growth_monotone_derivation_lift_properties hG (i := 0) le_rfl (by norm_num)))).1 (w_taylor_bound w k)
  have index_bound : ∀ w, alg_hom_rename (cidx w) = X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D (τ w)) := fun w => by
    show z'.val _ = _
    rw [h_char_bound, wronskian_cast_eq]
  have hu : ∀ w k, u (cidx w) k = X.z.val (τ w k) := fun w k => h_char_bound _
  have log_height_bound : ∀ w, local_height_correction_term X D (τ w) w = Real.log (weighted_norm_adelic_transcendence_setup w (alg_hom_rename (cidx w))) -
      w.elim 0 fun q => if ∃ k, weighted_norm_adelic_transcendence_setup w (u (cidx w) k) ≠ 1 then Real.log (q : ℕ) else 0 := by
    intro w
    simp only [local_height_correction_term, index_bound, hu]
  obtain ⟨a, b', hsum⟩ := places_bijection_implies_log_decomposition_result h_closed_ball_prop nested_bool_fin_sum_type (Fin b) alg_hom_rename u hu0 cidx
  refine ⟨?_, ?_⟩
  · let weighted_summable_submodule : nested_bool_fin_sum_type → Set Nat.Primes := fun β => {q | alg_hom_rename β ≠ 0 ∧ weighted_norm_adelic_transcendence_setup (some q) (alg_hom_rename β) ≠ 1}
    have spectrum_map_composition_2 : ∀ β, (weighted_summable_submodule β).Finite := by
      intro β
      by_cases h : alg_hom_rename β = 0
      · exact Set.finite_empty.subset fun q hq => hq.1 h
      · exact (finitely_many_primes_with_nonunit_valuation h_closed_ball_prop h).subset fun q hq => hq.2
    have hF : (⋃ β, (weighted_summable_submodule β ∪ ⋃ k, {q : Nat.Primes | weighted_norm_adelic_transcendence_setup (some q) (u β k) ≠ 1})).Finite :=
      Set.finite_iUnion fun β => (spectrum_map_composition_2 β).union (Set.finite_iUnion fun k => finitely_many_primes_with_nonunit_valuation h_closed_ball_prop (hu0 β k))
    refine ((hF.image some).insert none).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    rcases w with _ | q
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩
      by_contra hq
      apply hw
      simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := hq (cidx (some q))
      have hk : ¬ ∃ k, weighted_norm_adelic_transcendence_setup (some q) (u (cidx (some q)) k) ≠ 1 := fun ⟨k, hk⟩ => h2 k hk
      rw [log_height_bound]
      simp only [Option.elim, hk, ite_false, sub_zero]
      by_cases h0 : alg_hom_rename (cidx (some q)) = 0
      · rw [h0]
        simp [weighted_norm_adelic_transcendence_setup]
      · have h3 : weighted_norm_adelic_transcendence_setup (some q) (alg_hom_rename (cidx (some q))) = 1 := by
          by_contra h3
          exact h1 ⟨h0, h3⟩
        rw [h3, Real.log_one]
  · rw [finsum_congr log_height_bound]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    apply h_log_house_bound_12
    apply hgate' a b'
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    have : 1 / ((g : ℝ) + 1) * J = J / (g + 1) := by ring
    rw [this]
    refine le_trans hlt'.le (le_of_eq (Eq.trans ?_ hsum.symm))
    congr 1
    funext w
    congr
    funext q
    by_cases h : ∃ k, weighted_norm_adelic_transcendence_setup w (u (cidx w) k) ≠ 1 <;> simp only [h, ↓reduceIte]

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
