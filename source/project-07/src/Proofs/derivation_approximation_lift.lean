module

public import Proofs.matrix_block_valuation_bounds
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open Fintype (card)

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem succ_at_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    bounded_dependence_with_constant g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simp [MvPolynomial.support_X]
    exact Nat.one_le_two_pow

private theorem lift_is_pointwise_bounded {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g ≤ G' g ∧ G g ≤ G' g ∧ G (G g) ≤ G' g :=
  ⟨(hG.1.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 99 g).trans (hG.2 g),
    (hG.1.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl).trans (hG.2 g),
    (hG.1.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (by norm_num) le_rfl).trans (hG.2 g)⟩

private theorem sum_derivation_apply {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

variable (X : filtration_data_structure_submodule_filtration_floor_decomposition)

private abbrev mk_indep_data (g : ℕ) (hS : X.size_bound_class g) : alg_indep_data_algebraic_independence_bounding :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }

private theorem derivation_vanishes_if_generators_vanish (hV : derivation_span_by_transcendence_basis) (d : Derivation ℚ X.K X.K)
    (hκ : ∀ x ∈ X.κ, d x = 0) (hT : ∀ i, d (X.T i) = 0) : d = 0 := by
  rw [hV X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ d hκ]
  simp [hT]

private theorem derivation_combo_vanishes_on_kappa (w : Fin X.s → X.K) : ∀ x ∈ X.κ, (∑ j, w j • X.D j) x = 0 := by
  intro x hx
  rw [sum_derivation_apply]
  simp [X.vertical _ x hx]

private theorem derivation_combo_evaluates_on_T (w : Fin X.s → X.K) (i : Fin X.s) : (∑ j, w j • X.D j) (X.T i) = w i := by
  rw [sum_derivation_apply]
  simp [X.dual]

private theorem linear_map_coeff_vanishes (hV : derivation_span_by_transcendence_basis) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (boolean_component_weight : LinearIndependent X.K v) (c : κ → X.K)
    (hc : ∀ i, ∑ a, c a * v a (X.T i) = 0) : c = 0 := by
  have h0 : ∑ a, c a • v a = 0 := derivation_vanishes_if_generators_vanish X hV _
    (fun x hx => by rw [sum_derivation_apply]; simp [hκ _ x hx]) (fun i => by rw [sum_derivation_apply]; exact hc i)
  funext a
  exact Fintype.linearIndependent_iff.1 boolean_component_weight c h0 a

private theorem plus_two_bounded_by_l (hV : derivation_span_by_transcendence_basis) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (boolean_component_weight : LinearIndependent X.K v) : card κ ≤ X.s := by
  let L : Derivation ℚ X.K X.K →ₗ[X.K] (Fin X.s → X.K) :=
    { toFun := fun d i => d (X.T i)
      map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent X.K (L ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := linear_map_coeff_vanishes X hV v hκ boolean_component_weight c (fun i => by
      have := congrFun hc i
      simpa [L, Finset.sum_apply] using this)
    exact fun a => congrFun h a
  simpa using hL.fintype_card_le_finrank

private theorem approx_D {G : ℕ → ℕ} (hL : size_bound_class.entropy_admissibility G) {g : ℕ} (hS : X.size_bound_class g) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (h_generic : X.vertical_independent g v) (a : κ) (f : X.K) (hf : bounded_dependence_with_constant g X.y f) :
    bounded_dependence_with_constant (G g) X.y (v a f) := by
  have hS' : bounded_height_framework.V.algebraic_independence_bounding.Field.basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hS
  have hcard := hS'.card_le
  have h1 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  refine hL.2.2.2.2.2.2.2.1 (mk_indep_data X g hS) g (v a) f ⟨h1, h1, ?_⟩ hf
  rintro (k | i)
  · have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS'.base]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    show bounded_dependence_with_constant g X.y (v a (X.c (X.j k)))
    rw [h_generic.1 a _ hmem]
    have : 0 < card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    exact succ_at_zero _ (by omega)
  · exact h_generic.2.2 a i

private theorem derivation_combo_coefficient_height_bound {G : ℕ → ℕ} (hV : derivation_span_by_transcendence_basis) (hC : size_bound_class.cramer_rule_determinant G) {g : ℕ} (hS : X.size_bound_class g)
    {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K) (h_generic : X.vertical_independent g v) (c : κ → X.K)
    (hc : ∀ i, bounded_dependence_with_constant g X.y ((∑ a, c a • v a) (X.T i))) (a : κ) : bounded_dependence_with_constant (G g) X.y (c a) := by
  have hS' : bounded_height_framework.V.algebraic_independence_bounding.Field.basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  have hle : card κ ≤ g := (plus_two_bounded_by_l X hV v h_generic.1 h_generic.2.1).trans hsg
  obtain ⟨c', hc', heq⟩ := hC (mk_indep_data X g hS) g ⊤ (Fin X.s) κ (fun i a => v a (X.T i))
    (fun i => (∑ a, c a • v a) (X.T i)) hle
    (fun i => ⟨⟨IntermediateField.mem_top, hc i⟩, fun a => ⟨IntermediateField.mem_top, h_generic.2.2 a i⟩⟩)
    ⟨c, fun i => by rw [sum_derivation_apply]; simp only [mul_comm]⟩
  have h : c - c' = 0 := linear_map_coeff_vanishes X hV v h_generic.1 h_generic.2.1 _ (fun i => by
    have h := heq i
    rw [sum_derivation_apply] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm])
  rw [sub_eq_zero.1 h]
  exact (hc' a).2

private theorem matrix_solution_support_decomposition {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ F : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ F, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ F, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun F => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ F, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have h_intro_var_27 : P F := (Finset.mem_filter.1 hF).2
  refine ⟨F, h_intro_var_27, fun x hx h0 => ?_⟩
  by_contra kernel_nonzero
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (funext h)
  have not_in_separation : i ∉ F := fun h => hi (h0 i h)
  have hPi : P (insert i F) := by
    intro t
    obtain ⟨w, hw, h_aeval_eq_map⟩ := h_intro_var_27 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [h_aeval_eq_map f hf, h0 f hf]
  have := hmax (insert i F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem not_in_separation] at this
  omega

private theorem extend_derivations_with_linear_constraints {G G' : ℕ → ℕ} (hV : derivation_span_by_transcendence_basis) (hG : Lift G G') (hL : size_bound_class.entropy_admissibility G)
    (hC : size_bound_class.cramer_rule_determinant G) {g : ℕ} (hS : X.size_bound_class g) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (h_generic : X.vertical_independent g v) (μ : Type) (A : μ → Fin X.s → X.K) (hA : ∀ m i, bounded_dependence_with_constant g X.y (A m i))
    (h_exists_poly : ∀ m a, ∑ i, A m i * v a (X.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.vertical_independent (G' g) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ X.K X.K, d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔
        (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0 := by
  classical
  have hS' : bounded_height_framework.V.algebraic_independence_bounding.Field.basis_structure g X.totranscendence_data_diophantine_approximation_framework_2 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  obtain ⟨wronskian_valuation_bounds_2, term_wzxwjk, field_descent_to_valuation⟩ := lift_is_pointwise_bounded hG g
  have h_g_dominates : g ≤ G g := (hG.1.lower_tail_sup g).le
  obtain ⟨F, hsurj, hinj⟩ := matrix_solution_support_decomposition A
  have hw : ∀ f : F, ∃ w : Fin X.s → X.K, (∀ j, bounded_dependence_with_constant (G (G g)) X.y (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : F, w f' = if f' = f then 1 else 0 := by
    intro f
    have hT := hS'.size.2.2 (f : Fin X.s)
    have hint := (hL.1 (mk_indep_data X g hS) g _ _ hT hT).2.2.2.2.2
    have h0 : bounded_dependence_with_constant (G g) X.y (0 : X.K) := by simpa using hint 0 (by simp)
    have h1 : bounded_dependence_with_constant (G g) X.y (1 : X.K) := by simpa using hint 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin X.s) then 1 else 0)
    obtain ⟨c, hc, nu_sum_eq_m⟩ := hC (mk_indep_data X g hS) (G g) ⊤ (μ ⊕ F) (Fin X.s)
      (Sum.elim A fun f' i => if i = (f' : Fin X.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by simp only [Fintype.card_fin]; omega)
      (by
        rintro (m | f')
        · exact ⟨⟨IntermediateField.mem_top, h0⟩,
            fun j => ⟨IntermediateField.mem_top, approximation_monotone_in_degree_approximation_ring_operations h_g_dominates (hA m j)⟩⟩
        · refine ⟨⟨IntermediateField.mem_top, ?_⟩, fun j => ⟨IntermediateField.mem_top, ?_⟩⟩ <;>
            dsimp only [Sum.elim_inr] <;> split_ifs <;> assumption)
      ⟨x, by
        rintro (m | f')
        · simpa using hx m
        · simp [hxF _ f'.2]⟩
    exact ⟨c, fun j => (hc j).2, fun m => by simpa using nu_sum_eq_m (.inl m),
      fun f' => by simpa using nu_sum_eq_m (.inr f')⟩
  choose w h_witness_30 hz_2 h_aeval_eq_map using hw
  let U : F → Derivation ℚ X.K X.K := fun f => ∑ j, w f j • X.D j
  have h_vanishes_on_kappa : ∀ f, ∀ x ∈ X.κ, U f x = 0 := fun f => derivation_combo_vanishes_on_kappa X (w f)
  have hUT : ∀ f i, U f (X.T i) = w f i := fun f => derivation_combo_evaluates_on_T X (w f)
  let Q : Submodule X.K (Derivation ℚ X.K X.K) :=
    { carrier := {d | (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0}
      add_mem' := by
        rintro d e ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ ⟨he1, e2_intertwining⟩
        refine ⟨fun x hx => by simp [moller_column_decomposition x hx, he1 x hx], fun m => ?_⟩
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, modular_difference_expression_derivative m, e2_intertwining m, add_zero]
      zero_mem' := ⟨fun x _ => by simp, fun m => by simp⟩
      smul_mem' := by
        rintro c d ⟨moller_column_decomposition, modular_difference_expression_derivative⟩
        refine ⟨fun x hx => by simp [moller_column_decomposition x hx], fun m => ?_⟩
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, modular_difference_expression_derivative m, mul_zero] }
  let t₀ : Set (Derivation ℚ X.K X.K) := Set.range v ∪ Set.range U
  have h_t0_subset_q : t₀ ⊆ Q := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨h_generic.1 a, fun m => h_exists_poly m a⟩
    · exact ⟨h_vanishes_on_kappa f, fun m => by simp only [hUT]; exact hz_2 f m⟩
  have h_valuation_cond_3 : ∀ d ∈ t₀, ∀ i, bounded_dependence_with_constant (G' g) X.y (d (X.T i)) := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩) i
    · exact approximation_monotone_in_degree_approximation_ring_operations wronskian_valuation_bounds_2 (h_generic.2.2 a i)
    · rw [hUT]
      exact approximation_monotone_in_degree_approximation_ring_operations field_descent_to_valuation (h_witness_30 f i)
  have v_injective : Function.Injective v := h_generic.2.1.injective
  obtain ⟨b, hbt, quadratic_form_bound_by_rank, product_valuation_bound_relation_valuation_construction, hb⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff v_injective).2 h_generic.2.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hbt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ X.K X.K := fun k => (e k : Derivation ℚ X.K X.K)
  have hu : ∀ k, u k ∈ b \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have u_injective_x : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = b := by
    rw [Set.Sum.elim_range]
    have : Set.range u = b \ Set.range v := by
      ext d
      constructor
      · rintro ⟨k, rfl⟩
        exact hu k
      · intro hd
        exact ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩
    rw [this, Set.union_sdiff_cancel quadratic_form_bound_by_rank]
  have coeff_zero_injective : Function.Injective (Sum.elim v u) :=
    v_injective.sumElim u_injective_x (fun a k h => (hu k).2 ⟨a, h⟩)
  have hli : LinearIndependent X.K (Sum.elim v u) := (linearIndepOn_id_range_iff coeff_zero_injective).1 (by rw [hrange]; exact hb)
  have h_deformation : Submodule.span X.K (Set.range (Sum.elim v u)) = Submodule.span X.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 product_valuation_bound_relation_valuation_construction)
  have hmem : ∀ a, Sum.elim v u a ∈ t₀ := fun a => hbt (hrange.subset (Set.mem_range_self a))
  refine ⟨_, u, ⟨fun a x hx => (h_t0_subset_q (hmem a)).1 x hx, hli, fun a i => h_valuation_cond_3 _ (hmem a) i⟩, fun d => ?_⟩
  rw [h_deformation]
  constructor
  · intro hd
    exact Submodule.span_le.2 h_t0_subset_q hd
  · rintro ⟨moller_column_decomposition, modular_difference_expression_derivative⟩
    have exp_nilpotent_intertiner : d = ∑ f : F, d (X.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : F, d (X.T f) • U f) (X.T i)) (fun m => ?_) (fun f hf => ?_)
      · refine derivation_vanishes_if_generators_vanish X hV _ (fun x hx => ?_) (fun i => congrFun hy i)
        simp [moller_column_decomposition x hx, h_vanishes_on_kappa _ x hx]
      · simp only [Derivation.sub_apply, sum_derivation_apply, hUT, mul_sub, Finset.sum_sub_distrib, modular_difference_expression_derivative m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hz_2 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : F => h_aeval_eq_map f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [exp_nilpotent_intertiner]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

theorem lift_preservation_main_result_nullstellensatz_lift_framework : lift_preserves_derivation_span_characterization := by
  intro hV G G' hG hL hC X g κ _ v hS h_generic
  exact ⟨plus_two_bounded_by_l X hV v h_generic.1 h_generic.2.1,
    fun a f hf => approximation_monotone_in_degree_approximation_ring_operations (lift_is_pointwise_bounded hG g).2.1 (approx_D X hL hS v h_generic a f hf),
    fun c hc a => approximation_monotone_in_degree_approximation_ring_operations (lift_is_pointwise_bounded hG g).2.1 (derivation_combo_coefficient_height_bound X hV hC hS v h_generic c hc a),
    fun μ A hA h_exists_poly => extend_derivations_with_linear_constraints X hV hG hL hC hS v h_generic μ A hA h_exists_poly⟩

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
