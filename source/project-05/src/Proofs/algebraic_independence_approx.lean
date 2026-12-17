module
public import Proofs.transcendence_setup
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.number_field_setup
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable (S : number_field_setup) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ]

private theorem degree_one_lower_bound {σ : Type} {t : σ → L} {g : ℕ} (h : bounded_algebraic_dependence g t) : 1 ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := h
  by_contra hg
  have h0 : H.totalDegree = 0 := by have := hb.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  exact hH (by rw [h0, hz, map_zero])

theorem algebraic_independence_transfer_transcendence_setup {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ) (y : τ → L) :
    bounded_dependence_with_constant g y (algebraMap S.k L θ) := by
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨μ, hμ, hb, hz⟩ := hD.2.1
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap S.k L θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap S.k L ∘ fun _ => θ := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem ratio_of_growing_elements {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) {g : ℕ} {y : τ → L} (hy : AlgebraicIndependent ℚ y)
    {n : Type} (w : n → L) (hw : ∀ i, bounded_dependence_with_constant g y (w i)) {a b : MvPolynomial n ℤ} (ha : bounded_height_number_field_structure g a)
    (hb : bounded_height_number_field_structure g b) (h0 : aeval w b ≠ 0) : bounded_dependence_with_constant (G g) y (aeval w a / aeval w b) :=
  (hG { K := L, τ := τ, y := y, indep := hy } g n).1 w _ hw ⟨a, b, ha, hb, h0, mul_div_cancel₀ _ h0⟩

private theorem aux_poly_eval_approximation {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {n : Type} (w : n → L) (hw : ∀ i, bounded_dependence_with_constant g y (w i))
    (a : Fin (S.r + 1) → MvPolynomial n ℤ) (ha : ∀ l, bounded_height_number_field_structure g (a l)) {P : S.G.pointed_stalk_hom L}
    (hP : P.compatibility_condition_extension_data_boundedness fun l => aeval w (a l)) : ∃ o z, S.ω.base_point_condition o z ∧ P.compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G g) y (z l) := by
  obtain ⟨o, ho, h0⟩ := hP.representative_satisfies_nonvanishing_condition
  have hP' := hP.smul (inv_ne_zero h0)
  refine ⟨o, (aeval w (a o))⁻¹ • fun l => aeval w (a l), ⟨ho, ?_, fun i => hP'.system_aeval_vanishing S.homogeneous i⟩,
    hP', fun l => ?_⟩
  · simp [h0]
  · have := ratio_of_growing_elements hG hy w hw (ha l) (ha o) h0
    simpa [div_eq_inv_mul] using this

theorem approximation_from_vanishing {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {P : S.G.pointed_stalk_hom L} {x : Fin (S.r + 1) → L} (hx : P.compatibility_condition_extension_data_boundedness x)
    (hs : ∀ l, bounded_dependence_with_constant g y (x l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ P.compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G g) y (z l) := by
  have h1 : 1 ≤ g := degree_one_lower_bound (hs 0)
  exact aux_poly_eval_approximation S hG hy x hs (fun l => X l) (fun l => (poly_variable_degree_bound l).mono h1) (by simpa using hx)

private theorem aeval_composition_option_elim (θ : S.k) (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → L)
    (q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ) :
    aeval x (aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q :
        MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) =
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem difference_approximation_leq {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) {g m : ℕ} (hgm : g ≤ m) {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.pointed_stalk_hom L}
    {x x' : Fin (S.r + 1) → L} (hx : P.compatibility_condition_extension_data_boundedness x) (hx' : Q.compatibility_condition_extension_data_boundedness x') (hs : ∀ l, bounded_dependence_with_constant m y (x l))
    (hs' : ∀ l, bounded_dependence_with_constant m y (x' l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (P - Q).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G m) y (z l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete L P Q x x' hx hx'
  obtain ⟨_, -, h_closed_bound⟩ := id hS
  choose q hq h_approx_2 using h_closed_bound j
  have hsub : (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x x') (S.G.law j l) := S.G.sound L P Q x x' hx hx' j l₀ hj
  have h_support_subset : (P - Q).compatibility_condition_extension_data_boundedness fun l =>
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) (Sum.elim x x')) (q l) := by
    convert hsub using 2 with l
    rw [← h_approx_2 l, aeval_composition_option_elim]
  refine aux_poly_eval_approximation S hG hy _ (fun o => ?_) q (fun l => (hq l).mono hgm) h_support_subset
  rcases o with _ | i | i
  · exact (algebraic_independence_transfer_transcendence_setup S hS y).mono hgm
  · exact hs i
  · exact hs' i

theorem difference_approximation {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) {g : ℕ} {θ : S.k} (hS : S.setup_satisfies_conditions g θ)
    {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.pointed_stalk_hom L} {x x' : Fin (S.r + 1) → L} (hx : P.compatibility_condition_extension_data_boundedness x)
    (hx' : Q.compatibility_condition_extension_data_boundedness x') (hs : ∀ l, bounded_dependence_with_constant g y (x l)) (hs' : ∀ l, bounded_dependence_with_constant g y (x' l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (P - Q).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G g) y (z l) :=
  difference_approximation_leq S hG le_rfl hS hy hx hx' hs hs'

private theorem negation_approximation {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.pointed_stalk_hom L}
    {x : Fin (S.r + 1) → L} (hx : P.compatibility_condition_extension_data_boundedness x) (hs : ∀ l, bounded_dependence_with_constant m y (x l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (-P).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[2] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := difference_approximation_leq S hG hgm hS hy hx hx hs hs
  have hm : m ≤ G m := (hG'.lower_tail_sup m).le
  obtain ⟨o, w, hw, sup_tangent_det_pos, hws⟩ := difference_approximation_leq S hG (hgm.trans hm) hS hy hz hx hzs fun l => (hs l).mono hm
  exact ⟨o, w, hw, by simpa using sup_tangent_det_pos, hws⟩

private theorem sum_approximation {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.pointed_stalk_hom L}
    {x x' : Fin (S.r + 1) → L} (hx : P.compatibility_condition_extension_data_boundedness x) (hx' : Q.compatibility_condition_extension_data_boundedness x') (hs : ∀ l, bounded_dependence_with_constant m y (x l))
    (hs' : ∀ l, bounded_dependence_with_constant m y (x' l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (P + Q).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[3] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := negation_approximation S hG hG' hgm hS hy hx' hs'
  have hm : m ≤ G^[2] m := hG'.le_iterate_self 2 m
  obtain ⟨o, w, hw, sup_tangent_det_pos, hws⟩ := difference_approximation_leq S hG (hgm.trans hm) hS hy hx hz (fun l => (hs l).mono hm) hzs
  exact ⟨o, w, hw, by simpa [sub_eq_add_neg] using sup_tangent_det_pos, hws⟩

theorem negation_approximation_single {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.pointed_stalk_hom L} {x : Fin (S.r + 1) → L}
    (hx : P.compatibility_condition_extension_data_boundedness x) (hs : ∀ l, bounded_dependence_with_constant g y (x l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (-P).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[2] g) y (z l) :=
  negation_approximation S hG hG' le_rfl hS hy hx hs

theorem sum_approximation_single {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.pointed_stalk_hom L}
    {x x' : Fin (S.r + 1) → L} (hx : P.compatibility_condition_extension_data_boundedness x) (hx' : Q.compatibility_condition_extension_data_boundedness x') (hs : ∀ l, bounded_dependence_with_constant g y (x l))
    (hs' : ∀ l, bounded_dependence_with_constant g y (x' l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (P + Q).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[3] g) y (z l) :=
  sum_approximation S hG hG' le_rfl hS hy hx hx' hs hs'

private theorem finite_sum_approximation_transcendence_setup {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) (n : ℕ)
    (P : Fin (n + 1) → S.G.pointed_stalk_hom L) (x : Fin (n + 1) → Fin (S.r + 1) → L) (hx : ∀ i, (P i).compatibility_condition_extension_data_boundedness (x i))
    (hs : ∀ i l, bounded_dependence_with_constant g y (x i l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (∑ i, P i).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[3 * (n + 1)] g) y (z l) := by
  induction n with
  | zero =>
    obtain ⟨o, z, hz, hPz, hzs⟩ := approximation_from_vanishing S hG hy (hx 0) (hs 0)
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  | succ n ih =>
    obtain ⟨-, z, -, hz, hzs⟩ := ih (fun i => P i.castSucc) (fun i => x i.castSucc) (fun i => hx _) fun i => hs _
    have hm : g ≤ G^[3 * (n + 1)] g := hG'.le_iterate_self _ g
    obtain ⟨o, w, hw, sup_tangent_det_pos, hws⟩ := sum_approximation S hG hG' hm hS hy hz (hx (Fin.last _)) hzs
      fun l => (hs _ l).mono hm
    refine ⟨o, w, hw, by rw [Fin.sum_univ_castSucc]; exact sup_tangent_det_pos, fun l => ?_⟩
    have e : 3 * (n + 1 + 1) = 3 + 3 * (n + 1) := by ring
    rw [e, Function.iterate_add_apply]
    exact hws l

theorem finite_sum_approximation_pos {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {n : ℕ} (hn : 0 < n)
    (P : Fin n → S.G.pointed_stalk_hom L) (x : Fin n → Fin (S.r + 1) → L) (hx : ∀ i, (P i).compatibility_condition_extension_data_boundedness (x i))
    (hs : ∀ i l, bounded_dependence_with_constant g y (x i l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (∑ i, P i).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[3 * n] g) y (z l) := by
  cases n with
  | zero => omega
  | succ n => exact finite_sum_approximation_transcendence_setup S hG hG' hS hy n P x hx hs

theorem scalar_multiple_approximation_transcendence_setup {G : ℕ → ℕ} (hG : size_bound_class.number_field_p_adic_transfer G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {θ : S.k}
    (hS : S.setup_satisfies_conditions g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hm : 0 < m) {P : S.G.pointed_stalk_hom L}
    {x : Fin (S.r + 1) → L} (hx : P.compatibility_condition_extension_data_boundedness x) (hs : ∀ l, bounded_dependence_with_constant g y (x l)) :
    ∃ o z, S.ω.base_point_condition o z ∧ (m • P).compatibility_condition_extension_data_boundedness z ∧ ∀ l, bounded_dependence_with_constant (G^[3 * m] g) y (z l) := by
  obtain ⟨o, z, h1, h2, h3⟩ := finite_sum_approximation_pos S hG hG' hS hy hm (fun _ => P) (fun _ => x) (fun _ => hx)
    fun _ => hs
  exact ⟨o, z, h1, by simpa using h2, h3⟩

theorem algebraic_independent_subfamily_transcendence_setup {G : ℕ → ℕ} (hG : size_bound_class.non_indep_bounded_is_small G) (hG' : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (hτ : Fintype.card τ ≤ g) (x : Fin (S.r + 1) → L) (hr : S.r + 1 ≤ g)
    (hs : ∀ l, bounded_dependence_with_constant g y (x l)) :
    ∃ T : Finset (Fin (S.r + 1)), AlgebraicIndependent ℚ (fun t : T => x t) ∧
      ∀ l, bounded_dependence_with_constant (G g) (fun t : T => x t) (x l) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset (Fin (S.r + 1)) => AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))) := (Finset.mem_filter.1 hT).2
  refine ⟨T, hTi, fun l => ?_⟩
  by_cases hl : l ∈ T
  · refine ⟨X none - X (some ⟨l, hl⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
    exact ((poly_variable_degree_bound _).sub_2 (poly_variable_degree_bound _)).mono (hG'.grows_at_least_b_plus_two g |>.trans' (by omega))
  · refine hG { K := L, τ := τ, y := y, indep := hy } g (Option T) _ ⟨hτ, ?_, fun o => ?_⟩ fun hind => ?_
    · have : T.card ≤ S.r := by
        have := Finset.card_le_card (Finset.subset_univ T)
        have h2 : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hl (h ▸ Finset.mem_univ l)⟩
        have := Finset.card_lt_card h2
        simp at this
        omega
      simp
      omega
    · rcases o with _ | t
      · exact hs l
      · exact hs t
    · have pred_trace := (AlgebraicIndependent.option_iff.1 hind).2
      have h_algebraic_indep : AlgebraicIndepOn ℚ x (insert l (T : Set (Fin (S.r + 1)))) :=
        hTi.insert (by rwa [Set.image_eq_range])
      have := hmax (insert l T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using h_algebraic_indep⟩)
      rw [Finset.card_insert_of_notMem hl] at this
      omega

theorem alg_indep_over_E_iff_Q [Algebra S.E L] {n : Type} (x : n → L) :
    AlgebraicIndependent S.E x ↔ AlgebraicIndependent ℚ x := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact ⟨fun h => h.restrictScalars (algebraMap ℚ S.E).injective, fun h => h.extendScalars S.E⟩

end valuation_height_bounds_4.derivation_height_main.number_field_setup
