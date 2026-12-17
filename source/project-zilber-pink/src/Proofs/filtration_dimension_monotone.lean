import Proofs.covering_existence_bounds
import Proofs.cross_ratio_derivation
import Proofs.ackermann_approximation_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.Y
open matrix_quadratic_form_bounds Matrix MvPolynomial group_action_lie_algebra
variable {g : ℕ} {𝓕 : Set (triplet_structure g → ℂ)} {Γ : Subgroup (multiplicative_submultiplicative g)} {S V W W' : Set (triplet_structure g)}

theorem sub_2 (h : ring_like_structure_on_relation 𝓕 W) : W ⊆ symm_implies g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem bounded_on (h : structural_properties 𝓕 Γ) (W) : BddAbove (irreducible_chain_indices 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, sub_2 (h2 i).1.1⟩⟩)

theorem dim_bound_for_special_set (h : structural_properties 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (bounded_on h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem strict_subset_increases_dim (h : structural_properties 𝓕 Γ) (a : is_irreducible_component_irreducible_component_dimension_3 𝓕 W) (b : is_irreducible_component_irreducible_component_dimension_3 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := irreducible_chain_indices 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (bounded_on h W)
  unfold dim
  generalize sSup (irreducible_chain_indices 𝓕 W) = n at c h1 h2
  refine le_csSup (bounded_on h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem exists_maximal_element (h : structural_properties 𝓕 Γ) {P : Set (triplet_structure g) → Prop} (hP : ∀ Y, P Y → is_irreducible_component_irreducible_component_dimension_3 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => dim_bound_for_special_set h (sub_2 (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (strict_subset_increases_dim h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem gl_rep_one (τ : triplet_structure g) : multiplicative_action_instance (1 : matrix_over g ℤ) τ = τ := by
  rw [multiplicative_action_instance, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem action_preserves_subgroup_covering_existence_bounds (h : structural_properties (eval_family_on_support Γ) Γ) (c : ring_like_structure_on_relation (eval_family_on_support Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = multiplicative_action_instance γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨sub_2 (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem compact_preimage_extraction (h : structural_properties (eval_family_on_support Γ) Γ) (hV : is_irreducible_component_irreducible_component_dimension_3 (eval_family_on_support Γ) V) (l : IsLeast {S | schneider_transcendence_height Γ S ∧ V ⊆ S} S) {T τ}
    (t : schneider_transcendence_height Γ T) (d : dim (eval_family_on_support Γ) V + dim (eval_family_on_support Γ) T < dim (eval_family_on_support Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W ∧ τ ∈ W ∧ dim (eval_family_on_support Γ) W < dim (eval_family_on_support Γ) V := by
  obtain ⟨W, w_of_EE_identity, ⟨a, b, c⟩, w_of_WEx_identity⟩ := exists_maximal_element h (P := fun Y => is_irreducible_component_irreducible_component_dimension_3 (eval_family_on_support Γ) Y ∧ Y ⊆ V ∧
    codimension_irreducible_component_dimension_3 (eval_family_on_support Γ) Γ Y ≤ dim (eval_family_on_support Γ) T) (fun _ p => p.1) ⟨h.1 τ (sub_2 hV.1 hτ.1), action_preserves_subgroup_covering_existence_bounds h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = multiplicative_action_instance γ.1 τ} ⊆ S ∧ dim (eval_family_on_support Γ) S = n})
        ⟨T, t, action_preserves_subgroup_covering_existence_bounds h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [codimension_irreducible_component_dimension_3]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (w_of_WEx_identity ⟨y, s2, n.trans c⟩ s1.1)⟩, w_of_EE_identity ⟨1, Γ.one_mem, (gl_rep_one τ).symm⟩,
    strict_subset_increases_dim h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim (eval_family_on_support Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := dim_bound_for_special_set h (l.2 ⟨a', b'⟩)
  simp only [codimension_irreducible_component_dimension_3] at c
  omega

theorem eval_homogeneous_scaling_covering_existence_bounds {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem eval_homogeneous_normalize {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← eval_homogeneous_scaling_covering_existence_bounds hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem specialized_aeval {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, eval_homogeneous_normalize hP h0, h, mul_zero, mul_zero, map_zero]
theorem root_ratio_in_subfield_extension (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : complex_structure_matrix K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : graded_finite_generation.field_data K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (specialized_aeval hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((eval_homogeneous_normalize hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem finite_set_of_extension_elements (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, graded_finite_generation.field_data K n {x i}) :
    graded_finite_generation.field_data K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, choice_q_H_pi_bound⟩ := ih
    obtain ⟨L', _, m_divisible_by_three, choice_cp_log_q_bound⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 m_divisible_by_three
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (choice_cp_log_q_bound rfl)) fun y hy => (le_sup_left : L ≤ _) (choice_q_H_pi_bound hy)
theorem rename_preserves_coefficients_in_subfield (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))}

theorem relation_implies_property (h : structural_properties (eval_family_on_support Γ) Γ) (f : bounded_separated_set_def Γ K M ω ω' V) : def_maximal_existence Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => schneider_transcendence_height Γ Y ∧ Y ⊆ V) Q} ⊆ {W | is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have matrix_right_inverse := Nat.sInf_le (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ Q ⊆ S ∧ dim (eval_family_on_support Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, matrix_left_inverse⟩ := Nat.sInf_mem (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim (eval_family_on_support Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := strict_subset_increases_dim h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [codimension_irreducible_component_dimension_3]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, q_bracket_bound, pm_identity⟩ := exists_maximal_element h (P := fun Y => schneider_transcendence_height Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 pm_identity, q_bracket_bound⟩

theorem strengthened_construction_with_nonvanishing (h : structural_properties (eval_family_on_support Γ) Γ) (hn : ∀ τ ∈ symm_implies g, rational_theta_series M τ ≠ 0) (f : bounded_separated_set_def Γ K M ω ω' V) :
    finite_exceptional_set_property Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (triplet_structure g)) (hW : is_maximal_irreducible_in (eval_family_on_support Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := compact_preimage_extraction h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = multiplicative_action_instance γ.1 x} := fun x hx => by_contra fun n => by
    have := strict_subset_increases_dim h (h.1 _ (sub_2 o.1.1 hx)) o.1 ⟨action_preserves_subgroup_covering_existence_bounds h o.1.1 hx, n⟩
    omega
  obtain ⟨combine_tori, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (eval_family_on_support Γ) W = 0 by omega] at combine_tori
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (action_preserves_subgroup_covering_existence_bounds h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (sub_2 hV.1 hτ.1))
  obtain ⟨L, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := finite_set_of_extension_elements K.toSubfield Finset.univ (growth_factor_growth_sequence_moments M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := combine_tori ![c₀, i]
    obtain ⟨L, a, b, c⟩ := root_ratio_in_subfield_extension K.toSubfield matrix_left_inverse unit_shift_lemma (x := rational_theta_series M τ ∘ ![c₀, i]) h0 (pair_four_eq_neg_2 τ m)
    exact ⟨L, a, b.trans (Nat.le_floor matrix_right_inverse), c⟩
  refine ⟨L, l1, by simpa [two_mul] using choice_q_H_pi_bound, fun c₁ c => ?_⟩
  have := div_mem (m_divisible_by_three ⟨c, Finset.mem_univ c, rfl⟩) (m_divisible_by_three ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [growth_factor_growth_sequence_moments, growth_factor_growth_sequence_moments, div_div_div_cancel_right₀ h0] at this

theorem indep_2 (f : symplectic_structure) (hl : filtration_pair g M 𝒯) (hG : galois_conjugation_condition g M) (hΓ : Over Γ M) (hV : is_irreducible_component_irreducible_component_dimension_3 (eval_family_on_support Γ) V) :
    ∃ c : Fin (dim (eval_family_on_support Γ) V + 1) → separating_model_data g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (eval_family_on_support Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (rational_theta_series M τ ∘ c) P = 0) → P = 0 := by
  have infimum_related_value := f.exists_reduction g M 𝒯 hl
  obtain ⟨hno, proj_second_component⟩ := f.dimension_equals_height _ _ _ _ _ infimum_related_value
  obtain ⟨-, -, hidx, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, hinv, -, -⟩ := f.diff_order_2 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (orbit_closure_filter.orbit_quotient_minimal_set_correspondence (a := fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) (W' := V) (f.analytic_class_char_2 g M 𝒯 hl Γ hΓ) f.height_bound_implies_2 hno
    (fun τ hτ => ⟨group_action_identity_group_action_lie_algebra_3 f.gram_det_bounds τ, fun γ _ => ⟨group_action_preserves_subset f.gram_det_bounds γ hτ, fun δ _ => group_action_mul_compat_group_action_lie_algebra f.gram_det_bounds δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_index_orbit_finiteness f.gram_det_bounds hidx hinv Γ hW, fun γ _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation γ W hW⟩)
    (fun S hS γ _ => (f.spec_condition_b_2 g M 𝒯 hl).2.1 S hS γ) (orbit_equiv_characterization f.gram_det_bounds hl hΓ)
    (f.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ infimum_related_value (f.linearization_hypotheses g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (infimum_related_value.ne τ₀ (sub_2 hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.smoothness_lifted_2 _ _ (((f.clifford_identities _ _ _ _ _ infimum_related_value).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (eval_family_on_support Γ) V)).1
    (d.symm.trans (proj_second_component W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => specialized_aeval hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (eval_family_on_support Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((eval_homogeneous_normalize hP (x := rational_theta_series M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem property_from_construction (x : symplectic_structure) (hl : filtration_pair g M 𝒯) (hG : galois_conjugation_condition g M) (hΓ : Over Γ M) (h : structural_properties (eval_family_on_support Γ) Γ)
    (f : bounded_separated_set_def Γ K M ω ω' V) : dimension_decrease_covering Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := indep_2 x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (eval_family_on_support Γ) W < dim (eval_family_on_support Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (eval_family_on_support Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (rational_theta_series M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (eval_family_on_support Γ) W + 2 ≤ dim (eval_family_on_support Γ) V + 1 := by omega
    obtain ⟨e, P, matrix_right_inverse, matrix_left_inverse, ⟨⟨k, unit_shift_lemma, pair_four_eq_neg_2⟩, K_difference_in_span⟩, bounded_isotropic_set_cardinality⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 unit_shift_lemma).trans matrix_right_inverse, fun e => matrix_left_inverse (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), pair_four_eq_neg_2.rename_isHomogeneous, rename_preserves_coefficients_in_subfield K.toSubfield _ K_difference_in_span, fun τ hτ => by
        rw [eval_rename]; exact bounded_isotropic_set_cardinality τ hτ⟩
  choose! k P p1 p2 two_pow_le_ack_three pow_four_le_two_pow ad_H_is_diagonalizable using key
  have hom := IsHomogeneous.prod s P k two_pow_le_ack_three
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    rename_preserves_coefficients_in_subfield K.toSubfield _ (bounded_lattice_approximation.coeff_prod_in_subfield (K := K.toSubfield) s P pow_four_le_two_pow)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := compact_preimage_extraction h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (ad_H_is_diagonalizable W hW τ m)

theorem property_from_data (x : symplectic_structure) (zp : main_subgroup_property) (hl : filtration_pair g M 𝒯) (hG : galois_conjugation_condition g M) {C κ} (b : height_bounded_by g M C κ) : subalgebra_extension_existence g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨relation_implies_property h f, property_from_construction x hl hG hΓ h f, strengthened_construction_with_nonvanishing h (x.exists_reduction g M 𝒯 hl).ne f⟩

theorem univ_case_consequence (x : symplectic_structure) (zp : main_subgroup_property) (hG : self_referential_minimal_divisor) (u : approximation_growth_bounds.uniform_bounded_degree) : uniform_bounded_degree := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.forall_g_base g).tower_le_prod (hG g)).tower_le_prod (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, property_from_data x zp l ga b⟩
theorem property_from_good (x : symplectic_structure) (zp : main_subgroup_property) (good : base_data_existence_prop) (e : approximation_growth_bounds.reduction_axioms) : reduction_axioms := fun g M hM hd =>
  property_from_data x zp (good g M hM hd).compatible_structure_canonical_family (good g M hM hd).p_adic_main_theorem (e g M hM hd)

theorem main_result_covering_existence_bounds (x : symplectic_structure) (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) (good : base_data_existence_prop) (existence_of_bounded_coefficients_bounded_approximation_properties_3 : analytic_bound_hypothesis) (modular_form_norm_estimates : combined_conditions_hold_approximation_growth_bounds)
    (eqn : main_estimate_from_conditions) (ht : large_radius_conclusion) (cast_to_complex : final_estimate) : galois_automorphisms_alg_closure := by
  intro g M hM hd Γ hΓ d τ hτ total_coeff_degree
  have h_mu_property := good g M hM hd
  generalize hb : E 20 M = b at h_mu_property
  have f_preserves_bound := h_mu_property.tower_one_lower_bound
  obtain ⟨e1, e2⟩ := modular_form_norm_estimates g M b h_mu_property
  have lv : number_theoretic_transfer.OpSubgroupStructure g M := ⟨dvd_trans ⟨4, rfl⟩ h_mu_property.dvd, ⟨_, h_mu_property.compatible_structure_canonical_family, hq g M hM⟩, h_mu_property.p_adic_main_theorem, _, e1⟩
  have h := ht g M _ lv ⟨h_mu_property.mono (E_geq_R_monotone_lower_bound 30 b), e1, (eqn g M b h_mu_property lv).mono (up le_rfl)⟩
  rw [E_add_cancel] at h
  have c := cast_to_complex g M _ (f_preserves_bound.E _) (le_R_implies_le_E _ h_mu_property.g_le_b) hM (le_R_implies_le_E _ h_mu_property.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_add_cancel] at c
  have ad_scaling_real_extended : (0 : ℝ) < N.truncated_composition_in_kernel g := by exact_mod_cast N.positivity_siegel_theta_bound_2 g
  have monomial_inverse_map : lie_lattice_approximation_property g (1 / N.truncated_composition_in_kernel g) (E (3 + (40 + 30)) b) := (existence_of_bounded_coefficients_bounded_approximation_properties_3 g _ b f_preserves_bound h_mu_property.g_le_b (one_div_pos.2 ad_scaling_real_extended)
    (by rw [one_div, inv_inv]; exact_mod_cast h_mu_property.red.2.2)).mono (le_E_up_real le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ entropy_bound_function M := by
    refine le_trans (approximate_function f_preserves_bound (Le.add (Le.mul Le.rational_num_bound (Le.le_of_le_R le_rfl)) Le.rational_num_bound)) ?_
    rw [← hb, E_add_cancel]
    exact (E_ackermann5_bound (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c monomial_inverse_map k
  generalize entropy_bound_function M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ total_coeff_degree
  obtain ⟨-, t1, t2⟩ := x.spec_condition_b_2 g M _ h_mu_property.compatible_structure_canonical_family
  obtain ⟨l, -, sum_bounded_by_next_growth⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, k_leq_R_bound, -⟩ := total_coeff_degree
    exact Module.finrank_pos.trans_le k_leq_R_bound
  refine ⟨jet_universe_contains_special_set Γ (neighborhood_set_construction M τ), ⟨⟨(orbit_equiv_characterization x.gram_det_bounds h_mu_property.compatible_structure_canonical_family hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (gl_rep_one τ).symm⟩,
    fun S' hS' => ?_⟩, main_bound x h_mu_property.compatible_structure_canonical_family hΓ (fun τ hτ => (h_mu_property.red.1 τ hτ).imp fun _ => h_mu_property.red.2.1 _) monomial_inverse_map
      ((sum_bounded_by_next_growth n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (orbit_equiv_characterization x.gram_det_bounds h_mu_property.compatible_structure_canonical_family hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (group_action_mul_compat_group_action_lie_algebra x.gram_det_bounds δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact group_action_preserves_subset x.gram_det_bounds ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end approximation_growth_bounds.Y
