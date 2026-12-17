import Proofs.covering_existence_bounds
import Proofs.cross_ratio_derivation
import Proofs.ackermann_approximation_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.Y
open matrix_quadratic_form_bounds Matrix MvPolynomial group_action_lie_algebra
variable {g : ℕ} {𝓕 : Set (valuation_ring_structure g → ℂ)} {Γ : Subgroup (multiplicative_submultiplicative g)} {S V W W' : Set (valuation_ring_structure g)}

theorem sub_2 (h : ring_like_structure_on_relation 𝓕 W) : W ⊆ symm_implies g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem bounded_on (h : soundness_predicate 𝓕 Γ) (W) : BddAbove (irreducible_chain_indices 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, sub_2 (h2 i).1.1⟩⟩)

theorem prime_ideal_dim_bound (h : soundness_predicate 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (bounded_on h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem strict_subset_increases_dim (h : soundness_predicate 𝓕 Γ) (a : is_irreducible_component_irreducible_component_dimension_3 𝓕 W) (b : is_irreducible_component_irreducible_component_dimension_3 𝓕 W') (s : W ⊂ W') :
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

theorem exists_maximal_element (h : soundness_predicate 𝓕 Γ) {P : Set (valuation_ring_structure g) → Prop} (hP : ∀ Y, P Y → is_irreducible_component_irreducible_component_dimension_3 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => prime_ideal_dim_bound h (sub_2 (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (strict_subset_increases_dim h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem mulVec_one_x (τ : valuation_ring_structure g) : H_det_one (1 : real_matrix g ℤ) τ = τ := by
  rw [H_det_one, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem action_preserves_subgroup_covering_existence_bounds (h : soundness_predicate (triple_from_pair Γ) Γ) (c : ring_like_structure_on_relation (triple_from_pair Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = H_det_one γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨sub_2 (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem exists_power_divisibility (h : soundness_predicate (triple_from_pair Γ) Γ) (hV : is_irreducible_component_irreducible_component_dimension_3 (triple_from_pair Γ) V) (l : IsLeast {S | schneider_transcendence_height Γ S ∧ V ⊆ S} S) {T τ}
    (t : schneider_transcendence_height Γ T) (d : dim (triple_from_pair Γ) V + dim (triple_from_pair Γ) T < dim (triple_from_pair Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, is_maximal_irreducible_in (triple_from_pair Γ) Γ V W ∧ τ ∈ W ∧ dim (triple_from_pair Γ) W < dim (triple_from_pair Γ) V := by
  obtain ⟨W, period_matrix_col0, ⟨a, b, c⟩, period_matrix_col1⟩ := exists_maximal_element h (P := fun Y => is_irreducible_component_irreducible_component_dimension_3 (triple_from_pair Γ) Y ∧ Y ⊆ V ∧
    codimension_irreducible_component_dimension_3 (triple_from_pair Γ) Γ Y ≤ dim (triple_from_pair Γ) T) (fun _ p => p.1) ⟨h.1 τ (sub_2 hV.1 hτ.1), action_preserves_subgroup_covering_existence_bounds h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = H_det_one γ.1 τ} ⊆ S ∧ dim (triple_from_pair Γ) S = n})
        ⟨T, t, action_preserves_subgroup_covering_existence_bounds h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [codimension_irreducible_component_dimension_3]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (period_matrix_col1 ⟨y, s2, n.trans c⟩ s1.1)⟩, period_matrix_col0 ⟨1, Γ.one_mem, (mulVec_one_x τ).symm⟩,
    strict_subset_increases_dim h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim (triple_from_pair Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := prime_ideal_dim_bound h (l.2 ⟨a', b'⟩)
  simp only [codimension_irreducible_component_dimension_3] at c
  omega

theorem eval_scalar_mul_homogeneous_matrix_quadratic_forms {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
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
  rw [← eval_scalar_mul_homogeneous_matrix_quadratic_forms hP]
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
    obtain ⟨L, _, l1, sum_type_cardinality_bound⟩ := ih
    obtain ⟨L', _, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 H1_pi_plus_terms_le_exp_T
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (cp_log_q_times_H1_pi_le_q_times rfl)) fun y hy => (le_sup_left : L ≤ _) (sum_type_cardinality_bound hy)
theorem rename_preserves_coefficients_in_subfield (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))}

theorem main_construction_from_hypothesis (h : soundness_predicate (triple_from_pair Γ) Γ) (f : minimal_prime_property Γ K M ω ω' V) : covering_existence_property Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => schneider_transcendence_height Γ Y ∧ Y ⊆ V) Q} ⊆ {W | is_maximal_irreducible_in (triple_from_pair Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have nat_index_eq := Nat.sInf_le (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ Q ⊆ S ∧ dim (triple_from_pair Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, pair_two_eq_add⟩ := Nat.sInf_mem (s := {n | ∃ S, schneider_transcendence_height Γ S ∧ W ⊆ S ∧ dim (triple_from_pair Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := strict_subset_increases_dim h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [codimension_irreducible_component_dimension_3]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, field_extension_valuation_closure, existence_of_t_and_pi⟩ := exists_maximal_element h (P := fun Y => schneider_transcendence_height Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 existence_of_t_and_pi, field_extension_valuation_closure⟩

theorem strengthened_construction_with_nonvanishing (h : soundness_predicate (triple_from_pair Γ) Γ) (hn : ∀ τ ∈ symm_implies g, rational_theta_series M τ ≠ 0) (f : minimal_prime_property Γ K M ω ω' V) :
    finite_set_approximation_one_dim Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (valuation_ring_structure g)) (hW : is_maximal_irreducible_in (triple_from_pair Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := exists_power_divisibility h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = H_det_one γ.1 x} := fun x hx => by_contra fun n => by
    have := strict_subset_increases_dim h (h.1 _ (sub_2 o.1.1 hx)) o.1 ⟨action_preserves_subgroup_covering_existence_bounds h o.1.1 hx, n⟩
    omega
  obtain ⟨snd_equivariant_maps_and_constructible_functions_2, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (triple_from_pair Γ) W = 0 by omega] at snd_equivariant_maps_and_constructible_functions_2
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (action_preserves_subgroup_covering_existence_bounds h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (sub_2 hV.1 hτ.1))
  obtain ⟨L, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T⟩ := finite_set_of_extension_elements K.toSubfield Finset.univ (boltzmann_factor M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, nat_index_eq, pair_two_eq_add, pair_three_eq_mul, pair_four_eq_neg⟩ := snd_equivariant_maps_and_constructible_functions_2 ![c₀, i]
    obtain ⟨L, a, b, c⟩ := root_ratio_in_subfield_extension K.toSubfield pair_two_eq_add pair_three_eq_mul (x := rational_theta_series M τ ∘ ![c₀, i]) h0 (pair_four_eq_neg τ m)
    exact ⟨L, a, b.trans (Nat.le_floor nat_index_eq), c⟩
  refine ⟨L, l1, by simpa [two_mul] using sum_type_cardinality_bound, fun c₁ c => ?_⟩
  have := div_mem (H1_pi_plus_terms_le_exp_T ⟨c, Finset.mem_univ c, rfl⟩) (H1_pi_plus_terms_le_exp_T ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [boltzmann_factor, boltzmann_factor, div_div_div_cancel_right₀ h0] at this

theorem indep_pair_indep (f : lie_algebra_slice_axioms_bundle) (hl : filtration_pair g M 𝒯) (hG : galois_conjugation_condition g M) (hΓ : Over Γ M) (hV : is_irreducible_component_irreducible_component_dimension_3 (triple_from_pair Γ) V) :
    ∃ c : Fin (dim (triple_from_pair Γ) V + 1) → extended_index_type_sieve_bilinear_intersection_axioms g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (triple_from_pair Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (rational_theta_series M τ ∘ c) P = 0) → P = 0 := by
  have infimum_related_value := f.exists_reduction g M 𝒯 hl
  obtain ⟨hno, kronecker_2⟩ := f.dimension_equals_height_2 _ _ _ _ _ infimum_related_value
  obtain ⟨-, -, hidx, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hinv, -, -⟩ := f.diff_order g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (orbit_closure_filter.orbit_quotient_minimal_set_correspondence (a := fun (γ : multiplicative_submultiplicative g) τ => H_det_one γ.1 τ) (W' := V) (f.analytic_class_char_2 g M 𝒯 hl Γ hΓ) f.height_bound_implies_2 hno
    (fun τ hτ => ⟨matrix_linear_map_one f.gram_det_bounds τ, fun γ _ => ⟨action_closure f.gram_det_bounds γ hτ, fun δ _ => matrix_linear_map_comp f.gram_det_bounds δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_orbit_under_subgroup f.gram_det_bounds hidx hinv Γ hW, fun γ _ => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat γ W hW⟩)
    (fun S hS γ _ => (f.spec_condition_b_2 g M 𝒯 hl).2.1 S hS γ) (orbit_equiv_characterization f.gram_det_bounds hl hΓ)
    (f.gaussian_sum_period_domain _ _ _ _ _ _ _ _ _ infimum_related_value (f.linearization_hypotheses g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (infimum_related_value.ne τ₀ (sub_2 hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.smoothness_lifted _ _ (((f.clifford_identities _ _ _ _ _ infimum_related_value).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (triple_from_pair Γ) V)).1
    (d.symm.trans (kronecker_2 W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => specialized_aeval hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (triple_from_pair Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((eval_homogeneous_normalize hP (x := rational_theta_series M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem property_from_construction (x : lie_algebra_slice_axioms_bundle) (hl : filtration_pair g M 𝒯) (hG : galois_conjugation_condition g M) (hΓ : Over Γ M) (h : soundness_predicate (triple_from_pair Γ) Γ)
    (f : minimal_prime_property Γ K M ω ω' V) : multivariate_polynomial_vanishing_bound_covering_existence_bounds Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := indep_pair_indep x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (triple_from_pair Γ) W < dim (triple_from_pair Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (triple_from_pair Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (rational_theta_series M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (triple_from_pair Γ) W + 2 ≤ dim (triple_from_pair Γ) V + 1 := by omega
    obtain ⟨e, P, nat_index_eq, pair_two_eq_add, ⟨⟨k, pair_three_eq_mul, pair_four_eq_neg⟩, pair_five_eq_inv⟩, bounded_isotropic_set_cardinality⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 pair_three_eq_mul).trans nat_index_eq, fun e => pair_two_eq_add (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), pair_four_eq_neg.rename_isHomogeneous, rename_preserves_coefficients_in_subfield K.toSubfield _ pair_five_eq_inv, fun τ hτ => by
        rw [eval_rename]; exact bounded_isotropic_set_cardinality τ hτ⟩
  choose! k P p1 p2 main_composite_result_height_bounds primrec2_pair_fst primrec2_const_second using key
  have hom := IsHomogeneous.prod s P k main_composite_result_height_bounds
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    rename_preserves_coefficients_in_subfield K.toSubfield _ (proper_valuation_subring.coeff_prod_in_subfield (K := K.toSubfield) s P primrec2_pair_fst)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := exists_power_divisibility h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (primrec2_const_second W hW τ m)

theorem property_from_data (x : lie_algebra_slice_axioms_bundle) (zp : main_subgroup_property) (hl : filtration_pair g M 𝒯) (hG : galois_conjugation_condition g M) {C κ} (b : height_bounded_by g M C κ) : subalgebra_extension_existence g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨main_construction_from_hypothesis h f, property_from_construction x hl hG hΓ h f, strengthened_construction_with_nonvanishing h (x.exists_reduction g M 𝒯 hl).ne f⟩

theorem univ_case_consequence (x : lie_algebra_slice_axioms_bundle) (zp : main_subgroup_property) (hG : field_automorphism_compatibility) (u : approximation_growth_bounds.separating_polynomial_property_bounded_degree_variety_conjectures) : separating_polynomial_property_bounded_degree_variety_conjectures := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.forall_g_base g).holds_for_and (hG g)).holds_for_and (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, property_from_data x zp l ga b⟩
theorem property_from_good (x : lie_algebra_slice_axioms_bundle) (zp : main_subgroup_property) (good : base_data_existence_prop) (e : approximation_growth_bounds.reduction_axioms) : reduction_axioms := fun g M hM hd =>
  property_from_data x zp (good g M hM hd).fin_prod_embedding (good g M hM hd).implies_4 (e g M hM hd)

theorem main_result_covering_existence_bounds (x : lie_algebra_slice_axioms_bundle) (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) (good : base_data_existence_prop) (existence_of_bounded_coefficients_bounded_approximation_properti : analytic_bound_hypothesis) (monoid_inequality_bound : combined_conditions_hold_approximation_growth_bounds)
    (eqn : main_estimate_from_conditions) (ht : alternative_bound_from_bundle) (cast_to_complex : final_estimate) : galois_automorphisms_alg_closure := by
  intro g M hM hd Γ hΓ d τ hτ total_coeff_degree
  have gt_implies_trivial_gt := good g M hM hd
  generalize hb : E 20 M = b at gt_implies_trivial_gt
  have sc_iterate_predicate := gt_implies_trivial_gt.sigma_tendsto_at_top
  obtain ⟨e1, e2⟩ := monoid_inequality_bound g M b gt_implies_trivial_gt
  have lv : number_theoretic_transfer.growth_parameters g M := ⟨dvd_trans ⟨4, rfl⟩ gt_implies_trivial_gt.dvd, ⟨_, gt_implies_trivial_gt.fin_prod_embedding, hq g M hM⟩, gt_implies_trivial_gt.implies_4, _, e1⟩
  have h := ht g M _ lv ⟨gt_implies_trivial_gt.mono (E_geq_R_monotone_lower_bound 30 b), e1, (eqn g M b gt_implies_trivial_gt lv).mono (up le_rfl)⟩
  rw [E_add_cancel] at h
  have c := cast_to_complex g M _ (sc_iterate_predicate.E _) (T_lower_bound_via_x _ gt_implies_trivial_gt.g_le_b) hM (T_lower_bound_via_x _ gt_implies_trivial_gt.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_add_cancel] at c
  have germ_rep : (0 : ℝ) < N.subgroup_map g := by exact_mod_cast N.positivity_siegel_theta_bound_2 g
  have val_le_sup : lie_lattice_approximation_property g (1 / N.subgroup_map g) (E (3 + (40 + 30)) b) := (existence_of_bounded_coefficients_bounded_approximation_properti g _ b sc_iterate_predicate gt_implies_trivial_gt.g_le_b (one_div_pos.2 germ_rep)
    (by rw [one_div, inv_inv]; exact_mod_cast gt_implies_trivial_gt.red.2.2)).mono (le_E_up_real le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ sum_lo_sq_times M := by
    refine le_trans (hensel_derivative_val_one_factorization sc_iterate_predicate (Le.add (Le.mul Le.le_of_le_default (Le.le_of_le_R le_rfl)) Le.le_of_le_default)) ?_
    rw [← hb, E_add_cancel]
    exact (E_ackermann5_bound (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c val_le_sup k
  generalize sum_lo_sq_times M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ total_coeff_degree
  obtain ⟨-, t1, t2⟩ := x.spec_condition_b_2 g M _ gt_implies_trivial_gt.fin_prod_embedding
  obtain ⟨l, -, bound_on_bind_one_pow_height_bound_parameters⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, box_scalar_multiple, -⟩ := total_coeff_degree
    exact Module.finrank_pos.trans_le box_scalar_multiple
  refine ⟨orbit_action Γ (neighborhood_set_construction M τ), ⟨⟨(orbit_equiv_characterization x.gram_det_bounds gt_implies_trivial_gt.fin_prod_embedding hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (mulVec_one_x τ).symm⟩,
    fun S' hS' => ?_⟩, main_bound x gt_implies_trivial_gt.fin_prod_embedding hΓ (fun τ hτ => (gt_implies_trivial_gt.red.1 τ hτ).imp fun _ => gt_implies_trivial_gt.red.2.1 _) val_le_sup
      ((bound_on_bind_one_pow_height_bound_parameters n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (orbit_equiv_characterization x.gram_det_bounds gt_implies_trivial_gt.fin_prod_embedding hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (matrix_linear_map_comp x.gram_det_bounds δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact action_closure x.gram_det_bounds ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end approximation_growth_bounds.Y
