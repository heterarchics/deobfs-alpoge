module
public import Proofs.finsum_list_independence
import Proofs.finset_sum_pairing_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.encoding_fiber_decomposition

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.partition_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section Blocks

variable {Pl h_pl_type σ : Type}

def block_diagonal_matrix_house_bound_infrastructure (e : root_continuity_and_factorization Pl h_pl_type σ) (α : σ) : Pl ⊕ h_pl_type :=
  match e.symm α with
  | .inl (π, _) => .inl π
  | .inr i => .inr i

theorem extract_pl_component_inl (e : root_continuity_and_factorization Pl h_pl_type σ) (π : Pl) (i : Fin 2) : block_diagonal_matrix_house_bound_infrastructure e (e (.inl (π, i))) = .inl π := by
  simp [block_diagonal_matrix_house_bound_infrastructure]

theorem extract_pl_component_inr (e : root_continuity_and_factorization Pl h_pl_type σ) (j : h_pl_type) : block_diagonal_matrix_house_bound_infrastructure e (e (.inr j)) = .inr j := by
  simp [block_diagonal_matrix_house_bound_infrastructure]

theorem extract_pl_component_eq_inl_iff (e : root_continuity_and_factorization Pl h_pl_type σ) (α : σ) (π : Pl) :
    block_diagonal_matrix_house_bound_infrastructure e α = .inl π ↔ α = e.up π ∨ α = e.lo π := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j
  · rw [extract_pl_component_inl]
    simp only [Sum.inl.injEq, root_continuity_and_factorization.up, root_continuity_and_factorization.lo, e.injective.eq_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  · rw [extract_pl_component_inr]
    simp [root_continuity_and_factorization.up, root_continuity_and_factorization.lo, e.injective.eq_iff]

theorem extract_pl_component_eq_inr_iff (e : root_continuity_and_factorization Pl h_pl_type σ) (α : σ) (j : h_pl_type) : block_diagonal_matrix_house_bound_infrastructure e α = .inr j ↔ α = e (.inr j) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j'
  · rw [extract_pl_component_inl]
    simp [e.injective.eq_iff]
  · rw [extract_pl_component_inr]
    simp [e.injective.eq_iff]

theorem up_ne_lo (e : root_continuity_and_factorization Pl h_pl_type σ) (π : Pl) : e.up π ≠ e.lo π := by
  intro h
  have := e.injective h
  simp at this

theorem not_witness_lo (e : root_continuity_and_factorization Pl h_pl_type σ) (π : Pl) : ¬ e.is_up (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem not_witness_inr (e : root_continuity_and_factorization Pl h_pl_type σ) (j : h_pl_type) : ¬ e.is_up (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem eval_well_defined (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} (u : ℤ) (X X' : Box Q) (α : σ)
    (h : ∀ β, block_diagonal_matrix_house_bound_infrastructure e β = block_diagonal_matrix_house_bound_infrastructure e α → X β = X' β) : e.rel_update u X α = e.rel_update u X' α := by
  by_cases bound_monotone_exponent : e.is_up α
  · obtain ⟨π, rfl⟩ := bound_monotone_exponent
    have hlo : block_diagonal_matrix_house_bound_infrastructure e (e.lo π) = block_diagonal_matrix_house_bound_infrastructure e (e.up π) := by
      rw [root_continuity_and_factorization.up, root_continuity_and_factorization.lo, extract_pl_component_inl, extract_pl_component_inl]
    rw [e.box_translation_upper_bound_shift, e.box_translation_upper_bound_shift, h (e.up π) rfl, h (e.lo π) hlo]
  · rw [e.box_translation_fixes_unconstrained u X α bound_monotone_exponent, e.box_translation_fixes_unconstrained u X' α bound_monotone_exponent]
    exact h α rfl

end Blocks

section binomial_reindexing_identity

variable {Pl h_pl_type σ : Type}

def fiber_type_encoding_fiber_decomposition (e : root_continuity_and_factorization Pl h_pl_type σ) (Q : σ → ℕ) : Pl ⊕ h_pl_type → Type
  | .inl π => Box fun i : Fin 2 => Q (index_pair_from_pi e π i)
  | .inr j => ZMod (Q (e (.inr j)))

instance fiber_type_fintype (e : root_continuity_and_factorization Pl h_pl_type σ) (Q : σ → ℕ) [∀ α, NeZero (Q α)] :
    ∀ x, Fintype (fiber_type_encoding_fiber_decomposition e Q x)
  | .inl π => (inferInstance : Fintype (Box fun i : Fin 2 => Q (index_pair_from_pi e π i)))
  | .inr j => (inferInstance : Fintype (ZMod (Q (e (.inr j)))))

def block_2 (e : root_continuity_and_factorization Pl h_pl_type σ) (Q : σ → ℕ) (X : Box Q) : ∀ x, fiber_type_encoding_fiber_decomposition e Q x
  | .inl π => fun i => X (index_pair_from_pi e π i)
  | .inr j => X (e (.inr j))

def unblock (e : root_continuity_and_factorization Pl h_pl_type σ) (Q : σ → ℕ) (Y : ∀ x, fiber_type_encoding_fiber_decomposition e Q x) :
    ∀ y : (Pl × Fin 2) ⊕ h_pl_type, ZMod (Q (e y))
  | .inl (π, i) => Y (.inl π) i
  | .inr j => Y (.inr j)

def block_equiv (e : root_continuity_and_factorization Pl h_pl_type σ) (Q : σ → ℕ) : Box Q ≃ ∀ x, fiber_type_encoding_fiber_decomposition e Q x where
  toFun := block_2 e Q
  invFun Y := Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)
  left_inv X := by
    funext α
    obtain ⟨y, rfl⟩ := e.surjective α
    show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q (block_2 e Q X))) (e y) = X (e y)
    rw [Equiv.piCongrLeft_apply_apply]
    rcases y with ⟨π, i⟩ | j <;> rfl
  right_inv Y := by
    funext x
    rcases x with π | j
    · funext i
      show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inl (π, i))) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inr j)) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl

theorem projections (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [Fintype h_pl_type] [DecidableEq Pl] [DecidableEq h_pl_type] {X : product_finite_type → Box Q} (hX : uniform_random_variable X) : uniform_random_variable fun o => block_2 e Q (X o) :=
  matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (block_equiv e Q)) X hX

def lift_j (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ) :
    ∀ x, approximation_data_field_sieve_construction w (fiber_type_encoding_fiber_decomposition e Q x)
  | .inl π => lift_zmod_to_box unit_empty_equiv_fin_two (fun i => J (index_pair_from_pi e π i)) u
  | .inr j => J (e (.inr j))

end binomial_reindexing_identity

section section_name_12

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [DecidableEq Pl] [DecidableEq h_pl_type] [Fintype σ]
  [DecidableEq σ]

theorem eval_commute_block (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α))) (u : ℤ)
    (X : product_finite_type → Box Q) (hX : uniform_random_variable X) :
    (lift_zmod_to_box e J u).Y X = (approximation_data_field_sieve_construction.iInf_mem_x (lift_j e J u)).Y (fun o => block_2 e Q (X o)) := by
  set p : σ → w.A.M.F := fun α => (J α).Y (fun o => e.rel_update u (X o) α) with hp
  have hU : ∀ α, uniform_random_variable (fun o => e.rel_update u (X o) α) := fun α =>
    (indep_pi_iff.mp (matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) X hX)).1 α
  have hL : (lift_zmod_to_box e J u).Y X = finsum_list (Finset.univ : Finset σ).toList p := rfl
  have hR : (approximation_data_field_sieve_construction.iInf_mem_x (lift_j e J u)).Y (fun o => block_2 e Q (X o)) =
      finsum_list (Finset.univ : Finset (Pl ⊕ h_pl_type)).toList
        (fun k => (lift_j e J u k).Y (fun o => block_2 e Q (X o) k)) := rfl
  have hind : ∀ k, Indep (fun o (β : {β // block_diagonal_matrix_house_bound_infrastructure e β = k}) => X o β) (fun o (β : {β // ¬ block_diagonal_matrix_house_bound_infrastructure e β = k}) => X o β) :=
    fun k => uniform_random_variable.indep_2 (matrix_word_data.composition_preserves_property_predicate_height_bounds
      (matrix_word_data.equiv_is_valid (Equiv.piEquivPiSubtypeProd (fun β => block_diagonal_matrix_house_bound_infrastructure e β = k) fun α => ZMod (Q α))) X hX)
  have hm : ∀ α, (p α).step_mean = 0 := fun α => (J α).mean _ (hU α)
  have opaque_X_property_from_group_data : ∀ k α, block_diagonal_matrix_house_bound_infrastructure e α = k → stabilizer_of_coloring (fun o (β : {β // block_diagonal_matrix_house_bound_infrastructure e β = k}) => X o β) (p α) := fun k α hk =>
    stabilizer_of_coloring.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      eval_well_defined e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, hβ.trans hk⟩
  have hout : ∀ k α, block_diagonal_matrix_house_bound_infrastructure e α ≠ k → stabilizer_of_coloring (fun o (β : {β // ¬ block_diagonal_matrix_house_bound_infrastructure e β = k}) => X o β) (p α) := fun k α hk =>
    stabilizer_of_coloring.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      eval_well_defined e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, by rw [hβ]; exact hk⟩
  rw [hL, hR, grouped_binary_product_decomposition p (block_diagonal_matrix_house_bound_infrastructure e) _ _ hind hm opaque_X_property_from_group_data hout _ (Finset.nodup_toList _) _
    (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  apply binary_product_congruence
  intro k _
  have hnd : ((Finset.univ : Finset σ).toList.filter fun i => decide (block_diagonal_matrix_house_bound_infrastructure e i = k)).Nodup :=
    (Finset.nodup_toList _).filter _
  rcases k with π | j
  · rw [binary_product_pair hnd (up_ne_lo e π) (fun i => by simp [extract_pl_component_eq_inl_iff]) p]
    show _ = span_of_finset_pairwise Finset.univ (fun i : Fin 2 => (J (index_pair_from_pi e π i)).Y
      (fun o => unit_empty_equiv_fin_two.rel_update u (fun i => X o (index_pair_from_pi e π i)) i))
    rw [fin_two_sum_eq_pair_add]
    congr 1
    · show (J (e.up π)).Y _ = (J (e.up π)).Y _
      congr 1
      funext o
      have h1 := unit_empty_equiv_fin_two.box_translation_upper_bound_shift u (fun i => X o (index_pair_from_pi e π i)) ()
      rw [e.box_translation_upper_bound_shift]
      exact h1.symm
    · show (J (e.lo π)).Y _ = (J (e.lo π)).Y _
      congr 1
      funext o
      have h1 := unit_empty_equiv_fin_two.box_translation_fixes_unconstrained u (fun i => X o (index_pair_from_pi e π i)) 1 (by
        rintro ⟨x, h⟩
        cases x
        have h0 : (unit_empty_equiv_fin_two.up () : Fin 2) = 0 := rfl
        rw [h0] at h
        exact absurd h (by decide))
      rw [e.box_translation_fixes_unconstrained u (X o) _ (not_witness_lo e π)]
      exact h1.symm
  · rw [binary_product_singleton hnd (a := e (.inr j)) (fun i => by simp [extract_pl_component_eq_inr_iff]) p]
    show (J (e (.inr j))).Y _ = (J (e (.inr j))).Y _
    congr 1
    funext o
    exact e.box_translation_fixes_unconstrained u (X o) _ (not_witness_inr e j)

theorem eval_commute_block_multidim (e : root_continuity_and_factorization Pl h_pl_type σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, approximation_data_field_sieve_construction w (ZMod (Q α)))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (X : product_finite_type → Box Q)
    (hX : uniform_random_variable X) :
    (matrix_word_data.to_multilinear_map hν pt t R fun v => lift_zmod_to_box e J (ν v)).Y X =
      (matrix_word_data.to_multilinear_map hν pt t R fun v => approximation_data_field_sieve_construction.iInf_mem_x (lift_j e J (ν v))).Y (fun o => block_2 e Q (X o)) := by
  show matrix_word_data.scaled_equidistributed_point hν pt t R _ X = matrix_word_data.scaled_equidistributed_point hν pt t R _ _
  unfold matrix_word_data.scaled_equidistributed_point matrix_word_data.construct_approximating_family
  simp only [eval_commute_block e J _ X hX]

end section_name_12

section Range

theorem bound_monotone_encoding_fiber_decomposition {L : Type} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {R R'' : ℝ} (hx : step_function_threshold_probabilistic_independence_bounds x R) (hR : R ≤ R'') :
    step_function_threshold_probabilistic_independence_bounds x R'' := by
  refine ⟨eq_top_iff.mpr ?_, fun a ha => hx.2 a (by linarith)⟩
  rw [← hx.1]
  exact x.anti (by linarith)

theorem bound_add_encoding_fiber_decomposition {L : Type} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (hx : step_function_threshold_probabilistic_independence_bounds x R) (hy : step_function_threshold_probabilistic_independence_bounds y R') :
    step_function_threshold_probabilistic_independence_bounds (x ⊞₂ y) (R + R') := by
  refine ⟨?_, ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine eq_top_iff.mpr (le_iInf₂ fun c' hc' => ?_)
    refine le_trans ?_ (le_iSup _ (-R))
    rw [hx.1, top_inf_eq]
    have hc : c' - -R ≤ -R' := by
      simp only [Set.mem_Iio] at hc'
      linarith
    have h1 : y.step (-R') ≤ y.step (c' - -R) := y.anti hc
    rw [hy.1] at h1
    exact h1
  · intro a ha
    rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D]
    refine eq_bot_iff.mpr ((iInf₂_le ((R + R' + a) / 2) (by simp only [Set.mem_Iio]; linarith)).trans ?_)
    refine iSup_le fun b => ?_
    by_cases hb : R < b
    · rw [hx.2 b hb, bot_inf_eq]
    · rw [not_lt] at hb
      rw [hy.2 _ (by linarith), inf_bot_eq]

end Range

section vanishing_on_fh

theorem tower_existence_from_parameters {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a) {ρ : ℝ}
    (hρ : sc.G ≤ ρ) : matrix_word_data.approximable_by_ball J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ρ (2 * sc.e) := by
  intro Y hY
  obtain ⟨y, hy, hd⟩ := J.toapproximation_structure_field_sieve_construction.approx Y hY
  exact ⟨y, bound_monotone_encoding_fiber_decomposition hy.range hρ, hd.trans (by linarith [sc.chain_edge_lengths_positive])⟩

theorem two_indexed_measure_bound {sc : sieve_parameter_context} {Q : Fin 2 → ℕ} [∀ i, NeZero (Q i)] {a : Fin 2 → ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.field_sieve_data sc (Q i) (a i)) (u : ℤ) {ρ : ℝ} (hρ : 2 * sc.G ≤ ρ) :
    matrix_word_data.approximable_by_ball (lift_zmod_to_box unit_empty_equiv_fin_two (fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u) ρ (2 * sc.e) := by
  intro Y hY
  have hU : ∀ i, uniform_random_variable (fun o => unit_empty_equiv_fin_two.rel_update u (Y o) i) := fun i =>
    (indep_pi_iff.mp (matrix_word_data.composition_preserves_property_predicate_height_bounds (unit_empty_equiv_fin_two.box_translation_preserves_uniform_fiber_cardinality u) Y hY)).1 i
  choose y hy hd using fun i => (J i).toapproximation_structure_field_sieve_construction.approx _ (hU i)
  refine ⟨span_of_finset_pairwise Finset.univ y, ?_, ?_⟩
  · rw [fin_two_sum_eq_pair_add]
    exact bound_monotone_encoding_fiber_decomposition (bound_add_encoding_fiber_decomposition (hy 0).range (hy 1).range) (by linarith)
  · show dist (span_of_finset_pairwise Finset.univ y)
      (span_of_finset_pairwise Finset.univ fun i => (J i).toapproximation_structure_field_sieve_construction.Y fun o => unit_empty_equiv_fin_two.rel_update u (Y o) i) ≤ _
    refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hd 0, hd 1]

end vanishing_on_fh

theorem twelve_T_over_T_pow_c_le_inv_T_pow_c1 (T : ℝ) (hT : 100 ≤ T) {c₁ c : ℕ} (hc : c₁ + 4 ≤ c) : 12 * T * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have house_pow_le_pow_house : T ^ (c₁ + 4) ≤ T ^ c := pow_le_pow_right₀ (by linarith) hc
  have iterated_tower_bounds_2 : 100 * T ≤ T ^ 2 := by nlinarith
  have cumulative_implication : T ^ 2 ≤ T ^ 4 := by
    rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
    nlinarith
  have h12 : 12 * T ≤ T ^ 4 := by linarith
  have H_product_rule : T ^ c₁ * (12 * T) ≤ T ^ c := by
    calc T ^ c₁ * (12 * T) ≤ T ^ c₁ * T ^ 4 := by gcongr
      _ = T ^ (c₁ + 4) := by ring
      _ ≤ T ^ c := house_pow_le_pow_house
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end spectral_character_approximation.encoding_fiber_decomposition
