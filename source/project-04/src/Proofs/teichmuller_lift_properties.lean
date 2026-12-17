module

public import Proofs.adjugate_matrix_norm_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

theorem prime_pow_ge_two (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem coe_nat_zmod_lift (n : ℕ) : zmod_digit_extraction p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [zmod_digit_extraction, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem coeff_additive_scaled_grid_lattice (a b : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 (a + b) = reduce_mod_p_probabilistic_independence_bounds_2 a + reduce_mod_p_probabilistic_independence_bounds_2 b :=
  Finsupp.ext fun i => digit_zero_additive_probabilistic_independence_bounds_2 (a i) (b i)
theorem coeff_smul_compat (s : ZMod p) (a : localization_at_prime_derivation_existence_localization p j) : reduce_mod_p_probabilistic_independence_bounds_2 ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduce_mod_p_probabilistic_independence_bounds_2 a :=
  Finsupp.ext fun i => (digit_zero_multiplicative_probabilistic_independence_bounds_2 _ (a i)).trans (by rw [coe_nat_zmod_lift, ZMod.natCast_zmod_val]; rfl)
theorem single_image (i : ℕ) : reduce_mod_p_probabilistic_independence_bounds_2 (single_finsupp_probabilistic_independence_bounds i : localization_at_prime_derivation_existence_localization p j) = Finsupp.single i 1 := by
  rw [reduce_mod_p_probabilistic_independence_bounds_2, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), coe_nat_zmod_lift, Nat.cast_one]
theorem finite_product_ghost_components (g : transfer_structure_congruence p j) : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 0), reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 1)] := by
  obtain ⟨b, -, hb, -⟩ := surjective_ring_hom_lift (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finsupp_zmod_p p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, single_image]

def one_point_inversion : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem one_point_ne_involution_orthogonal_lift_decomposition_2 (s : OnePoint (ZMod p)) : s ≠ one_point_inversion s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem linear_independent_pair_under_transform {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![one_point_linear_evaluation p d d' s, one_point_linear_evaluation p d d' (one_point_inversion s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [one_point_linear_evaluation, one_point_inversion] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem transformed_vector_nonzero {d d' : finsupp_zmod_p p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    one_point_linear_evaluation p d d' s ≠ 0 := (linear_independent_pair_under_transform h s).ne_zero 0

structure frame_relation_structure (g g' : transfer_structure_congruence p j) (s : OnePoint (ZMod p)) : Prop where
  line : lift_to_zmod_p_pow (derivation_wronskian_property_transfer g' 0) = one_point_linear_combination (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) s
  lift_swap_eq : lift_to_zmod_p_pow (derivation_wronskian_property_transfer g' 1) = one_point_swap_projection (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) s
  reduce_mod_p_eq_eval : reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g' 0) = one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 0)) (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 1)) s
  h_cross_relation : reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g' 1) = one_point_linear_evaluation p (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 0)) (reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 1)) (one_point_inversion s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (derivation_wronskian_property_transfer g '' ({0, 1} : Finset ℕ))
private theorem exists_frame_from_independent_pair {a b : localization_at_prime_derivation_existence_localization p j} (h : LinearIndependent (ZMod p) ![reduce_mod_p_probabilistic_independence_bounds_2 a, reduce_mod_p_probabilistic_independence_bounds_2 b]) :
    ∃ g : transfer_structure_congruence p j, derivation_wronskian_property_transfer g 0 = a ∧ derivation_wronskian_property_transfer g 1 = b := by
  obtain ⟨g, hg⟩ := chain_factorization ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem exists_related_frame (g : transfer_structure_congruence p j) (s : OnePoint (ZMod p)) : ∃ g', frame_relation_structure g g' s := by
  have h := finite_product_ghost_components g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := exists_frame_from_independent_pair (a := derivation_wronskian_property_transfer g 1) (b := derivation_wronskian_property_transfer g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg lift_to_zmod_p_pow e₀, congrArg lift_to_zmod_p_pow e₁, congrArg reduce_mod_p_probabilistic_independence_bounds_2 e₀, by simp [e₁, one_point_linear_evaluation, one_point_inversion], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have map_stab : reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 0 + (s.val : ZMod (p ^ (j + 1))) • derivation_wronskian_property_transfer g 1) = reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 0) + s • reduce_mod_p_probabilistic_independence_bounds_2 (derivation_wronskian_property_transfer g 1) := by
      rw [coeff_additive_scaled_grid_lattice, coeff_smul_compat]
    obtain ⟨g', e₀, e₁⟩ := exists_frame_from_independent_pair (map_stab ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg lift_to_zmod_p_pow e₁, (congrArg reduce_mod_p_probabilistic_independence_bounds_2 e₀).trans map_stab, congrArg reduce_mod_p_probabilistic_independence_bounds_2 e₁, ?_⟩
    · rw [e₀, lift_to_zmod_p_pow, eval_poly_add_gl2_transform_polynomials, vandermonde_smul_C]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem eval_one_eq_basis (i : ℕ) : lift_to_zmod_p_pow (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) i) = coeff_in_W_of_sum_mem (p ^ (j + 1)) (even_embedding i) := eval_single_basis even_embedding i
theorem zmod_pair_indep (g : transfer_structure_congruence p j) : uniform_random_variable (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1))) :=
  (independent_family_from_embedding_probabilistic_independence_bounds_2 g Fin.valEmbedding).comp (equiv_preserves_independence_probabilistic_independence_bounds (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem module_property_holds (g : transfer_structure_congruence p j) (i : ℕ) : uniform_random_variable (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i)) :=
  (indep_pi_family_iff.1 (independent_family_from_embedding_probabilistic_independence_bounds_2 g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem uniform_random_variable.congr_right_2 {Γ : Type} [Fintype Γ] {E E' : product_finite_type → Γ} (h : uniform_random_variable E) (h' : uniform_random_variable E') : vector_disagreement_negligible E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem exists_equiv_of_measurable {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair E₁ E₂)) :
    ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_rename σ E₁ = lift_to_zmod_p_pow (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) 0) ∧ loc_rename σ E₂ = lift_to_zmod_p_pow (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (zmod_pair_indep 1).1 (uniform_random_variable.congr_right_2 hE (zmod_pair_indep 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem local_independence_implies_goodness {Δ : Type} {Z : product_finite_type → Δ} (morphism_evaluation_at_points : Loc Z) : ∃ σ : equiv_relabeling_as_monodromy_matrix, exists_finite_dependent_set_avoiding_indices p j (loc_rename σ Z) := by
  obtain ⟨I, hI⟩ := morphism_evaluation_at_points
  let Γ := (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := prime_pow_ge_two p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : uniform_random_variable (coeff_in_W_of_sum_mem N 0) :=
    (indep_pi_family_iff.1 (well_behaved_via_embedding (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : uniform_random_variable (Prod.fst ∘ e ∘ coeff_in_W_of_sum_mem N 0) :=
    (indep_pair_iff_probabilistic_independence_bounds_2.1 (show uniform_random_variable (shifted_pair _ (Prod.snd ∘ e ∘ coeff_in_W_of_sum_mem N 0)) from u.comp (equiv_preserves_independence_probabilistic_independence_bounds e))).1
  obtain ⟨σ, hσ⟩ := conj' (image_preserves_automorphic_data I).1 u'.1 (uniform_random_variable.congr_right_2 (image_preserves_automorphic_data I) u')
  refine ⟨σ, {norm_map_2 N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : coeff_in_W_of_sum_mem N 0 ω = coeff_in_W_of_sum_mem N 0 ω' := by rw [coeff_in_W_of_sum_mem, coeff_in_W_of_sum_mem, h _ (by simp)]
    have : loc_rename σ (main_implication_from_degree I) ω = loc_rename σ (main_implication_from_degree I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [norm_map_2] at this
    omega
theorem good_independent_triple_normalization {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair E₁ E₂)) {Δ : Type} {Z : product_finite_type → Δ}
    (morphism_evaluation_at_points : Indep (shifted_pair E₁ E₂) Z) : ∃ σ : equiv_relabeling_as_monodromy_matrix, loc_rename σ E₁ = lift_to_zmod_p_pow (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) 0) ∧
      loc_rename σ E₂ = lift_to_zmod_p_pow (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) 1) ∧ exists_finite_dependent_set_avoiding_indices p j (loc_rename σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := local_independence_implies_goodness (p := p) (j := j) morphism_evaluation_at_points.2.1
  have u := zmod_pair_indep (1 : transfer_structure_congruence p j)
  have dep : DependsOn (shifted_pair (lift_to_zmod_p_pow (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) 0)) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer (1 : transfer_structure_congruence p j) 1)))
      (({norm_map_2 (p ^ (j + 1)) (even_embedding 0), norm_map_2 (p ^ (j + 1)) (even_embedding 1)} : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' h => by
    simp only [eval_one_eq_basis, shifted_pair, coeff_in_W_of_sum_mem]
    rw [h _ (by simp), h _ (by simp)]
  have ind := indep_of_disjoint_supports_probabilistic_independence_bounds dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.shifted_pair morphism_evaluation_at_points.2.1) (u.1.shifted_pair ind.2.1) fun c => by
    have law : probability_x (fun ω => loc_rename τ Z ω = c.2) = probability_x fun ω => Z ω = c.2 := measure_invariant_under_reindexing τ (morphism_evaluation_at_points.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [morphism_evaluation_at_points.2.2, ind.2.2, law, uniform_random_variable.congr_right_2 hE u]
  have eZ : loc_rename σ Z = loc_rename τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem symmetry_preserves_invariant (σ : equiv_relabeling_as_monodromy_matrix) (x : W.M.F) : norm_from_origin (σ • x) = norm_from_origin x := by rw [norm_from_origin, norm_from_origin, ← dist_smul σ x, smul_zero_eq_zero_indexed_family_kernel_2]
theorem equivariant_construction_commutes_with_symmetry {q y : reduction_structure_residue_map_module_structure W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : product_finite_type → ZMod (p ^ (j + 1))}
    (hE : uniform_random_variable (shifted_pair E₁ E₂)) (σ : equiv_relabeling_as_monodromy_matrix) (s) : σ • approximation_step_frobenius_approximation_convergence q y E₁ E₂ s = approximation_step_frobenius_approximation_convergence q y (loc_rename σ E₁) (loc_rename σ E₂) s := by
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 (single_row_update_preserves_independence hE s).1
  rw [approximation_step_frobenius_approximation_convergence, smul_add_2, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem frame_element_satisfies_relation {x : reduction_structure_residue_map_module_structure W (j + 1)} (hx : Eqv x) (g : transfer_structure_congruence p j) : (mk_pair_via_embedding even_embedding g 0).exists_nonvanishing_homogeneous W (x (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1))) := by
  have u := (indep_pair_iff_probabilistic_independence_bounds_2.1 (zmod_pair_indep (1 : transfer_structure_congruence p j))).2.1
  have e : x (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g 1)) = sq_2 _ even_embedding g • x (lift_to_zmod_p_pow (derivation_wronskian_property_transfer 1 1)) := by
    rw [hx _ _ u, renaming_hom_commutes_with_eval even_embedding (prime_pow_ge_two p j)]
    rfl
  rw [e, partition_block.exists_nonvanishing_homogeneous, mk_pair_via_embedding, inv_smul_smul]
  refine ((hx.holds_operator_norm_indicator_properties u).atom_in_empty_support (I := {norm_map_2 (p ^ (j + 1)) (even_embedding 1)}) fun ω ω' h => ?_).sqrt_2
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (even_embedding.injective (congrArg Prod.snd e)))
  rw [eval_one_eq_basis, coeff_in_W_of_sum_mem, coeff_in_W_of_sum_mem, h _ (by simp)]
theorem independent_of_all.sqrt_2 {y : W.M.F} (hy : independent_of_all p j y) (i : ℕ) : (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) i).exists_nonvanishing_homogeneous W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [partition_block.exists_nonvanishing_homogeneous, mk_pair_via_embedding, map_one, inv_one, one_smul]
  exact hI.sqrt_2 (by simp [off])

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
