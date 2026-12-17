module

public import Proofs.prime_power_independence

import Proofs.finset_sum_pairing_identities
import Proofs.finprod_independent_family

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (exists_normed_set_containing_family surjective_add_hom_is_measurable weighted_avg_insert_decompose unit_matrix_row_operation_closure)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (independent_family_independent_family_triangular_decomposition)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.independent_family_independent_family_triangular_decomposition
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.independent_family_independent_family_triangular_decomposition (finprod_erase_two)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.independent_family_independent_family_triangular_decomposition
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter

open scoped NNReal BigOperators Matrix

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : transfer_structure_congruence p j} {d : ℕ}
    {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem fourier_expansion_as_linear_combination {q : ℕ} (a : ℕ →₀ ZMod q) (ω : saturation_set) :
    four_point_cayley_matrix q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => submodule_finite_support_basis q (ι l) ω) a := rfl

theorem linear_independence_single_finsupp {R : Type} [CommRing R] (g : eventually_identity_linear_equiv_subgroup R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have hb : LinearIndependent R fun l : ℕ => (Finsupp.single l 1 : ℕ →₀ R) := by
    simpa using (Finsupp.basisSingleOne : Module.Basis ℕ R (ℕ →₀ R)).linearIndependent
  exact (hb.comp Subtype.val Subtype.val_injective).map' (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)).toLinearMap
    (LinearEquiv.ker _)

theorem span_equality_invertible_matrix {R : Type} [CommRing R] [Nontrivial R] {g g' : eventually_identity_linear_equiv_subgroup R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s')
          (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  let G : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g
  let G' : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) := g'
  let v : s → ℕ →₀ R := fun β => G (Finsupp.single β 1)
  let v' : s' → ℕ →₀ R := fun α => G' (Finsupp.single α 1)
  have boolean_component_weight : LinearIndependent R v := linear_independence_single_finsupp g s
  have hv' : LinearIndependent R v' := linear_independence_single_finsupp g' s'
  have hr : Set.range v = (fun l : ℕ => G (Finsupp.single l 1)) '' ↑s := by ext y; simp [v]
  have hr' : Set.range v' = (fun l : ℕ => G' (Finsupp.single l 1)) '' ↑s' := by ext y; simp [v']
  have heq : Submodule.span R (Set.range v') = Submodule.span R (Set.range v) := by
    rw [hr, hr', e]
  let b := Module.Basis.span boolean_component_weight
  let b'' := (Module.Basis.span hv').map (LinearEquiv.ofEq _ _ heq)
  let i : s ≃ s' := b.indexEquiv b''
  let b' := b''.reindex i.symm
  have hb' : ∀ α, ((b' α : _) : ℕ →₀ R) = v' (i α) := by
    intro α; simp [b', b'', Module.Basis.span_apply]
  refine ⟨i, (b.toMatrix b').transpose, ?_, fun α => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    have := b.invertibleToMatrix b'
    exact isUnit_of_invertible _
  · have key := congrArg Subtype.val (b.sum_repr (b' α))
    rw [hb'] at key
    change v' (i α) = _; rw [← key]
    simp [Module.Basis.toMatrix_apply, Matrix.transpose_apply, b, Module.Basis.span_apply, v]
    rfl

theorem span_reduction_to_unit (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index (1 : transfer_structure_congruence p j) '' Finset.range d) := by
  have himage : ∀ g' : transfer_structure_congruence p j, apply_group_element_at_index g' '' ↑(Finset.range d) =
      (g' : localization_at_prime_derivation_existence_localization p j ≃ₗ[ZMod (p ^ (j + 1))] localization_at_prime_derivation_existence_localization p j).toLinearMap ''
        ((fun l => (Finsupp.single l 1 : localization_at_prime_derivation_existence_localization p j)) '' ↑(Finset.range d)) := by
    intro g'; rw [Set.image_image]; rfl
  rw [himage, himage, Submodule.span_image, Submodule.span_image, ←
      Finsupp.supported_eq_span_single]
  set S := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (↑(Finset.range d) : Set ℕ)
  set G := (g : localization_at_prime_derivation_existence_localization p j ≃ₗ[ZMod (p ^ (j + 1))] localization_at_prime_derivation_existence_localization p j).toLinearMap
  have le : S.map G ≤ S := by
    refine Submodule.map_le_iff_le_comap.2
        ((Finsupp.supported_eq_span_single (α := ℕ) (ZMod (p ^ (j + 1)))
        (↑(Finset.range d) : Set ℕ)).trans_le (Submodule.span_le.2 ?_))
    rintro _ ⟨l, hl, rfl⟩
    exact (Finsupp.mem_supported (ZMod (p ^ (j + 1))) _).2 (hg.2 l (Finset.mem_range.1 hl))
  have : Finite S := Finite.of_injective (fun v : S => fun i : Finset.range d => (v : localization_at_prime_derivation_existence_localization p j) i)
      fun v w e => by
    ext i
    by_cases hi : i ∈ Finset.range d
    · exact congrFun e ⟨i, hi⟩
    · rw [Finsupp.notMem_support_iff.1 fun h => hi (v.2 h), Finsupp.notMem_support_iff.1 fun
        h => hi (w.2 h)]
  let f : S →ₗ[ZMod (p ^ (j + 1))] S := G.restrict fun v boolean_component_weight => le ⟨v, boolean_component_weight, rfl⟩
  have hf : Function.Surjective f := Finite.injective_iff_surjective.1 fun v w e =>
    Subtype.ext ((g : localization_at_prime_derivation_existence_localization p j ≃ₗ[ZMod (p ^ (j + 1))] localization_at_prime_derivation_existence_localization p j).injective (congrArg Subtype.val e))
  have one : S.map ((1 : transfer_structure_congruence p j) : localization_at_prime_derivation_existence_localization p j ≃ₗ[ZMod (p ^ (j + 1))] localization_at_prime_derivation_existence_localization p j).toLinearMap = S := by
    convert Submodule.map_id S using 2
    exact LinearMap.ext fun _ => rfl
  rw [one]
  refine le_antisymm le fun v boolean_component_weight => ?_
  obtain ⟨w, hw⟩ := hf ⟨v, boolean_component_weight⟩
  exact ⟨w, w.2, congrArg Subtype.val hw⟩

omit [Fact p.Prime] in
theorem membership_implies_coefficient_representation {a : localization_at_prime_derivation_existence_localization p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' s)) :
    measurable_wrt (four_point_cayley_matrix _ ι a) fun ω (l : s) => lifted_char_poly_eval ι g l ω := by
  intro ω ω' e
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨l, hl, rfl⟩ := h
    exact congrFun e ⟨l, hl⟩
  | zero => simp [fourier_expansion_as_linear_combination]
  | add a b _ _ ha hb => simp only [fourier_expansion_as_linear_combination, map_add] at ha hb ⊢; rw [ha, hb]
  | smul c a _ ha => simp only [fourier_expansion_as_linear_combination, map_smul] at ha ⊢; rw [ha]

theorem unit_matrix_preserves_relation {R : Type} [CommRing R] [Fintype R] {E : σ → saturation_set → R} (hE : proper_analytic_action_data fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : proper_analytic_action_data fun ω α => linear_combination_of_evaluations (M α) E ω := by
  have := hM.invertible
  have h_sum_elim_eq : (fun ω α => linear_combination_of_evaluations (M α) E ω) = fun ω => (Matrix.toLinearEquiv' M this).toEquiv fun
      β => E β ω := by
    funext ω α
    change _ = (M *ᵥ fun β => E β ω) α
    simp [linear_combination_of_evaluations, Matrix.mulVec, dotProduct]
  rw [h_sum_elim_eq]
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.equiv_preserves_valid_config hE _

theorem equidistributed_pair_iff {R : Type} [AddCommGroup R] [Fintype R] {E : σ → saturation_set → R}
    (hE : proper_analytic_action_data fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : proper_analytic_action_data (pair_height_add (E a) (E b)) :=
  hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ => R) a).prod
      (Pi.evalAddMonoidHom (fun _ => R) b))
    fun v => ⟨Function.update (fun _ => v.2) a v.1, by simp [hab.symm]⟩)

structure equidistribution_structure (x : divisibility_structure W (j + 1)) (m : ℝ) : Prop where
  Z_is_equivalence : eqv_and_measurable_structure x
  flat : Le x x
  eval_le_constant_bound : Le x (gamma_condition W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, proper_analytic_action_data E → x (fun ω => β * E ω) = x E
  mass : ∀ E, proper_analytic_action_data E → fin_sum_inclusion (gamma_condition W E) (x E) = m

def V (ι : ℕ ↪ ℕ) (x : divisibility_structure W (j + 1)) (g : transfer_structure_congruence p j)
    (s : Finset ℕ) : W.M.F := span_of_finset_pairwise s fun l => x (lifted_char_poly_eval ι g l)

variable {x y : divisibility_structure W (j + 1)} {m : ℝ}

theorem V_group_action_property (hx : Eqv x) (g' : transfer_structure_congruence p j) : t_pow_r_eq _ ι g' • V ι x g s = V ι x (g' * g) s := by
  unfold index_pairing_independence.V
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.smul_finite_sum]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun l _ => ?_
  rw [hx _ _ (entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.independent_single_proj ι g l), entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.reindex_mul_proj]

theorem v_set_membership_for_power (hx : Eqv x) (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (character_set_range (p ^ (j + 1)) ι d)
    (V ι x g (Finset.range d)) := by
  intro σ I hσ hdisj
  unfold index_pairing_independence.V
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.smul_finite_sum]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun l hl => ?_
  rw [hx _ _ (entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.independent_single_proj ι g l)]
  congr 1
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds hσ hdisj.symm
    (entropy_decomposition_determinant.probabilistic_independence_bounds.eval_depends_on_finite_support ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]

theorem up_preserves_measure_bound {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G) :
    equidistribution_structure (G.up (j + 1)) (j * log_ratio_expr η) :=
  let ⟨Z_is_equivalence, flat, tower_self_domination, unit, mass, _⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.good_function_structure_probabilistic_independence_bounds.G_up_properties h hG (Nat.le_succ j)
  ⟨Z_is_equivalence, flat, tower_self_domination, unit, mass⟩

theorem existence_of_flat_representative (hx : eqv_and_measurable_structure x) {E : σ → saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, is_nonpositive_on_special_set y :=
  exists_normed_set_containing_family (indep_pi_iff.1 hE).2 (x := fun α => x (E α)) fun α =>
    ⟨hx.valid_implies_well_formed _ ((indep_pi_iff.1 hE).1 α), Eqv.span_implies hx.eqv ((indep_pi_iff.1 hE).1 α)⟩

private theorem independence_preserved_under_update_character_orthogonality_independence {Γ : Type} [Fintype Γ] {E : σ → saturation_set → Γ}
    (hE : proper_analytic_action_data fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    proper_analytic_action_data fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (equiv_is_measurable (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)))
      using 3 with ω α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem linear_map_distributes_over_finsupp_sum {q : ℕ} (ι : ℕ ↪ ℕ) {τ : Type} [Fintype τ] (c : τ → ZMod q)
    (a : τ → ℕ →₀ ZMod q) :
    four_point_cayley_matrix q ι (∑ β, c β • a β) = linear_combination_of_evaluations c fun β => four_point_cayley_matrix q ι (a β) := by
  funext ω
  simp only [fourier_expansion_as_linear_combination, map_sum, map_smul, linear_combination_of_evaluations, smul_eq_mul]

private theorem matrix_row_update_commutes_with_dot_product {R : Type} [CommRing R] (M : Matrix σ σ R) (E : σ → saturation_set → R)
    (a : σ) (r : σ → R) :
    (fun α => linear_combination_of_evaluations (M.updateRow a r α) E) = Function.update (fun α => linear_combination_of_evaluations (M α) E) a (linear_combination_of_evaluations r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα <;> simp [*]

private theorem zmod_prime_power_is_local_ring_character_orthogonality_independence (p j : ℕ) [hp : Fact p.Prime] : IsLocalRing
    (ZMod (p ^ (j + 1))) := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) hp.out.one_lt⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : IsUnit a
  · exact Or.inl ha
  refine Or.inr (IsNilpotent.isUnit_one_sub ⟨j + 1, ?_⟩)
  have complex_sign_to_zmod2 : ¬ (a.val).Coprime (p ^ (j + 1)) := by
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ : p ∣ a.val := by
    by_contra hdvd
    exact complex_sign_to_zmod2 (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd).symm)
  rw [← ZMod.natCast_zmod_val a, hm, Nat.cast_mul, mul_pow, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]

private theorem box_invariant_under_unit_scaling {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    {j : ℕ} {x : divisibility_structure W (j + 1)} {m : ℝ} (hx : index_pairing_independence.equidistribution_structure x m) {A B : saturation_set → ZMod (p ^ (j + 1))}
    (hAB : proper_analytic_action_data (pair_height_add A B)) (u : (ZMod (p ^ (j + 1)))ˣ) :
    normed_smul_metric_space.box (x fun ω => A ω + u * B ω) (x B) = normed_smul_metric_space.box (x A) (x B) := by
  have hB : proper_analytic_action_data B := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.1 hAB).2.1
  have h_proper_analytic_action_7 : proper_analytic_action_data (pair_height_add A fun ω => (u : ZMod (p ^ (j + 1))) * B ω) :=
    hAB.comp (equiv_is_measurable ((Equiv.refl _).prodCongr (Units.mulLeft u)))
  have key := hx.flat A (fun ω => (u : ZMod (p ^ (j + 1))) * B ω) h_proper_analytic_action_7
  rwa [hx.unit u B hB] at key

private theorem box_invariant_under_scalar_scaling {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p}
    {j : ℕ} {x : divisibility_structure W (j + 1)} {m : ℝ} (hx : index_pairing_independence.equidistribution_structure x m) {A B : saturation_set → ZMod (p ^ (j + 1))}
    (hAB : proper_analytic_action_data (pair_height_add A B)) (c : ZMod (p ^ (j + 1))) :
    normed_smul_metric_space.box (x fun ω => A ω + c * B ω) (x B) = normed_smul_metric_space.box (x A) (x B) := by
  have := zmod_prime_power_is_local_ring_character_orthogonality_independence p j
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with ⟨u, rfl⟩ | ⟨u, hu⟩
  · exact box_invariant_under_unit_scaling hx hAB u
  · have hAB' : proper_analytic_action_data (pair_height_add (fun ω => A ω + B ω) B) := entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.independence_add_right hAB
    have hc : (fun ω => A ω + c * B ω) = fun ω => (A ω + B ω) + ↑(-u) * B ω := by
      funext ω
      rw [Units.val_neg, hu]
      ring
    have house_one_le_one_house_function_and_theta_polynomials : (fun ω => A ω + B ω) = fun ω => A ω + ↑(1 : (ZMod (p ^ (j + 1)))ˣ) * B ω := by
      funext ω
      simp
    rw [hc, box_invariant_under_unit_scaling hx hAB' (-u), house_one_le_one_house_function_and_theta_polynomials, box_invariant_under_unit_scaling hx hAB 1]

theorem sum_invariant_under_invertible_matrix (hx : equidistribution_structure x m) {E : σ → saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (span_of_finset_pairwise Finset.univ fun α => x (linear_combination_of_evaluations (M α) E)) = span_of_finset_pairwise Finset.univ fun α => x (E α) := by
  have h_proper_analytic_action_6 : ∀ F : σ → saturation_set → ZMod (p ^ (j + 1)), (proper_analytic_action_data fun ω α => F α ω) → ∀ a b : σ, a ≠ b →
      (span_of_finset_pairwise Finset.univ fun α => x (F α)) =
        (x (F a) ⊞₂ x (F b)) ⊞₂ span_of_finset_pairwise ((Finset.univ.erase a).erase b) fun α => x (F α) :=
    fun F hF a b hab => let ⟨K, hK, hmem, _⟩ := existence_of_flat_representative hx.Z_is_equivalence hF
      conditional_lift_independence.independent_family_independent_family_triangular_decomposition.finprod_erase_two ⟨K, hK, fun i _ => hmem i⟩ (Finset.mem_univ a)
          (Finset.mem_univ b) hab
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun N =>
    (proper_analytic_action_data fun ω α => linear_combination_of_evaluations (N α) E ω) ∧
      (span_of_finset_pairwise Finset.univ fun α => x (linear_combination_of_evaluations (N α) E)) = span_of_finset_pairwise Finset.univ fun α => x (E α)
  have sieve_swap_invariance : (∀ N (l : σ) (β : (ZMod (p ^ (j + 1)))ˣ), P N → P
      (N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l))) ∧
      ∀ N (l l' : σ) (c : ZMod (p ^ (j + 1))), l ≠ l' → P N → P
          (N.updateRow l (N l + c • N l')) := by
    refine ⟨fun N l β hN => ?_, fun N l l' c hll hN => ?_⟩
    · have height_bound_bilinear : ∀ α, linear_combination_of_evaluations ((N.updateRow l ((β : ZMod (p ^ (j + 1))) • N l)) α) E =
          Function.update (fun α => linear_combination_of_evaluations (N α) E) l (fun ω => β * linear_combination_of_evaluations (N l) E ω) α := by
        intro α; rw [congrFun (matrix_row_update_commutes_with_dot_product N E l _) α]; congr 1
        funext ω; simp [linear_combination_of_evaluations, Finset.mul_sum, mul_assoc]
      simp only [P, height_bound_bilinear]
      refine ⟨independence_preserved_under_update_character_orthogonality_independence hN.1 l (fun v => β * v l)
        fun v w hvw he => by simpa using he, ?_⟩
      refine Eq.trans (finite_sum_congruence_scaled_grid_lattice_3 fun α _ => ?_) hN.2
      rcases eq_or_ne α l with rfl | hα
      · simp only [Function.update_self]; exact hx.unit β _ ((indep_pi_iff.1 hN.1).1 α)
      · simp only [Function.update_of_ne hα]
    · set F := fun α => linear_combination_of_evaluations (N α) E
      have height_bound_bilinear : ∀ α, linear_combination_of_evaluations ((N.updateRow l (N l + c • N l')) α) E =
          Function.update F l (fun ω => F l ω + c * F l' ω) α := by
        intro α; rw [congrFun (matrix_row_update_commutes_with_dot_product N E l _) α]; congr 1
        funext ω; simp [F, linear_combination_of_evaluations, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have hU : proper_analytic_action_data fun ω α => Function.update F l (fun ω => F l ω + c * F l' ω) α ω :=
        independence_preserved_under_update_character_orthogonality_independence hN.1 l (fun v => v l + c * v l')
          fun v w hvw he => by
            rw [hvw l' hll.symm] at he
            exact add_right_cancel he
      simp only [P, height_bound_bilinear]
      refine ⟨hU, Eq.trans ?_ hN.2⟩
      rw [h_proper_analytic_action_6 _ hU l l' hll,
        h_proper_analytic_action_6 _ hN.1 l l' hll,
        Function.update_self, Function.update_of_ne hll.symm,
        box_invariant_under_scalar_scaling hx (equidistributed_pair_iff hN.1 hll) c]
      congr 1
      refine finite_sum_congruence_scaled_grid_lattice_3 fun α hα => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ α, linear_combination_of_evaluations ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α =>
    funext fun ω => by simp [linear_combination_of_evaluations, Matrix.one_apply]
  have hP1 : P 1 := ⟨by simpa only [house_one_le_one_house_function_and_theta_polynomials] using hE, by simp only [house_one_le_one_house_function_and_theta_polynomials]⟩
  exact (unit_matrix_row_operation_closure (n := j) ∅ P hP1 sieve_swap_invariance.1
      (fun N l l' h _ hN => by simpa using sieve_swap_invariance.2 N l l' 1 h hN)
    (fun N l l' h hN => sieve_swap_invariance.2 N l l' _ h hN) M hM (by simp)).2

theorem exists_small_set_for_finite_indexed_family (hx : eqv_and_measurable_structure x) (ι : ℕ ↪ ℕ) (g : transfer_structure_congruence p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, convex_hull_like_set 𝒦 ∧ (∀ l ∈ s, x (lifted_char_poly_eval ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, is_nonpositive_on_special_set y := by
  have hU := entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.independent_proj_finset ι g s
  obtain ⟨K, hK, hmem, hN⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_normed_set_containing_family (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff.1 hU).2
    (x := fun l : s => x (index_pairing_independence.lifted_char_poly_eval ι g l)) fun l =>
      ⟨hx.valid_implies_well_formed _ (entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.independent_single_proj ι g l),
        entropy_decomposition_determinant.probabilistic_independence_bounds.Eqv.span_implies hx.eqv (entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.independent_single_proj ι g l)⟩
  exact ⟨K, hK, fun l hl => hmem ⟨l, hl⟩, hN⟩

theorem v_set_depends_only_on_span (hx : equidistribution_structure x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (apply_group_element_at_index g '' s) = Submodule.span (ZMod (p ^ (j + 1)))
        (apply_group_element_at_index g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero j) (Fact.out : p.Prime).one_lt⟩
  obtain ⟨i, M, hM, height_bound_bilinear⟩ := span_equality_invertible_matrix e
  have coe : ∀ (K : Set W.M.F), convex_hull_like_set K → ∀ (g : transfer_structure_congruence p j) (t : Finset ℕ),
      (∀ l ∈ t, x (lifted_char_poly_eval ι g l) ∈ K) →
      (span_of_finset_pairwise t fun l => x (lifted_char_poly_eval ι g l)) = span_of_finset_pairwise Finset.univ fun l : t => x (lifted_char_poly_eval ι g l) := by
    intro K hK g t hm
    have ht : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t :=
        Finset.attach_map_val
    conv_lhs => rw [← ht]
    exact hK.sum_embedding_map _ fun l _ => hm l l.2
  obtain ⟨K, hK, hmem, -⟩ := exists_small_set_for_finite_indexed_family hx.Z_is_equivalence ι g s
  obtain ⟨K', hK', tau_maps_into_o, -⟩ := exists_small_set_for_finite_indexed_family hx.Z_is_equivalence ι g' s'
  unfold V
  rw [coe K hK g s hmem, coe K' hK' g' s' tau_maps_into_o]
  have is_unit_preserved_under_ring_map : (Finset.univ : Finset s).map i.toEmbedding = Finset.univ := Finset.map_univ_equiv i
  rw [← is_unit_preserved_under_ring_map, hK'.sum_embedding_map i.toEmbedding (u := fun l : s' => x (lifted_char_poly_eval ι g' l)) fun l _ =>
      tau_maps_into_o _ (i l).2]
  have hE : ∀ α : s, lifted_char_poly_eval ι g' ↑(i α) = linear_combination_of_evaluations (M α) fun β : s => lifted_char_poly_eval ι g ↑β := by
    intro α
    show four_point_cayley_matrix _ ι ((g' : localization_at_prime_derivation_existence_localization p j ≃ₗ[ZMod (p ^ (j + 1))] localization_at_prime_derivation_existence_localization p j) (Finsupp.single (↑(i α)) 1)) = _
    rw [height_bound_bilinear α, linear_map_distributes_over_finsupp_sum]
  simp only [Equiv.coe_toEmbedding, hE]
  exact (sum_invariant_under_invertible_matrix hx (independent_proj_finset ι g s) hM).symm

theorem v_set_trivial_generator_equals_general (hx : equidistribution_structure x m) (hg : eventually_identity_linear_equiv_subgroup.monotone_predicate_le g d) : V ι x 1 (Finset.range d) = V ι x g
    (Finset.range d) := by
  exact entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.v_set_depends_only_on_span hx (entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.span_reduction_to_unit hg).symm

theorem v_set_is_small (hx : eqv_and_measurable_structure x) : is_nonpositive_on_special_set (V ι x g s) :=
  let ⟨_, hK, hmem, hN⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.exists_small_set_for_finite_indexed_family hx ι g s
  hN _ (entropy_decomposition_determinant.probabilistic_independence_bounds.convex_cone_with_addition.span_of_finset_pairwise ⟨hK.zero, hK.smul, hK.box⟩ hmem)

theorem v_set_belongs_to_collection (hx : Eqv x) : V ι x g s ∈ common_eigenspace_of_embedding W ι g := by
  exact convex_cone_with_addition.span_of_finset_pairwise common_eigenspace_is_closed fun l _ => implies_common_eigenspace (Eqv.span_implies hx (independent_single_proj ι g l))

theorem v_set_evaluation_at_index (hx : eqv_and_measurable_structure x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : stabilizer_of_coloring (lifted_char_poly_eval ι g i) u) :
    fin_sum_inclusion (V ι x g s) u = fin_sum_inclusion (x (lifted_char_poly_eval ι g i)) u := by
  classical
  obtain ⟨K, hK, hmem, hN⟩ := exists_small_set_for_finite_indexed_family hx ι g s
  set f : ℕ → W.M.F := fun l => x (lifted_char_poly_eval ι g l)
  set Z := fun ω (l : s.erase i) => lifted_char_poly_eval ι g l ω
  have hfix : ∀ l, stabilizer_of_coloring (lifted_char_poly_eval ι g l) (f l) := fun l => Eqv.span_implies hx.eqv (independent_single_proj ι g l)
  have indep_shifted_pair_8 : measurable_wrt (lifted_char_poly_eval ι g i) fun ω (l : ({i} : Finset ℕ)) => lifted_char_poly_eval ι g l ω :=
    fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have h_prod_bound : is_nonpositive_on_special_set (span_of_finset_pairwise (s.erase i) f) :=
    hN _ (convex_cone_with_addition.span_of_finset_pairwise ⟨hK.zero, hK.smul, hK.box⟩ fun l hl => hmem l (Finset.mem_of_mem_erase hl))
  have key := (pythagorean_indep_families (Z := Z) (independent_proj_disjoint_finsets ι g
      (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s)))
    h_prod_bound (fun _ _ => (zero_cone_shift_subtraction_properties _).le) (by rwa [normed_smul_metric_space.op_zero_right])
    (convex_cone_with_addition.span_of_finset_pairwise (fixed_set_of_cocycle_nonempty_closed Z).1 fun l hl => stabilizer_of_coloring.mono (hfix l) fun _ _ e => congrFun e ⟨l, hl⟩)
    (fixed_set_of_cocycle_nonempty_closed Z).1.zero (stabilizer_of_coloring.mono (hfix i) indep_shifted_pair_8) (stabilizer_of_coloring.mono hu indep_shifted_pair_8)).2.1
  have hV : V ι x g s = f i ⊞₂ span_of_finset_pairwise (s.erase i) f := by
    change span_of_finset_pairwise s f = _
    conv_lhs => rw [← Finset.insert_erase hi]
    exact weighted_avg_insert_decompose hK (Finset.notMem_erase i s) fun l hl => hmem l (Finset.insert_erase hi ▸ hl)
  rw [hV, normed_smul_metric_space.op_commutativity]
  simpa [normed_smul_metric_space.midpoint_zero_left, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3] using key

theorem pairing_finsupp_sum_eq_mul (hx : equidistribution_structure x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    fin_sum_inclusion (V ι x g s) (mf_from_embedding_finsupp W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.additive_on_finsupp ι g β).invariant_2 _ (v_set_belongs_to_collection hx.Z_is_equivalence.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  have hu := entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.independent_single_proj ι g l
  rw [entropy_decomposition_determinant.probabilistic_independence_bounds.partition_block.Is.top (entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.sigma_is_projection ι g l),
    entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence.v_set_evaluation_at_index hx.Z_is_equivalence (hβ hl) (entropy_decomposition_determinant.probabilistic_independence_bounds.W_Z_satisfies_predicate hu.1),
        normed_smul_metric_space.hermitian_trace_form_symmetric, hx.mass _ hu]

theorem pairing_indicator_eq_vector : mf_from_embedding_finsupp W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (gamma_condition W) g s := by
  have hs : (∑ l ∈ s, Finsupp.single l (1 : ℝ)).support = s := by
    ext l; by_cases hl : l ∈ s <;> simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  unfold mf_from_embedding_finsupp V; rw [hs]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun l hl => ?_
  have h1 : (∑ l' ∈ s, Finsupp.single l' (1 : ℝ)) l = 1 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hl]
  have h2 := single_nonneg_x (W := W) (ι := ι) (g := g) l 1
  rw [NNReal.coe_one, one_smul, single_character_orthogonality_independence] at h2
  rw [h1, h2]

theorem pointwise_add_distrib (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) {A B : ℕ → saturation_set → ZMod (p ^ (j + 1))}
    (h : proper_analytic_action_data (pair_height_add (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (span_of_finset_pairwise s fun l => x (A l)) ⊞₂ (span_of_finset_pairwise s fun l => y (B l)) = span_of_finset_pairwise s fun l => x (A l)
        ⊞₂ y (B l) := by
  let Z : s ⊕ s → saturation_set → ZMod (p ^ (j + 1)) := Sum.elim (fun l => A l) fun l => B l
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data fun ω i => Z i ω := by
    have := h.comp (equiv_is_measurable (Equiv.sumArrowEquivProdArrow s s (ZMod (p ^ (j + 1)))).symm)
    convert this using 1; funext ω i; cases i <;> rfl
  obtain ⟨jac_det_field, h_char_eval⟩ := indep_pi_iff.1 one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family h_char_eval (x := Sum.elim (fun l : s => x (A l)) fun l : s => y
      (B l)) fun i => by
    cases i with
    | inl l => exact ⟨hx.valid_implies_well_formed _ (jac_det_field (.inl l)), Eqv.span_implies hx.eqv (jac_det_field (.inl l))⟩
    | inr l => exact ⟨hy.valid_implies_well_formed _ (jac_det_field (.inr l)), Eqv.span_implies hy.eqv (jac_det_field (.inr l))⟩
  exact (hK.finset_sum_distributes_over_binary_op (fun l hl => hmem (.inl ⟨l, hl⟩)) fun l hl => hmem (.inr ⟨l, hl⟩)).symm

theorem scalar_mul_pairing_invariance (hx : equidistribution_structure x m) {τ : equiv_relabeling_as_monodromy_matrix} (hτ : splitting_condition_character_orthogonality_independence (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V even_embedding x 1 (Finset.range d) ⊞₂ gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) =
      V odd_embedding x 1 (Finset.range d) ⊞₂ gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have one : eventually_identity_linear_equiv_subgroup.monotone_predicate_le (1 : transfer_structure_congruence p j) d := ⟨fun _ _ => rfl, fun l hl i hi => by
    have := Finsupp.support_single_subset hi
    simp_all⟩
  have h_char_poly_eval : ∀ (ι : ℕ ↪ ℕ) l, lifted_char_poly_eval ι (1 : transfer_structure_congruence p j) l = submodule_finite_support_basis (p ^ (j + 1)) (ι l) := fun ι l =>
      eval_single_probabilistic_independence_bounds ι l
  have hF : gamma_condition W (coordinate_projection_probabilistic_independence_bounds (character_set_range (p ^ (j + 1)) even_embedding d)) = V even_embedding (gamma_condition W : divisibility_structure W (j + 1)) (1 : transfer_structure_congruence p j)
      (Finset.range d) := by
    rw [← pairing_indicator_eq_vector, (range_single one).1]
  have ess_finite_type := pairwise_indep_symm (independence_of_indexed_families_character_orthogonality_independence_3 (prime_at_least_two p j) (Finset.range d))
  have h_indep_add_left := independence_add_right ess_finite_type
  rw [hF]
  unfold V
  rw [smul_finite_sum, finite_sum_congruence_scaled_grid_lattice_3 fun l hl => by
    rw [hx.Z_is_equivalence.eqv τ _ (independent_single_proj even_embedding 1 l), h_char_poly_eval, (hτ.2 l hl).1,
      show (fun ω => submodule_finite_support_basis (p ^ (j + 1)) (even_embedding l) ω + submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding l) ω) =
        fun ω => submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding l) ω + submodule_finite_support_basis (p ^ (j + 1)) (even_embedding l) ω from funext fun ω =>
            add_comm _ _]]
  simp only [h_char_poly_eval]
  rw [pointwise_add_distrib hx.Z_is_equivalence constant_map_is_equimeasurable (A := fun l ω => submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding l) ω + submodule_finite_support_basis
      (p ^ (j + 1)) (even_embedding l) ω)
      (B := fun l => submodule_finite_support_basis (p ^ (j + 1)) (even_embedding l)) h_indep_add_left,
    pointwise_add_distrib hx.Z_is_equivalence constant_map_is_equimeasurable (A := fun l => submodule_finite_support_basis (p ^ (j + 1)) (odd_embedding l))
        (B := fun l => submodule_finite_support_basis (p ^ (j + 1)) (even_embedding l)) ess_finite_type]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun l hl => hx.eval_le_constant_bound _ _ ?_
  exact ess_finite_type.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom _ ⟨l, hl⟩).prodMap
      (Pi.evalAddMonoidHom _ ⟨l, hl⟩))
    fun v => ⟨(fun _ => v.1, fun _ => v.2), rfl⟩)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.index_pairing_independence
