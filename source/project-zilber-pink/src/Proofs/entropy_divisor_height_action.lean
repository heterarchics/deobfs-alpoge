module

public import Proofs.entropy_decomposition_2
public import Proofs.finsupp_additive_homomorphism
public import Proofs.renaming_subgroup
public import Proofs.empty_module_10

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open matroid_structure_entropy_decomposition_determinant_3

variable {A : matroid_structure_entropy_decomposition_determinant_3}

abbrev lift_mul_invariance (a : matroid_isomorphism A) : matroid_isomorphism A →₀ ℤ := Finsupp.single a 1

inductive entropy_move_inductive (A : matroid_structure_entropy_decomposition_determinant_3) : (matroid_isomorphism A →₀ ℤ) → ℝ → Prop
  | neg (t : matroid_isomorphism A) : entropy_move_inductive A (-lift_mul_invariance t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.step_family) :
      entropy_move_inductive A (lift_mul_invariance (zmod_char_group_homomorphism U (base_case_is_good hU))) (-Real.binEntropy (finite_strict_complete_distance.theta_log_map U))
  | add (a b : matroid_isomorphism A) : entropy_move_inductive A (lift_mul_invariance (a + b) - (lift_mul_invariance a + lift_mul_invariance b)) 0
  | sub (a b : matroid_isomorphism A) : entropy_move_inductive A (lift_mul_invariance a + lift_mul_invariance b - lift_mul_invariance (a + b)) 0
  | g_S_bound {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
      entropy_move_inductive A (lift_mul_invariance (zmod_char_group_homomorphism (g_S_bound g S) (good_closed_under_matrix_map _ h)) - lift_mul_invariance (zmod_char_group_homomorphism S h))
        (A.delta_i g S - finite_strict_complete_distance.theta_log_map S * Real.log (matrix_max_abs_entry g) - row_support_log_sum g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) :
      entropy_move_inductive A
        (lift_mul_invariance (zmod_char_group_homomorphism (flat S) (good_closed_under_matrix_preimage _ h)) + lift_mul_invariance (zmod_char_group_homomorphism (submodule_map_sum_elim_zero S) (good_closed_under_matrix_map _ h))
          - lift_mul_invariance (zmod_char_group_homomorphism S h))
        (A.delta_i (left_inclusion_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem group_action_preserves_collection (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {U : A.M.Sub Unit} (hU : U ∈ A.step_family) :
    (A.act.hom g).app Unit U ∈ A.step_family := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, A.transfer_map_on_scaled_filtration g x a hx⟩

def move (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (matroid_isomorphism A →₀ ℤ) →+ (matroid_isomorphism A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_commutes_with_embedding_matrix_word_quotient_entropy (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (a : matroid_isomorphism A) : move g (lift_mul_invariance a) = lift_mul_invariance (g • a) :=
  Finsupp.mapDomain_single

theorem entropy_move_inductive.move (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {c : matroid_isomorphism A →₀ ℤ} {γ : ℝ} (h : entropy_move_inductive A c γ) :
    entropy_move_inductive A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_commutes_with_embedding_matrix_word_quotient_entropy] using entropy_move_inductive.neg (g • t)
  | step hU =>
    simpa only [move_commutes_with_embedding_matrix_word_quotient_entropy, smul_quotient_mk_commutes, admissible_structure_entropy_decomposition_determinant.log_bound_invariant] using entropy_move_inductive.step (group_action_preserves_collection g hU)
  | add a b => simpa only [map_sub, map_add, move_commutes_with_embedding_matrix_word_quotient_entropy, matroid_isomorphism.group_action_distributes_over_addition_matrix_word_quotient_entropy] using entropy_move_inductive.add (g • a) _
  | sub a b => simpa only [map_sub, map_add, move_commutes_with_embedding_matrix_word_quotient_entropy, matroid_isomorphism.group_action_distributes_over_addition_matrix_word_quotient_entropy] using entropy_move_inductive.sub (g • a) _
  | g_S_bound hg h =>
    simpa only [map_sub, move_commutes_with_embedding_matrix_word_quotient_entropy, smul_quotient_mk_commutes, matroid_structure_entropy_decomposition_determinant_4.Hom.eval_map_commutes_group_action_estimates, tau_projection_commutes_with_action, admissible_structure_entropy_decomposition_determinant.log_bound_invariant]
      using entropy_move_inductive.g_S_bound hg (is_unit_submodule_map g h)
  | cut h =>
    simpa only [map_sub, map_add, move_commutes_with_embedding_matrix_word_quotient_entropy, smul_quotient_mk_commutes, matroid_structure_entropy_decomposition_determinant_4.Hom.eval_map_commutes_group_action_estimates, matroid_structure_entropy_decomposition_determinant_4.Hom.reindex_t_app, tau_projection_commutes_with_action]
      using entropy_move_inductive.cut (is_unit_submodule_map g h)

def multilinear_decomposition_property (A : matroid_structure_entropy_decomposition_determinant_3) : Type 1 := {r : (matroid_isomorphism A →₀ ℤ) × ℝ // entropy_move_inductive A r.1 r.2}

instance : SMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (multilinear_decomposition_property A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_identity (c : matroid_isomorphism A →₀ ℤ) : move 1 c = c := by
  simp [move]

theorem move_mul (g h : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (c : matroid_isomorphism A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, mul_smul]
  rfl

instance : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (multilinear_decomposition_property A) where
  one_smul _ := Subtype.ext (Prod.ext (move_identity _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def tofast_growing_structure : (matroid_isomorphism A →₀ ℤ) →+ fast_growing_structure A := (Finsupp.linearCombination ℤ to_onnf_abbrev).toAddMonoidHom

theorem to_of_single (a : matroid_isomorphism A) : tofast_growing_structure (lift_mul_invariance a) = to_onnf_abbrev a :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem entropy_move_inductive.implies_to_matrix_word_quotient_entropy {c : matroid_isomorphism A →₀ ℤ} {γ : ℝ} (h : entropy_move_inductive A c γ) : bounded_by_decomposition (tofast_growing_structure c) γ := by
  cases h with
  | neg t => simpa only [map_neg, to_of_single] using bounded_by_decomposition.neg_2 t
  | step hU => simpa only [to_of_single] using bounded_by_decomposition.entropy_dual_neg (entropy_decomposition_matrix_word_quotient_entropy_3.approximate_function hU)
  | add a b => simpa only [map_sub, map_add, to_of_single, sub_self] using bounded_by_decomposition.integrable_zero_2 (A := A)
  | sub a b => simpa only [map_sub, map_add, to_of_single, sub_self] using bounded_by_decomposition.integrable_zero_2 (A := A)
  | g_S_bound hg h => simpa only [map_sub, to_of_single] using bounded_by_decomposition.graph_is_open (growth_bound_structure.g_S_bound hg h)
  | cut h => simpa only [map_sub, map_add, to_of_single] using bounded_by_decomposition.graph_is_open (growth_bound_structure.predicate_monotone_in_radius_v2 h)

def fst_divisor_height (r : multilinear_decomposition_property A) : matroid_isomorphism A →₀ ℤ := r.1.1

theorem additive_cone_pairing_decomposition (n n' : multilinear_decomposition_property A →₀ ℕ) :
    maximal_submonoid_extension.multiset_product_of_family fst_divisor_height (n + n') = maximal_submonoid_extension.multiset_product_of_family fst_divisor_height n + maximal_submonoid_extension.multiset_product_of_family fst_divisor_height n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem single_support_cone_pairing_decomposition (r : multilinear_decomposition_property A) (k : ℕ) :
    maximal_submonoid_extension.multiset_product_of_family fst_divisor_height (Finsupp.single r k) = k • fst_divisor_height r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem of_matrix_word_quotient_entropy (n : multilinear_decomposition_property A →₀ ℕ) :
    bounded_by_decomposition (tofast_growing_structure (maximal_submonoid_extension.multiset_product_of_family fst_divisor_height n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [maximal_submonoid_extension.multiset_product_of_family] using bounded_by_decomposition.integrable_zero_2 (A := A)
  | add n n' hn hn' =>
    rw [additive_cone_pairing_decomposition, map_add, Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring]
    exact hn.add hn'
  | single r k =>
    rw [single_support_cone_pairing_decomposition, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.implies_to_matrix_word_quotient_entropy.entropy_scalar_mult k

def is_effective_divisor (c : matroid_isomorphism A →₀ ℤ) : Prop := ∃ n, maximal_submonoid_extension.multiset_product_of_family fst_divisor_height n = c

theorem entropy_move_inductive.implies_matrix_word_quotient_entropy {c : matroid_isomorphism A →₀ ℤ} {γ : ℝ} (h : entropy_move_inductive A c γ) : is_effective_divisor c :=
  ⟨Finsupp.single (⟨(c, γ), h⟩ : multilinear_decomposition_property A) 1, (single_support_cone_pairing_decomposition _ 1).trans (one_smul _ _)⟩

theorem is_effective_divisor.add {c c' : matroid_isomorphism A →₀ ℤ} (h : is_effective_divisor c) (h' : is_effective_divisor c') : is_effective_divisor (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', additive_cone_pairing_decomposition n n'⟩

theorem of_single (a : matroid_isomorphism A) : is_effective_divisor (lift_mul_invariance a) := by
  refine matroid_isomorphism.lift_equiv (fun ι _ S h => ?_) a
  refine good_predicate_induction_principle (P := fun ι _ S => ∀ h : A.sub_module_closure_inductive S, is_effective_divisor (lift_mul_invariance (zmod_char_group_homomorphism S h)))
    (fun U hU _ => (entropy_move_inductive.step hU).implies_matrix_word_quotient_entropy) ?_ ?_ ?_ ?_ h h
  · intro ι κ _ _ S S' hS hS' ih ih' _
    have e := (entropy_move_inductive.add (zmod_char_group_homomorphism S hS) (zmod_char_group_homomorphism S' hS')).implies_matrix_word_quotient_entropy.add ((ih hS).add (ih' hS'))
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ e S hS ih h'
    rw [mk_word_map_eq e hS h']
    exact ih hS
  · intro ι κ _ _ g S hS hg ih _
    have e := (entropy_move_inductive.g_S_bound hg hS).implies_matrix_word_quotient_entropy.add (ih hS)
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ S hS ih
    have e := (entropy_move_inductive.cut hS).implies_matrix_word_quotient_entropy.add (ih hS)
    rw [sub_add_cancel] at e
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa only [add_neg_cancel_right] using
        e.add (entropy_move_inductive.neg (zmod_char_group_homomorphism (submodule_map_sum_elim_zero S) (good_closed_under_matrix_map _ hS))).implies_matrix_word_quotient_entropy
    · simpa only [add_neg_cancel_comm] using
        e.add (entropy_move_inductive.neg (zmod_char_group_homomorphism (flat S) (good_closed_under_matrix_preimage _ hS))).implies_matrix_word_quotient_entropy

theorem exists_solution_of_nonzero (A : matroid_structure_entropy_decomposition_determinant_3) : ∃ f : matroid_isomorphism A → ℝ, (∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) a, f (g • a) = f a) ∧
    ∃ φ : (matroid_isomorphism A →₀ ℤ) →+ ℝ, (∀ a, φ (lift_mul_invariance a) = f a) ∧ ∀ c γ, entropy_move_inductive A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hinv⟩ := maximal_submonoid_extension.exists_invariant_function (G := exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) exists_renaming_subgroup.subgroup_closure_finite
    (fst_divisor_height (A := A)) (fun r => r.1.2)
    (fun g _ _ => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => bounded_by_decomposition.error_term_nonpositive (by simpa [hn] using of_matrix_word_quotient_entropy n))
    of_single fun b => (entropy_move_inductive.neg b).implies_matrix_word_quotient_entropy
  refine ⟨f, hinv, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, ?_⟩
  intro c γ h
  simpa [Finsupp.linearCombination_apply, zsmul_eq_mul, fst_divisor_height] using hf (⟨(c, γ), h⟩ : multilinear_decomposition_property A)

end entropy_decomposition_determinant.matrix_word_quotient_entropy
