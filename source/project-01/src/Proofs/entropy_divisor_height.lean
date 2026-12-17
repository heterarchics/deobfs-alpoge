module

public import Proofs.entropy_decomposition_bound
public import Proofs.finsupp_weighted_combination
public import Proofs.renaming_subgroup
public import Proofs.empty_module_16

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_word_quotient_entropy
open adelic_structure

variable {A : adelic_structure}

abbrev mem_and_inv_mem_implies_reduction_nonzero (a : structure_sigma_decomposition_and_lattice A) : structure_sigma_decomposition_and_lattice A →₀ ℤ := Finsupp.single a 1

inductive entropy_relation (A : adelic_structure) : (structure_sigma_decomposition_and_lattice A →₀ ℤ) → ℝ → Prop
  | neg (t : structure_sigma_decomposition_and_lattice A) : entropy_relation A (-mem_and_inv_mem_implies_reduction_nonzero t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.step_family) :
      entropy_relation A (mem_and_inv_mem_implies_reduction_nonzero (mk_word U (filter_implies_vanishing hU))) (-Real.binEntropy (finite_strict_complete_distance.r_log_bound U))
  | add (a b : structure_sigma_decomposition_and_lattice A) : entropy_relation A (mem_and_inv_mem_implies_reduction_nonzero (a + b) - (mem_and_inv_mem_implies_reduction_nonzero a + mem_and_inv_mem_implies_reduction_nonzero b)) 0
  | sub (a b : structure_sigma_decomposition_and_lattice A) : entropy_relation A (mem_and_inv_mem_implies_reduction_nonzero a + mem_and_inv_mem_implies_reduction_nonzero b - mem_and_inv_mem_implies_reduction_nonzero (a + b)) 0
  | mapped_sub {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : entropy_relation A (mem_and_inv_mem_implies_reduction_nonzero (mk_word (mapped_sub g S) (vanishing_map_forward _ h)) - mem_and_inv_mem_implies_reduction_nonzero (mk_word S h))
        (A.moment_matrix g S - finite_strict_complete_distance.r_log_bound S * Real.log (matrix_max_abs_entry g) - row_support_log_sum g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.sub_module_closure_inductive S) :
      entropy_relation A (mem_and_inv_mem_implies_reduction_nonzero (mk_word (flat S) (vanishing_map_backward _ h)) + mem_and_inv_mem_implies_reduction_nonzero (mk_word (invariant_2 S) (vanishing_map_forward _ h)) - mem_and_inv_mem_implies_reduction_nonzero (mk_word S h))
        (A.moment_matrix (left_inclusion_matrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem act_preserves_membership (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {U : A.M.Sub Unit} (hU : U ∈ A.step_family) : (A.act.hom g).app Unit U ∈ A.step_family := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.action_step_commute g x a hx⟩

def move (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : (structure_sigma_decomposition_and_lattice A →₀ ℤ) →+ (structure_sigma_decomposition_and_lattice A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_single_matrix_word_quotient_entropy (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (a : structure_sigma_decomposition_and_lattice A) : move g (mem_and_inv_mem_implies_reduction_nonzero a) = mem_and_inv_mem_implies_reduction_nonzero (g • a) := Finsupp.mapDomain_single

theorem entropy_relation.move (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {c : structure_sigma_decomposition_and_lattice A →₀ ℤ} {γ : ℝ} (h : entropy_relation A c γ) : entropy_relation A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_single_matrix_word_quotient_entropy] using entropy_relation.neg (g • t)
  | step hU => simpa only [move_single_matrix_word_quotient_entropy, smul_quotient_mk_commutes, A.log_bound_invariant] using entropy_relation.step (act_preserves_membership g hU)
  | add a b => simpa only [map_sub, map_add, move_single_matrix_word_quotient_entropy, structure_sigma_decomposition_and_lattice.smul_add_distrib] using entropy_relation.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, move_single_matrix_word_quotient_entropy, structure_sigma_decomposition_and_lattice.smul_add_distrib] using entropy_relation.sub (g • a) (g • b)
  | mapped_sub hg h =>
    simpa only [map_sub, move_single_matrix_word_quotient_entropy, smul_quotient_mk_commutes, matroid_structure_entropy_decomposition_determinant_2.Hom.graded_component_homomorphism_compat, matrix_index_group_action_invariant, A.log_bound_invariant] using entropy_relation.mapped_sub hg (act_preserves g h)
  | cut h =>
    simpa only [map_sub, map_add, move_single_matrix_word_quotient_entropy, smul_quotient_mk_commutes, matroid_structure_entropy_decomposition_determinant_2.Hom.graded_component_homomorphism_compat, matroid_structure_entropy_decomposition_determinant_2.Hom.reindex_t_app, matrix_index_group_action_invariant]
      using entropy_relation.cut (act_preserves g h)

def decomposable_predicate (A : adelic_structure) : Type 1 := {r : (structure_sigma_decomposition_and_lattice A →₀ ℤ) × ℝ // entropy_relation A r.1 r.2}

instance : SMul (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (decomposable_predicate A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_one_eq_id_alt (c : structure_sigma_decomposition_and_lattice A →₀ ℤ) : move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id

theorem move_mul (g h : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (c : structure_sigma_decomposition_and_lattice A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))

instance : MulAction (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (decomposable_predicate A) where
  one_smul _ := Subtype.ext (Prod.ext (move_one_eq_id_alt _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def tograded_submodule_family : (structure_sigma_decomposition_and_lattice A →₀ ℤ) →+ graded_submodule_family A := (Finsupp.linearCombination ℤ subring_of_pairs).toAddMonoidHom

theorem to_divisor_map_single (a : structure_sigma_decomposition_and_lattice A) : tograded_submodule_family (mem_and_inv_mem_implies_reduction_nonzero a) = subring_of_pairs a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)

theorem entropy_relation.height_implies_bound {c : structure_sigma_decomposition_and_lattice A →₀ ℤ} {γ : ℝ} (h : entropy_relation A c γ) : bounded_by_decomposition (tograded_submodule_family c) γ := by
  cases h with
  | neg t => simpa only [map_neg, to_divisor_map_single] using bounded_by_decomposition.int_neg_primrec t
  | step hU => simpa only [to_divisor_map_single] using bounded_by_decomposition.exists_independent_single_family (.hensel_derivative_val_one_factorization hU)
  | add a b => simpa only [map_sub, map_add, to_divisor_map_single, sub_self] using bounded_by_decomposition.zero_2
  | sub a b => simpa only [map_sub, map_add, to_divisor_map_single, sub_self] using bounded_by_decomposition.zero_2
  | mapped_sub hg h => simpa only [map_sub, to_divisor_map_single] using bounded_by_decomposition.lift_operator (.mapped_sub hg h)
  | cut h => simpa only [map_sub, map_add, to_divisor_map_single] using bounded_by_decomposition.lift_operator (.step_indicator_diff_orthogonal_pair_lattice_steps h)

def fst_divisor_height (r : decomposable_predicate A) : structure_sigma_decomposition_and_lattice A →₀ ℤ := r.1.1

theorem construction_additive (n n' : decomposable_predicate A →₀ ℕ) : maximal_submonoid_extension.subst_scalar_commute fst_divisor_height (n + n') = maximal_submonoid_extension.subst_scalar_commute fst_divisor_height n + maximal_submonoid_extension.subst_scalar_commute fst_divisor_height n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem fst_divisor_height_single (r : decomposable_predicate A) (k : ℕ) : maximal_submonoid_extension.subst_scalar_commute fst_divisor_height (Finsupp.single r k) = k • fst_divisor_height r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem height_sum_eq (n : decomposable_predicate A →₀ ℕ) : bounded_by_decomposition (tograded_submodule_family (maximal_submonoid_extension.subst_scalar_commute fst_divisor_height n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [maximal_submonoid_extension.subst_scalar_commute] using bounded_by_decomposition.zero_2
  | add n n' h h' =>
    rw [construction_additive, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [fst_divisor_height_single, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.height_implies_bound.approx_nsmul k

def is_effective_divisor (c : structure_sigma_decomposition_and_lattice A →₀ ℤ) : Prop := ∃ n, maximal_submonoid_extension.subst_scalar_commute fst_divisor_height n = c

theorem entropy_relation.height_implies_effective {c : structure_sigma_decomposition_and_lattice A →₀ ℤ} {γ : ℝ} (h : entropy_relation A c γ) : is_effective_divisor c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (fst_divisor_height_single _ _).trans (one_smul _ _)⟩

theorem is_effective_divisor.add {c c' : structure_sigma_decomposition_and_lattice A →₀ ℤ} (h : is_effective_divisor c) (h' : is_effective_divisor c') : is_effective_divisor (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', construction_additive n n'⟩

theorem single_is_effective (a : structure_sigma_decomposition_and_lattice A) : is_effective_divisor (mem_and_inv_mem_implies_reduction_nonzero a) := by
  induction a using structure_sigma_decomposition_and_lattice.is_unit_of_is_unit_submodule with | _ ι S h
  refine induction_principle_submodule_elimination_and_entropy (P := fun ι _ S => ∀ h : A.sub_module_closure_inductive S, is_effective_divisor (mem_and_inv_mem_implies_reduction_nonzero (mk_word S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (entropy_relation.step hU).height_implies_effective
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (entropy_relation.add (mk_word S h) (mk_word S' h')).height_implies_effective.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [mk_word_map_eq e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (entropy_relation.mapped_sub hg h).height_implies_effective.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (entropy_relation.cut h).height_implies_effective.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (entropy_relation.neg (mk_word (invariant_2 S) (vanishing_map_forward _ h))).height_implies_effective
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (entropy_relation.neg (mk_word (flat S) (vanishing_map_backward _ h))).height_implies_effective
      rwa [add_neg_cancel_comm] at h₁

theorem exists_solution_of_nonzero (A : adelic_structure) : ∃ f : structure_sigma_decomposition_and_lattice A → ℝ, (∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) a, f (g • a) = f a) ∧
    ∃ φ : (structure_sigma_decomposition_and_lattice A →₀ ℤ) →+ ℝ, (∀ a, φ (mem_and_inv_mem_implies_reduction_nonzero a) = f a) ∧ ∀ c γ, entropy_relation A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := maximal_submonoid_extension.invariant_dual_exists (G := exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) exists_renaming_subgroup.exists_renaming_closure_finite
    (fst_divisor_height (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => bounded_by_decomposition.quantity_E_nonpositive (A := A) (by simpa only [hn, map_zero] using height_sum_eq n))
    single_is_effective (fun b => (entropy_relation.neg b).height_implies_effective)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, fst_divisor_height] using hf ⟨(c, γ), h⟩

end entropy_decomposition_determinant.matrix_word_quotient_entropy
