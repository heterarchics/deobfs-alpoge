module

public import Proofs.empty_module_18

@[expose] public section

open Finsupp

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref

variable {q : ℕ} (ι : ℕ ↪ ℕ)

private theorem size_of (hq : 2 ≤ q) (l : ℕ) : class_with_size_at_least_two.size (trace_JAJA q l) = q := by
  simp [trace_JAJA, class_with_size_at_least_two.size]; omega

theorem injective_character_orthogonality_independence_3 {l l' : ℕ} : trace_JAJA q l = trace_JAJA q l' ↔ l = l' := ⟨congrArg Prod.snd, fun h => h ▸ rfl⟩

theorem eval_eq_iff_pointwise_eq (hq : 2 ≤ q) {l : ℕ} {ω ω' : saturation_set} :
    submodule_finite_support_basis q l ω = submodule_finite_support_basis q l ω' ↔ ω (trace_JAJA q l) = ω' (trace_JAJA q l) := by
  have h (ω : saturation_set) : (ω (trace_JAJA q l) : ℕ) < q := (ω (trace_JAJA q l)).isLt.trans_eq (size_of hq l)
  simp only [submodule_finite_support_basis, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h _), Fin.val_inj]

variable (q) in
def ev (ω : saturation_set) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q :=
  linearCombination (ZMod q) fun l => submodule_finite_support_basis q (ι l) ω

theorem ev_single (ω : saturation_set) (l : ℕ) : ev q ι ω (single l 1) = submodule_finite_support_basis q (ι l) ω := by simp [ev]

theorem eval_congr_on_vars {ω ω' : saturation_set} {a : ℕ →₀ ZMod q}
    (h : ∀ l ∈ a.support, ω (trace_JAJA q (ι l)) = ω' (trace_JAJA q (ι l))) :
    ev q ι ω a = ev q ι ω' a := Finset.sum_congr rfl fun l hl => by simp only [submodule_finite_support_basis, h l hl]

open Classical in
def modify_omega (ω : saturation_set) (x : ℕ → ZMod q) : saturation_set := fun n =>
  if h : ∃ l, trace_JAJA q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n

theorem modify_omega_unchanged_off_indices (ω : saturation_set) (x : ℕ → ZMod q) {n : pair_index_type_entropy_decomposition_determinant} (h : ∀ l, trace_JAJA q (ι l) ≠ n) :
    modify_omega ι ω x n = ω n := dite_eq_right (not_exists.2 h)

theorem modify_omega_eval_recovers (hq : 2 ≤ q) (ω : saturation_set) (x : ℕ → ZMod q) (l : ℕ) :
    submodule_finite_support_basis q (ι l) (modify_omega ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩; have e : ∃ l', trace_JAJA q (ι l') = trace_JAJA q (ι l) := ⟨l, rfl⟩
  simp only [submodule_finite_support_basis, modify_omega, dite_eq_left e, ι.injective (injective_character_orthogonality_independence_3.1 e.choose_spec), Fin.val_ofNat,
    size_of hq, Nat.mod_eq_of_lt (ZMod.val_lt (x l)), ZMod.natCast_zmod_val]

theorem omega_eq_of_eval_and_off_indices (hq : 2 ≤ q) {ω ω' : saturation_set} (h : ∀ l, submodule_finite_support_basis q (ι l) ω = submodule_finite_support_basis q (ι l) ω')
    (h' : ∀ n, (∀ l, trace_JAJA q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := funext fun n => by
  by_cases e : ∃ l, trace_JAJA q (ι l) = n
  exacts [e.choose_spec ▸ (eval_eq_iff_pointwise_eq hq).1 (h _), h' n (not_exists.1 e)]

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : saturation_set) : saturation_set :=
  modify_omega ι ω fun l => ev q ι ω (f (single l 1))

theorem ev_pull (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : saturation_set) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := LinearMap.congr_fun
  (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (by simp [ev, pull, modify_omega_eval_recovers ι hq]) :
    ev q ι (pull ι f ω) = (ev q ι ω).comp f) a

theorem pull_identity_matrix_row_operations_rref_3 (hq : 2 ≤ q) (ω : saturation_set) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  omega_eq_of_eval_and_off_indices ι hq (fun l => by rw [← ev_single, ev_pull ι hq, Module.End.one_apply, ev_single])
    fun n hn => modify_omega_unchanged_off_indices ι ω _ hn

theorem pull_composition_matrix_row_operations_rref_3 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : saturation_set) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) :=
  omega_eq_of_eval_and_off_indices ι hq (fun l => by simp only [← ev_single, ev_pull ι hq, Module.End.mul_apply])
    fun n hn => by simp only [pull, modify_omega_unchanged_off_indices ι _ _ hn]

def multiplicative_action_instance (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm saturation_set where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by
        rw [← pull_composition_matrix_row_operations_rref_3 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_identity_matrix_row_operations_rref_3 ι hq ω
      right_inv ω := by
        rw [← pull_composition_matrix_row_operations_rref_3 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_identity_matrix_row_operations_rref_3 ι hq ω }
  map_one' := Equiv.ext (pull_identity_matrix_row_operations_rref_3 ι hq)
  map_mul' g h := Equiv.ext (pull_composition_matrix_row_operations_rref_3 ι hq h.symm.toLinearMap g.symm.toLinearMap)

theorem ev_symm_linear_equiv_to_perm (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : saturation_set)
    (a : ℕ →₀ ZMod q) : ev q ι ((multiplicative_action_instance ι hq g).symm ω) a = ev q ι ω (g a) := ev_pull ι hq _ ω a

theorem symm_linear_equiv_to_perm_off_indices (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : saturation_set) {n : pair_index_type_entropy_decomposition_determinant}
    (h : ∀ l, trace_JAJA q (ι l) ≠ n) : (multiplicative_action_instance ι hq g).symm ω n = ω n :=
  show pull ι g.toLinearMap ω n = ω n from modify_omega_unchanged_off_indices ι ω _ h

theorem renaming_preservation_under_restricted_map (hq : 2 ≤ q) {π : Equiv.Perm saturation_set} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (eval_family_on_support : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a))
    (other : ∀ ω n, (∀ l, trace_JAJA q (ι l) ≠ n) → π.symm ω n = ω n) {T : Finset ℕ}
    (tail_span : ∀ l ∉ T, g (single l 1) = single l 1)
    (Z_satisfies_relation : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => trace_JAJA q (ι l)) := by
  classical
  set I := T.image fun l => trace_JAJA q (ι l)
  have hoff : ∀ μ, ∀ n ∉ I, π.symm μ n = μ n := fun μ n hn => by
    by_cases hl : ∃ l, trace_JAJA q (ι l) = n
    · obtain ⟨l, rfl⟩ := hl
      refine (eval_eq_iff_pointwise_eq hq).1 ?_
      rw [← ev_single, ← ev_single, eval_family_on_support, tail_span l fun h => hn (Finset.mem_image_of_mem _ h)]
    · exact other μ n fun l h => hl ⟨l, h⟩
  refine ⟨fun ω => Setoid.ker_def.2 (funext fun n => by simpa using (hoff (π ω) n n.2).symm),
    fun ω ω' h => ?_⟩
  rw [entropy_decomposition_determinant.submodule_family_from_aux, Setoid.ker_def] at h ⊢
  simp only [funext_iff, Subtype.forall] at h ⊢
  let extended_siegel_domain : saturation_set := fun n => if n ∈ I then π ω' n else π ω n
  have h_j_invariant_cases : π.symm extended_siegel_domain = ω := funext fun n => by
    by_cases hn : n ∈ I
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      refine (eval_eq_iff_pointwise_eq hq).1 ?_
      rw [← ev_single, eval_family_on_support, eval_congr_on_vars (ω' := π ω') ι fun k hk => ?_, ← eval_family_on_support, ev_single,
        Equiv.symm_apply_apply]
      · unfold submodule_finite_support_basis; rw [h _ hn]
      · have h_in_cone : trace_JAJA q (ι k) ∈ I := Finset.mem_image_of_mem _ (Z_satisfies_relation l hl hk)
        simp only [extended_siegel_domain, h_in_cone, ↓reduceIte]
    · rw [hoff extended_siegel_domain n hn]; simpa [extended_siegel_domain, hn] using (hoff (π ω) n hn).symm
  intro m hm
  simpa [extended_siegel_domain, hm] using
    (congrFun (show extended_siegel_domain = π ω by rw [← h_j_invariant_cases, Equiv.apply_symm_apply]) m).symm

end entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref
