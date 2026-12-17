module

public import Proofs.empty_module_17

@[expose] public section

open Finsupp
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem injective_matrix_row_operations_rref {l l' : ℕ} : norm_map_2 q l = norm_map_2 q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem eq_iff_eval_eq (hq : 2 ≤ q) {l : ℕ} {ω ω' : product_finite_type} : coeff_in_W_of_sum_mem q l ω = coeff_in_W_of_sum_mem q l ω' ↔ ω (norm_map_2 q l) = ω' (norm_map_2 q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [coeff_in_W_of_sum_mem, coeff_in_W_of_sum_mem, h]⟩
  have lt : ∀ ω : product_finite_type, (ω (norm_map_2 q l) : ℕ) < q := fun ω => (ω (norm_map_2 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : product_finite_type) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => coeff_in_W_of_sum_mem q (ι l) ω
theorem ev_single_eq (ω : product_finite_type) (l : ℕ) : ev q ι ω (single l 1) = coeff_in_W_of_sum_mem q (ι l) ω := by simp [ev]
theorem ev_truncate_congruence {ω ω' : product_finite_type} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (norm_map_2 q (ι l)) = ω' (norm_map_2 q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [coeff_in_W_of_sum_mem, h l hl]

open Classical in
def update_at_indices (ω : product_finite_type) (x : ℕ → ZMod q) : product_finite_type := fun n =>
  if h : ∃ l, norm_map_2 q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem shift_agrees_outside_index_range (ω : product_finite_type) (x : ℕ → ZMod q) {n : pair_index_type_entropy_decomposition_determinant} (h : ∀ l, norm_map_2 q (ι l) ≠ n) : update_at_indices ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem shift_recovers_sequence_value (hq : 2 ≤ q) (ω : product_finite_type) (x : ℕ → ZMod q) (l : ℕ) : coeff_in_W_of_sum_mem q (ι l) (update_at_indices ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', norm_map_2 q (ι l') = norm_map_2 q (ι l) := ⟨l, rfl⟩
  have size : class_with_size_at_least_two.size (norm_map_2 q (ι l)) = q := Nat.sub_add_cancel hq
  rw [coeff_in_W_of_sum_mem, update_at_indices, dite_eq_left h, ι.injective (injective_matrix_row_operations_rref.1 h.choose_spec), Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem shift_extensionality (hq : 2 ≤ q) {ω ω' : product_finite_type} (h : ∀ l, coeff_in_W_of_sum_mem q (ι l) ω = coeff_in_W_of_sum_mem q (ι l) ω')
    (h' : ∀ n, (∀ l, norm_map_2 q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, norm_map_2 q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (eq_iff_eval_eq hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : product_finite_type) : product_finite_type := update_at_indices ι ω fun l => ev q ι ω (f (single l 1))
theorem pull_evaluation_commutes (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : product_finite_type) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [ev_single_eq, pull, shift_recovers_sequence_value ι hq]
theorem pull_identity_matrix_row_operations_rref_2 (hq : 2 ≤ q) (ω : product_finite_type) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  shift_extensionality ι hq (fun l => by rw [← ev_single_eq, pull_evaluation_commutes ι hq, Module.End.one_apply, ev_single_eq]) fun _ => shift_agrees_outside_index_range ι _ _
theorem pull_composition_matrix_row_operations_rref_2 (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : product_finite_type) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine shift_extensionality ι hq (fun l => ?_) fun n hn => ?_
  · rw [← ev_single_eq, ← ev_single_eq, pull_evaluation_commutes ι hq, pull_evaluation_commutes ι hq, pull_evaluation_commutes ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, shift_agrees_outside_index_range ι _ _ hn, shift_agrees_outside_index_range ι _ _ hn, shift_agrees_outside_index_range ι _ _ hn]

def base_tag_true (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm product_finite_type where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← pull_composition_matrix_row_operations_rref_2 ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_identity_matrix_row_operations_rref_2 ι hq ω
      right_inv ω := by rw [← pull_composition_matrix_row_operations_rref_2 ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_identity_matrix_row_operations_rref_2 ι hq ω }
  map_one' := Equiv.ext (pull_identity_matrix_row_operations_rref_2 ι hq)
  map_mul' g h := Equiv.ext (pull_composition_matrix_row_operations_rref_2 ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem inverse_linear_equiv_evaluation (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : product_finite_type) (a : ℕ →₀ ZMod q) :
    ev q ι ((base_tag_true ι hq g).symm ω) a = ev q ι ω (g a) := pull_evaluation_commutes ι hq _ ω a
theorem inverse_perm_agrees_outside_range (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : product_finite_type) {n : pair_index_type_entropy_decomposition_determinant}
    (h : ∀ l, norm_map_2 q (ι l) ≠ n) : (base_tag_true ι hq g).symm ω n = ω n :=
  shift_agrees_outside_index_range ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem renaming_from_linear_equiv (hq : 2 ≤ q) {π : Equiv.Perm product_finite_type} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (triple_from_pair : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, norm_map_2 q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (tail_span : ∀ l ∉ T, g (single l 1) = single l 1) (of_target : ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => norm_map_2 q (ι l)) := by
  refine Renaming.inv_2 (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, norm_map_2 q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (eq_iff_eval_eq hq).1 ?_
      rw [← ev_single_eq, triple_from_pair, tail_span l fun hl => hn (Finset.mem_image_of_mem _ hl), ev_single_eq]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (eq_iff_eval_eq hq).1 ?_
    rw [← ev_single_eq, ← ev_single_eq, triple_from_pair, triple_from_pair]
    exact ev_truncate_congruence ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (of_target l hl hk)⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_row_operations_rref
