module

public import Proofs.unit_subobject_action
public import Proofs.step_complementarity
public import Proofs.row_update_invariants

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section Lattice
variable {L : Type*} [valued_complete_lattice L]

def witt_congruence_pair (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : Prop :=
  (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def val_preserving_equiv_subgroup (L : Type*) [valued_complete_lattice L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (val_preserving_equiv_subgroup L) (step_function_structure_entropy_decomposition_determinant L) where
  smul e x := step_function_structure_entropy_decomposition_determinant.map_step_function ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem val_preserving_equiv_subgroup.smul_step_eq_apply (e : val_preserving_equiv_subgroup L) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (e • x).step a = e.1 (x.step a) :=
  rfl
theorem val_preserving_equiv_subgroup.box_equivariant (e : val_preserving_equiv_subgroup L) (x y : step_function_structure_entropy_decomposition_determinant L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  step_function_structure_entropy_decomposition_determinant.midpoint_commutes_unconditionally ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem val_preserving_equiv_subgroup.bracket_group_invariant (e : val_preserving_equiv_subgroup L) (x y : step_function_structure_entropy_decomposition_determinant L) : fin_sum_inclusion (e • x) (e • y) = fin_sum_inclusion x y :=
  step_function_structure_entropy_decomposition_determinant.inner_eq_under_map ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top (fun a b => e.1.map_inf a b) x y
theorem val_preserving_equiv_subgroup.smul_of_stable (e : val_preserving_equiv_subgroup L) (S : L) : e • step_function_structure_entropy_decomposition_determinant.lift_equiv S = step_function_structure_entropy_decomposition_determinant.lift_equiv (e.1 S) :=
  step_function_structure_entropy_decomposition_determinant.f_preserves_step ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem val_preserving_equiv_subgroup.transitive_via (e : val_preserving_equiv_subgroup L) {x x' y : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' y) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (e • x) (e • x') (e • y) := fun a => by
  unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level
  rw [val_preserving_equiv_subgroup.smul_step_eq_apply, ← val_preserving_equiv_subgroup.smul_of_stable, val_preserving_equiv_subgroup.bracket_group_invariant, val_preserving_equiv_subgroup.bracket_group_invariant]
  exact h a

theorem monotone_map_box_inequality {f : L → L} (mono : Monotone f)
    (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : step_function_structure_entropy_decomposition_determinant L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [step_function_structure_entropy_decomposition_determinant.add_step_in_D, step_function_structure_entropy_decomposition_determinant.add_step_in_D]
  refine le_iInf₂ fun b hb => ?_
  have hb' : b + (c + c') ∈ Set.Iio a := by simp only [Set.mem_Iio] at hb ⊢; linarith
  refine (mono (iInf₂_le _ hb')).trans ((sup _).trans_le (iSup_le fun s => ?_))
  refine (mono.map_inf_le _ _).trans (le_iSup_of_le (s - c) (inf_le_inf (h s) ((h' _).trans_eq ?_)))
  congr 1; ring

namespace witt_congruence_pair
variable {x y z x' y' : step_function_structure_entropy_decomposition_determinant L} {c c' : ℝ}
theorem identity_2 (x : step_function_structure_entropy_decomposition_determinant L) (hc : 0 ≤ c) : witt_congruence_pair x x c :=
  ⟨fun a => x.anti (sub_le_self a hc), fun a => x.anti (sub_le_self a hc)⟩
theorem symm (h : witt_congruence_pair x y c) : witt_congruence_pair y x c := And.symm h
theorem trans (h : witt_congruence_pair x y c) (h' : witt_congruence_pair y z c') : witt_congruence_pair x z (c + c') :=
  ⟨fun a => by simpa only [sub_sub] using (h.1 a).trans (h'.1 _),
    fun a => by simpa only [sub_sub, add_comm c] using (h'.2 a).trans (h.2 _)⟩
theorem mono (h : witt_congruence_pair x y c) (hc : c ≤ c') : witt_congruence_pair x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (by linarith)), fun a => (h.2 a).trans (x.anti (by linarith))⟩
theorem smul (e : val_preserving_equiv_subgroup L) (h : witt_congruence_pair x y c) : witt_congruence_pair (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : witt_congruence_pair x y c) (h' : witt_congruence_pair x' y' c') : witt_congruence_pair (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨monotone_map_box_inequality (f := id) monotone_id (fun _ => rfl) h.1 h'.1,
    monotone_map_box_inequality (f := id) monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem of_stab {z' : step_function_structure_entropy_decomposition_determinant L} (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' x) (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' y)
    (h : witt_congruence_pair (x ⊞₂ z) (y ⊞₂ z) c) : witt_congruence_pair x y c := by
  have := h.box (identity_2 z' le_rfl)
  rwa [hz.between_add_n_identity hx, hz.between_add_n_identity hy, add_zero] at this
end witt_congruence_pair

def same_charpoly_under_rep (p : ℕ) {ι : Type} (x y : ℕ → ι → step_function_structure_entropy_decomposition_determinant L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, witt_congruence_pair (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace same_charpoly_under_rep
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → step_function_structure_entropy_decomposition_determinant L}
theorem identity_2 (x : ℕ → ι → step_function_structure_entropy_decomposition_determinant L) : same_charpoly_under_rep p x x :=
  ⟨0, .of_forall fun D i => witt_congruence_pair.identity_2 _ (zero_div _).ge⟩
theorem of_equality (h : ∀ D i, x D i = y D i) : same_charpoly_under_rep p x y :=
  ⟨0, .of_forall fun D i => by rw [h D i]; exact witt_congruence_pair.identity_2 _ (zero_div _).ge⟩
theorem symm (h : same_charpoly_under_rep p x y) : same_charpoly_under_rep p y x :=
  h.imp fun _ hc => hc.mono fun _ h i => (h i).symm
theorem trans (h : same_charpoly_under_rep p x y) (h' : same_charpoly_under_rep p y z) : same_charpoly_under_rep p x z :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).trans (h.2 i)⟩
theorem smul (e : ℕ → ι → val_preserving_equiv_subgroup L) (h : same_charpoly_under_rep p x y) :
    same_charpoly_under_rep p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D h i => (h i).smul (e D i)
theorem box (h : same_charpoly_under_rep p x y) (h' : same_charpoly_under_rep p x' y') :
    same_charpoly_under_rep p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i :=
  let ⟨c, hc⟩ := h; let ⟨c', hc'⟩ := h'
  ⟨c + c', (hc.and hc').mono fun D h i => by rw [add_div]; exact (h.1 i).box (h.2 i)⟩
theorem comp (h : same_charpoly_under_rep p x y) (f : ℕ → ι' → ι) :
    same_charpoly_under_rep p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D h i => h (f D i)
theorem of_finite_fibers_x {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, same_charpoly_under_rep p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : same_charpoly_under_rep p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, (eventually_all.2 hc).mono fun D h i =>
    (h (f i) ⟨i, rfl⟩).mono (by gcongr; exact hC ⟨f i, rfl⟩)⟩
theorem of_stab {z z' : step_function_structure_entropy_decomposition_determinant L} (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hx : ∀ D i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' (x D i))
    (hy : ∀ D i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' (y D i))
    (h : same_charpoly_under_rep p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : same_charpoly_under_rep p x y :=
  h.imp fun _ hc => hc.mono fun D h i => witt_congruence_pair.of_stab hz (hx D i) (hy D i) (h i)
end same_charpoly_under_rep
end Lattice

variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K}

abbrev weighted_family (M : finite_strict_complete_distance.{0} K) := M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra

def good_shift_structure (φ : weighted_family M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).sub_map_by_endomorphism φ ≤ y.step (a - c)

def units_to_order_iso_sub : (weighted_family M)ˣ →* val_preserving_equiv_subgroup (M.Sub Unit) where
  toFun u := ⟨{ toFun := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism u.1, invFun := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism u⁻¹.1
                left_inv := matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_map_unit_smul u, right_inv := matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_map_unit_inv_smul u
                map_rel_iff' := fun {a b} => ⟨fun h => (matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_map_unit_smul u a).ge.trans
                  ((matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support u⁻¹.1 h).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_map_unit_smul u b).le),
                  matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _⟩ },
    unit_action_preserves_card u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul u.1 v.1)))
theorem units_action_step_commutes (u : (weighted_family M)ˣ) (x : M.F) (a : ℝ) :
    (units_to_order_iso_sub u • x).step a = (x.step a).sub_map_by_endomorphism u.1 := rfl

section group_action_on_matroid
variable {G : Type} [Group G] (b : finite_strict_complete_distance.group_action_on_matroid G M)
theorem hom_inv_app_unit_left_inv (g : G) (S : M.Sub Unit) :
    (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def group_to_order_iso_sub : G →* val_preserving_equiv_subgroup (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := hom_inv_app_unit_left_inv b g,
                right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.hom_is_group_hom g).iff_not_succ }, b.theta_log_map g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end group_action_on_matroid

def hom_induces_alg_endo_subalgebra_map (Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4) : weighted_family M →ₐ[K] weighted_family M' := Φ.hom_induced_algebra_map_on_center.choose
theorem hom_app_unit_commutes_with_unit_action (Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4) (φ : weighted_family M) (S : M.Sub Unit) :
    Φ.app Unit (S.sub_map_by_endomorphism φ) = (Φ.app Unit S).sub_map_by_endomorphism (hom_induces_alg_endo_subalgebra_map Φ φ) :=
  Φ.hom_induced_algebra_map_on_center.choose_spec.2.1 φ Unit S
abbrev transported_element {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (x : M.F) : M'.F :=
  finite_strict_complete_distance.lift_filter_from_submodule Φ (h Unit) x
theorem map_field_element_step_eq {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (x : M.F) (a : ℝ) :
    (transported_element h x).step a = Φ.app Unit (x.step a) := rfl
theorem map_field_element_smul_units {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) (u : (weighted_family M)ˣ) (x : M.F) :
    transported_element h (units_to_order_iso_sub u • x) = units_to_order_iso_sub (Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom u) • transported_element h x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => hom_app_unit_commutes_with_unit_action Φ u.1 (x.step a))
theorem transported_distance_eq {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) {x y : M.F} {c : ℝ} :
    witt_congruence_pair (transported_element h x) (transported_element h y) c ↔ witt_congruence_pair x y c := by
  simp only [witt_congruence_pair, map_field_element_step_eq, h.iff_not_succ]
theorem transported_eq {Φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom M'.tomatroid_structure_entropy_decomposition_determinant_4} (h : finite_strict_complete_distance.preserves_length Φ) {φ : weighted_family M} {x y : M.F}
    {c : ℝ} : good_shift_structure (hom_induces_alg_endo_subalgebra_map Φ φ) (transported_element h x) (transported_element h y) c ↔ good_shift_structure φ x y c := by
  simp only [good_shift_structure, map_field_element_step_eq, ← hom_app_unit_commutes_with_unit_action, h.iff_not_succ]
theorem group_units_cross_relation {G : Type} [Group G] (b : finite_strict_complete_distance.group_action_on_matroid G M) (g : G) (u : (weighted_family M)ˣ) :
    group_to_order_iso_sub b g * units_to_order_iso_sub u = units_to_order_iso_sub (Units.map (hom_induces_alg_endo_subalgebra_map (b.hom g)).toMonoidHom u) * group_to_order_iso_sub b g :=
  Subtype.ext (OrderIso.ext (funext fun S => hom_app_unit_commutes_with_unit_action (b.hom g) u.1 S))

namespace good_shift_structure
variable {φ ψ : weighted_family M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : good_shift_structure φ x y c) (hc : c ≤ c') : good_shift_structure φ x y c' :=
  fun a => (h a).trans (y.anti (by linarith))
theorem stab_self_zero (h : ∀ a, Stab φ (x.step a)) : good_shift_structure φ x x 0 := fun a => by
  rw [sub_zero]; exact h a
theorem mul (h : good_shift_structure φ y z c) (h' : good_shift_structure ψ x y c') : good_shift_structure (φ * ψ) x z (c + c') := fun a => by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, show a - (c + c') = a - c' - c by ring]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support φ (h' a)).trans (h _)
theorem integrable_zero_2 : good_shift_structure 0 x y c := fun _ => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_zero _).trans_le bot_le
theorem add (h : good_shift_structure φ x y c) (h' : good_shift_structure ψ x y c) : good_shift_structure (φ + ψ) x y c :=
  fun a => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_add_le φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : good_shift_structure φ x y c) : good_shift_structure (a • φ) x y c :=
  fun t => (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_smul_le_submodule_lattice_operations_2 a φ _).trans (h t)
theorem box (h : good_shift_structure φ x y c) (h' : good_shift_structure φ x' y' c') :
    good_shift_structure φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  monotone_map_box_inequality (f := fun S => matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism φ S) (fun _ _ => matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support φ)
    (fun A => finite_strict_complete_distance.seminorm_iSup_eq_iSup φ A) h h'
theorem add_right_2 (h : good_shift_structure φ y z c) (h' : witt_congruence_pair x y c') : good_shift_structure φ x z (c + c') := fun a => by
  rw [show a - (c + c') = a - c' - c by ring]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support φ (h'.1 a)).trans (h _)
theorem add_left_near_invariant_condition (h : good_shift_structure φ x y c) (h' : witt_congruence_pair y z c') : good_shift_structure φ x z (c + c') := fun a => by
  rw [← sub_sub]; exact (h a).trans (h'.1 _)
theorem conj (h : good_shift_structure φ x y c) {u : (weighted_family M)ˣ} (hu : Commute φ u.1) :
    good_shift_structure φ (units_to_order_iso_sub u • x) (units_to_order_iso_sub u • y) c := fun a => by
  rw [units_action_step_commutes, units_action_step_commutes, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, hu.eq, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (h a)
theorem of_stab {z' : M.F} (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' x) (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : good_shift_structure φ (x ⊞₂ z) (y ⊞₂ z) c) : good_shift_structure φ x y c := by
  have := h.box (stab_self_zero hφ)
  rwa [hz.between_add_n_identity hx, hz.between_add_n_identity hy, add_zero] at this
end good_shift_structure
theorem iff_conj_pair {u : (weighted_family M)ˣ} {x y : M.F} {c : ℝ} :
    witt_congruence_pair (units_to_order_iso_sub u • x) y c ↔ good_shift_structure u.1 x y c ∧ good_shift_structure u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => ((units_to_order_iso_sub u).1.symm_apply_le).symm)

end entropy_decomposition_determinant.module_map_teichmuller
