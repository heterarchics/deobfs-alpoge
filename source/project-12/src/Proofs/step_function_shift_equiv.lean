module

public import Proofs.unit_subobject_action
public import Proofs.step_complement_related
public import Proofs.row_update_invariants

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

section Lattice
variable {L : Type*} [valued_complete_lattice L]

def witt_congruence_pair (x y : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : Prop := (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def val_preserving_equiv_subgroup (L : Type*) [valued_complete_lattice L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (val_preserving_equiv_subgroup L) (step_function_structure_entropy_decomposition_determinant L) where
  smul e x := step_function_structure_entropy_decomposition_determinant.ball_map ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem val_preserving_equiv_subgroup.smul_step_eq_step_div (e : val_preserving_equiv_subgroup L) (x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) : (e • x).step a = e.1 (x.step a) := rfl
theorem val_preserving_equiv_subgroup.smul_sup_x (e : val_preserving_equiv_subgroup L) (x y : step_function_structure_entropy_decomposition_determinant L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_addition_orthogonal_pair_lattice_steps ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem val_preserving_equiv_subgroup.smul_distance_invariant (e : val_preserving_equiv_subgroup L) (x y : step_function_structure_entropy_decomposition_determinant L) : inner_product_form (e • x) (e • y) = inner_product_form x y :=
  step_function_structure_entropy_decomposition_determinant.inner_eq_under_map ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem val_preserving_equiv_subgroup.smul_of_stable (e : val_preserving_equiv_subgroup L) (S : L) : e • step_function_structure_entropy_decomposition_determinant.ite_one_zero S = step_function_structure_entropy_decomposition_determinant.ite_one_zero (e.1 S) :=
  step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem val_preserving_equiv_subgroup.step_bound_transfer (e : val_preserving_equiv_subgroup L) {x x' y : step_function_structure_entropy_decomposition_determinant L} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels x x' y) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels (e • x) (e • x') (e • y) := fun a => by
  have eval_with_bound := h a
  rwa [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, ← smul_distance_invariant e, ← smul_distance_invariant e (step_function_structure_entropy_decomposition_determinant.ite_one_zero _) x', smul_of_stable] at eval_with_bound

theorem monotone_sup_step_bound {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : step_function_structure_entropy_decomposition_determinant L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [step_function_structure_entropy_decomposition_determinant.add_step, step_function_structure_entropy_decomposition_determinant.add_step]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := lt_sub_iff_add_lt.1 hb
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

namespace witt_congruence_pair
variable {x y z x' y' : step_function_structure_entropy_decomposition_determinant L} {c c' : ℝ}
theorem Le_refl (x : step_function_structure_entropy_decomposition_determinant L) (hc : 0 ≤ c) : witt_congruence_pair x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : witt_congruence_pair x y c) : witt_congruence_pair y x c := ⟨h.2, h.1⟩
theorem trans (h : witt_congruence_pair x y c) (h' : witt_congruence_pair y z c') : witt_congruence_pair x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : witt_congruence_pair x y c) (hc : c ≤ c') : witt_congruence_pair x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : val_preserving_equiv_subgroup L) (h : witt_congruence_pair x y c) : witt_congruence_pair (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : witt_congruence_pair x y c) (h' : witt_congruence_pair x' y' c') : witt_congruence_pair (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨monotone_sup_step_bound monotone_id (fun _ => rfl) h.1 h'.1, monotone_sup_step_bound monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem Top_H_cancel {z' : step_function_structure_entropy_decomposition_determinant L} (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels z z' x) (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels z z' y)
    (h : witt_congruence_pair (x ⊞₂ z) (y ⊞₂ z) c) : witt_congruence_pair x y c := by
  have sum := h.box (Le_refl z' le_rfl)
  rwa [hz.add_right_inv hx, hz.add_right_inv hy, add_zero] at sum
end witt_congruence_pair

def equiv_valuation_valuation_equivalence_properties (p : ℕ) {ι : Type} (x y : ℕ → ι → step_function_structure_entropy_decomposition_determinant L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, witt_congruence_pair (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace equiv_valuation_valuation_equivalence_properties
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → step_function_structure_entropy_decomposition_determinant L}
theorem Le_refl (x : ℕ → ι → step_function_structure_entropy_decomposition_determinant L) : equiv_valuation_valuation_equivalence_properties p x x :=
  ⟨0, .of_forall fun D i => witt_congruence_pair.Le_refl (x D i) (zero_div _).ge⟩
theorem approx_eq_gamma (h : ∀ D i, x D i = y D i) : equiv_valuation_valuation_equivalence_properties p x y := by
  obtain rfl : x = y := funext₂ h
  exact Le_refl x
theorem symm (h : equiv_valuation_valuation_equivalence_properties p x y) : equiv_valuation_valuation_equivalence_properties p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
theorem trans (h : equiv_valuation_valuation_equivalence_properties p x y) (h' : equiv_valuation_valuation_equivalence_properties p y z) : equiv_valuation_valuation_equivalence_properties p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
theorem smul (e : ℕ → ι → val_preserving_equiv_subgroup L) (h : equiv_valuation_valuation_equivalence_properties p x y) : equiv_valuation_valuation_equivalence_properties p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
theorem box (h : equiv_valuation_valuation_equivalence_properties p x y) (h' : equiv_valuation_valuation_equivalence_properties p x' y') :
    equiv_valuation_valuation_equivalence_properties p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
theorem comp (h : equiv_valuation_valuation_equivalence_properties p x y) (f : ℕ → ι' → ι) : equiv_valuation_valuation_equivalence_properties p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem via_predicate_support {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, equiv_valuation_valuation_equivalence_properties p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : equiv_valuation_valuation_equivalence_properties p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem Top_H_cancel {z z' : step_function_structure_entropy_decomposition_determinant L} (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hx : ∀ D i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels z z' (x D i))
    (hy : ∀ D i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels z z' (y D i)) (h : equiv_valuation_valuation_equivalence_properties p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : equiv_valuation_valuation_equivalence_properties p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).Top_H_cancel hz (hx D i) (hy D i)
end equiv_valuation_valuation_equivalence_properties
end Lattice

variable {K : Type} [Field K] {M M' : finite_strict_complete_distance.{0} K}

abbrev weighted_family (M : finite_strict_complete_distance.{0} K) := M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra

def good_shift_structure (φ : weighted_family M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).map_algEndo φ ≤ y.step (a - c)

def units_to_order_iso : (weighted_family M)ˣ →* val_preserving_equiv_subgroup (M.Sub Unit) where
  toFun u := ⟨{ toFun := matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo u.1, invFun := matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo u⁻¹.1
                left_inv := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_unit_smul_inv_smul u, right_inv := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_unit_inv_smul_smul u
                map_rel_iff' := fun {a b} => ⟨fun h => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_unit_smul_inv_smul u a).ge.trans
                  ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le u⁻¹.1 h).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_unit_smul_inv_smul u b).le), matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _⟩ },
    unit_cardinality_invariance u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_one))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul u.1 v.1)))
theorem unit_smul_step_eval (u : (weighted_family M)ˣ) (x : M.F) (a : ℝ) : (units_to_order_iso u • x).step a = (x.step a).map_algEndo u.1 := rfl

section group_action_on_matroid
variable {G : Type} [Group G] (b : finite_strict_complete_distance.group_action_on_matroid G M)
theorem inverse_app_composition (g : G) (S : M.Sub Unit) : (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def group_to_order_iso_hom : G →* val_preserving_equiv_subgroup (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := inverse_app_composition b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.hom_is_group_hom g).gamma_order_anti_lex }, b.log_cubed_bound g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end group_action_on_matroid

def hom_induces_alg_endo_subalgebra_map (Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2) : weighted_family M →ₐ[K] weighted_family M' := Φ.hom_induces_compatible_algebra_homomorphism.choose
theorem app_unit_commutes_with (Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2) (φ : weighted_family M) (S : M.Sub Unit) :
    Φ.app Unit (S.map_algEndo φ) = (Φ.app Unit S).map_algEndo (hom_induces_alg_endo_subalgebra_map Φ φ) := Φ.hom_induces_compatible_algebra_homomorphism.choose_spec.2.1 φ Unit S
abbrev map_field_element {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (x : M.F) : M'.F := finite_strict_complete_distance.cone_maps_to_cone Φ (h Unit) x
theorem map_field_element_step_eq {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (x : M.F) (a : ℝ) :
    (map_field_element h x).step a = Φ.app Unit (x.step a) := rfl
theorem map_field_element_smul_units {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) (u : (weighted_family M)ˣ) (x : M.F) :
    map_field_element h (units_to_order_iso u • x) = units_to_order_iso (Units.map (hom_induces_alg_endo_subalgebra_map Φ).toMonoidHom u) • map_field_element h x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => app_unit_commutes_with Φ u.1 (x.step a))
theorem preserved_under_map_module_map_teichmuller_2 {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) {x y : M.F} {c : ℝ} :
    witt_congruence_pair (map_field_element h x) (map_field_element h y) c ↔ witt_congruence_pair x y c :=
  and_congr (forall_congr' fun _ => h.gamma_order_anti_lex) (forall_congr' fun _ => h.gamma_order_anti_lex)
theorem preserved_under_map_module_map_teichmuller_3 {Φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M'.tomatroid_structure_entropy_decomposition_determinant_2} (h : finite_strict_complete_distance.preserves_length Φ) {φ : weighted_family M} {x y : M.F} {c : ℝ} :
    good_shift_structure (hom_induces_alg_endo_subalgebra_map Φ φ) (map_field_element h x) (map_field_element h y) c ↔ good_shift_structure φ x y c :=
  forall_congr' fun a => by rw [map_field_element_step_eq, map_field_element_step_eq, ← app_unit_commutes_with, h.gamma_order_anti_lex]
theorem group_action_units_conjugation {G : Type} [Group G] (b : finite_strict_complete_distance.group_action_on_matroid G M) (g : G) (u : (weighted_family M)ˣ) :
    group_to_order_iso_hom b g * units_to_order_iso u = units_to_order_iso (Units.map (hom_induces_alg_endo_subalgebra_map (b.hom g)).toMonoidHom u) * group_to_order_iso_hom b g :=
  Subtype.ext (OrderIso.ext (funext (app_unit_commutes_with (b.hom g) u.1)))

namespace good_shift_structure
variable {φ ψ : weighted_family M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : good_shift_structure φ x y c) (hc : c ≤ c') : good_shift_structure φ x y c' := fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
theorem zero_of_stab (h : ∀ a, Stab φ (x.step a)) : good_shift_structure φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
theorem mul (h : good_shift_structure φ y z c) (h' : good_shift_structure ψ x y c') : good_shift_structure (φ * ψ) x z (c + c') := fun a => by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, add_comm, ← sub_sub]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le φ (h' a)).trans (h _)
theorem zero_2 : good_shift_structure 0 x y c := fun _ => (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_zero _).trans_le bot_le
theorem add (h : good_shift_structure φ x y c) (h' : good_shift_structure ψ x y c) : good_shift_structure (φ + ψ) x y c :=
  fun a => (matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_add_le φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : good_shift_structure φ x y c) : good_shift_structure (a • φ) x y c :=
  fun t => (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_smul_le_submodule_lattice_operations_2 a φ _).trans (h t)
theorem box (h : good_shift_structure φ x y c) (h' : good_shift_structure φ x' y' c') : good_shift_structure φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  monotone_sup_step_bound (L := M.Sub Unit) (fun _ _ => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le φ) (finite_strict_complete_distance.sub_map_iSup φ) h h'
theorem trans_near_invariant_condition (h : good_shift_structure φ y z c) (h' : witt_congruence_pair x y c') : good_shift_structure φ x z (c + c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le φ (h'.1 a)).trans (h _)
theorem additivity_of_relation (h : good_shift_structure φ x y c) (h' : witt_congruence_pair y z c') : good_shift_structure φ x z (c + c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
theorem unit_smul_left_equiv (u : (weighted_family M)ˣ) : good_shift_structure φ (units_to_order_iso u • x) y c ↔ good_shift_structure (φ * u.1) x y c :=
  forall_congr' fun a => by rw [unit_smul_step_eval, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul]
theorem unit_smul_right_equiv (u : (weighted_family M)ˣ) : good_shift_structure φ x (units_to_order_iso u • y) c ↔ good_shift_structure (u⁻¹.1 * φ) x y c :=
  forall_congr' fun a => by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul]
    exact (units_to_order_iso u).1.symm_apply_le.symm
theorem conj (h : good_shift_structure φ x y c) {u : (weighted_family M)ˣ} (hu : Commute φ u.1) :
    good_shift_structure φ (units_to_order_iso u • x) (units_to_order_iso u • y) c := by
  rwa [unit_smul_left_equiv, unit_smul_right_equiv, hu.eq, Units.inv_mul_cancel_left]
theorem Top_H_cancel {z' : M.F} (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hx : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels z z' x) (hy : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : good_shift_structure φ (x ⊞₂ z) (y ⊞₂ z) c) : good_shift_structure φ x y c := by
  have sum := h.box (zero_of_stab hφ)
  rwa [hz.add_right_inv hx, hz.add_right_inv hy, add_zero] at sum
end good_shift_structure
theorem unit_action_iff_pair {u : (weighted_family M)ˣ} {x y : M.F} {c : ℝ} :
    witt_congruence_pair (units_to_order_iso u • x) y c ↔ good_shift_structure u.1 x y c ∧ good_shift_structure u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (units_to_order_iso u).1.symm_apply_le.symm)

end entropy_decomposition_determinant.module_map_teichmuller
