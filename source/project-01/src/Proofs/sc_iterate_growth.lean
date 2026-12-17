import Proofs.approximation_relation_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open Finset tower_exp_and_integral_bounds Matrix P
attribute [local irreducible] power_sum_product_bound

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, growth_param_conditions x → power_sum_product_bound^[99] x ≤ F x
  sigma_tendsto_at_top : growth_param_conditions R
def sc_from_ack (m : ℕ) {R : ℕ} (b : growth_param_conditions R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (tower_exp_iterate_le_ack4 (computable_binary_composition_computable_function_closure_5 b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def sc_from_ack_two {R : ℕ} (b : growth_param_conditions R) : Sc := sc_from_ack 2 b
def sc_from_growth {F : ℕ → ℕ} (g : graded_submodule_family F) {R : ℕ} (b : growth_param_conditions R) : Sc := ⟨F, R, g.mono, fun x b => ((iterated_map_bound_bounded_k b).trans (bound_A_monotone 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def conditional_on_K_parameters (j : ℕ) : ℕ := s.F^[j] s.R
theorem computable_succ_computable_function_closure_5 (j : ℕ) : s.conditional_on_K_parameters (j + 1) = s.F (s.conditional_on_K_parameters j) := Function.iterate_succ_apply' _ _ _
theorem sc_iterate_predicate (j : ℕ) : growth_param_conditions (s.conditional_on_K_parameters j) := j.rec s.sigma_tendsto_at_top fun j b => b.trans (((iterate_tower_exp_ge_identity _ _).trans (s.le _ b)).trans (s.computable_succ_computable_function_closure_5 j).ge)
theorem succ_from_bound (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : power_sum_product_bound^[k] (s.conditional_on_K_parameters j) ≤ s.conditional_on_K_parameters (j + 1) :=
  (iterate_tower_exp_monotone_in_k h _).trans ((s.le _ (s.sc_iterate_predicate j)).trans (s.computable_succ_computable_function_closure_5 j).ge)
theorem up (h : i ≤ j := by omega) : s.conditional_on_K_parameters i ≤ s.conditional_on_K_parameters j := monotone_nat_of_le_succ (s.succ_from_bound · 0) h
end Sc
theorem ack_bound_by_iterate_bounded_complex_field_properties {F : ℕ → ℕ} (g : graded_submodule_family F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class sc_reaches_class (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.conditional_on_K_parameters j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem count_in_set (s : Sc) (n k : ℕ) {j : ℕ} [h : sc_reaches_class s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.conditional_on_K_parameters k := h.le.trans (s.up l)
namespace sc_reaches_class
class bool_eq_true (b : Bool) : Prop where h : b = true
instance : bool_eq_true (no_index true) := ⟨rfl⟩
instance (priority := 10) le_of_le_x [h : bool_eq_true (Nat.ble n 65536)] : sc_reaches_class s (no_index (OfNat.ofNat n)) 0 := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top (Nat.le_of_ble_eq_true h.h)⟩
instance conditional_on_K_parameters : sc_reaches_class s (s.conditional_on_K_parameters j) j := ⟨le_rfl⟩
instance height_of_base {R : ℕ} {b : growth_param_conditions R} : sc_reaches_class (sc_from_ack_two b) R 0 := ⟨le_rfl⟩
instance height_of_apply {F R} {g : graded_submodule_family F} {b : growth_param_conditions R} : sc_reaches_class (sc_from_growth g b) R 0 := ⟨le_rfl⟩
instance height_of_iterated {R : ℕ} {b : growth_param_conditions R} : sc_reaches_class (sc_from_ack k b) R 0 := ⟨le_rfl⟩
section
variable [a : sc_reaches_class s m i] [b : sc_reaches_class s n j]
instance mul : sc_reaches_class s (m * n) (max i j + 1) := ⟨(valuation_mul_mono (count_in_set s m _) (count_in_set s n _)).trans (s.succ_from_bound _ 1)⟩
instance add : sc_reaches_class s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [count_in_set s m (max i j), count_in_set s n (max i j)]) ((sq_le_two_pow_approximation_growth_bounds _).trans (s.succ_from_bound _ 1))⟩
instance pow : sc_reaches_class s (m ^ n) (max i j + 1) := ⟨(two_pow_q_le_C ((count_in_set s m _).trans (Nat.le_add_right _ _)) ((count_in_set s n _).trans (Nat.le_add_right _ _))).trans
  (s.succ_from_bound _ 1)⟩
instance max_valuation : sc_reaches_class s (max m n) (max i j) := ⟨max_le (count_in_set s m _) (count_in_set s n _)⟩
omit b
instance factorization_into_roots : sc_reaches_class s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (factorial_le_tower_exp _)).trans (s.succ_from_bound _ 1)⟩
instance sub_2 : sc_reaches_class s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance map_div_2 : sc_reaches_class s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance height_range_card : sc_reaches_class s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : sc_reaches_class s x.1 i := ⟨x.2.le.trans a.le⟩
theorem pred_iff_subst {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : sc_reaches_class s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : sc_reaches_class s (Fintype.card (Fin m)) i := pred_iff_subst (Fintype.card_fin m)
end
instance mem_and_inv_mem_implies_reduction_nonzero {_ : Fintype Unit} : sc_reaches_class s (Fintype.card Unit) 0 := pred_iff_subst (a := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : sc_reaches_class s (Fintype.card Empty) 0 := pred_iff_subst (a := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top⟩) Fintype.card_empty
instance bool_card_bound {_ : Fintype Bool} : sc_reaches_class s (Fintype.card Bool) 0 := pred_iff_subst (a := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : sc_reaches_class s (Fintype.card σ) i] [sc_reaches_class s (Fintype.card τ) j]
instance prod_card_bound {_ : Fintype (σ × τ)} : sc_reaches_class s (Fintype.card (σ × τ)) (max i j + 1) := pred_iff_subst (Fintype.card_prod σ τ)
instance sum_is_type_fn {_ : Fintype (σ ⊕ τ)} : sc_reaches_class s (Fintype.card (σ ⊕ τ)) (max i j + 1) := pred_iff_subst (Fintype.card_sum (α := σ) (β := τ))
instance fin_succ_is_type_fn {_ : Fintype (τ → σ)} : sc_reaches_class s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact pred_iff_subst Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : sc_reaches_class s (Fintype.card (Option σ)) (max i 0 + 1) := pred_iff_subst (a := add (b := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top⟩)) Fintype.card_option
instance subtype_card_bound {p : σ → Prop} {_ : Fintype {x // p x}} : sc_reaches_class s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) to_finsupp_monomial_lemmas (t : Finset σ) : sc_reaches_class s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance rank_K_K_reaches_class_zero : sc_reaches_class s (card_ge_three_bound K K) 0 := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top (k := 1)⟩
instance rank_complex_over_real_reaches_class_zero : sc_reaches_class s (card_ge_three_bound ℝ ℂ) 0 := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top (k := 2)⟩
instance rank_K_unit_reaches_class_zero : sc_reaches_class s (card_ge_three_bound K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] [sc_reaches_class s (card_ge_three_bound K α) i] [sc_reaches_class s (card_ge_three_bound K β) j] {_ : Fintype σ} {_ : Fintype τ} [sc_reaches_class s (Fintype.card σ) k]
  [sc_reaches_class s (Fintype.card τ) l]
instance continuous_fin_cons_of_analytic : sc_reaches_class s (card_ge_three_bound K (α × β)) (max i j + 1) := pred_iff_subst (m := card_ge_three_bound K α + card_ge_three_bound K β) Fintype.card_sum
instance function_finite_dimensional_bound : sc_reaches_class s (card_ge_three_bound K (σ → α)) (max k i + 1) := pred_iff_subst (m := Fintype.card σ * card_ge_three_bound K α) (Fintype.card_prod _ _)
instance matrix_finite_dimensional_bound : sc_reaches_class s (card_ge_three_bound K (Matrix σ τ α)) (max k (max l i + 1) + 1) := function_finite_dimensional_bound (α := τ → α)
end sc_reaches_class

variable [Field K] [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] [FiniteDimAlgebraicClosure K γ] [FiniteDimAlgebraicClosure K E]
class algebraic_element (K : Type) [Field K] (s : Sc) {β : Type} [FiniteDimAlgebraicClosure K β] (b : β) (j : outParam ℕ) : Prop where al : coordinate_integrality K (s.conditional_on_K_parameters j) b
class place_type_measure_minkowski_constructions (K : Type) [Field K] (s : Sc) {α β : Type} [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : card_ge_three_bound K α ≤ s.conditional_on_K_parameters j
  h : hermitian_complex_structure K (s.conditional_on_K_parameters j) f
class strong_transcendental_witness (K : Type) [Field K] (s : Sc) {α β : Type} [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] (f : α → β) (j : outParam ℕ) : Prop where p : place_type_measure_minkowski_constructions K s f j
variable (K β) in
class linear_constraints [AddCommGroup β] : Prop where add : ∀ x y : β, FiniteDimAlgebraicClosure.e (K := K) (x + y) = FiniteDimAlgebraicClosure.e x + FiniteDimAlgebraicClosure.e y
variable (K E) in
class good_ring [CommRing E] : Prop extends linear_constraints K E where
  prod : ∀ {α ι : Type} [FiniteDimAlgebraicClosure K α] {R : ℕ}, growth_param_conditions R → card_ge_three_bound K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, hermitian_complex_structure K R (f i)) →
    hermitian_complex_structure K (power_sum_product_bound^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, growth_param_conditions R → vanishing_ideal_cone_geometry R z → coordinate_integrality K (power_sum_product_bound^[8] R) z
  la : ∀ {R : ℕ} {z : E}, growth_param_conditions R → coordinate_integrality K R z → vanishing_ideal_cone_geometry (power_sum_product_bound^[8] R) z
instance : good_ring K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (prod_2 n c h) (iterate_tower_exp_monotone_in_k (by omega) _)
  al _ h _ := predicate_monotone_in_R_tower_exp_and_integral_bounds h (iterate_tower_exp_ge_identity _ _)
  la _ h := predicate_monotone_in_R_tower_exp_and_integral_bounds (h ()) (iterate_tower_exp_ge_identity _ _)
instance : good_ring ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := finite_product_algebraic b n
  al b := complex_algebraic_membership b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (bounded_add_tower_exp_and_integral_bounds (R := power_sum_product_bound^[4] R) (predicate_monotone_in_R_tower_exp_and_integral_bounds (algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure Complex.ofRealHom (h (0 : Fin 2))) (iterate_tower_exp_ge_identity 4 R))
    (bounded_mul_tower_exp_and_integral_bounds (algebraic_preserved_under_ring_hom_algebraic_dependence_matroid_closure Complex.ofRealHom (h (1 : Fin 2))) (algebraic_from_power_condition b 1 (by omega) (by simp)) (computable_binary_composition_computable_function_closure_5 b)) ((computable_binary_composition_computable_function_closure_5 b).trans (iterate_tower_exp_ge_identity 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : linear_constraints K α] [v : linear_constraints K β] [Fintype σ] [Fintype τ]
instance : linear_constraints K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : linear_constraints K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : linear_constraints K (Matrix σ τ α) := inferInstanceAs (linear_constraints K (σ → τ → α))
instance algebraic_element.zero_2 : algebraic_element K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ zero_bounded_tower_exp_and_integral_bounds (computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top)⟩
end
namespace algebraic_element
theorem up {b : β} (h : algebraic_element K s b i) (l : i ≤ j := by omega) : coordinate_integrality K (s.conditional_on_K_parameters j) b := fun x => predicate_monotone_in_R_tower_exp_and_integral_bounds (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : algebraic_element K s a i] [h' : algebraic_element K s b j] : algebraic_element K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) primrec_fst_of_tuple [Fintype σ] {b : σ → β} {x : σ} [h : algebraic_element K s b i] : algebraic_element K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : algebraic_element K s b i] : algebraic_element K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance inv_2 [Field E] [r : good_ring K E] {z : E} [h : algebraic_element K s z i] : algebraic_element K s z⁻¹ (i + 1) :=
  ⟨fun y => predicate_monotone_in_R_tower_exp_and_integral_bounds (r.al ((s.sc_iterate_predicate i).trans (iterate_tower_exp_ge_identity 8 _)) (bounded_inv_tower_exp_and_integral_bounds (r.la (s.sc_iterate_predicate i) h.al)) y) (s.succ_from_bound i 16)⟩
variable [CommRing E] [r : good_ring K E]
theorem of_le_pow_two {z : E} (h : vanishing_ideal_cone_geometry (s.conditional_on_K_parameters i) z) : algebraic_element K s z (i + 1) := ⟨fun y => predicate_monotone_in_R_tower_exp_and_integral_bounds (r.al (s.sc_iterate_predicate i) h y) (s.succ_from_bound i 8)⟩
instance int {c : ℤ} [h : sc_reaches_class s c.natAbs i] : algebraic_element K s (c : E) (i + 1) := of_le_pow_two (int_abs_le_implies_bounded ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (computable_binary_composition_computable_function_closure_5 (s.sc_iterate_predicate i)))
instance padic_alg_cl_nat_cast [h : sc_reaches_class s n i] : algebraic_element K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance one_2 : algebraic_element K s (1 : E) 1 := Nat.cast_one (R := E) ▸ padic_alg_cl_nat_cast (h := ⟨computable_binary_composition_computable_function_closure_5 s.sigma_tendsto_at_top⟩)
instance le_of_le_x [n.AtLeastTwo] [sc_reaches_class.bool_eq_true (Nat.ble n 65536)] : algebraic_element K s (no_index (OfNat.ofNat n) : E) 1 := padic_alg_cl_nat_cast (h := .le_of_le_x)
instance implies_of_pred [FiniteDimAlgebraicClosure K ℂ] [good_ring K ℂ] : algebraic_element K s Complex.I 1 := of_le_pow_two (algebraic_from_power_condition (s.sc_iterate_predicate 0) 1 (by omega) (by simp))
end algebraic_element

end fast_growing_bounds_algebraic.K
