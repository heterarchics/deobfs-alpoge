import Proofs.approximation_relation_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.K
open Finset tower_exp_and_integral_bounds Matrix P
attribute [local irreducible] power_2

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, growth_param_conditions x → power_2^[99] x ≤ F x
  sigma_tendsto_at_top : growth_param_conditions R
def sc_from_ack (m : ℕ) {R : ℕ} (b : growth_param_conditions R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (A_iterate_bound (pair_satisfies b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def sc_from_ack_two {R : ℕ} (b : growth_param_conditions R) : Sc := sc_from_ack 2 b
def sc_from_growth {F : ℕ → ℕ} (g : fast_growing_structure F) {R : ℕ} (b : growth_param_conditions R) : Sc := ⟨F, R, g.mono, fun x b => ((A_lower_bound_shift b).trans (A_increasing 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def conditional_on_K_parameters (j : ℕ) : ℕ := s.F^[j] s.R
theorem step_succ (j : ℕ) : s.conditional_on_K_parameters (j + 1) = s.F (s.conditional_on_K_parameters j) := Function.iterate_succ_apply' _ _ _
theorem sc_iterate_predicate (j : ℕ) : growth_param_conditions (s.conditional_on_K_parameters j) := j.rec s.sigma_tendsto_at_top fun j b => b.trans (((A_iterate_increasing _ _).trans (s.le _ b)).trans (s.step_succ j).ge)
theorem step_at_integer (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : power_2^[k] (s.conditional_on_K_parameters j) ≤ s.conditional_on_K_parameters (j + 1) :=
  (monotone_iterate_le h _).trans ((s.le _ (s.sc_iterate_predicate j)).trans (s.step_succ j).ge)
theorem up (h : i ≤ j := by omega) : s.conditional_on_K_parameters i ≤ s.conditional_on_K_parameters j := monotone_nat_of_le_succ (s.step_at_integer · 0) h
end Sc
theorem A_monotone_two_args {F : ℕ → ℕ} (g : fast_growing_structure F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class sc_reaches_class (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.conditional_on_K_parameters j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem count_in_set (s : Sc) (n k : ℕ) {j : ℕ} [h : sc_reaches_class s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.conditional_on_K_parameters k := h.le.trans (s.up l)
namespace sc_reaches_class
class bool_eq_true (b : Bool) : Prop where h : b = true
instance : bool_eq_true (no_index true) := ⟨rfl⟩
instance (priority := 10) le_of_le_x [h : bool_eq_true (Nat.ble n 65536)] : sc_reaches_class s (no_index (OfNat.ofNat n)) 0 := ⟨pair_satisfies s.sigma_tendsto_at_top (Nat.le_of_ble_eq_true h.h)⟩
instance conditional_on_K_parameters : sc_reaches_class s (s.conditional_on_K_parameters j) j := ⟨le_rfl⟩
instance height_of_base {R : ℕ} {b : growth_param_conditions R} : sc_reaches_class (sc_from_ack_two b) R 0 := ⟨le_rfl⟩
instance height_of_apply {F R} {g : fast_growing_structure F} {b : growth_param_conditions R} : sc_reaches_class (sc_from_growth g b) R 0 := ⟨le_rfl⟩
instance height_of_iterated {R : ℕ} {b : growth_param_conditions R} : sc_reaches_class (sc_from_ack k b) R 0 := ⟨le_rfl⟩
section
variable [a : sc_reaches_class s m i] [b : sc_reaches_class s n j]
instance mul : sc_reaches_class s (m * n) (max i j + 1) := ⟨(entropy_subadditive (count_in_set s m _) (count_in_set s n _)).trans (s.step_at_integer _ 1)⟩
instance add : sc_reaches_class s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [count_in_set s m (max i j), count_in_set s n (max i j)]) ((sq_le_pow_three _).trans (s.step_at_integer _ 1))⟩
instance pow : sc_reaches_class s (m ^ n) (max i j + 1) := ⟨(two_pow_q_le_C ((count_in_set s m _).trans (Nat.le_add_right _ _)) ((count_in_set s n _).trans (Nat.le_add_right _ _))).trans
  (s.step_at_integer _ 1)⟩
instance max_valuation : sc_reaches_class s (max m n) (max i j) := ⟨max_le (count_in_set s m _) (count_in_set s n _)⟩
omit b
instance factorial_2 : sc_reaches_class s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (factorial_le_tower_exp _)).trans (s.step_at_integer _ 1)⟩
instance sub_2 : sc_reaches_class s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance log_level_div : sc_reaches_class s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance height_range_card : sc_reaches_class s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : sc_reaches_class s x.1 i := ⟨x.2.le.trans a.le⟩
theorem card_transfer {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : sc_reaches_class s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : sc_reaches_class s (Fintype.card (Fin m)) i := card_transfer (Fintype.card_fin m)
end
instance mem_and_inv_mem_implies_reduction_nonzero {_ : Fintype Unit} : sc_reaches_class s (Fintype.card Unit) 0 := card_transfer (a := ⟨pair_satisfies s.sigma_tendsto_at_top⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : sc_reaches_class s (Fintype.card Empty) 0 := card_transfer (a := ⟨pair_satisfies s.sigma_tendsto_at_top⟩) Fintype.card_empty
instance bool_card_bound {_ : Fintype Bool} : sc_reaches_class s (Fintype.card Bool) 0 := card_transfer (a := ⟨pair_satisfies s.sigma_tendsto_at_top⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : sc_reaches_class s (Fintype.card σ) i] [sc_reaches_class s (Fintype.card τ) j]
instance prod_card_bound {_ : Fintype (σ × τ)} : sc_reaches_class s (Fintype.card (σ × τ)) (max i j + 1) := card_transfer (Fintype.card_prod σ τ)
instance joint_filter {_ : Fintype (σ ⊕ τ)} : sc_reaches_class s (Fintype.card (σ ⊕ τ)) (max i j + 1) := card_transfer (Fintype.card_sum (α := σ) (β := τ))
instance over_of_apply {_ : Fintype (τ → σ)} : sc_reaches_class s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact card_transfer Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : sc_reaches_class s (Fintype.card (Option σ)) (max i 0 + 1) := card_transfer (a := add (b := ⟨pair_satisfies s.sigma_tendsto_at_top⟩)) Fintype.card_option
instance subtype_card_bound {p : σ → Prop} {_ : Fintype {x // p x}} : sc_reaches_class s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) state_predicate (t : Finset σ) : sc_reaches_class s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance nat_sub_ceil_div_one : sc_reaches_class s (to_lex_ordering K K) 0 := ⟨pair_satisfies s.sigma_tendsto_at_top (k := 1)⟩
instance nat_mul_floor_div_inequality : sc_reaches_class s (to_lex_ordering ℝ ℂ) 0 := ⟨pair_satisfies s.sigma_tendsto_at_top (k := 2)⟩
instance rank_K_unit_reaches_class_zero : sc_reaches_class s (to_lex_ordering K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] [sc_reaches_class s (to_lex_ordering K α) i] [sc_reaches_class s (to_lex_ordering K β) j] {_ : Fintype σ} {_ : Fintype τ} [sc_reaches_class s (Fintype.card σ) k]
  [sc_reaches_class s (Fintype.card τ) l]
instance rank_K_prod_reaches_class_max_plus_one : sc_reaches_class s (to_lex_ordering K (α × β)) (max i j + 1) := card_transfer (m := to_lex_ordering K α + to_lex_ordering K β) Fintype.card_sum
instance function_finite_dimensional_bound : sc_reaches_class s (to_lex_ordering K (σ → α)) (max k i + 1) := card_transfer (m := Fintype.card σ * to_lex_ordering K α) (Fintype.card_prod _ _)
instance nat_succ_sub_ceil_div_succ : sc_reaches_class s (to_lex_ordering K (Matrix σ τ α)) (max k (max l i + 1) + 1) := function_finite_dimensional_bound (α := τ → α)
end sc_reaches_class

variable [Field K] [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] [FiniteDimAlgebraicClosure K γ] [FiniteDimAlgebraicClosure K E]
class algebraic_element (K : Type) [Field K] (s : Sc) {β : Type} [FiniteDimAlgebraicClosure K β] (b : β) (j : outParam ℕ) : Prop where al : coordinate_integrality K (s.conditional_on_K_parameters j) b
class place_type_measure_minkowski_constructions (K : Type) [Field K] (s : Sc) {α β : Type} [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : to_lex_ordering K α ≤ s.conditional_on_K_parameters j
  h : mv_poly_8_vars K (s.conditional_on_K_parameters j) f
class strong_transcendental_witness (K : Type) [Field K] (s : Sc) {α β : Type} [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] (f : α → β) (j : outParam ℕ) : Prop where p : place_type_measure_minkowski_constructions K s f j
variable (K β) in
class linear_constraints [AddCommGroup β] : Prop where add : ∀ x y : β, FiniteDimAlgebraicClosure.e (K := K) (x + y) = FiniteDimAlgebraicClosure.e x + FiniteDimAlgebraicClosure.e y
variable (K E) in
class good_ring [CommRing E] : Prop extends linear_constraints K E where
  prod : ∀ {α ι : Type} [FiniteDimAlgebraicClosure K α] {R : ℕ}, growth_param_conditions R → to_lex_ordering K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, mv_poly_8_vars K R (f i)) →
    mv_poly_8_vars K (power_2^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, growth_param_conditions R → vanishing_ideal_cone_geometry R z → coordinate_integrality K (power_2^[8] R) z
  la : ∀ {R : ℕ} {z : E}, growth_param_conditions R → coordinate_integrality K R z → vanishing_ideal_cone_geometry (power_2^[8] R) z
instance : good_ring K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (finset_prod_x n c h) (monotone_iterate_le (by omega) _)
  al _ h _ := complex_ball_monotone h (A_iterate_increasing _ _)
  la _ h := complex_ball_monotone (h ()) (A_iterate_increasing _ _)
instance : good_ring ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := finite_product_algebraic b n
  al b := complex_algebraic_membership b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (bounded_add_tower_exp_and_integral_bounds (R := power_2^[4] R) (complex_ball_monotone (algebraMap_preserves_valuation Complex.ofRealHom (h (0 : Fin 2))) (A_iterate_increasing 4 R))
    (bounded_mul_tower_exp_and_integral_bounds (algebraMap_preserves_valuation Complex.ofRealHom (h (1 : Fin 2))) (algebraic_from_power_condition b 1 (by omega) (by simp)) (pair_satisfies b)) ((pair_satisfies b).trans (A_iterate_increasing 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : linear_constraints K α] [v : linear_constraints K β] [Fintype σ] [Fintype τ]
instance : linear_constraints K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : linear_constraints K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : linear_constraints K (Matrix σ τ α) := inferInstanceAs (linear_constraints K (σ → τ → α))
instance algebraic_element.zero_2 : algebraic_element K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ zero_bounded_tower_exp_and_integral_bounds (pair_satisfies s.sigma_tendsto_at_top)⟩
end
namespace algebraic_element
theorem up {b : β} (h : algebraic_element K s b i) (l : i ≤ j := by omega) : coordinate_integrality K (s.conditional_on_K_parameters j) b := fun x => complex_ball_monotone (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : algebraic_element K s a i] [h' : algebraic_element K s b j] : algebraic_element K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) ack_le_add_iter [Fintype σ] {b : σ → β} {x : σ} [h : algebraic_element K s b i] : algebraic_element K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : algebraic_element K s b i] : algebraic_element K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance inv_2 [Field E] [r : good_ring K E] {z : E} [h : algebraic_element K s z i] : algebraic_element K s z⁻¹ (i + 1) :=
  ⟨fun y => complex_ball_monotone (r.al ((s.sc_iterate_predicate i).trans (A_iterate_increasing 8 _)) (bounded_inv_tower_exp_and_integral_bounds (r.la (s.sc_iterate_predicate i) h.al)) y) (s.step_at_integer i 16)⟩
variable [CommRing E] [r : good_ring K E]
theorem of_fintype_sum {z : E} (h : vanishing_ideal_cone_geometry (s.conditional_on_K_parameters i) z) : algebraic_element K s z (i + 1) := ⟨fun y => complex_ball_monotone (r.al (s.sc_iterate_predicate i) h y) (s.step_at_integer i 8)⟩
instance int {c : ℤ} [h : sc_reaches_class s c.natAbs i] : algebraic_element K s (c : E) (i + 1) := of_fintype_sum (int_abs_le_implies_bounded ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (pair_satisfies (s.sc_iterate_predicate i)))
instance equiv_refl_nat [h : sc_reaches_class s n i] : algebraic_element K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance one_2 : algebraic_element K s (1 : E) 1 := Nat.cast_one (R := E) ▸ equiv_refl_nat (h := ⟨pair_satisfies s.sigma_tendsto_at_top⟩)
instance le_of_le_x [n.AtLeastTwo] [sc_reaches_class.bool_eq_true (Nat.ble n 65536)] : algebraic_element K s (no_index (OfNat.ofNat n) : E) 1 := equiv_refl_nat (h := .le_of_le_x)
instance sub_of_unit [FiniteDimAlgebraicClosure K ℂ] [good_ring K ℂ] : algebraic_element K s Complex.I 1 := of_fintype_sum (algebraic_from_power_condition (s.sc_iterate_predicate 0) 1 (by omega) (by simp))
end algebraic_element

end fast_growing_bounds_algebraic.K
